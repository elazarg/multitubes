/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Heterogeneous pure differential privacy for a binary release

Each dataset carries the probability of releasing one. For a neighboring pair a privacy
factor bounds the probability ratio in both directions for each of the two outcomes.
The strongest lower bound that one endpoint forces at the other is a monotone map of the
unit interval. The least lax majorant of prescribed floors decides compatibility with caps.

## Main definitions

* `DifferentialPrivacy.IsPrivatePair` gives the four inequalities on neighboring datasets.
* `DifferentialPrivacy.privacyTransport` propagates lower bounds on both edge orientations.

## Main results

* `DifferentialPrivacy.isPrivate_iff_isLaxSection` identifies privacy with a lax section.
* `DifferentialPrivacy.exists_private_between_iff` characterizes feasible interval promises.
* `DifferentialPrivacy.factorTwoChain_conflict` certifies a conflict on three datasets.
-/

@[expose] public section

noncomputable section

namespace DifferentialPrivacy

open Maths

/-- A finite real privacy factor of at least one on a neighboring pair. -/
abbrev Factor := Set.Ici (1 : ℝ)

/-- Pure binary privacy bounds each outcome's probability at either endpoint by the factor
times the same outcome's probability at the other endpoint. -/
def IsPrivatePair (a : Factor) (x y : unitInterval) : Prop :=
  ((x : ℝ) ≤ a.val * y.val ∧ 1 - y.val ≤ a.val * (1 - x.val)) ∧
  ((y : ℝ) ≤ a.val * x.val ∧ 1 - x.val ≤ a.val * (1 - y.val))

/-- The lower bound on the probability of releasing one forced by a neighboring dataset. -/
def lowerStep (a : Factor) (x : unitInterval) : unitInterval :=
  ⟨max (x.val / a.val) (1 - a.val * (1 - x.val)), by
    have ha : 0 ≤ a.val := zero_le_one.trans a.property
    refine ⟨(div_nonneg x.property.1 ha).trans (le_max_left _ _), max_le ?_ ?_⟩
    · exact div_le_one_of_le₀ (x.property.2.trans a.property) ha
    · exact sub_le_self _ (mul_nonneg ha (sub_nonneg.mpr x.property.2))⟩

/-- Increasing the source probability increases the forced lower bound weakly. -/
theorem lowerStep_monotone (a : Factor) : Monotone (lowerStep a) := by
  intro x y h
  change x.val ≤ y.val at h
  have ha : 0 ≤ a.val := zero_le_one.trans a.property
  exact max_le_max (div_le_div_of_nonneg_right h ha)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) ha) _)

/-- A lower step encodes the two oriented privacy inequalities for the two outcomes. -/
theorem lowerStep_le_iff (a : Factor) (x y : unitInterval) :
    lowerStep a x ≤ y ↔ x.val ≤ a.val * y.val ∧ 1 - y.val ≤ a.val * (1 - x.val) := by
  change max _ _ ≤ (y : ℝ) ↔ _
  rw [max_le_iff, div_le_iff₀ (zero_lt_one.trans_le a.property), mul_comm y.val]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- A neighboring dataset can only weaken a propagated probability lower bound. -/
theorem lowerStep_le_self (a : Factor) (x : unitInterval) : lowerStep a x ≤ x := by
  apply (lowerStep_le_iff ..).2
  exact ⟨le_mul_of_one_le_left x.property.1 a.property,
    le_mul_of_one_le_left (sub_nonneg.mpr x.property.2) a.property⟩

variable {V E : Type*} (G : EdgeGraph V E) (factor : E → Factor)

/-- Lower-bound transport on both orientations of every neighboring pair. -/
def privacyTransport : Transport G.symmetrization (fun _ => unitInterval) where
  edgeMap edge := lowerStep (factor edge.1)

/-- All edge maps in binary privacy transport are monotone. -/
theorem privacyTransport_isMonotone : (privacyTransport G factor).IsMonotone :=
  fun edge => lowerStep_monotone (factor edge.1)

/-- The four binary privacy inequalities on each pair are precisely the lax-section condition
on the graph with both orientations. -/
theorem isPrivate_iff_isLaxSection (p : V → unitInterval) :
    (∀ e, IsPrivatePair (factor e) (p (G.source e)) (p (G.target e))) ↔
      (privacyTransport G factor).IsLaxSection p := by
  constructor
  · intro h ⟨e, reverse⟩
    cases reverse with
    | false => exact (lowerStep_le_iff ..).mpr (h e).1
    | true => exact (lowerStep_le_iff ..).mpr (h e).2
  · intro h e
    exact ⟨(lowerStep_le_iff ..).mp (h (e, false)), (lowerStep_le_iff ..).mp (h (e, true))⟩

/-- Binary private probabilities between given floors and caps exist exactly when the least
lax majorant of the floors lies below the caps. -/
theorem exists_private_between_iff (floors caps : V → unitInterval) :
    (∃ p, (∀ e, IsPrivatePair (factor e) (p (G.source e)) (p (G.target e))) ∧
      floors ≤ p ∧ p ≤ caps) ↔ (privacyTransport G factor).leastLaxMajorant floors ≤ caps := by
  simp only [isPrivate_iff_isLaxSection G factor]
  exact Transport.exists_isLaxSection_between_iff_leastLaxMajorant_le
    (privacyTransport_isMonotone G factor) floors caps

/-- On two successive factor-two edges, a floor of 90% at the start forces at least 80%
at the middle and at least 60% at the end. -/
theorem factorTwoChain_bounds {x y z : unitInterval} (hfloor : (9 : ℝ) / 10 ≤ x.val)
    (hxy : IsPrivatePair ⟨2, by norm_num⟩ x y) (hyz : IsPrivatePair ⟨2, by norm_num⟩ y z) :
    (4 : ℝ) / 5 ≤ y.val ∧ (3 : ℝ) / 5 ≤ z.val := by
  have h₁ : 1 - y.val ≤ 2 * (1 - x.val) := hxy.1.2
  have h₂ : 1 - z.val ≤ 2 * (1 - y.val) := hyz.1.2
  constructor <;> linarith

/-- A terminal cap of 59% conflicts with a starting floor of 90% across two factor-two
privacy edges. -/
theorem factorTwoChain_conflict {x y z : unitInterval} (hfloor : (9 : ℝ) / 10 ≤ x.val)
    (hcap : z.val ≤ (59 : ℝ) / 100) (hxy : IsPrivatePair ⟨2, by norm_num⟩ x y)
    (hyz : IsPrivatePair ⟨2, by norm_num⟩ y z) : False := by
  linarith [(factorTwoChain_bounds hfloor hxy hyz).2]

end DifferentialPrivacy
