/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.EquilibriumPresentation
public import Maths.Multitubes.HiddenGenerators
public import Maths.Multitubes.OptionalChains
import Mathlib.Order.Preorder.Finite

/-!
# Synthesizing a port equilibrium set from chains of generators

Each additional chain can supply a linearly ordered family of hidden generators.
The least level supplies the baseline. To realize a prescribed tuple, choose on each
chain the greatest level supplying a tuple below it. The visible and hidden contributions
then support every generator below that tuple.

## Main definitions

* `Maths.IsEquilibriumSummary` records the conditions on the two parts of the summary.

## Main results

* `Maths.Transport.isEquilibriumSummary` proves necessity for finitely many distinct ports.
* `Maths.IsEquilibriumSummary.realize` constructs a realization from a chain cover.

* `Maths.exists_equilibriumPresentation_iff` realizes exactly the prescribed port tuples
  from a cover of the hidden generators by finite chains.
-/

@[expose] public section

namespace Maths

open Transport

universe u

variable {P H : Type*} {B : P → Type u} [∀ p, CompleteLinearOrder (B p)] [DecidableEq P]
  {K : H → Type u} [∀ h, CompleteLinearOrder (K h)] [∀ h, Finite (K h)]
  (C : ClosureOperator (∀ p, B p)) (S : Set (∀ p, B p))
  (emit : ∀ h, K h →o (∀ p, B p))

/-- A cover of the hidden generators by monotone lists of tuples in the prescribed set
suffices to realize the set. The first entry of each list is the baseline. -/
theorem exists_equilibriumPresentation_iff
    (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p)))
    (hs : S.Finite) (hb : C ⊥ ∈ S)
    (hj : ∀ a ∈ S, ∀ c ∈ S, a ⊔ c ∈ S) (hc : ∀ a ∈ S, C.IsClosed a)
    (hf : (strictPresentation C).portEquilibria ⊥ id ⊆ S)
    (he : ∀ h a, emit h a ∈ S) (hzero : ∀ h, emit h ⊥ = C ⊥)
    (hcover : ∀ j, IsHiddenGenerator C S j → ∃ h a, emit h a = j)
    (z : ∀ p, B p) :
    (∃ y : ∀ h, K h, (equilibriumPresentation C S).bellman
      (C ⊥ ⊔ ⨆ h, emit h (y h)) z = z) ↔ z ∈ S := by
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, hy⟩
    exact mem_of_equilibriumPresentation C S hC hs hb hj hc hf
      (fun h => emit h (y h)) (fun h => he h _) z hy
  have hb' : IsLeast S (C ⊥) := ⟨hb, fun _ ha => C.closure_min bot_le (hc _ ha)⟩
  have hchoice (h : H) : ∃ a, emit h a ≤ z ∧ ∀ b, emit h b ≤ z → b ≤ a := by
    let U := {a | emit h a ≤ z}
    obtain ⟨a, ha, hm⟩ := U.toFinite.exists_maximal
      ⟨⊥, (hzero h).le.trans (hb'.2 hz)⟩
    exact ⟨a, ha, fun b hle => (le_total b a).elim id (hm hle)⟩
  choose y hy hymax using hchoice
  refine ⟨y, le_antisymm (bellman_le_iff.mpr ⟨sup_le (hb'.2 hz) (iSup_le hy),
    (isLaxSection_equilibriumPresentation_iff C S hC z).mpr (hc z hz)⟩) ?_⟩
  apply le_of_forall_portGenerator_le hs hb' hz (le_sup_left.trans le_sup_left)
  intro j hgen hjz
  by_cases hhid : IsHiddenGenerator C S j
  · obtain ⟨h, a, ha⟩ := hcover j hhid
    have hle := (emit h).monotone (hymax h a (ha.le.trans hjz))
    exact ha.ge.trans (hle.trans ((le_iSup (fun i => emit i (y i)) h).trans
      (le_sup_right.trans le_sup_left)))
  · have hvis : ∃ p a, C (Function.update ⊥ p a) = j := by
      by_contra hn
      exact hhid ⟨hgen, fun p a heq => hn ⟨p, a, heq⟩⟩
    obtain ⟨p, a, rfl⟩ := hvis
    have hle := (C.le_closure _).trans hjz
    exact (response_le_equilibriumPresentation C S z p a
      (update_le_iff.mp hle).1 hgen.1).trans le_sup_right

/-- The conditions on an equilibrium summary of a piece with distinct ports. The
strict presentation supplies the tuples required even without optional support. -/
structure IsEquilibriumSummary : Prop where
  /-- Single-port requests determine the closure. -/
  decompose : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))
  /-- The least response without additional floors occurs. -/
  baseline : C ⊥ ∈ S
  /-- Any two unforced tuples can be joined. -/
  join : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S
  /-- Every unforced equilibrium extends to a lax section. -/
  closed : ∀ a ∈ S, C.IsClosed a
  /-- Equilibria forced by the closure occur. -/
  forced : (strictPresentation C).portEquilibria ⊥ id ⊆ S

/-- Every monotone piece on complete chains with finitely many distinct ports meets
the summary conditions. The internal graph may be infinite. -/
theorem Transport.isEquilibriumSummary {V E : Type*} {G : EdgeGraph V E}
    {F : V → Type*} [∀ v, CompleteLinearOrder (F v)] {T : Transport G F}
    [Finite P] [DecidableEq V] (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (hi : Function.Injective port) :
    IsEquilibriumSummary (boundaryClosure hm lower port) (T.portEquilibria lower port) := by
  have hC := boundaryClosure_eq_iSup_of_chain hm lower port
  refine ⟨hC, (isLeast_portEquilibria hm lower port).1, ?_, ?_,
    portEquilibria_strictPresentation_subset hm lower port hi hC⟩
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    refine ⟨x ⊔ y, ?_, fun p => ?_⟩
    · rw [bellman_sup hm, hx, hy]
    · rw [Pi.sup_apply, Pi.sup_apply, ha p, hb p]
  · rintro a ⟨x, hx, ha⟩
    obtain ⟨hl, hs⟩ := bellman_le_iff.mp hx.le
    exact ⟨x, hl, hs, ha⟩

/-- A cover by chains gives an actual realization of both parts of the summary,
with one additional vertex per chain. -/
theorem IsEquilibriumSummary.realize [DecidableEq H] (h : IsEquilibriumSummary C S)
    (hs : S.Finite) (he : ∀ i a, emit i a ∈ S) (hzero : ∀ i, emit i ⊥ = C ⊥)
    (hcover : ∀ j, IsHiddenGenerator C S j → ∃ i a, emit i a = j) :
    let T := equilibriumPresentation C S
    let lower := optionalChainFamily (C ⊥) (⊥ : ∀ i, K i)
    boundaryClosure (T.isMonotone_withOptionalChains emit
      (equilibriumPresentation_isMonotone C S)) lower Sum.inl = C ∧
      (T.withOptionalChains emit).portEquilibria lower Sum.inl = S := by
  dsimp only
  constructor
  · rw [boundaryClosure_withOptionalChains _ _ _ _ (fun i => (hzero i).le)]
    exact boundaryClosure_equilibriumPresentation C S h.decompose
  · rw [portEquilibria_withOptionalChains]
    exact Set.ext fun z => exists_equilibriumPresentation_iff C S emit h.decompose hs
      h.baseline h.join h.closed h.forced he hzero hcover z

end Maths
