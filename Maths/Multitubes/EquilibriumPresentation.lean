/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ForcedEquilibria
public import Maths.Multitubes.PortGenerators
import Mathlib.Order.Preorder.Finite

/-!
# Single-port support for unforced equilibria

A closure and a set of port equilibria prescribe a graph on the ports. In addition to the
strict contributions forced by the closure, each edge transmits the responses to single-port
requests that belong to the prescribed set. These extra contributions preserve the closure.

## Main definitions

* `Maths.equilibriumPresentation` adds the single-port responses that are equilibria.

## Main results

* `Maths.boundaryClosure_equilibriumPresentation` recovers the given closure.
* `Maths.mem_of_equilibriumPresentation` excludes spurious equilibria even when additional
  lower data are supplied by hidden vertices.
* `Maths.le_of_forall_portGenerator_le` reduces domination of a tuple in a finite set to
  domination of the generators below it.
-/

@[expose] public section

noncomputable section

namespace Maths

open Transport

variable {A : Type*} [CompleteLattice A] {S : Set A} {b z w : A}

/-- In a finite set with a least element, a member lies below a bound if the least
element and all port generators below that member do. -/
theorem le_of_forall_portGenerator_le (hs : S.Finite) (hb : IsLeast S b) (hz : z ∈ S)
    (hw : b ≤ w) (h : ∀ j, IsPortGenerator S j → j ≤ z → j ≤ w) : z ≤ w := by
  by_contra hn
  let U := {j | j ∈ S ∧ j ≤ z ∧ ¬ j ≤ w}
  have hu : U.Finite := hs.subset fun _ hj => hj.1
  obtain ⟨j, ⟨hj, hjz, hnw⟩, hmin⟩ := hu.exists_minimal ⟨z, hz, le_rfl, hn⟩
  refine hnw (h j ⟨hj, ⟨b, hb.1, lt_of_le_not_ge (hb.2 hj) fun he => hnw (he.trans hw)⟩,
    ?_⟩ hjz)
  rintro a ha c hc rfl
  by_cases haw : a ≤ w
  · have hn' : ¬ c ≤ w := fun hcw => hnw (sup_le haw hcw)
    exact Or.inr (le_antisymm (hmin ⟨hc, le_sup_right.trans hjz, hn'⟩ le_sup_right)
      le_sup_right)
  · exact Or.inl (le_antisymm (hmin ⟨ha, le_sup_left.trans hjz, haw⟩ le_sup_left)
      le_sup_left)

private theorem exists_largest_below (hs : S.Finite) (hb : b ∈ S) (hle : b ≤ z)
    (hj : ∀ a ∈ S, ∀ c ∈ S, a ⊔ c ∈ S) :
    ∃ m ∈ S, m ≤ z ∧ ∀ a ∈ S, a ≤ z → a ≤ m := by
  have hu : {a | a ∈ S ∧ a ≤ z}.Finite := hs.subset fun _ ha => ha.1
  obtain ⟨m, ⟨hm, hmz⟩, hmax⟩ := hu.exists_maximal ⟨b, hb, hle⟩
  exact ⟨m, hm, hmz, fun a ha haz =>
    le_sup_right.trans (hmax ⟨hj m hm a ha, sup_le hmz haz⟩ le_sup_left)⟩

variable {P : Type*} [DecidableEq P] {B : P → Type*} [∀ p, CompleteLinearOrder (B p)]
  (C : ClosureOperator (∀ p, B p)) (R : Set (∀ p, B p))

/-- Keep strict contributions and also allow a single-port request to support its
full response when that response belongs to the prescribed equilibrium set. -/
def equilibriumPresentation : Transport (closurePresentationGraph P) B where
  edgeMap e x := (strictPresentation C).edgeMap e x ⊔
    ⨆ (a : B e.1) (_ : a ≤ x) (_ : C (Function.update ⊥ e.1 a) ∈ R),
      C (Function.update ⊥ e.1 a) e.2

/-- Larger inputs allow all contributions available at smaller inputs. -/
theorem equilibriumPresentation_isMonotone : (equilibriumPresentation C R).IsMonotone := by
  intro e x y hxy
  exact sup_le_sup (strictPresentation_isMonotone C e hxy)
    (iSup_le fun a => iSup_le fun ha => le_iSup_of_le a (le_iSup_of_le (ha.trans hxy) le_rfl))

private theorem strict_le_presentation (z : ∀ p, B p) :
    (strictPresentation C).incomingSup z ≤ (equilibriumPresentation C R).incomingSup z :=
  incomingSup_le_iff.mpr fun e =>
    le_sup_left.trans (edgeMap_le_incomingSup (T := equilibriumPresentation C R) z e)

/-- A single-port response in the prescribed set is available at all larger inputs. -/
theorem response_le_equilibriumPresentation (z : ∀ p, B p) (p : P) (a : B p)
    (ha : a ≤ z p) (hr : C (Function.update ⊥ p a) ∈ R) :
    C (Function.update ⊥ p a) ≤ (equilibriumPresentation C R).incomingSup z := by
  intro q
  refine le_trans ?_ (edgeMap_le_incomingSup (T := equilibriumPresentation C R) z (p, q))
  refine le_sup_of_le_right (le_iSup_of_le a (le_iSup_of_le ha ?_))
  exact le_iSup (fun _ : C (Function.update ⊥ p a) ∈ R =>
    C (Function.update ⊥ p a) q) hr

variable (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p)))
include hC

/-- The augmented port graph has exactly the prescribed closed tuples as lax sections. -/
theorem isLaxSection_equilibriumPresentation_iff (z : ∀ p, B p) :
    (equilibriumPresentation C R).IsLaxSection z ↔ C.IsClosed z := by
  constructor
  · intro hz
    apply (isLaxSection_strictPresentation_iff C hC z).mp
    exact isLaxSection_iff_incomingSup_le.mpr ((strict_le_presentation C R z).trans
      (isLaxSection_iff_incomingSup_le.mp hz))
  · intro hz e
    refine sup_le ((isLaxSection_strictPresentation_iff C hC z).mpr hz e) ?_
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun _ => ?_
    exact C.closure_min (update_le_iff.mpr ⟨ha, fun _ _ => bot_le⟩) hz e.2

/-- Adding single-port support preserves the closure with the baseline as floor. -/
theorem boundaryClosure_equilibriumPresentation :
    boundaryClosure (equilibriumPresentation_isMonotone C R) (C ⊥) id = C := by
  apply ClosureOperator.ext_isClosed
  intro z
  rw [isClosed_boundaryClosure_iff]
  constructor
  · rintro ⟨x, _, hx, he⟩
    exact (show x = z from funext he) ▸ (isLaxSection_equilibriumPresentation_iff C R hC x).mp hx
  · intro hz
    exact ⟨z, C.closure_min bot_le hz,
      (isLaxSection_equilibriumPresentation_iff C R hC z).mpr hz, fun _ => rfl⟩

/-- A fixed point with extra floors supplied by members of a finite join-closed set
belongs to that set if all strict-presentation equilibria do. -/
theorem mem_of_equilibriumPresentation (hs : R.Finite) (hb : C ⊥ ∈ R)
    (hj : ∀ a ∈ R, ∀ c ∈ R, a ⊔ c ∈ R) (hc : ∀ a ∈ R, C.IsClosed a)
    (hf : (strictPresentation C).portEquilibria ⊥ id ⊆ R)
    {H : Type*} (u : H → ∀ p, B p) (hu : ∀ i, u i ∈ R) (z : ∀ p, B p)
    (hz : (equilibriumPresentation C R).bellman (C ⊥ ⊔ ⨆ i, u i) z = z) : z ∈ R := by
  obtain ⟨hl, hlax⟩ := bellman_le_iff.mp hz.le
  obtain ⟨m, hm, hmz, hmax⟩ := exists_largest_below hs hb (le_sup_left.trans hl) hj
  have hstrict := (isLaxSection_strictPresentation_iff C hC z).mpr
    ((isLaxSection_equilibriumPresentation_iff C R hC z).mp hlax)
  have he : (strictPresentation C).bellman (⊥ ⊔ m) z = z := by
    refine le_antisymm (bellman_le_iff.mpr ⟨sup_le bot_le hmz, hstrict⟩) (hz.ge.trans ?_)
    rw [bot_sup_eq]
    refine sup_le (le_sup_of_le_left (sup_le (hmax _ hb (le_sup_left.trans hl))
      (iSup_le fun i => hmax _ (hu i) ((le_iSup u i).trans (le_sup_right.trans hl))))) ?_
    apply incomingSup_le_iff.mpr
    intro e
    refine sup_le (le_sup_of_le_right (edgeMap_le_incomingSup z e)) ?_
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun hr => ?_
    have hle := (response_le_equilibriumPresentation C R z e.1 a ha hr).trans
      (isLaxSection_iff_incomingSup_le.mp hlax)
    exact (hmax _ hr hle e.2).trans le_sup_left
  obtain ⟨y, hy, hzy⟩ := (bellman_sup_eq_iff_exists_fixed
    (strictPresentation_isMonotone C) _ _ _).mp he
  have hfix : (strictPresentation C).leastLaxMajorant (⊥ ⊔ m) = m := by
    rw [bot_sup_eq]
    exact ((isLaxSection_strictPresentation_iff C hC m).mpr (hc m hm)).leastLaxMajorant_eq
  rw [hzy, hfix]
  exact hj m hm y (hf ⟨y, hy, fun _ => rfl⟩)

end Maths
