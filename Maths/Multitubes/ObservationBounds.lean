/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.Lattice

import Mathlib.Order.Minimal
import Mathlib.Tactic.Choose

/-!
# Infeasible coordinate bounds

In a set of families on chains closed under binary joins, lower coordinate bounds can be
satisfied simultaneously whenever they can be satisfied separately with the given upper bounds.
For a single lower bound, each upper bound in a minimal infeasible subset is violated by a
different member of an antichain in the set of coordinate witnesses.

## Main definitions

* `Maths.ObservationBounds.Feasible`: simultaneous satisfaction of finite coordinate bounds.

## Main results

* `Maths.ObservationBounds.exists_infeasible_subset`: if the coordinate witnesses have width at
  most `k`, an infeasible system of coordinate bounds has a subsystem of at most `k + 1` bounds.
-/

@[expose] public section

namespace Maths.ObservationBounds

variable {V : Type*} {F : V → Type*}

/-- Some family in `S` lies above every lower bound in `L` and below every upper bound in `U`. -/
def Feasible [∀ v, LE (F v)] (S : Set (∀ v, F v)) (L U : Finset (Σ v, F v)) : Prop :=
  ∃ x ∈ S, (∀ a ∈ L, a.2 ≤ x a.1) ∧ ∀ a ∈ U, x a.1 ≤ a.2

variable [∀ v, LinearOrder (F v)] {S P : Set (∀ v, F v)} {b : ∀ v, F v} {k : ℕ}

private theorem feasible_of_singletons
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) {L U : Finset (Σ v, F v)}
    (hU : Feasible S ∅ U) (hL : ∀ a ∈ L, Feasible S {a} U) : Feasible S L U := by
  classical
  induction L using Finset.induction_on with
  | empty => exact hU
  | @insert a L _ ih =>
    obtain ⟨x, hx, hxa, hxU⟩ := hL a (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hyL, hyU⟩ := ih fun c hc => hL c (Finset.mem_insert_of_mem hc)
    refine ⟨x ⊔ y, hsup x hx y hy, ?_, ?_⟩
    · intro c hc
      rw [Pi.sup_apply]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (hxa _ (Finset.mem_singleton_self _)).trans le_sup_left
      · exact (hyL _ hc).trans le_sup_right
    · intro c hc
      rw [Pi.sup_apply]
      exact sup_le (hxU c hc) (hyU c hc)

private theorem exists_infeasible_upper_subset
    (hP : P ⊆ S)
    (hgen : ∀ x ∈ S, ∀ v, b v < x v → ∃ p ∈ P, p ≤ x ∧ p v = x v)
    (hwidth : ∀ A : Finset (∀ v, F v), (↑A : Set (∀ v, F v)) ⊆ P →
      IsAntichain (· ≤ ·) (↑A : Set (∀ v, F v)) → A.card ≤ k)
    {a : Σ v, F v} {U : Finset (Σ v, F v)} (ha : b a.1 < a.2)
    (h : ¬ Feasible S {a} U) :
    ∃ U' ⊆ U, U'.card ≤ k ∧ ¬ Feasible S {a} U' := by
  classical
  obtain ⟨U', hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun W => W ⊆ U ∧ ¬ Feasible S {a} W) Finset.card ⟨U, Finset.Subset.rfl, h⟩
  obtain ⟨hsub, hbad⟩ := hmin.prop
  have hwitness (c : ↑U') : ∃ p ∈ P, ¬ p c.1.1 ≤ c.1.2 ∧
      ∀ d ∈ U'.erase c.1, p d.1 ≤ d.2 := by
    have hfeasible : Feasible S {a} (U'.erase c.1) := by
      by_contra herase
      exact hmin.not_lt ⟨(Finset.erase_subset _ _).trans hsub, herase⟩
        (Finset.card_erase_lt_of_mem c.2)
    obtain ⟨x, hx, hxL, hxU⟩ := hfeasible
    have hxa := hxL a (Finset.mem_singleton_self _)
    obtain ⟨p, hp, hpx, hpa⟩ := hgen x hx a.1 (ha.trans_le hxa)
    have hpU (d) (hd : d ∈ U'.erase c.1) : p d.1 ≤ d.2 :=
      ((Pi.le_def.mp hpx) d.1).trans (hxU d hd)
    refine ⟨p, hp, ?_, hpU⟩
    intro hpc
    apply hbad
    refine ⟨p, hP hp, ?_, ?_⟩
    · intro d hd
      obtain rfl := Finset.mem_singleton.mp hd
      rwa [hpa]
    · intro d hd
      by_cases hdc : d = c.1
      · subst d
        exact hpc
      · exact hpU d (Finset.mem_erase.mpr ⟨hdc, hd⟩)
  choose p hp hviol hkeep using hwitness
  have hincomp (c d : ↑U') (hcd : c ≠ d) : ¬ p c ≤ p d := by
    intro hle
    have hval : c.1 ≠ d.1 := fun heq => hcd (Subtype.ext heq)
    exact hviol c (((Pi.le_def.mp hle) c.1.1).trans
      (hkeep d c.1 (Finset.mem_erase.mpr ⟨hval, c.2⟩)))
  have hinj : Function.Injective p := by
    intro c d heq
    by_contra hcd
    exact hincomp c d hcd heq.le
  have hcard := hwidth (U'.attach.image p) (by
      intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact hp c) (by
      intro x hx y hy hxy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
      exact hincomp c d (fun hcd => hxy (congrArg p hcd)))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach] at hcard
  exact ⟨U', hsub, hcard, hbad⟩

/-- If every coordinate above the least family in `S` is attained by a witness in `P` below that
family, and finite antichains in `P` have size at most `k`, every infeasible set of coordinate
bounds has an infeasible subset with at most one lower bound and at most `k + 1` bounds in all. -/
theorem exists_infeasible_subset
    (hb : b ∈ S) (hbot : ∀ x ∈ S, b ≤ x)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hP : P ⊆ S)
    (hgen : ∀ x ∈ S, ∀ v, b v < x v → ∃ p ∈ P, p ≤ x ∧ p v = x v)
    (hwidth : ∀ A : Finset (∀ v, F v), (↑A : Set (∀ v, F v)) ⊆ P →
      IsAntichain (· ≤ ·) (↑A : Set (∀ v, F v)) → A.card ≤ k)
    {L U : Finset (Σ v, F v)} (h : ¬ Feasible S L U) :
    ∃ L' ⊆ L, ∃ U' ⊆ U, L'.card ≤ 1 ∧ L'.card + U'.card ≤ k + 1 ∧
      ¬ Feasible S L' U' := by
  classical
  by_cases hbU : ∀ a ∈ U, b a.1 ≤ a.2
  · have hU : Feasible S ∅ U := ⟨b, hb, by simp, hbU⟩
    obtain ⟨a, ha⟩ := not_forall.mp (fun hL => h (feasible_of_singletons hsup hU hL))
    have haL : a ∈ L := by
      by_contra hnotmem
      exact ha fun hmem => (hnotmem hmem).elim
    have hbad := fun hfeasible => ha (fun _ => hfeasible)
    have hab : b a.1 < a.2 := lt_of_not_ge fun hle =>
      hbad ⟨b, hb, by simpa using hle, hbU⟩
    obtain ⟨U', hsub, hcard, hU'⟩ := exists_infeasible_upper_subset hP hgen hwidth hab hbad
    refine ⟨{a}, Finset.singleton_subset_iff.mpr haL, U', hsub, by simp, ?_, hU'⟩
    simpa [Nat.add_comm] using Nat.add_le_add_right hcard 1
  · obtain ⟨a, ha⟩ := not_forall.mp hbU
    have haU : a ∈ U := by
      by_contra hnotmem
      exact ha fun hmem => (hnotmem hmem).elim
    refine ⟨∅, Finset.empty_subset _, {a}, Finset.singleton_subset_iff.mpr haU, by simp,
      by simp, ?_⟩
    rintro ⟨x, hx, _, hxU⟩
    exact ha fun _ => ((Pi.le_def.mp (hbot x hx)) a.1).trans
      (hxU a (Finset.mem_singleton_self _))

end Maths.ObservationBounds
