/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.CountingBasis
public import Maths.Multitubes.CountingContexts
public import Maths.Multitubes.CountingGluing
public import Maths.Multitubes.TwoPortCounts
public import Maths.Multitubes.TwoPortDivisibility
public import Maths.Multitubes.TwoPortReduction
public import Maths.Multitubes.ComparableCounts
import Paper.Audit

/-!
# Counting equilibria under feedback

A port records its display and whether it is deficient. Counting by these observations
determines the number of equilibria in every feedback context. Floors and threshold loops
give local generators. On two Boolean ports the status counts have nonnegative minors.
At saturation the mixed count of compatible pairs is divisible by the central count.

## Main results

* `Maths.CountingPaper.subset_counts` and `Maths.CountingPaper.recover` give Lemma 2.1.
* `Maths.CountingPaper.glue` gives the gluing formula of Proposition 2.2.
* `Maths.CountingPaper.monitor` and `Maths.CountingPaper.full_abstraction` give the
  table identities of Lemma 2.3 and Theorem 2.4.
* `Maths.CountingPaper.local_generators` is the additive statement in Lemma 3.1.
* `Maths.CountingPaper.minor` and `Maths.CountingPaper.reduce_matrix` give the lattice
  inequality and arithmetic reduction in Section 4.
* `Maths.CountingPaper.divisibility` is the finite-family lemma in Section 5.
* `Maths.CountingPaper.chain_intervals` checks the interval test for comparable ports.
-/

@[expose] public section

namespace Maths.CountingPaper

open Finset PortMultiplicity CountingContext

section Tables

variable {P X Y : Type*} [Fintype P] [DecidableEq P] {B : P → Type*}
  [∀ p, LinearOrder (B p)]

omit [DecidableEq P] in
/-- At a display the deficient ports are those with strictly smaller supply. -/
theorem def_deficits (z b : ∀ p, B p) :
    deficits z b = univ.filter fun p => b p < z p := rfl

/-- A histogram entry counts compatible candidates with exactly the listed deficits. -/
theorem def_histogram (z : ∀ p, B p) (s : Finset X) (L : X → ∀ p, B p) (d : Finset P) :
    histogram z s L d = (s.filter fun x => L x ≤ z ∧ deficits z (L x) = d).card := rfl

omit [DecidableEq P] in
/-- A response counts candidates satisfying the port equations. -/
theorem def_response (z u : ∀ p, B p) (s : Finset X) (L : X → ∀ p, B p) :
    response z s L u = (s.filter fun x => ∀ p, max (L x p) (u p) = z p).card := rfl

/-- **Lemma 2.1** (`lem:subset`), subset sums at a fixed display. -/
theorem subset_counts {z u : ∀ p, B p} (s : Finset X) (L : X → ∀ p, B p) (hu : u ≤ z) :
    response z s L u =
      ∑ d ∈ (univ.filter fun p => u p = z p).powerset, histogram z s L d :=
  response_eq_sum s L hu

variable [∀ p, OrderBot (B p)]

/-- **Lemma 2.1** (`lem:subset`), recovery of the histogram. -/
theorem recover (z : ∀ p, B p) (s : Finset X) (L : X → ∀ p, B p)
    (t : Finset Y) (R : Y → ∀ p, B p) :
    response z s L = response z t R ↔ histogram z s L = histogram z t R :=
  response_eq_iff z s L t R

omit [∀ p, OrderBot (B p)] in
/-- **Proposition 2.2** (`prop:glue`), gluing multiplies counts and intersects deficits. -/
theorem glue (z : ∀ p, B p) (s : Finset X) (t : Finset Y)
    (L : X → ∀ p, B p) (R : Y → ∀ p, B p) (d : Finset P) :
    histogram z (s ×ˢ t) (fun q => L q.1 ⊔ R q.2) d =
      ∑ a : Finset P, ∑ b : Finset P,
        if a ∩ b = d then histogram z s L a * histogram z t R b else 0 :=
  histogram_product_sup z s t L R d

variable [∀ p, Fintype (B p)]

/-- **Theorem 2.4** (`thm:full`), the response tables from the two candidate systems
agree under all weighted feedback tests exactly when the histograms agree everywhere. -/
theorem full_abstraction (s : (∀ p, B p) → Finset X) (L : (∀ p, B p) → X → ∀ p, B p)
    (t : (∀ p, B p) → Finset Y) (R : (∀ p, B p) → Y → ∀ p, B p) :
    (∀ f w, feedbackTotal (fun u z => response z (s z) (L z) u) f w =
      feedbackTotal (fun u z => response z (t z) (R z) u) f w) ↔
    ∀ z, histogram z (s z) (L z) = histogram z (t z) (R z) := by
  rw [feedbackTotals_eq_iff]
  constructor
  · intro h z
    exact (recover _ _ _ _ _).mp (funext fun u => congrFun (congrFun h u) z)
  · intro h
    funext u z
    exact congrFun ((recover _ _ _ _ _).mpr (h z)) u

end Tables

section Monitors

variable {U Z : Type*} [Fintype Z] [PartialOrder Z] [DecidableLE Z]

/-- Baseline and monitored counts, the latter with two choices below the threshold. -/
theorem def_monitor (N : U → Z → ℕ) (u : U) (t : Z) :
    total N u = ∑ z, N u z ∧
    monitoredTotal N u t = ∑ z, N u z * (if z ≤ t then 2 else 1) := ⟨rfl, rfl⟩

omit [PartialOrder Z] [DecidableLE Z] in
/-- A feedback test selects a request and a multiplicity at each display. -/
theorem def_feedback (N : U → Z → ℕ) (f : Z → U) (w : Z → ℕ) :
    feedbackTotal N f w = ∑ z, N (f z) z * w z := rfl

/-- **Lemma 2.3** (`lem:monitor`), baseline and monitored totals separate response tables. -/
theorem monitor {N N' : U → Z → ℕ} :
    (total N = total N' ∧ monitoredTotal N = monitoredTotal N') ↔ N = N' :=
  monitoredTotals_eq_iff

end Monitors

/-- **Lemma 3.1** (`lem:local`), the two sets of rows generate the same additive subgroup. -/
theorem local_generators {A : Type*} [AddCommGroup A] {n : ℕ}
    (K : AddSubgroup A) (S F : Fin (n + 1) → A) (D L : Fin n → A)
    (hLast : F (Fin.last n) = S (Fin.last n))
    (hFloor : ∀ i, F i.castSucc = S i.castSucc + D i + (F i.succ - S i.succ))
    (hLoop : ∀ i, L i = F i.succ + S i.castSucc) :
    ((∀ i, F i ∈ K) ∧ (∀ i, L i ∈ K)) ↔ ((∀ i, S i ∈ K) ∧ (∀ i, D i ∈ K)) :=
  floor_loop_mem_iff K S F D L hLast hFloor hLoop

open Classical in
/-- A port is off, deficient or supplied according to the two threshold tests. -/
theorem def_status {X : Type*} [Lattice X] (p : PortObservation X) (x : X) :
    p.status x = if p.active x then if p.supplied x then 2 else 1 else 0 := rfl

/-- A cell fixes the two statuses. -/
theorem def_cell {X : Type*} [Lattice X] [Fintype X] (p q : PortObservation X) (i j : ℕ) :
    p.cell q i j = univ.filter fun x => p.status x = i ∧ q.status x = j := rfl

/-- **Lemma 4.2** (`lem:minor`), every two-by-two minor of the status counts is nonnegative. -/
theorem minor {X : Type*} [DistribLattice X] [Fintype X] (p q : PortObservation X)
    {i j k l : ℕ} (hik : i < k) (hjl : j < l) :
    (p.cell q i l).card * (p.cell q k j).card ≤
      (p.cell q i j).card * (p.cell q k l).card :=
  p.card_mul_card_le q hik hjl

/-- **Theorem 4.3** (`thm:pinned`), the integer generation step of the realization proof. -/
theorem reduce_matrix {a b c d : ℕ} :
    TwoPortReduction.Generated a b c d ↔ b * c ≤ a * d ∧ 0 < d :=
  TwoPortReduction.generated_iff

/-- **Lemma 5.1** (`lem:divides`), divisibility of the compatible-pair count at saturation. -/
theorem divisibility {T X Y U V : Type*} [Fintype T] (lo hi : T)
    (f : T → Finset X) (g : T → Finset Y) (h : T → Finset U) (k : T → Finset V) (r s : ℕ)
    (hf : ∀ t, f t ⊆ f lo) (hg : ∀ t, g t ⊆ g lo)
    (hh : ∀ t, h t ⊆ h hi) (hk : ∀ t, k t ⊆ k hi)
    (hpos : 0 < ∑ t, (f t).card) (kpos : 0 < ∑ t, (k t).card)
    (hlow : ∑ t, (f t).card * (g t).card ≤ r)
    (hhigh : ∑ t, (k t).card * (h t).card ≤ s)
    (hgeq : ∑ t, (g t).card = Fintype.card T * r)
    (hheq : ∑ t, (h t).card = Fintype.card T * s)
    (compatible : Y × U → Prop) [DecidablePred compatible] :
    Fintype.card T ∣ ∑ t, ((g t ×ˢ h t).filter compatible).card :=
  TwoPortDivisibility.dvd_mixed_count lo hi f g h k r s hf hg hh hk hpos kpos
    hlow hhigh hgeq hheq compatible

/-- **Proposition 6.2** (`prop:missing`), existence of the seven required interval counts. -/
theorem chain_intervals {a x b z d : ℕ} :
    (∃ m lq lp sq sp, ComparableCounts.IntervalCounts m lq lp sq sp a x b z d) ↔
      0 < d ∧ x ≤ b ∧ b - x ≤ a ∧ z ≤ d ∧ d - z ≤ b :=
  ComparableCounts.exists_interval_counts_iff

end Maths.CountingPaper

/-- info: every declaration below Maths.CountingPaper depends only on propext, Classical.choice
and Quot.sound -/
#guard_msgs (whitespace := lax) in
#audit_namespace Maths.CountingPaper
