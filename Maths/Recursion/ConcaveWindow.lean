/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Window queries over running composites of concave maps

Let `f₁, f₂, …` be concave nondecreasing self-maps of `[0, ∞)`, and let `P t` be the running
composite `f t ∘ ⋯ ∘ f 1 ∘ P 0` (`Maths.ConcaveWindow.IsConcaveRun`).  Replaying a window from an
initial value `x` visits `P t x` at time `t`.  This file proves the order facts on which the
window queries over such a log rest.

**Single crossing without a positivity side condition.**  For `i ≤ j` and `0 < x ≤ x'`, if the
later composite strictly exceeds the earlier one at `x'`, it does so at `x`
(`Maths.ConcaveWindow.IsConcaveRun.lt_of_lt`).  The positive inputs at which `P j` strictly
exceeds `P i` therefore form an initial segment of `(0, ∞)`.  A concave nondecreasing self-map
of `[0, ∞)` vanishing at a positive input vanishes on all of `[0, ∞)`
(`Maths.ConcaveCrossing.eq_zero_of_apply_eq_zero`), which removes the hypothesis `0 < P i x` of
`Maths.ConcaveCrossing.lt_of_le_of_lt_of_eq_comp`.

**Window peak.**  On a nonempty finite window `s` of times, the *peak time* at `x`
(`Maths.ConcaveWindow.peakTime`) is the earliest time of `s` at which `t ↦ P t x` is largest.
It is antitone on `(0, ∞)` (`Maths.ConcaveWindow.IsConcaveRun.antitoneOn_peakTime`): as the
initial value decreases, the earliest maximizing time can only move later.  So for each time
`i` the predicate `peakTime x ≤ i` is monotone in `x > 0`
(`Maths.ConcaveWindow.IsConcaveRun.peakTime_le_of_le`), and the peak time is found by binary
search over the decreasing cutoffs at which successive maximizers take over.  At `x = 0` the
statement fails: `x` and `2 x / (1 + x)` tie at `0`, and the later one wins on `(0, 1)`.  The
antitonicity uses nothing but single crossing: the peak time is antitone on every set of
initial values on which the family is single crossing
(`Maths.ConcaveWindow.IsSingleCrossing.antitoneOn_peakTime`), and concave runs are single
crossing on `(0, ∞)` (`Maths.ConcaveWindow.IsConcaveRun.isSingleCrossing`).

**First breach.**  The *first breach* above a cap `h` (`Maths.ConcaveWindow.firstBreach`) is the
first time of the window with `h < P t x`, a `Nat.find` over the monotone predicate "some time up
to `t` breaches" (`Maths.ConcaveWindow.monotone_breachBy`,
`Maths.ConcaveWindow.firstBreach_eq_find_breachBy`).  It is antitone in the initial value
(`Maths.ConcaveWindow.firstBreach_le_firstBreach`).  This uses only monotonicity of each `P t`.

**Restart set.**  The initial values meeting every cap of the window
(`Maths.ConcaveWindow.restartSet`) form a lower subset of `[0, ∞)`
(`Maths.ConcaveWindow.mem_restartSet_of_le`); when every `P t` is continuous on `[0, ∞)` the set
is empty, all of `[0, ∞)`, or `[0, x*]` (`Maths.ConcaveWindow.restartSet_trichotomy`).  This too
uses only monotonicity, together with continuity.

## Main definitions

* `Maths.ConcaveWindow.IsConcaveRun`: the running composites of a log of concave nondecreasing
  self-maps of `[0, ∞)`.
* `Maths.ConcaveWindow.peakTime`: the earliest time of a window at which the replay is largest.
* `Maths.ConcaveWindow.IsSingleCrossing`: later maps of a family strictly above earlier ones on
  an initial segment of a set of initial values.
* `Maths.ConcaveWindow.breachBy`: some time of the window up to a given time exceeds the cap.
* `Maths.ConcaveWindow.firstBreach`: the first time of the window exceeding the cap.
* `Maths.ConcaveWindow.restartSet`: the initial values meeting every cap of a window.

## Main results

* `Maths.ConcaveWindow.IsConcaveRun.of_succ`: running composites of concave nondecreasing
  self-maps.
* `Maths.ConcaveWindow.IsConcaveRun.lt_of_lt`: single crossing of two running composites.
* `Maths.ConcaveWindow.IsSingleCrossing.antitoneOn_peakTime` and
  `Maths.ConcaveWindow.IsConcaveRun.isSingleCrossing`: the peak time of every single-crossing
  family is antitone, and concave runs are single crossing on `(0, ∞)`.
* `Maths.ConcaveWindow.IsConcaveRun.antitoneOn_peakTime`,
  `Maths.ConcaveWindow.IsConcaveRun.peakTime_le_of_le`: the peak time moves later as the initial
  value decreases.
* `Maths.ConcaveWindow.monotone_breachBy`, `Maths.ConcaveWindow.firstBreach_eq_find_breachBy`,
  `Maths.ConcaveWindow.firstBreach_le_firstBreach`: the first breach as a search over a monotone
  predicate, antitone in the initial value.
* `Maths.ConcaveWindow.mem_restartSet_of_le`, `Maths.ConcaveWindow.restartSet_trichotomy`: the
  restart set is an initial interval of `[0, ∞)`.

## Tags

single crossing, upper envelope, binary search, window query, Beverton–Holt, spill-only storage,
Riccati covariance
-/

@[expose] public section

open Set

namespace Maths.ConcaveWindow

open ConcaveCrossing

/-! ### Running composites -/

/-- `P` is the sequence of running composites of a log of concave nondecreasing self-maps of
`[0, ∞)`: every `P i` is such a map, and every later `P j` factors as `G ∘ P i` through such a
map `G`. -/
structure IsConcaveRun (P : ℕ → ℝ → ℝ) : Prop where
  /-- Every running composite is a concave nondecreasing self-map of `[0, ∞)`. -/
  isConcaveMonotoneSelfMap : ∀ i, IsConcaveMonotoneSelfMap (P i)
  /-- A later running composite factors through an earlier one. -/
  exists_comp : ∀ i j, i ≤ j → ∃ G, IsConcaveMonotoneSelfMap G ∧ P j = G ∘ P i

namespace IsConcaveRun

/-- The running composites `P (t + 1) = f (t + 1) ∘ P t` of concave nondecreasing self-maps of
`[0, ∞)`, started from such a map `P 0`. -/
theorem of_succ {f P : ℕ → ℝ → ℝ} (hf : ∀ t, IsConcaveMonotoneSelfMap (f t))
    (hP0 : IsConcaveMonotoneSelfMap (P 0)) (hP : ∀ t, P (t + 1) = f (t + 1) ∘ P t) :
    IsConcaveRun P := by
  have hfac : ∀ i j, i ≤ j → ∃ G, IsConcaveMonotoneSelfMap G ∧ P j = G ∘ P i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨id, IsConcaveMonotoneSelfMap.id, rfl⟩
    | succ j _ ih =>
      obtain ⟨G, hG, hPj⟩ := ih
      exact ⟨f (j + 1) ∘ G, (hf _).comp hG, by rw [hP, hPj]; rfl⟩
  refine ⟨fun i => ?_, hfac⟩
  obtain ⟨G, hG, hPi⟩ := hfac 0 i (Nat.zero_le i)
  exact hPi ▸ hG.comp hP0

variable {P : ℕ → ℝ → ℝ}

/-- Each running composite is nonnegative on `[0, ∞)`. -/
theorem nonneg (hP : IsConcaveRun P) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P i x :=
  (hP.isConcaveMonotoneSelfMap i).mapsTo (show x ∈ Ici 0 from hx)

/-- Each running composite is nondecreasing on `[0, ∞)`. -/
theorem apply_le_apply (hP : IsConcaveRun P) (i : ℕ) {x x' : ℝ} (hx : 0 ≤ x) (hxx' : x ≤ x') :
    P i x ≤ P i x' :=
  (hP.isConcaveMonotoneSelfMap i).monotoneOn (show x ∈ Ici 0 from hx)
    (show x' ∈ Ici 0 from hx.trans hxx') hxx'

/-- **Single crossing of running composites.**  For times `i ≤ j` and inputs `0 < x ≤ x'`, if
`P i x' < P j x'` then `P i x < P j x`: the positive inputs at which the later composite strictly
exceeds the earlier one form an initial segment of `(0, ∞)`. -/
theorem lt_of_lt (hP : IsConcaveRun P) {i j : ℕ} (hij : i ≤ j) {x x' : ℝ} (hx : 0 < x)
    (hxx' : x ≤ x') (hlt : P i x' < P j x') : P i x < P j x := by
  obtain ⟨G, hG, hPj⟩ := hP.exists_comp i j hij
  exact lt_of_lt_of_eq_comp (hP.isConcaveMonotoneSelfMap i) hG.concaveOn
    (hG.mapsTo (show (0 : ℝ) ∈ Ici 0 from le_rfl)) (fun y _ => by rw [hPj]; rfl) hx hxx' hlt

end IsConcaveRun

/-! ### Window peak -/

/-- A nonempty finite window has a time at which `t ↦ P t x` is largest. -/
theorem exists_isPeak (P : ℕ → ℝ → ℝ) {s : Finset ℕ} (hs : s.Nonempty) (x : ℝ) :
    ∃ i, i ∈ s ∧ ∀ j ∈ s, P j x ≤ P i x := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => P j x) hs
  exact ⟨i, hi, hmax⟩

open scoped Classical in
/-- The *peak time* of a nonempty finite window `s` at the initial value `x`: the earliest time
of `s` at which `t ↦ P t x` is largest. -/
noncomputable def peakTime (P : ℕ → ℝ → ℝ) {s : Finset ℕ} (hs : s.Nonempty) (x : ℝ) : ℕ :=
  Nat.find (exists_isPeak P hs x)

variable {P : ℕ → ℝ → ℝ} {s : Finset ℕ}

/-- The peak time lies in the window. -/
theorem peakTime_mem (hs : s.Nonempty) (x : ℝ) : peakTime P hs x ∈ s := by
  classical
  exact (Nat.find_spec (exists_isPeak P hs x)).1

/-- The replay at the peak time is the largest over the window. -/
theorem apply_le_apply_peakTime (hs : s.Nonempty) (x : ℝ) {j : ℕ} (hj : j ∈ s) :
    P j x ≤ P (peakTime P hs x) x := by
  classical
  exact (Nat.find_spec (exists_isPeak P hs x)).2 j hj

/-- The peak time is at most every maximizing time of the window. -/
theorem peakTime_le (hs : s.Nonempty) {x : ℝ} {i : ℕ} (hi : i ∈ s)
    (hmax : ∀ j ∈ s, P j x ≤ P i x) : peakTime P hs x ≤ i := by
  classical
  exact Nat.find_min' (exists_isPeak P hs x) ⟨hi, hmax⟩

/-- A time of the window strictly before the peak time has a strictly smaller replay. -/
theorem apply_lt_apply_peakTime (hs : s.Nonempty) {x : ℝ} {j : ℕ} (hj : j ∈ s)
    (hjlt : j < peakTime P hs x) : P j x < P (peakTime P hs x) x := by
  refine (apply_le_apply_peakTime hs x hj).lt_of_ne fun heq => ?_
  refine absurd (peakTime_le hs hj fun l hl => ?_) (not_le.2 hjlt)
  exact heq ▸ apply_le_apply_peakTime hs x hl

/-- A family `P` of maps indexed by time is single crossing on a set `S` of initial values when,
for times `i ≤ j` and initial values `x ≤ x'` in `S`, `P i x' < P j x'` forces
`P i x < P j x`. -/
def IsSingleCrossing (P : ℕ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃x' : ℝ⦄, x' ∈ S → x ≤ x' → P i x' < P j x' →
    P i x < P j x

/-- **The peak time of a single-crossing family is antitone.**  As the initial value in `S`
decreases, the earliest time of largest replay over a window can only move later. -/
theorem IsSingleCrossing.antitoneOn_peakTime {P : ℕ → ℝ → ℝ} {S : Set ℝ} {s : Finset ℕ}
    (hP : IsSingleCrossing P S) (hs : s.Nonempty) : AntitoneOn (peakTime P hs) S := by
  intro x hx x' hx' hxx'
  by_contra hlt
  push Not at hlt
  have hi := peakTime_mem (P := P) hs x'
  have hj := peakTime_mem (P := P) hs x
  have hlt' := apply_lt_apply_peakTime hs hj hlt
  exact absurd (apply_le_apply_peakTime hs x hi) (not_le.2 (hP hlt.le hx hx' hxx' hlt'))

/-- Running composites of concave nondecreasing self-maps of `[0, ∞)` are single crossing on
`(0, ∞)`. -/
theorem IsConcaveRun.isSingleCrossing (hP : IsConcaveRun P) : IsSingleCrossing P (Ioi 0) :=
  fun _ _ hij _ hx _ _ hxx' hlt => hP.lt_of_lt hij hx hxx' hlt

/-- **The peak time is antitone in the initial value.**  For running composites of concave
nondecreasing self-maps of `[0, ∞)`, as the positive initial value decreases the earliest time
of largest replay over a window can only move later. -/
theorem IsConcaveRun.antitoneOn_peakTime (hP : IsConcaveRun P) (hs : s.Nonempty) :
    AntitoneOn (peakTime P hs) (Ioi 0) :=
  hP.isSingleCrossing.antitoneOn_peakTime hs

/-- The monotone predicate behind the binary search for the peak time: once the peak time at a
positive initial value is at most `i`, it stays at most `i` for every larger initial value. -/
theorem IsConcaveRun.peakTime_le_of_le (hP : IsConcaveRun P) (hs : s.Nonempty) {x x' : ℝ}
    (hx : 0 < x) (hxx' : x ≤ x') {i : ℕ} (hi : peakTime P hs x ≤ i) : peakTime P hs x' ≤ i :=
  (hP.antitoneOn_peakTime hs hx (show x' ∈ Ioi 0 from hx.trans_le hxx') hxx').trans hi

/-! ### First breach -/

/-- Some time of the window `s` up to `t` has replay strictly above the cap `h`. -/
def breachBy (P : ℕ → ℝ → ℝ) (s : Finset ℕ) (h x : ℝ) (t : ℕ) : Prop :=
  ∃ u ∈ s, u ≤ t ∧ h < P u x

/-- Breaching by time `t` is monotone in `t`. -/
theorem monotone_breachBy (h x : ℝ) : Monotone (breachBy P s h x) :=
  fun _ _ htt' ⟨u, hu, hut, hbreach⟩ => ⟨u, hu, hut.trans htt', hbreach⟩

open scoped Classical in
/-- The first time of the window `s` at which the replay from `x` exceeds the cap `h`, given
that some time does. -/
noncomputable def firstBreach (P : ℕ → ℝ → ℝ) (s : Finset ℕ) (h x : ℝ)
    (hb : ∃ t ∈ s, h < P t x) : ℕ :=
  Nat.find hb

/-- The first breach is a breach. -/
theorem firstBreach_spec {h x : ℝ} (hb : ∃ t ∈ s, h < P t x) :
    firstBreach P s h x hb ∈ s ∧ h < P (firstBreach P s h x hb) x := by
  classical
  exact Nat.find_spec hb

/-- No time of the window before the first breach exceeds the cap. -/
theorem firstBreach_le {h x : ℝ} (hb : ∃ t ∈ s, h < P t x) {t : ℕ} (ht : t ∈ s)
    (hbreach : h < P t x) : firstBreach P s h x hb ≤ t := by
  classical
  exact Nat.find_min' hb ⟨ht, hbreach⟩

open scoped Classical in
/-- The first breach is the least time by which the window has breached, a search over the
monotone predicate `breachBy`. -/
theorem firstBreach_eq_find_breachBy {h x : ℝ} (hb : ∃ t ∈ s, h < P t x) :
    firstBreach P s h x hb =
      Nat.find (show ∃ t, breachBy P s h x t from
        let ⟨t, ht, hbreach⟩ := hb; ⟨t, t, ht, le_rfl, hbreach⟩) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hut, hbreach⟩ := Nat.find_spec (show ∃ t, breachBy P s h x t from
      let ⟨t, ht, hbreach⟩ := hb; ⟨t, t, ht, le_rfl, hbreach⟩)
    exact (firstBreach_le hb hu hbreach).trans hut
  · obtain ⟨hmem, hbreach⟩ := firstBreach_spec hb
    exact Nat.find_min' _ ⟨_, hmem, le_rfl, hbreach⟩

/-- **The first breach is antitone in the initial value.**  If every replay map is nondecreasing
on `[0, ∞)`, a larger initial value breaches no later. -/
theorem firstBreach_le_firstBreach (hmono : ∀ t ∈ s, MonotoneOn (P t) (Ici 0)) {h x x' : ℝ}
    (hx : 0 ≤ x) (hxx' : x ≤ x') (hb : ∃ t ∈ s, h < P t x) (hb' : ∃ t ∈ s, h < P t x') :
    firstBreach P s h x' hb' ≤ firstBreach P s h x hb := by
  obtain ⟨hmem, hbreach⟩ := firstBreach_spec hb
  exact firstBreach_le hb' hmem (hbreach.trans_le (hmono _ hmem (show x ∈ Ici 0 from hx)
    (show x' ∈ Ici 0 from hx.trans hxx') hxx'))

/-! ### Restart set -/

/-- The initial values in `[0, ∞)` whose replay meets the cap `h` at every time of the window. -/
def restartSet (P : ℕ → ℝ → ℝ) (s : Finset ℕ) (h : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ ∀ t ∈ s, P t x ≤ h}

/-- The restart set is a lower subset of `[0, ∞)`. -/
theorem mem_restartSet_of_le (hmono : ∀ t ∈ s, MonotoneOn (P t) (Ici 0)) {h x x' : ℝ}
    (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ∈ restartSet P s h) : x ∈ restartSet P s h :=
  ⟨hx, fun t ht => (hmono t ht (show x ∈ Ici 0 from hx) (show x' ∈ Ici 0 from hx'.1) hxx').trans
    (hx'.2 t ht)⟩

/-- With continuous replay maps the restart set is closed. -/
theorem isClosed_restartSet (hcont : ∀ t ∈ s, ContinuousOn (P t) (Ici 0)) (h : ℝ) :
    IsClosed (restartSet P s h) := by
  have : restartSet P s h = Ici 0 ∩ ⋂ t ∈ s, Ici 0 ∩ P t ⁻¹' Iic h := by
    ext x
    simp only [restartSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ici, mem_preimage,
      mem_Iic]
    exact ⟨fun ⟨hx, hP⟩ => ⟨hx, fun t ht => ⟨hx, hP t ht⟩⟩,
      fun ⟨hx, hP⟩ => ⟨hx, fun t ht => (hP t ht).2⟩⟩
  rw [this]
  exact isClosed_Ici.inter <| isClosed_biInter fun t ht =>
    (hcont t ht).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

/-- **The restart set is an initial interval.**  If every replay map is continuous and
nondecreasing on `[0, ∞)`, the initial values meeting every cap of the window form the empty
set, all of `[0, ∞)`, or `[0, x*]` for some `x* ≥ 0`. -/
theorem restartSet_trichotomy (hmono : ∀ t ∈ s, MonotoneOn (P t) (Ici 0))
    (hcont : ∀ t ∈ s, ContinuousOn (P t) (Ici 0)) (h : ℝ) :
    restartSet P s h = ∅ ∨ restartSet P s h = Ici 0 ∨
      ∃ xmax, 0 ≤ xmax ∧ restartSet P s h = Icc 0 xmax := by
  rcases (restartSet P s h).eq_empty_or_nonempty with hempty | hne
  · exact Or.inl hempty
  right
  by_cases hbdd : BddAbove (restartSet P s h)
  · right
    have hmem : sSup (restartSet P s h) ∈ restartSet P s h :=
      (isClosed_restartSet hcont h).csSup_mem hne hbdd
    refine ⟨_, hmem.1, Subset.antisymm (fun x hx => ⟨hx.1, le_csSup hbdd hx⟩)
      fun x hx => mem_restartSet_of_le hmono hx.1 hx.2 hmem⟩
  · left
    refine Subset.antisymm (fun x hx => hx.1) fun x hx => ?_
    obtain ⟨x', hx', hlt⟩ := not_bddAbove_iff.1 hbdd x
    exact mem_restartSet_of_le hmono hx hlt.le hx'

end Maths.ConcaveWindow
