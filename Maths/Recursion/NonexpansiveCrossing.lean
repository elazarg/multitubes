/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveWindow
public import Maths.Recursion.TwoSidedReflection
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single crossing for monotone nonexpansive maps

A map `G : ℝ → ℝ` is *monotone nonexpansive* when it is nondecreasing and `y ↦ G y - y` is
nonincreasing; equivalently, when it is nondecreasing and `1`-Lipschitz.  The class contains the
constants, the clamps `y ↦ max l y` and `y ↦ min u y`, and the affine maps `y ↦ b + a * y` with
`0 ≤ a ≤ 1`, and it is closed under composition.  So it contains the two-sided clamps
`y ↦ min u (max l (a * y + b))` with `0 ≤ a ≤ 1`, the stages of the two-sided reflection, and the
max-affine and upper-clamped affine maps with slope in `[0, 1]`.  These maps need not be concave:
`y ↦ max 1 y` is convex and not concave on `[0, ∞)`.  For the clamped affine maps, `y ↦ G y - y`
is nonincreasing as soon as the slope is at most `1`, with no sign condition
(`Maths.TransferSummary.ClampedAffineSummary.antitone_apply_sub`,
`Maths.TransferSummary.MaxAffineSummary.antitone_apply_sub`,
`Maths.ConcaveCrossing.UpperClampedAffine.antitone_apply_sub`).

**Single crossing.**  If `P` is nondecreasing and `Q = G ∘ P` with `y ↦ G y - y` nonincreasing,
then `x ↦ Q x - P x` is nonincreasing.  So for every constant `c` the inputs with
`P x + c < Q x` form an initial segment: if `P x' + c < Q x'` and `x ≤ x'`, then
`P x + c < Q x`.  Unlike the single crossing of concave maps
(`Maths.ConcaveCrossing.lt_of_lt_of_eq_comp`), no positivity of the input is needed, and the
statement holds at every level `c`; for a two-sided clamp it is
`Maths.TransferSummary.ClampedAffineSummary.lt_apply_add_of_le`.  Along running composites
`P t = f t ∘ ⋯ ∘ f 1 ∘ P 0` of monotone nonexpansive maps, started from a nondecreasing `P 0`,
every pair of composites crosses at most once.

**Peak times.**  Single crossing of a family `P` of running composites on a set `S` of initial
values is all that the antitonicity of the peak time over a window uses
(`Maths.ConcaveWindow.IsSingleCrossing.antitoneOn_peakTime`).  Concave runs are single crossing
on `(0, ∞)` (`Maths.ConcaveWindow.IsConcaveRun.isSingleCrossing`), and runs of monotone
nonexpansive maps on the whole line.

## Main definitions

* `Maths.NonexpansiveCrossing.IsMonotoneNonexpansive`: a nondecreasing map `G` with
  `y ↦ G y - y` nonincreasing.
* `Maths.NonexpansiveCrossing.IsNonexpansiveRun`: running composites of monotone nonexpansive
  maps.

## Main results

* `Maths.NonexpansiveCrossing.isMonotoneNonexpansive_iff`: monotone nonexpansive maps are the
  nondecreasing `1`-Lipschitz maps.
* `Maths.NonexpansiveCrossing.IsMonotoneNonexpansive.comp`: closure under composition.
* `Maths.TransferSummary.ClampedAffineSummary.isMonotoneNonexpansive`,
  `Maths.TransferSummary.MaxAffineSummary.isMonotoneNonexpansive`, and
  `Maths.ConcaveCrossing.UpperClampedAffine.isMonotoneNonexpansive`: the two-sided and one-sided
  clamps with slope in `[0, 1]`.
* `Maths.NonexpansiveCrossing.not_concaveOn_max_one`: a clamp that is not concave.
* `Maths.NonexpansiveCrossing.antitoneOn_sub_of_eq_comp` and
  `Maths.NonexpansiveCrossing.add_lt_of_le_of_add_lt_of_eq_comp`: **single crossing at every
  level**.
* `Maths.NonexpansiveCrossing.IsNonexpansiveRun.of_succ`,
  `Maths.NonexpansiveCrossing.IsNonexpansiveRun.antitone_sub`, and
  `Maths.NonexpansiveCrossing.IsNonexpansiveRun.add_lt_of_add_lt`: single crossing of running
  composites.
* `Maths.NonexpansiveCrossing.IsNonexpansiveRun.isSingleCrossing` and
  `Maths.NonexpansiveCrossing.IsNonexpansiveRun.antitone_peakTime`: the peak time is antitone in
  the initial value on the whole line.

## Tags

single crossing, two-sided reflection, clamp, finite buffer, nonexpansive map, Lipschitz map,
peak index, window query
-/

@[expose] public section

noncomputable section

open Set

namespace Maths

namespace NonexpansiveCrossing

/-! ### Monotone nonexpansive maps -/

/-- A monotone nonexpansive map of the line: nondecreasing, with `y ↦ G y - y` nonincreasing. -/
structure IsMonotoneNonexpansive (G : ℝ → ℝ) : Prop where
  /-- The map is nondecreasing. -/
  monotone : Monotone G
  /-- The map minus the identity is nonincreasing. -/
  antitone_sub : Antitone fun y => G y - y

/-- The displacement is antitone exactly when every increment is at most its input increment. -/
theorem antitone_sub_iff_apply_sub_apply_le {A : Type*} [AddCommGroup A] [Preorder A]
    [IsOrderedAddMonoid A] {G : A → A} :
    (Antitone fun x => G x - x) ↔ ∀ ⦃x y⦄, x ≤ y → G y - G x ≤ y - x := by
  unfold Antitone
  simp only [sub_le_sub_iff]
  constructor <;> intro h x y hxy <;> simpa only [add_comm (G x) y] using h hxy

namespace IsMonotoneNonexpansive

variable {G H : ℝ → ℝ}

/-- A monotone nonexpansive map increases by at most the increase of its input. -/
theorem apply_sub_apply_le (hG : IsMonotoneNonexpansive G) {x y : ℝ} (hxy : x ≤ y) :
    G y - G x ≤ y - x :=
  antitone_sub_iff_apply_sub_apply_le.mp hG.antitone_sub hxy

/-- The identity is monotone nonexpansive. -/
theorem id : IsMonotoneNonexpansive _root_.id :=
  ⟨monotone_id, fun x y _ => by simp⟩

/-- A constant map is monotone nonexpansive. -/
theorem const (c : ℝ) : IsMonotoneNonexpansive fun _ => c :=
  ⟨monotone_const, fun x y hxy => by simp only; linarith⟩

/-- **Composition closure.**  Monotone nonexpansive maps are closed under composition. -/
theorem comp (hG : IsMonotoneNonexpansive G) (hH : IsMonotoneNonexpansive H) :
    IsMonotoneNonexpansive (G ∘ H) := by
  refine ⟨hG.monotone.comp hH.monotone, fun x y hxy => ?_⟩
  have h1 := hG.antitone_sub (hH.monotone hxy)
  have h2 := hH.antitone_sub hxy
  simp only [Function.comp_apply] at h1 h2 ⊢
  linarith

/-- The lower clamp `y ↦ max l y` is monotone nonexpansive. -/
theorem max_left (l : ℝ) : IsMonotoneNonexpansive fun y => max l y := by
  refine ⟨fun x y hxy => max_le_max le_rfl hxy, fun x y hxy => ?_⟩
  simp only
  rw [← max_sub_sub_right, ← max_sub_sub_right, sub_self, sub_self]
  exact max_le_max (by linarith) le_rfl

/-- The upper clamp `y ↦ min u y` is monotone nonexpansive. -/
theorem min_left (u : ℝ) : IsMonotoneNonexpansive fun y => min u y := by
  refine ⟨fun x y hxy => min_le_min le_rfl hxy, fun x y hxy => ?_⟩
  simp only
  rw [← min_sub_sub_right, ← min_sub_sub_right, sub_self, sub_self]
  exact min_le_min (by linarith) le_rfl

/-- An affine map `y ↦ b + a * y` with `0 ≤ a ≤ 1` is monotone nonexpansive. -/
theorem affine {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : ℝ) :
    IsMonotoneNonexpansive fun y => b + a * y := by
  refine ⟨fun x y hxy => show b + a * x ≤ b + a * y by nlinarith, fun x y hxy => ?_⟩
  change b + a * y - y ≤ b + a * x - x
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hxy)]

end IsMonotoneNonexpansive

/-- **Monotone nonexpansive maps are the nondecreasing `1`-Lipschitz maps.** -/
theorem isMonotoneNonexpansive_iff {G : ℝ → ℝ} :
    IsMonotoneNonexpansive G ↔ Monotone G ∧ LipschitzWith 1 G := by
  refine ⟨fun hG => ⟨hG.monotone, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    fun ⟨hmono, hlip⟩ => ⟨hmono, fun x y hxy => ?_⟩⟩
  · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hxy
    · have h1 := hG.apply_sub_apply_le hxy
      have h2 := hG.monotone hxy
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := hG.apply_sub_apply_le hxy
      have h2 := hG.monotone hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · have h := hlip.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.2 hxy)] at h
    have h' := le_abs_self (G y - G x)
    simp only
    linarith

/-- **Clamps need not be concave.**  The lower clamp `y ↦ max 1 y`, a monotone nonexpansive map,
is not concave on `[0, ∞)`. -/
theorem not_concaveOn_max_one : ¬ConcaveOn ℝ (Ici 0) fun y : ℝ => max 1 y := by
  intro hconc
  have h := hconc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_two) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h

/-! ### Single crossing -/

/-- **Single crossing at every level.**  If `P` is nondecreasing on `s` and `Q = G ∘ P` on `s`
with `y ↦ G y - y` nonincreasing, then `x ↦ Q x - P x` is nonincreasing on `s`. -/
theorem antitoneOn_sub_of_eq_comp {α : Type*} [Preorder α] {P Q : α → ℝ} {G : ℝ → ℝ}
    {s : Set α} (hG : Antitone fun y => G y - y) (hP : MonotoneOn P s)
    (hQ : ∀ x ∈ s, Q x = G (P x)) : AntitoneOn (fun x => Q x - P x) s := by
  intro x hx x' hx' hxx'
  simp only [hQ x hx, hQ x' hx']
  exact hG (hP hx hx' hxx')

/-- **Single crossing.**  If `P` is nondecreasing on `s` and `Q = G ∘ P` on `s` with
`y ↦ G y - y` nonincreasing, then for every level `c`, `P x' + c < Q x'` at a larger input `x'`
forces `P x + c < Q x` at every smaller input `x`. -/
theorem add_lt_of_le_of_add_lt_of_eq_comp {α : Type*} [Preorder α] {P Q : α → ℝ} {G : ℝ → ℝ}
    {s : Set α} (hG : Antitone fun y => G y - y) (hP : MonotoneOn P s)
    (hQ : ∀ x ∈ s, Q x = G (P x)) {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s) (hxx' : x ≤ x')
    (c : ℝ) (hlt : P x' + c < Q x') : P x + c < Q x := by
  have h := antitoneOn_sub_of_eq_comp hG hP hQ hx hx' hxx'
  simp only at h
  linarith

/-! ### Running composites -/

/-- `P` is a sequence of running composites of monotone nonexpansive maps: every `P i` is
nondecreasing, and every later `P j` factors as `G ∘ P i` through a monotone nonexpansive map
`G`. -/
structure IsNonexpansiveRun (P : ℕ → ℝ → ℝ) : Prop where
  /-- Every running composite is nondecreasing. -/
  monotone : ∀ i, Monotone (P i)
  /-- A later running composite factors through an earlier one. -/
  exists_comp : ∀ i j, i ≤ j → ∃ G, IsMonotoneNonexpansive G ∧ P j = G ∘ P i

namespace IsNonexpansiveRun

variable {P : ℕ → ℝ → ℝ}

/-- The running composites `P (t + 1) = f (t + 1) ∘ P t` of monotone nonexpansive maps, started
from a nondecreasing map `P 0`. -/
theorem of_succ {f : ℕ → ℝ → ℝ} (hf : ∀ t, IsMonotoneNonexpansive (f t))
    (hP0 : Monotone (P 0)) (hP : ∀ t, P (t + 1) = f (t + 1) ∘ P t) : IsNonexpansiveRun P := by
  have hfac : ∀ i j, i ≤ j → ∃ G, IsMonotoneNonexpansive G ∧ P j = G ∘ P i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨_root_.id, IsMonotoneNonexpansive.id, rfl⟩
    | succ j _ ih =>
      obtain ⟨G, hG, hPj⟩ := ih
      exact ⟨f (j + 1) ∘ G, (hf _).comp hG, by rw [hP, hPj]; rfl⟩
  refine ⟨fun i => ?_, hfac⟩
  obtain ⟨G, hG, hPi⟩ := hfac 0 i (Nat.zero_le i)
  exact hPi ▸ hG.monotone.comp hP0

/-- For times `i ≤ j`, the difference `x ↦ P j x - P i x` is nonincreasing. -/
theorem antitone_sub (hP : IsNonexpansiveRun P) {i j : ℕ} (hij : i ≤ j) :
    Antitone fun x => P j x - P i x := by
  obtain ⟨G, hG, hPj⟩ := hP.exists_comp i j hij
  exact antitoneOn_univ.1 (antitoneOn_sub_of_eq_comp hG.antitone_sub
    ((hP.monotone i).monotoneOn _) fun x _ => by rw [hPj]; rfl)

/-- **Single crossing of running composites.**  For times `i ≤ j`, inputs `x ≤ x'` and every
level `c`, if `P i x' + c < P j x'` then `P i x + c < P j x`. -/
theorem add_lt_of_add_lt (hP : IsNonexpansiveRun P) {i j : ℕ} (hij : i ≤ j) {x x' : ℝ}
    (hxx' : x ≤ x') (c : ℝ) (hlt : P i x' + c < P j x') : P i x + c < P j x := by
  have h := hP.antitone_sub hij hxx'
  simp only at h
  linarith

end IsNonexpansiveRun

end NonexpansiveCrossing

/-! ### Clamps -/

namespace TransferSummary

/-- A clamped affine map with slope in `[0, 1]` is monotone nonexpansive. -/
theorem ClampedAffineSummary.isMonotoneNonexpansive {G : ClampedAffineSummary}
    (hslope0 : 0 ≤ G.slope) (hslope1 : G.slope ≤ 1) :
    NonexpansiveCrossing.IsMonotoneNonexpansive G.apply :=
  ⟨monotone_apply hslope0, antitone_apply_sub hslope1⟩

/-- A max-affine map with slope in `[0, 1]` is monotone nonexpansive. -/
theorem MaxAffineSummary.isMonotoneNonexpansive {G : MaxAffineSummary} (hslope0 : 0 ≤ G.slope)
    (hslope1 : G.slope ≤ 1) : NonexpansiveCrossing.IsMonotoneNonexpansive G.apply :=
  ⟨fun x y hxy => max_le_max le_rfl (by nlinarith), antitone_apply_sub hslope1⟩

end TransferSummary

/-- An upper-clamped affine map with slope in `[0, 1]` is monotone nonexpansive. -/
theorem ConcaveCrossing.UpperClampedAffine.isMonotoneNonexpansive {G : UpperClampedAffine}
    (hslope0 : 0 ≤ G.slope) (hslope1 : G.slope ≤ 1) :
    NonexpansiveCrossing.IsMonotoneNonexpansive G.apply :=
  ⟨monotone_apply hslope0, antitone_apply_sub hslope1⟩

/-! ### Peak times -/

namespace NonexpansiveCrossing.IsNonexpansiveRun

open ConcaveWindow

variable {P : ℕ → ℝ → ℝ}

/-- Running composites of monotone nonexpansive maps are single crossing on the whole line. -/
theorem isSingleCrossing (hP : IsNonexpansiveRun P) : IsSingleCrossing P univ := by
  intro i j hij x _ x' _ hxx' hlt
  have h := hP.add_lt_of_add_lt hij hxx' 0 (by rwa [add_zero])
  rwa [add_zero] at h

/-- For running composites of monotone nonexpansive maps, the peak time over a window is antitone
in the initial value on the whole line. -/
theorem antitone_peakTime (hP : IsNonexpansiveRun P) {s : Finset ℕ} (hs : s.Nonempty) :
    Antitone (peakTime P hs) :=
  antitoneOn_univ.1 (hP.isSingleCrossing.antitoneOn_peakTime hs)

end NonexpansiveCrossing.IsNonexpansiveRun

end Maths
