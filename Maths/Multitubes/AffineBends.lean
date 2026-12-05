/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.PiecewiseAffineFeasibility
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational bends for piecewise-affine lax sections

A nondecreasing affine piece on a closed interval gives one bend: to the left of the interval
there is no requirement, on the interval the target must dominate the affine value, and to
the right it must dominate the value at the right endpoint. At a missing endpoint the
corresponding disjunct is absent. Flat pieces give disjunctions of unary bounds.

A list of pieces covering the line gives a conjunction of bends. Its size is linear even
when there are many pieces at each of many edges. The strongly polynomial algorithm of
Bodirsky and Mamino for rational bends thus applies to real lax-section feasibility.

## Main definitions

* `Maths.AffineBend`: a source bound, an affine lower bound and a target bound in disjunction.
* `Maths.AffineBend.ofPieces`: compile each nonempty interval of an edge to one bend.

## Main results

* `Maths.AffineBend.length_ofPieces_le`: at most one bend is emitted per input piece.
* `Maths.AffineBend.allows_iff`: the conjunction at one edge is its epigraph on rational inputs.
* `Maths.AffineBend.exists_rat_iff_exists_isLaxSection`: rational satisfiability of the emitted
  bends is equivalent to existence of a real lax section.

## References

* M. Bodirsky and M. Mamino, *A polynomial-time algorithm for median-closed semilinear
  constraints*, Definition 3.1 and Theorem 5.4, arXiv:1808.10068.
-/

@[expose] public section

namespace Maths

/-- The disjunction `x < left`, `slope * x + shift ≤ y`, or `cap ≤ y`. Missing bounds
give no disjunct. A zero slope makes the middle disjunct unary. -/
structure AffineBend where
  /-- Optional strict upper bound on the source. -/
  left : Option ℚ
  /-- Nonnegative slope of the affine disjunct. -/
  slope : ℚ≥0
  /-- Constant term of the affine disjunct. -/
  shift : ℚ
  /-- Optional weak lower bound on the target. -/
  cap : Option ℚ
  deriving DecidableEq

namespace AffineBend

/-- Evaluate the three disjuncts with rational arithmetic. -/
def allows (b : AffineBend) (x y : ℚ) : Bool :=
  b.left.any (x < ·) || decide ((b.slope : ℚ) * x + b.shift ≤ y) || b.cap.any (· ≤ y)

variable {P : Type*} (slope : P → ℚ≥0) (shift : P → ℚ) (lo hi : P → Option ℚ)

/-- Compile an edge by dropping empty intervals and emitting one bend for each remaining piece. -/
def ofPieces (pieces : List P) : List AffineBend :=
  (pieces.filter fun p => (lo p).all fun l => (hi p).all fun u => decide (l ≤ u)).map fun p =>
    ⟨lo p, slope p, shift p, (hi p).map fun u => (slope p : ℚ) * u + shift p⟩

/-- The clause count is at most the input piece count. -/
theorem length_ofPieces_le (pieces : List P) :
    (ofPieces slope shift lo hi pieces).length ≤ pieces.length := by
  simpa only [ofPieces, List.length_map] using List.length_filter_le _ pieces

/-- On rational inputs the conjunction of the bends of a nondecreasing real edge map is exactly
its lax inequality. Overlaps, singleton intervals and either unbounded tail are allowed. -/
theorem allows_iff (pieces : List P) (f : ℝ → ℝ) (hm : Monotone f)
    (cover : ∀ x : ℝ, ∃ p ∈ pieces, (∀ l ∈ lo p, (l : ℝ) ≤ x) ∧ ∀ u ∈ hi p, x ≤ (u : ℝ))
    (agree : ∀ p ∈ pieces, ∀ x : ℝ, (∀ l ∈ lo p, (l : ℝ) ≤ x) → (∀ u ∈ hi p, x ≤ (u : ℝ)) →
      f x = ((slope p : ℚ) : ℝ) * x + shift p) (x y : ℚ) :
    (∀ b ∈ ofPieces slope shift lo hi pieces, b.allows x y = true) ↔ f x ≤ y := by
  simp only [ofPieces, List.forall_mem_map, List.mem_filter, Option.all_eq_true, allows,
    Option.any_map]
  simp only [Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨p, hp, hl, hu⟩ := cover x
    have hn : ∀ l ∈ lo p, ∀ u ∈ hi p, l ≤ u := fun l h u hu' => by
      exact Rat.cast_le.mp ((hl l h).trans (hu u hu'))
    rw [agree p hp x hl hu, ← Rat.cast_mul, ← Rat.cast_add, Rat.cast_le]
    rcases h p ⟨hp, hn⟩ with ((⟨l, h, hlt⟩ | hline) | ⟨u, h, hcap⟩)
    · exact False.elim ((not_lt_of_ge (hl l h)) (Rat.cast_lt.mpr hlt))
    · exact hline
    · have hxu : x ≤ u := Rat.cast_le.mp (hu u h)
      exact (add_le_add (mul_le_mul_of_nonneg_left hxu (slope p).property)
        (le_refl (shift p))).trans hcap
  · intro h p ⟨hp, hn⟩
    by_cases hl : ∀ l ∈ lo p, (l : ℝ) ≤ x
    · by_cases hu : ∀ u ∈ hi p, (x : ℝ) ≤ u
      · left
        right
        rw [agree p hp x hl hu] at h
        exact (Rat.cast_le (K := ℝ)).mp (by simpa only [Rat.cast_add, Rat.cast_mul] using h)
      · push Not at hu
        obtain ⟨u, hmem, hux⟩ := hu
        have hval := (hm hux.le).trans h
        rw [agree p hp u (fun l h => Rat.cast_le.mpr (hn l h u hmem))
          (fun z hz => by
            have he : u = z := Option.some.inj (hmem.symm.trans hz)
            simp [he])] at hval
        right
        refine ⟨u, hmem, (Rat.cast_le (K := ℝ)).mp ?_⟩
        simpa only [Rat.cast_add, Rat.cast_mul] using hval
    · push Not at hl
      obtain ⟨l, hmem, hxl⟩ := hl
      exact Or.inl (Or.inl ⟨l, hmem, Rat.cast_lt.mp hxl⟩)

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {G : EdgeGraph (Fin n) E}

/-- The compiled rational bends have a simultaneous solution exactly when the monotone
piecewise-affine transport has a real lax section. -/
theorem exists_rat_iff_exists_isLaxSection (pieces : E → List P) (T : Transport G fun _ => ℝ)
    (hm : T.IsMonotone)
    (cover : ∀ e (x : ℝ), ∃ p ∈ pieces e,
      (∀ l ∈ lo p, (l : ℝ) ≤ x) ∧ ∀ u ∈ hi p, x ≤ (u : ℝ))
    (agree : ∀ e, ∀ p ∈ pieces e, ∀ x : ℝ, (∀ l ∈ lo p, (l : ℝ) ≤ x) →
      (∀ u ∈ hi p, x ≤ (u : ℝ)) → T.edgeMap e x = ((slope p : ℚ) : ℝ) * x + shift p) :
    (∃ q : Fin n → ℚ, ∀ e, ∀ b ∈ ofPieces slope shift lo hi (pieces e),
      b.allows (q (G.source e)) (q (G.target e)) = true) ↔ ∃ x, T.IsLaxSection x := by
  have edge (e : E) := allows_iff slope shift lo hi (pieces e) (T.edgeMap e) (hm e)
    (cover e) (agree e)
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨fun v => (q v : ℝ), fun e => (edge e _ _).1 (hq e)⟩
  · intro hx
    obtain ⟨q, hq⟩ := (AffineEdgeBound.checkBranches_iff_rational _ _).1
      ((AffineEdgeBound.check_affinePieces_iff_exists_isLaxSection G pieces
        (fun p => (slope p : ℚ)) shift lo hi T cover agree).2 hx)
    refine ⟨q, fun e => (edge e _ _).2 ?_⟩
    obtain ⟨rows, hmem, hrows⟩ := hq e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hle, hl, hu⟩ := (AffineEdgeBound.holds_affinePiece_iff ..).1 hrows
    rwa [agree e p hp _ hl hu]

end AffineBend

end Maths
