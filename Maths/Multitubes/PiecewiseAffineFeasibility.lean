/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Maths.LinearProgramming.Feasibility
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Feasibility for rational piecewise-affine edge constraints on the real line

Each edge admits finitely many branches, each a conjunction of rational affine bounds in its
two endpoint values. Choose a branch per edge and use Fourier-Motzkin elimination on that
system. This gives an executable test for real solutions, including continuous piecewise-affine
maps specified on finitely many closed intervals or rays with rational data.

## Main definitions

* `Maths.AffineEdgeBound`: a rational weak linear inequality in the two endpoint values.
* `Maths.AffineEdgeBound.affinePiece`: the bounds for a line on a possibly unbounded interval.
* `Maths.AffineEdgeBound.checkBranches`: Boolean feasibility for all the edge constraints.

## Main results

* `Maths.AffineEdgeBound.holds_affinePiece_iff`: the bounds express interval membership and the
  lax inequality for the corresponding line.
* `Maths.AffineEdgeBound.checkBranches_iff_exists_isLaxSection`: when the branches describe
  the edge inequalities, the test decides the existence of a real lax section.
* `Maths.AffineEdgeBound.checkBranches_iff_rational`: every feasible system of rational branches
  has a rational assignment.
* `Maths.AffineEdgeBound.check_affinePieces_iff_exists_isLaxSection`: interval coverage and
  agreement with the affine formulas suffice for correctness.
-/

@[expose] public section

namespace Maths

/-- A bound of the form `offset ≤ sourceCoeff * a + targetCoeff * b`. -/
structure AffineEdgeBound where
  /-- Coefficient of the source value. -/
  sourceCoeff : ℚ
  /-- Coefficient of the target value. -/
  targetCoeff : ℚ
  /-- Lower bound on the linear combination. -/
  offset : ℚ

namespace AffineEdgeBound

/-- The bound holds for these real endpoint values. -/
def Holds (row : AffineEdgeBound) (a b : ℝ) : Prop :=
  (row.offset : ℝ) ≤ row.sourceCoeff * a + row.targetCoeff * b

/-- Encode an affine inequality on a closed interval. Either endpoint may be absent. -/
def affinePiece (slope shift : ℚ) (lo hi : Option ℚ) : List AffineEdgeBound :=
  ⟨-slope, 1, shift⟩ ::
    (lo.toList.map fun r => ⟨1, 0, r⟩) ++ (hi.toList.map fun r => ⟨-1, 0, -r⟩)

/-- The three types of rows in an affine piece impose its affine inequality and bounds on its
source value. -/
theorem holds_affinePiece_iff (slope shift : ℚ) (lo hi : Option ℚ) (a b : ℝ) :
    (∀ row ∈ affinePiece slope shift lo hi, row.Holds a b) ↔
      (slope : ℝ) * a + shift ≤ b ∧ (∀ l ∈ lo, (l : ℝ) ≤ a) ∧ ∀ h ∈ hi, a ≤ (h : ℝ) := by
  cases lo <;> cases hi <;>
    simp [affinePiece, Holds, add_comm]

variable {n : ℕ} {E : Type*} (G : EdgeGraph (Fin n) E)
variable (branches : E → List (List AffineEdgeBound))

/-- A branch index at each edge. -/
abbrev Choice := (e : E) → Fin (branches e).length

/-- Rows of the affine system selected by a branch choice. -/
abbrev Row (choice : Choice branches) := (e : E) × Fin ((branches e)[choice e]).length

/-- The local inequality indexed by a row of the selected system. -/
def bound (choice : Choice branches) (r : Row branches choice) : AffineEdgeBound :=
  (branches r.1)[choice r.1][r.2]

/-- A matrix entry of a selected branch system. At a loop both contributions enter one column. -/
def coeff (choice : Choice branches) (r : Row branches choice) (v : Fin n) : ℚ :=
  let b := bound branches choice r
  (if v = G.source r.1 then b.sourceCoeff else 0) +
    (if v = G.target r.1 then b.targetCoeff else 0)

/-- Test the finite choices of a branch per edge using rational arithmetic throughout. -/
def checkBranches [Fintype E] [DecidableEq E] : Bool :=
  decide (∃ choice : Choice branches, LinearProgramming.checkFeasible (coeff G branches choice)
    (fun r => (bound branches choice r).offset) = true)

private theorem eval_coeff [Fintype E] (choice : Choice branches) (r : Row branches choice)
    (x : Fin n → ℝ) :
    LinearProgramming.rowEval (fun i j => (coeff G branches choice i j : ℝ)) r x =
      (bound branches choice r).sourceCoeff * x (G.source r.1) +
        (bound branches choice r).targetCoeff * x (G.target r.1) := by
  have h (j : Fin n) : (coeff G branches choice r j : ℝ) * x j =
      (if j = G.source r.1 then (bound branches choice r).sourceCoeff * x j else 0) +
      (if j = G.target r.1 then (bound branches choice r).targetCoeff * x j else 0) := by
    simp only [coeff, Rat.cast_add, add_mul]
    congr 1 <;> split <;> simp_all
  simp only [LinearProgramming.rowEval, h, Finset.sum_add_distrib]
  simp

/-- The branch test succeeds exactly when every edge can choose a branch whose bounds are all
satisfied by a common real vertex assignment. -/
theorem checkBranches_iff [Fintype E] [DecidableEq E] :
    checkBranches G branches = true ↔ ∃ x : Fin n → ℝ, ∀ e, ∃ branch ∈ branches e,
      ∀ row ∈ branch, row.Holds (x (G.source e)) (x (G.target e)) := by
  simp only [checkBranches, decide_eq_true_eq, LinearProgramming.checkFeasible_rat_iff_real,
    LinearProgramming.IsFeasible, eval_coeff]
  constructor
  · rintro ⟨c, x, hx⟩
    refine ⟨x, fun e => ⟨_, List.getElem_mem (c e).isLt, ?_⟩⟩
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact hx ⟨e, i, hi⟩
  · rintro ⟨x, hx⟩
    choose branch hb hrows using hx
    have hidx (e : E) : ∃ i : Fin (branches e).length, (branches e)[i] = branch e := by
      obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (hb e)
      exact ⟨⟨i, hi⟩, h⟩
    choose c hc using hidx
    refine ⟨c, x, fun r => hrows r.1 _ ?_⟩
    rw [← hc r.1]
    exact List.getElem_mem ..

/-- Real feasibility of rational branches is equivalent to feasibility by a rational assignment. -/
theorem checkBranches_iff_rational [Fintype E] [DecidableEq E] :
    checkBranches G branches = true ↔ ∃ x : Fin n → ℚ, ∀ e, ∃ branch ∈ branches e,
      ∀ row ∈ branch, row.Holds (x (G.source e)) (x (G.target e)) := by
  constructor
  · intro h
    obtain ⟨choice, hc⟩ := of_decide_eq_true h
    obtain ⟨x, hx⟩ := (LinearProgramming.checkFeasible_eq_true_iff _ _).1 hc
    refine ⟨x, fun e => ⟨_, List.getElem_mem (choice e).isLt, ?_⟩⟩
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    let r : Row branches choice := ⟨e, i, hi⟩
    have hrow : ((bound branches choice r).offset : ℝ) ≤
        (LinearProgramming.rowEval (coeff G branches choice) r x : ℚ) := by exact_mod_cast hx r
    calc
      _ ≤ _ := hrow
      _ = _ := by
        simpa only [LinearProgramming.rowEval, Rat.cast_sum, Rat.cast_mul, r, bound,
          Fin.getElem_fin] using
          eval_coeff G branches choice r (fun v => (x v : ℝ))
  · rintro ⟨x, hx⟩
    exact (checkBranches_iff G branches).2 ⟨fun v => (x v : ℝ), hx⟩

/-- For any edge transport whose lax inequalities are represented by the listed branches, the
Boolean decides the existence of a real lax section. -/
theorem checkBranches_iff_exists_isLaxSection [Fintype E] [DecidableEq E]
    (T : Transport G fun _ => ℝ)
    (h : ∀ e a b, T.edgeMap e a ≤ b ↔ ∃ branch ∈ branches e, ∀ row ∈ branch, row.Holds a b) :
    checkBranches G branches = true ↔ ∃ x, T.IsLaxSection x := by
  rw [checkBranches_iff]
  exact exists_congr fun x => forall_congr' fun e => (h e (x _) (x _)).symm

/-- If the intervals cover the real line at every edge and the assigned affine formulas give
its map on their respective intervals, feasibility of the piecewise-affine transport is
decided by its finite branch system. Endpoints may belong to more than one interval. -/
theorem check_affinePieces_iff_exists_isLaxSection [Fintype E] [DecidableEq E] {P : Type*}
    (pieces : E → List P) (slope shift : P → ℚ) (lo hi : P → Option ℚ)
    (T : Transport G fun _ => ℝ)
    (cover : ∀ e (x : ℝ), ∃ p ∈ pieces e,
      (∀ l ∈ lo p, (l : ℝ) ≤ x) ∧ ∀ u ∈ hi p, x ≤ (u : ℝ))
    (agree : ∀ e, ∀ p ∈ pieces e, ∀ x : ℝ, (∀ l ∈ lo p, (l : ℝ) ≤ x) →
      (∀ u ∈ hi p, x ≤ (u : ℝ)) → T.edgeMap e x = (slope p : ℝ) * x + shift p) :
    checkBranches G (fun e => (pieces e).map fun p =>
      affinePiece (slope p) (shift p) (lo p) (hi p)) = true ↔ ∃ x, T.IsLaxSection x := by
  apply checkBranches_iff_exists_isLaxSection
  intro e a b
  constructor
  · intro h
    obtain ⟨p, hp, hl, hu⟩ := cover e a
    refine ⟨_, List.mem_map_of_mem hp, (holds_affinePiece_iff ..).2 ⟨?_, hl, hu⟩⟩
    rwa [← agree e p hp a hl hu]
  · rintro ⟨branch, hmem, hrows⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨h, hl, hu⟩ := (holds_affinePiece_iff ..).1 hrows
    rwa [agree e p hp a hl hu]

end AffineEdgeBound

end Maths
