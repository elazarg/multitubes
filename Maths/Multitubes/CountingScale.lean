/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Scaling two-port count tables

Each pair of Boolean interval endpoints determines whether an acyclic port is blocked,
free or supplied. The crosswise intervals of two independent pieces give a product table.
Adding counts to its blocked/blocked and supplied/supplied cells can yield a multiple of
a prescribed table. A free port contributes both an off display and a deficient display
to the resulting port status histogram.

## Main definitions

* `Maths.CountingScale.intervalCount` counts pairs of independent piece assignments with
  prescribed interval categories.
* `Maths.CountingScale.histogram` converts interval counts to port status counts.

## Main results

* `Maths.CountingScale.interval_category` classifies consistent Boolean intervals.
* `Maths.CountingScale.intervalCount_eq` computes interval counts by multiplication.
* `Maths.CountingScale.interval_table` gives the full table for two independent pieces.
* `Maths.CountingScale.adjacent_tests` gives the adjacent minor tests in interval coordinates.
* `Maths.CountingScale.corrected_table` computes the scaled table and its histogram after
  the two corner corrections.
-/

@[expose] public section

namespace Maths.CountingScale

open Finset

/-- The lower endpoint of a blocked, free or supplied interval. -/
def lower : Fin 3 → Bool := ![false, false, true]

/-- The upper endpoint of a blocked, free or supplied interval. -/
def upper : Fin 3 → Bool := ![false, true, true]

/-- The endpoints of every consistent Boolean interval specify a unique category.
The indices zero, one and two stand for blocked, free and supplied. -/
theorem interval_category (l u : Bool) :
    l ≤ u ↔ ∃! a : Fin 3, l = lower a ∧ u = upper a := by
  cases l <;> cases u
  · refine ⟨fun _ => ⟨0, by decide, ?_⟩, fun _ => by decide⟩
    intro a ha
    fin_cases a <;> first | rfl | exact ((by decide : ¬ _) ha).elim
  · refine ⟨fun _ => ⟨1, by decide, ?_⟩, fun _ => by decide⟩
    intro a ha
    fin_cases a <;> first | rfl | exact ((by decide : ¬ _) ha).elim
  · refine ⟨fun h => ((by decide : ¬ true ≤ false) h).elim, ?_⟩
    rintro ⟨a, ha, _⟩
    fin_cases a <;> exact ((by decide : ¬ _) ha).elim
  · refine ⟨fun _ => ⟨2, by decide, ?_⟩, fun _ => by decide⟩
    intro a ha
    fin_cases a <;> first | rfl | exact ((by decide : ¬ _) ha).elim

/-- Count the assignments in a piece with the specified two terminal readings. -/
def pieceCount {X : Type*} (s : Finset X) (bits : X → Bool × Bool) (x y : Bool) : ℕ :=
  (s.filter fun z => bits z = (x, y)).card

/-- Count pairs of assignments with prescribed categories for the crossed intervals
`[V,X]` and `[Y,U]`, where the piece readings are `(X,Y)` and `(U,V)`. -/
def intervalCount {X Y : Type*} (s : Finset X) (t : Finset Y)
    (left : X → Bool × Bool) (right : Y → Bool × Bool) (a b : Fin 3) : ℕ :=
  ((s ×ˢ t).filter fun z =>
    left z.1 = (upper a, lower b) ∧ right z.2 = (upper b, lower a)).card

/-- For fixed interval categories, the terminal readings of the independent pieces
are fixed and the number of compatible pairs is the product of their counts. -/
theorem intervalCount_eq {X Y : Type*} (s : Finset X) (t : Finset Y)
    (left : X → Bool × Bool) (right : Y → Bool × Bool) (a b : Fin 3) :
    intervalCount s t left right a b =
      pieceCount s left (upper a) (lower b) * pieceCount t right (upper b) (lower a) := by
  rw [intervalCount, pieceCount, pieceCount, ← card_product]
  congr 1
  ext z
  simp only [mem_filter, mem_product]
  exact ⟨fun ⟨⟨hz, hw⟩, hl, hr⟩ => ⟨⟨hz, hl⟩, hw, hr⟩,
    fun ⟨⟨hz, hl⟩, hw, hr⟩ => ⟨⟨hz, hw⟩, hl, hr⟩⟩

/-- Convert a table indexed by blocked, free and supplied into a histogram indexed
by off, deficient and supplied. Only free intervals admit both off and deficient. -/
def histogram (K : Fin 3 → Fin 3 → ℕ) (a b : Fin 3) : ℕ :=
  K a b + (if a = 0 then K 1 b else 0) + (if b = 0 then
    K a 1 + (if a = 0 then K 1 1 else 0) else 0)

/-- The four adjacent minor inequalities of the histogram in interval coordinates. -/
theorem adjacent_tests (r f i g m k j h s : ℕ) :
    let K : Fin 3 → Fin 3 → ℕ := ![![r, f, i], ![g, m, k], ![j, h, s]]
    let H := histogram K
    (H 0 1 * H 1 0 ≤ H 0 0 * H 1 1 ∧ H 0 2 * H 1 1 ≤ H 0 1 * H 1 2 ∧
      H 1 1 * H 2 0 ≤ H 1 0 * H 2 1 ∧ H 1 2 * H 2 1 ≤ H 1 1 * H 2 2) ↔
      f * g ≤ r * m ∧ m * i ≤ f * k ∧ m * j ≤ g * h ∧ h * k ≤ s * m := by
  simp [histogram, Nat.mul_add, Nat.mul_comm]

/-- If the terminal pairs have count tables with rows `(f,i),(m,k)` and `(g,j),(m,h)`,
the crossed Boolean intervals have the indicated blocked, free and supplied counts. -/
theorem interval_table {X Y : Type*} (u : Finset X) (v : Finset Y)
    (left : X → Bool × Bool) (right : Y → Bool × Bool) (f i g j m k h : ℕ)
    (hf : pieceCount u left false false = f) (hi : pieceCount u left false true = i)
    (hm₁ : pieceCount u left true false = m) (hk : pieceCount u left true true = k)
    (hg : pieceCount v right false false = g) (hj : pieceCount v right false true = j)
    (hm₂ : pieceCount v right true false = m) (hh : pieceCount v right true true = h) :
    intervalCount u v left right =
      ![![f * g, f * m, i * m], ![g * m, m * m, m * k], ![m * j, m * h, h * k]] := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [intervalCount_eq, lower, upper, hf, hi, hm₁, hk, hg, hj, hm₂, hh, Nat.mul_comm]

/-- The two nonnegative corner corrections give the target interval table multiplied
by its free/free count. The resulting port status histogram has the same multiplier. -/
theorem corrected_table (r f i g m k j h s : ℕ) (hr : f * g ≤ r * m)
    (hs : h * k ≤ s * m) :
    let K : Fin 3 → Fin 3 → ℕ := ![![r, f, i], ![g, m, k], ![j, h, s]]
    let B : Fin 3 → Fin 3 → ℕ :=
      ![![f * g, f * m, i * m], ![g * m, m * m, m * k], ![m * j, m * h, h * k]]
    let C : Fin 3 → Fin 3 → ℕ := fun a b =>
      B a b + (if a = 0 ∧ b = 0 then r * m - f * g else 0) +
        (if a = 2 ∧ b = 2 then s * m - h * k else 0)
    C = (fun a b => m * K a b) ∧ histogram C = fun a b => m * histogram K a b := by
  intro K B C
  have hC : C = fun a b => m * K a b := by
    funext a b
    fin_cases a <;> fin_cases b <;>
      simp [K, B, C, Nat.mul_comm m r, Nat.mul_comm m s] <;> first | ac_rfl | omega
  refine ⟨hC, ?_⟩
  rw [hC]
  funext a b
  fin_cases a <;> fin_cases b <;> simp [histogram, Nat.mul_add]

end Maths.CountingScale
