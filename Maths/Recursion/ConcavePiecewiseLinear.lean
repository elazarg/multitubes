/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.Subhomogeneous
public import Mathlib.Data.Finset.Lattice.Prod
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Lattice

/-!
# Concave piecewise-linear maps of `[0, ∞]`

A *concave piecewise-linear map* is the pointwise minimum `y ↦ min_i (a_i * y + b_i)` of a
nonempty finite family of lines with nonnegative slopes `a_i` and nonnegative shifts `b_i`, read
on `[0, ∞]`.  A line is stored as its slope-shift pair `(a, b)` of nonnegative reals, a *piece*,
and a map as a `Finset` of pieces.  With the conventions of `ℝ≥0∞`, `0 * ∞ = 0`, so the value at
`∞` is the least shift of a piece of slope `0`, or `∞` when every slope is positive
(`Maths.ConcavePiecewiseLinear.ofPieces_top`).  Storage with spill and leak,
`y ↦ min (y + inflow) (γ * y + c) capacity`, is of this form.

**Closure.**  Composition is realized by the composite pieces
`(a, b) ∘ (c, d) = (a * c, a * d + b)`: a nondecreasing map commutes with a finite minimum, so
`E (min_j G_j y) = min_{i,j} E_i (G_j y)` (`Maths.ConcavePiecewiseLinear.ofPieces_compPieces`).
The composite family of an outer family `t` and an inner family `s` has at most `|t| * |s|`
pieces (`Maths.ConcavePiecewiseLinear.card_compPieces_le`), but fewer suffice: **pieces add**, and
at most `|t| + |s| - 1` composite pieces represent the composite
(`Maths.ConcavePiecewiseLinear.exists_ofPieces_eq_comp_card_le`).  The *active piece* at a point,
the piece of least slope attaining the minimum there (`Maths.ConcavePiecewiseLinear.activePiece`),
moves towards smaller slopes as the point increases
(`Maths.ConcavePiecewiseLinear.monotone_pieceKey_activePiece`).  So, along increasing inputs, the
active piece of the inner map and the active piece of the outer map at the inner value form a
chain in the product of two chains with `|s|` and `|t|` elements, which has at most
`|t| + |s| - 1` elements (`Maths.ConcavePiecewiseLinear.card_le_card_add_card_sub_one`).  Minima
are realized by unions.

**The hypotheses of the threshold theory.**  A concave piecewise-linear map is nondecreasing,
continuous on `[0, ∞]`, finite on finite inputs, and subhomogeneous
(`Maths.ConcavePiecewiseLinear.isSubhomogeneous_ofPieces`).  On finite values it agrees with the
real map `x ↦ min_i (a_i * x + b_i)`, a concave nondecreasing self-map of `[0, ∞)`
(`Maths.ConcavePiecewiseLinear.isConcaveMonotoneSelfMap_realOfPieces`).

**The upper adjoint.**  For a level `z` below the value at `∞`, the set `{y | E y ≤ z}` is the
union over the pieces of `{y | a * y + b ≤ z}`, which is empty for a piece of slope `0`, since its
shift is at least `E ∞ > z`, and is `[0, (z - b) / a]` or empty for a piece of positive slope.  So
the upper adjoint `z ↦ sSup {y | E y ≤ z}` is the largest value `(z - b) / a` over the pieces of
positive slope (`Maths.ConcavePiecewiseLinear.upperAdjoint_ofPieces`), and it is `∞` from
`E ∞` on.  With a bottom element adjoined for the levels below `E 0`, which no input reaches, this
is the upper adjoint of a Galois connection
(`Maths.ConcavePiecewiseLinear.upperAdjoint_withBotMap_ofPieces`).

**Joins.**  On the chain `[0, ∞]`, every nondecreasing map preserves binary joins, and so does a
join `max (f a) (g b)` of nondecreasing maps of two inputs
(`Maths.ConcavePiecewiseLinear.max_map_max_map_max`).  The minimum of two inputs does not, and is
no join of maps of one input each (`Maths.ConcavePiecewiseLinear.not_exists_min_eq_max`).

## Main definitions

* `Maths.ConcavePiecewiseLinear.line`: the line `y ↦ a * y + b` of a piece `(a, b)`.
* `Maths.ConcavePiecewiseLinear.ofPieces`: the minimum of the lines of a nonempty finite family
  of pieces.
* `Maths.ConcavePiecewiseLinear.compPieces`: the family of composite pieces.
* `Maths.ConcavePiecewiseLinear.IsConcavePiecewiseLinear`: a map of `[0, ∞]` that is the minimum
  of the lines of a nonempty finite family of pieces.
* `Maths.ConcavePiecewiseLinear.realOfPieces`: the real map of a family of pieces.
* `Maths.ConcavePiecewiseLinear.pieceKey`: the order of pieces by decreasing slope, then increasing
  shift.
* `Maths.ConcavePiecewiseLinear.activePiece`: the piece of least slope attaining the minimum at a
  point.

## Main results

* `Maths.ConcavePiecewiseLinear.ofPieces_compPieces`,
  `Maths.ConcavePiecewiseLinear.card_compPieces_le`,
  `Maths.ConcavePiecewiseLinear.IsConcavePiecewiseLinear.comp`,
  `Maths.ConcavePiecewiseLinear.IsConcavePiecewiseLinear.min`: **closure** under composition and
  binary minima.
* `Maths.ConcavePiecewiseLinear.monotone_pieceKey_activePiece`: the active piece moves towards
  smaller slopes.
* `Maths.ConcavePiecewiseLinear.card_le_card_add_card_sub_one`: a chain in the product of two
  chains with `k` and `l` elements has at most `k + l - 1` elements.
* `Maths.ConcavePiecewiseLinear.exists_ofPieces_eq_comp_card_le`: **pieces add**, the composite
  is represented by at most `|t| + |s| - 1` composite pieces.
* `Maths.ConcavePiecewiseLinear.ofPieces_top`: the value at `∞`.
* `Maths.ConcavePiecewiseLinear.monotone_ofPieces`,
  `Maths.ConcavePiecewiseLinear.continuous_ofPieces`,
  `Maths.ConcavePiecewiseLinear.ofPieces_ne_top`, and
  `Maths.ConcavePiecewiseLinear.isSubhomogeneous_ofPieces`: the hypotheses of the threshold
  theory.
* `Maths.ConcavePiecewiseLinear.ofPieces_ofReal` and
  `Maths.ConcavePiecewiseLinear.isConcaveMonotoneSelfMap_realOfPieces`: concavity on finite
  values.
* `Maths.ConcavePiecewiseLinear.upperAdjoint_ofPieces` and
  `Maths.ConcavePiecewiseLinear.upperAdjoint_ofPieces_of_le`: **the upper adjoint**.
* `Maths.ConcavePiecewiseLinear.galoisConnection_withBotMap_ofPieces`,
  `Maths.ConcavePiecewiseLinear.upperAdjoint_withBotMap_ofPieces`, and
  `Maths.ConcavePiecewiseLinear.upperAdjoint_withBotMap_ofPieces_of_lt`: the upper adjoint with a
  bottom element adjoined.
* `Maths.ConcavePiecewiseLinear.ofPieces_max`,
  `Maths.ConcavePiecewiseLinear.max_map_max_map_max`,
  `Maths.ConcavePiecewiseLinear.min_max_ne_max_min`, and
  `Maths.ConcavePiecewiseLinear.not_exists_min_eq_max`: **separation by joins**.

## Tags

concave piecewise-linear map, minimum of lines, storage with spill, subhomogeneous map, residual,
upper adjoint, Galois connection, join preservation
-/

@[expose] public section

noncomputable section

namespace Maths.ConcavePiecewiseLinear

open Set Subhomogeneous
open scoped ENNReal NNReal

/-! ### Pieces and their minima -/

/-- The line `y ↦ a * y + b` of a piece `(a, b)`, read on `[0, ∞]`. -/
def line (p : ℝ≥0 × ℝ≥0) (y : ℝ≥0∞) : ℝ≥0∞ :=
  p.1 * y + p.2

/-- The concave piecewise-linear map of a nonempty finite family of pieces: the pointwise minimum
of their lines. -/
def ofPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) (y : ℝ≥0∞) : ℝ≥0∞ :=
  s.inf' hs fun p => line p y

/-- The family of composite pieces: `(a, b) ∘ (c, d) = (a * c, a * d + b)` for `(a, b)` in the
outer family `t` and `(c, d)` in the inner family `s`. -/
def compPieces (t s : Finset (ℝ≥0 × ℝ≥0)) : Finset (ℝ≥0 × ℝ≥0) :=
  (t ×ˢ s).image fun q => (q.1.1 * q.2.1, q.1.1 * q.2.2 + q.1.2)

/-- A map of `[0, ∞]` is concave piecewise-linear when it is the minimum of the lines of a
nonempty finite family of pieces, lines with nonnegative slopes and shifts. -/
def IsConcavePiecewiseLinear (h : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∃ (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty), h = ofPieces s hs

/-- Composition of lines is the line of the composite piece. -/
theorem line_line (q p : ℝ≥0 × ℝ≥0) (y : ℝ≥0∞) :
    line q (line p y) = line (q.1 * p.1, q.1 * p.2 + q.2) y := by
  simp only [line, ENNReal.coe_mul, ENNReal.coe_add]
  ring

/-- A line is nondecreasing. -/
theorem monotone_line (p : ℝ≥0 × ℝ≥0) : Monotone (line p) := fun _ _ hxy => by
  simp only [line]
  gcongr

/-- A line is continuous on `[0, ∞]`. -/
theorem continuous_line (p : ℝ≥0 × ℝ≥0) : Continuous (line p) :=
  (ENNReal.continuous_const_mul ENNReal.coe_ne_top).add continuous_const

/-- The value of a line at `∞`: its shift when its slope is `0`, and `∞` otherwise. -/
theorem line_top (p : ℝ≥0 × ℝ≥0) : line p ⊤ = if p.1 = 0 then (p.2 : ℝ≥0∞) else ⊤ := by
  split_ifs with h
  · simp [line, h]
  · simp [line, ENNReal.mul_top (ENNReal.coe_ne_zero.2 h)]

variable {s t : Finset (ℝ≥0 × ℝ≥0)}

/-- The map lies below the line of each of its pieces. -/
theorem ofPieces_le_line (hs : s.Nonempty) {p : ℝ≥0 × ℝ≥0} (hp : p ∈ s) (y : ℝ≥0∞) :
    ofPieces s hs y ≤ line p y :=
  Finset.inf'_le _ hp

/-- The minimum is attained by a piece. -/
theorem exists_ofPieces_eq (hs : s.Nonempty) (y : ℝ≥0∞) :
    ∃ p ∈ s, ofPieces s hs y = line p y :=
  Finset.exists_mem_eq_inf' hs _

/-- The map lies below a level exactly when the line of some piece does. -/
theorem ofPieces_le_iff (hs : s.Nonempty) {y z : ℝ≥0∞} :
    ofPieces s hs y ≤ z ↔ ∃ p ∈ s, line p y ≤ z :=
  Finset.inf'_le_iff hs

/-- The map lies above a level exactly when the line of every piece does. -/
theorem le_ofPieces_iff (hs : s.Nonempty) {y z : ℝ≥0∞} :
    z ≤ ofPieces s hs y ↔ ∀ p ∈ s, z ≤ line p y :=
  Finset.le_inf'_iff hs _

/-- A single piece gives its line. -/
@[simp] theorem ofPieces_singleton (p : ℝ≥0 × ℝ≥0) (y : ℝ≥0∞) :
    ofPieces {p} (Finset.singleton_nonempty p) y = line p y := rfl

/-- The union of two families gives the pointwise minimum. -/
theorem ofPieces_union (hs : s.Nonempty) (ht : t.Nonempty) (y : ℝ≥0∞) :
    ofPieces (s ∪ t) (hs.mono Finset.subset_union_left) y =
      min (ofPieces s hs y) (ofPieces t ht y) :=
  Finset.inf'_union hs ht _

/-- The value at `0` is the least shift. -/
theorem ofPieces_zero (hs : s.Nonempty) :
    ofPieces s hs 0 = s.inf' hs fun p => (p.2 : ℝ≥0∞) := by
  simp [ofPieces, line]

/-- **The value at `∞`.**  It is the least shift of a piece of slope `0`, and `∞` when every slope
is positive. -/
theorem ofPieces_top (hs : s.Nonempty) :
    ofPieces s hs ⊤ = (s.filter fun p => p.1 = 0).inf fun p => (p.2 : ℝ≥0∞) := by
  refine le_antisymm (Finset.le_inf fun p hp => ?_) (Finset.le_inf' hs _ fun p hp => ?_)
  · rw [Finset.mem_filter] at hp
    refine (ofPieces_le_line hs hp.1 ⊤).trans ?_
    rw [line_top, ite_eq_left hp.2]
  · rw [line_top]
    split_ifs with h
    · exact Finset.inf_le (f := fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞)) (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact le_top

/-! ### The hypotheses of the threshold theory -/

/-- A concave piecewise-linear map is nondecreasing. -/
theorem monotone_ofPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) :
    Monotone (ofPieces s hs) := fun _ _ hxy =>
  Finset.le_inf' hs _ fun p hp => (ofPieces_le_line hs hp _).trans (monotone_line p hxy)

/-- A concave piecewise-linear map is continuous on `[0, ∞]`. -/
theorem continuous_ofPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) :
    Continuous (ofPieces s hs) :=
  Continuous.finset_inf'_apply hs fun p _ => continuous_line p

/-- A concave piecewise-linear map is finite on finite inputs. -/
theorem ofPieces_ne_top (hs : s.Nonempty) {y : ℝ≥0∞} (hy : y ≠ ⊤) : ofPieces s hs y ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hs
  refine ne_top_of_le_ne_top ?_ (ofPieces_le_line ⟨p, hp⟩ hp y)
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hy, ENNReal.coe_ne_top⟩

/-- A line is subhomogeneous: `a * (c * y) + b ≤ c * (a * y + b)` for `c ≥ 1`. -/
theorem line_mul_le (p : ℝ≥0 × ℝ≥0) {c : ℝ≥0∞} (hc : 1 ≤ c) (y : ℝ≥0∞) :
    line p (c * y) ≤ c * line p y := by
  simp only [line]
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (p.1 : ℝ≥0∞) c]
  gcongr
  exact le_mul_of_one_le_left zero_le hc

/-- **Subhomogeneity.**  A concave piecewise-linear map is subhomogeneous. -/
theorem isSubhomogeneous_ofPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) :
    IsSubhomogeneous (ofPieces s hs) := by
  intro c hc _ y
  obtain ⟨p, hp, hpy⟩ := exists_ofPieces_eq hs y
  rw [hpy]
  exact (ofPieces_le_line hs hp _).trans (line_mul_le p hc y)

/-! ### Concavity on finite values -/

/-- The real map `x ↦ min_i (a_i * x + b_i)` of a nonempty finite family of pieces. -/
def realOfPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) (x : ℝ) : ℝ :=
  s.inf' hs fun p => (p.1 : ℝ) * x + p.2

/-- On finite values a concave piecewise-linear map is its real map. -/
theorem ofPieces_ofReal (hs : s.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    ofPieces s hs (ENNReal.ofReal x) = ENNReal.ofReal (realOfPieces s hs x) := by
  simp only [ofPieces, realOfPieces]
  rw [Finset.apply_inf'_eq_inf'_comp hs ENNReal.ofReal fun a b => ENNReal.ofReal_min a b]
  refine Finset.inf'_congr hs rfl fun p _ => ?_
  simp only [Function.comp_apply, line]
  rw [ENNReal.ofReal_add (mul_nonneg p.1.coe_nonneg hx) p.2.coe_nonneg,
    ENNReal.ofReal_mul p.1.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Concavity.**  The real map of a family of pieces is a concave, nondecreasing self-map of
`[0, ∞)`. -/
theorem isConcaveMonotoneSelfMap_realOfPieces (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) :
    ConcaveCrossing.IsConcaveMonotoneSelfMap (realOfPieces s hs) := by
  refine ⟨⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩, fun x _ y _ hxy => ?_,
    fun x hx => ?_⟩
  · obtain ⟨p, hp, hpz⟩ := Finset.exists_mem_eq_inf' hs
      fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) * (a • x + b • y) + p.2
    simp only [realOfPieces, smul_eq_mul] at hpz ⊢
    rw [hpz]
    have hx := Finset.inf'_le (fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) * x + p.2) hp
    have hy := Finset.inf'_le (fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) * y + p.2) hp
    calc a * s.inf' hs (fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) * x + p.2) +
          b * s.inf' hs (fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) * y + p.2)
        ≤ a * ((p.1 : ℝ) * x + p.2) + b * ((p.1 : ℝ) * y + p.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (p.1 : ℝ) * (a * x + b * y) + p.2 := by linear_combination (p.2 : ℝ) * hab
  · refine Finset.le_inf' hs _ fun p hp => (Finset.inf'_le _ hp).trans ?_
    have := p.1.coe_nonneg
    gcongr
  · refine Finset.le_inf' hs _ fun p _ => ?_
    have := p.1.coe_nonneg
    have := p.2.coe_nonneg
    have : (0 : ℝ) ≤ x := hx
    positivity

/-! ### Closure under composition -/

/-- The composite family of two nonempty families is nonempty. -/
theorem nonempty_compPieces (ht : t.Nonempty) (hs : s.Nonempty) : (compPieces t s).Nonempty :=
  (ht.product hs).image _

/-- The composite family has at most `|t| * |s|` pieces. -/
theorem card_compPieces_le (t s : Finset (ℝ≥0 × ℝ≥0)) :
    (compPieces t s).card ≤ t.card * s.card :=
  Finset.card_image_le.trans (Finset.card_product t s).le

/-- **Composition.**  The map of the composite family is the composite of the maps. -/
theorem ofPieces_compPieces (ht : t.Nonempty) (hs : s.Nonempty) (y : ℝ≥0∞) :
    ofPieces (compPieces t s) (nonempty_compPieces ht hs) y = ofPieces t ht (ofPieces s hs y) := by
  simp only [ofPieces, compPieces]
  rw [Finset.inf'_image, Finset.inf'_product_left]
  refine Finset.inf'_congr ht rfl fun q _ => ?_
  rw [Finset.apply_inf'_eq_inf'_comp hs (line q) fun _ _ => (monotone_line q).map_min]
  refine Finset.inf'_congr hs rfl fun p _ => ?_
  simp only [Function.comp_apply, line_line]

namespace IsConcavePiecewiseLinear

variable {f h : ℝ≥0∞ → ℝ≥0∞}

/-- A concave piecewise-linear map is nondecreasing. -/
theorem monotone (hh : IsConcavePiecewiseLinear h) : Monotone h := by
  obtain ⟨s, hs, rfl⟩ := hh
  exact monotone_ofPieces s hs

/-- A concave piecewise-linear map is continuous on `[0, ∞]`. -/
theorem continuous (hh : IsConcavePiecewiseLinear h) : Continuous h := by
  obtain ⟨s, hs, rfl⟩ := hh
  exact continuous_ofPieces s hs

/-- A concave piecewise-linear map is subhomogeneous. -/
theorem isSubhomogeneous (hh : IsConcavePiecewiseLinear h) : IsSubhomogeneous h := by
  obtain ⟨s, hs, rfl⟩ := hh
  exact isSubhomogeneous_ofPieces s hs

/-- The composite of two concave piecewise-linear maps is concave piecewise-linear. -/
theorem comp (hh : IsConcavePiecewiseLinear h) (hf : IsConcavePiecewiseLinear f) :
    IsConcavePiecewiseLinear (h ∘ f) := by
  obtain ⟨t, ht, rfl⟩ := hh
  obtain ⟨s, hs, rfl⟩ := hf
  exact ⟨compPieces t s, nonempty_compPieces ht hs,
    funext fun y => (ofPieces_compPieces ht hs y).symm⟩

/-- The pointwise minimum of two concave piecewise-linear maps is concave piecewise-linear. -/
theorem min (hh : IsConcavePiecewiseLinear h) (hf : IsConcavePiecewiseLinear f) :
    IsConcavePiecewiseLinear fun y => min (h y) (f y) := by
  obtain ⟨s, hs, rfl⟩ := hh
  obtain ⟨t, ht, rfl⟩ := hf
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, funext fun y => (ofPieces_union hs ht y).symm⟩

/-- The line of a piece is concave piecewise-linear. -/
theorem line (p : ℝ≥0 × ℝ≥0) : IsConcavePiecewiseLinear (ConcavePiecewiseLinear.line p) :=
  ⟨{p}, Finset.singleton_nonempty p, rfl⟩

/-- A finite constant is concave piecewise-linear. -/
theorem const (b : ℝ≥0) : IsConcavePiecewiseLinear fun _ => (b : ℝ≥0∞) :=
  ⟨{(0, b)}, Finset.singleton_nonempty _, funext fun y => by simp [ConcavePiecewiseLinear.line]⟩

/-- The identity is concave piecewise-linear. -/
theorem id : IsConcavePiecewiseLinear _root_.id :=
  ⟨{(1, 0)}, Finset.singleton_nonempty _, funext fun y => by simp [ConcavePiecewiseLinear.line]⟩

end IsConcavePiecewiseLinear

/-! ### Pieces add -/

/-- The key ordering pieces by decreasing slope, and pieces of equal slope by increasing
shift. -/
def pieceKey (p : ℝ≥0 × ℝ≥0) : ℝ≥0ᵒᵈ ×ₗ ℝ≥0 :=
  toLex (OrderDual.toDual p.1, p.2)

/-- Distinct pieces have distinct keys. -/
theorem pieceKey_injective : Function.Injective pieceKey := fun p q h => by
  simp only [pieceKey, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at h
  exact Prod.ext h.1 h.2

/-- A piece has a smaller key than another when its slope is larger, or when the slopes agree and
its shift is smaller. -/
theorem pieceKey_lt_pieceKey {p q : ℝ≥0 × ℝ≥0} :
    pieceKey p < pieceKey q ↔ q.1 < p.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  rw [pieceKey, pieceKey, Prod.Lex.toLex_lt_toLex]
  simp only [OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]

/-- Some piece attains the minimum at every point. -/
theorem nonempty_filter_line_eq (hs : s.Nonempty) (u : ℝ≥0∞) :
    (s.filter fun p => line p u = ofPieces s hs u).Nonempty := by
  obtain ⟨p, hp, hpu⟩ := exists_ofPieces_eq hs u
  exact ⟨p, Finset.mem_filter.2 ⟨hp, hpu.symm⟩⟩

/-- The active piece at a point: among the pieces attaining the minimum there, the one of least
slope, and of least shift among those. -/
def activePiece (s : Finset (ℝ≥0 × ℝ≥0)) (hs : s.Nonempty) (u : ℝ≥0∞) : ℝ≥0 × ℝ≥0 :=
  Classical.choose (Finset.exists_max_image _ pieceKey (nonempty_filter_line_eq hs u))

/-- The defining property of the active piece. -/
theorem activePiece_spec (hs : s.Nonempty) (u : ℝ≥0∞) :
    activePiece s hs u ∈ s.filter (fun p => line p u = ofPieces s hs u) ∧
      ∀ p ∈ s.filter (fun p => line p u = ofPieces s hs u),
        pieceKey p ≤ pieceKey (activePiece s hs u) :=
  Classical.choose_spec (Finset.exists_max_image _ pieceKey (nonempty_filter_line_eq hs u))

/-- The active piece is a piece. -/
theorem activePiece_mem (hs : s.Nonempty) (u : ℝ≥0∞) : activePiece s hs u ∈ s :=
  (Finset.mem_filter.1 (activePiece_spec hs u).1).1

/-- The active piece attains the minimum. -/
theorem line_activePiece (hs : s.Nonempty) (u : ℝ≥0∞) :
    line (activePiece s hs u) u = ofPieces s hs u :=
  (Finset.mem_filter.1 (activePiece_spec hs u).1).2

/-- Every piece attaining the minimum has a key at most that of the active piece. -/
theorem pieceKey_le_activePiece (hs : s.Nonempty) {u : ℝ≥0∞} {p : ℝ≥0 × ℝ≥0} (hp : p ∈ s)
    (hpu : line p u = ofPieces s hs u) : pieceKey p ≤ pieceKey (activePiece s hs u) :=
  (activePiece_spec hs u).2 p (Finset.mem_filter.2 ⟨hp, hpu⟩)

/-- **The active piece moves towards smaller slopes.**  Along increasing inputs the key of the
active piece does not decrease. -/
theorem monotone_pieceKey_activePiece (hs : s.Nonempty) :
    Monotone fun u => pieceKey (activePiece s hs u) := by
  intro u u' huu'
  dsimp only
  rcases huu'.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hu : u ≠ ⊤ := hlt.ne_top
  have hi := activePiece_mem hs u
  have hi' := activePiece_mem hs u'
  have hiu := line_activePiece hs u
  have hiu' := line_activePiece hs u'
  have hmax' : ∀ p ∈ s, line p u' = ofPieces s hs u' →
      pieceKey p ≤ pieceKey (activePiece s hs u') :=
    fun p hp hpu => pieceKey_le_activePiece hs hp hpu
  generalize activePiece s hs u = i at hi hiu ⊢
  generalize activePiece s hs u' = i' at hi' hiu' hmax' ⊢
  by_contra hcon
  rcases pieceKey_lt_pieceKey.1 (not_le.1 hcon) with hslope | ⟨hslope, hshift⟩
  · refine hcon (hmax' i hi (le_antisymm ?_ (ofPieces_le_line hs hi u')))
    obtain ⟨d, hd⟩ : ∃ d, u' = u + d := ⟨u' - u, (add_tsub_cancel_of_le huu').symm⟩
    rw [hd] at hiu' ⊢
    rw [← hiu']
    calc line i (u + d) = line i u + i.1 * d := by
          simp only [line]
          ring
      _ ≤ line i' u + i'.1 * d := by
          refine add_le_add (hiu ▸ ofPieces_le_line hs hi' u) ?_
          gcongr
      _ = line i' (u + d) := by
          simp only [line]
          ring
  · refine lt_irrefl (ofPieces s hs u) ?_
    calc ofPieces s hs u ≤ line i' u := ofPieces_le_line hs hi' u
      _ = i.1 * u + i'.2 := by rw [line, hslope]
      _ < i.1 * u + i.2 := ENNReal.add_lt_add_left
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (ENNReal.coe_lt_coe.2 hshift)
      _ = ofPieces s hs u := hiu

/-- The number of elements of a finite set whose key lies below the key of `x` is monotone in that
key, and strictly increasing towards the key of an element of the set. -/
private theorem card_filter_key_le {ι γ : Type*} [LinearOrder γ] (k : ι → γ) (D : Finset ι)
    {x x' : ι} (hx' : x' ∈ D) :
    (k x ≤ k x' → (D.filter fun a => k a ≤ k x).card ≤ (D.filter fun a => k a ≤ k x').card) ∧
      (k x < k x' → (D.filter fun a => k a ≤ k x).card <
        (D.filter fun a => k a ≤ k x').card) := by
  refine ⟨fun hle => Finset.card_le_card fun a ha => ?_, fun hlt => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨x', ?_, fun hmem => ?_⟩)⟩
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans hle⟩
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans hlt.le⟩
  · exact Finset.mem_filter.2 ⟨hx', le_rfl⟩
  · exact (Finset.mem_filter.1 hmem).2.not_gt hlt

/-- **Chains in a product of two chains.**  A set of pairs from `A ×ˢ B` that is totally ordered
by the componentwise order of injective keys into linear orders has at most `|A| + |B| - 1`
elements: the sum of the ranks of the two components strictly increases along the chain. -/
theorem card_le_card_add_card_sub_one {P Q α β : Type*} [LinearOrder α] [LinearOrder β]
    {kP : P → α} {kQ : Q → β} (hkP : Function.Injective kP) (hkQ : Function.Injective kQ)
    {A : Finset P} {B : Finset Q} {C : Finset (P × Q)} (hC : C ⊆ A ×ˢ B)
    (hchain : ∀ c ∈ C, ∀ c' ∈ C, (kP c.1 ≤ kP c'.1 ∧ kQ c.2 ≤ kQ c'.2) ∨
      (kP c'.1 ≤ kP c.1 ∧ kQ c'.2 ≤ kQ c.2)) :
    C.card ≤ A.card + B.card - 1 := by
  let rank : P × Q → ℕ := fun c =>
    (A.filter fun a => kP a ≤ kP c.1).card + (B.filter fun b => kQ b ≤ kQ c.2).card
  have hstep : ∀ c ∈ C, ∀ c' ∈ C, kP c.1 ≤ kP c'.1 → kQ c.2 ≤ kQ c'.2 → rank c = rank c' →
      c = c' := by
    intro c _ c' hc' h1 h2 heq
    obtain ⟨hA', hB'⟩ := Finset.mem_product.1 (hC hc')
    have hP := card_filter_key_le kP A (x := c.1) hA'
    have hQ := card_filter_key_le kQ B (x := c.2) hB'
    have e1 : kP c.1 = kP c'.1 := by
      by_contra hne
      have := hP.2 (lt_of_le_of_ne h1 hne)
      have := hQ.1 h2
      simp only [rank] at heq
      omega
    have e2 : kQ c.2 = kQ c'.2 := by
      by_contra hne
      have := hQ.2 (lt_of_le_of_ne h2 hne)
      have := hP.1 h1
      simp only [rank] at heq
      omega
    exact Prod.ext (hkP e1) (hkQ e2)
  have hinj : Set.InjOn rank C := by
    intro c hc c' hc' heq
    rcases hchain c hc c' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hstep c hc c' hc' h1 h2 heq
    · exact (hstep c' hc' c hc h1 h2 heq.symm).symm
  have hmaps : Set.MapsTo rank C (Finset.Icc 2 (A.card + B.card)) := by
    intro c hc
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 (hC hc)
    have h1 : 0 < (A.filter fun a => kP a ≤ kP c.1).card :=
      Finset.card_pos.2 ⟨c.1, Finset.mem_filter.2 ⟨hA, le_rfl⟩⟩
    have h2 : 0 < (B.filter fun b => kQ b ≤ kQ c.2).card :=
      Finset.card_pos.2 ⟨c.2, Finset.mem_filter.2 ⟨hB, le_rfl⟩⟩
    have h3 := Finset.card_filter_le A fun a => kP a ≤ kP c.1
    have h4 := Finset.card_filter_le B fun b => kQ b ≤ kQ c.2
    rw [Finset.mem_coe, Finset.mem_Icc]
    constructor <;> simp only [rank] <;> omega
  have hcard := Finset.card_le_card_of_injOn rank hmaps hinj
  rw [Nat.card_Icc] at hcard
  omega

/-- **Pieces add.**  The composite of the concave piecewise-linear maps of `t` and `s` is the map
of a family of at most `|t| + |s| - 1` composite pieces.  Along increasing inputs the active piece
of the inner map, and the active piece of the outer map at the inner value, move towards smaller
slopes, so the active pairs form a chain in the product of two chains with `|t|` and `|s|`
elements. -/
theorem exists_ofPieces_eq_comp_card_le (ht : t.Nonempty) (hs : s.Nonempty) :
    ∃ (r : Finset (ℝ≥0 × ℝ≥0)) (hr : r.Nonempty), r ⊆ compPieces t s ∧
      r.card ≤ t.card + s.card - 1 ∧ ∀ y, ofPieces r hr y = ofPieces t ht (ofPieces s hs y) := by
  classical
  let pair : ℝ≥0∞ → (ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0) := fun y =>
    (activePiece t ht (ofPieces s hs y), activePiece s hs y)
  let C := (t ×ˢ s).filter fun c => ∃ y, pair y = c
  let comp : (ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0) → ℝ≥0 × ℝ≥0 := fun q =>
    (q.1.1 * q.2.1, q.1.1 * q.2.2 + q.1.2)
  have hpairC : ∀ y, pair y ∈ C := fun y => Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨activePiece_mem ht _, activePiece_mem hs y⟩, y, rfl⟩
  have hC : C.Nonempty := ⟨pair 0, hpairC 0⟩
  refine ⟨C.image comp, hC.image _, Finset.image_subset_image (Finset.filter_subset _ _), ?_,
    fun y => le_antisymm ?_ ?_⟩
  · refine Finset.card_image_le.trans (card_le_card_add_card_sub_one pieceKey_injective
      pieceKey_injective (Finset.filter_subset _ _) fun c hc c' hc' => ?_)
    obtain ⟨y, rfl⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨y', rfl⟩ := (Finset.mem_filter.1 hc').2
    rcases le_total y y' with h | h
    · exact Or.inl ⟨monotone_pieceKey_activePiece ht (monotone_ofPieces s hs h),
        monotone_pieceKey_activePiece hs h⟩
    · exact Or.inr ⟨monotone_pieceKey_activePiece ht (monotone_ofPieces s hs h),
        monotone_pieceKey_activePiece hs h⟩
  · refine (Finset.inf'_le (fun p => line p y) (Finset.mem_image_of_mem comp (hpairC y))).trans
      (le_of_eq ?_)
    calc line (comp (pair y)) y
        = line (activePiece t ht (ofPieces s hs y)) (line (activePiece s hs y) y) :=
          (line_line (activePiece t ht (ofPieces s hs y)) (activePiece s hs y) y).symm
      _ = ofPieces t ht (ofPieces s hs y) := by rw [line_activePiece, line_activePiece]
  · rw [← ofPieces_compPieces ht hs y]
    exact Finset.inf'_mono _ (Finset.image_subset_image (Finset.filter_subset _ _)) _

/-! ### The upper adjoint -/

/-- **The upper adjoint.**  For a level `z` below the value at `∞`, the upper adjoint
`z ↦ sSup {y | E y ≤ z}` of a concave piecewise-linear map is the largest value `(z - b) / a` over
the pieces `(a, b)` of positive slope.  A piece with `b > z` contributes `0`, so no case
distinction on the shifts is needed. -/
theorem upperAdjoint_ofPieces (hs : s.Nonempty) {z : ℝ≥0∞} (hz : z < ofPieces s hs ⊤) :
    upperAdjoint (ofPieces s hs) z =
      (s.filter fun p => 0 < p.1).sup fun p => (z - p.2) / p.1 := by
  refine le_antisymm (sSup_le fun y hy => ?_) (Finset.sup_le fun p hp => ?_)
  · obtain ⟨p, hp, hpy⟩ := (ofPieces_le_iff hs).1 hy
    have hpos : 0 < p.1 := by
      refine pos_iff_ne_zero.2 fun h0 => hz.not_ge ((ofPieces_le_line hs hp ⊤).trans ?_)
      calc line p ⊤ = line p y := by simp [line, h0]
        _ ≤ z := hpy
    refine le_trans ?_ (Finset.le_sup (f := fun p : ℝ≥0 × ℝ≥0 => (z - p.2) / p.1)
      (Finset.mem_filter.2 ⟨hp, hpos⟩))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hpos.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top hpy
  · rw [Finset.mem_filter] at hp
    rcases le_total (p.2 : ℝ≥0∞) z with hle | hle
    · refine le_sSup ((ofPieces_le_line hs hp.1 _).trans (le_of_eq ?_))
      rw [line, ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hp.2.ne') ENNReal.coe_ne_top,
        tsub_add_cancel_of_le hle]
    · rw [tsub_eq_zero_of_le hle, ENNReal.zero_div]
      exact zero_le

/-- From the value at `∞` on, the upper adjoint is `∞`. -/
theorem upperAdjoint_ofPieces_of_le (hs : s.Nonempty) {z : ℝ≥0∞} (hz : ofPieces s hs ⊤ ≤ z) :
    upperAdjoint (ofPieces s hs) z = ⊤ :=
  top_unique (le_sSup hz)

/-- With a bottom element adjoined, a concave piecewise-linear map has an upper adjoint. -/
theorem galoisConnection_withBotMap_ofPieces (hs : s.Nonempty) :
    GaloisConnection (WithBot.map (ofPieces s hs)) (upperAdjoint (WithBot.map (ofPieces s hs))) :=
  galoisConnection_withBotMap
    (preservesNonemptySSup_of_continuous (monotone_ofPieces s hs) (continuous_ofPieces s hs))

/-- **The upper adjoint with a bottom element adjoined.**  Between the value at `0` and the value
at `∞`, it is the largest value `(z - b) / a` over the pieces `(a, b)` of positive slope. -/
theorem upperAdjoint_withBotMap_ofPieces (hs : s.Nonempty) {z : ℝ≥0∞}
    (h0 : ofPieces s hs 0 ≤ z) (hz : z < ofPieces s hs ⊤) :
    upperAdjoint (WithBot.map (ofPieces s hs)) (z : WithBot ℝ≥0∞) =
      (((s.filter fun p => 0 < p.1).sup fun p => (z - p.2) / p.1 : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  rw [upperAdjoint_withBotMap_coe
    (preservesNonemptySSup_of_continuous (monotone_ofPieces s hs) (continuous_ofPieces s hs)),
    ite_eq_left (by rwa [bot_eq_zero]), upperAdjoint_ofPieces hs hz]

/-- Below the value at `0`, no input qualifies: the upper adjoint with a bottom element adjoined
is the adjoined bottom element. -/
theorem upperAdjoint_withBotMap_ofPieces_of_lt (hs : s.Nonempty) {z : ℝ≥0∞}
    (hz : z < ofPieces s hs 0) :
    upperAdjoint (WithBot.map (ofPieces s hs)) (z : WithBot ℝ≥0∞) = ⊥ := by
  rw [upperAdjoint_withBotMap_coe
    (preservesNonemptySSup_of_continuous (monotone_ofPieces s hs) (continuous_ofPieces s hs)),
    ite_eq_right (by rwa [bot_eq_zero, not_le])]

/-! ### Separation by joins -/

/-- A concave piecewise-linear map preserves binary joins, as every nondecreasing map of a chain
does. -/
theorem ofPieces_max (hs : s.Nonempty) (x y : ℝ≥0∞) :
    ofPieces s hs (max x y) = max (ofPieces s hs x) (ofPieces s hs y) :=
  (monotone_ofPieces s hs).map_max

/-- A join `max (f a) (g b)` of nondecreasing maps of one input each preserves binary joins of the
pairs of inputs. -/
theorem max_map_max_map_max {α β : Type*} [LinearOrder α] [LinearOrder β] {f g : α → β}
    (hf : Monotone f) (hg : Monotone g) (a a' b b' : α) :
    max (f (max a a')) (g (max b b')) = max (max (f a) (g b)) (max (f a') (g b')) := by
  rw [hf.map_max, hg.map_max, max_max_max_comm]

/-- **The minimum of two inputs preserves no joins.**  The inputs `(1, 0)` and `(0, 1)` both have
minimum `0`, while their join `(1, 1)` has minimum `1`. -/
theorem min_max_ne_max_min :
    min (max (1 : ℝ≥0∞) 0) (max 0 1) ≠ max (min 1 0) (min 0 1) := by
  simp

/-- **No join of maps of one input each is the minimum.**  On a nontrivial chain there are no maps
`f` and `g`, monotone or not, with `min a b = max (f a) (g b)` for all `a` and `b`. -/
theorem not_exists_min_eq_max {α : Type*} [LinearOrder α] [Nontrivial α] :
    ¬∃ f g : α → α, ∀ a b, min a b = max (f a) (g b) := by
  rintro ⟨f, g, hfg⟩
  obtain ⟨a, b, hab⟩ := exists_pair_lt α
  have h1 := hfg b a
  have h2 := hfg a b
  have h3 := hfg b b
  rw [min_eq_right hab.le] at h1
  rw [min_eq_left hab.le] at h2
  rw [min_self] at h3
  have hf : f b ≤ a := by
    rw [h1]
    exact le_max_left _ _
  have hg : g b ≤ a := by
    rw [h2]
    exact le_max_right _ _
  refine hab.not_ge ?_
  rw [h3]
  exact max_le hf hg

end Maths.ConcavePiecewiseLinear

end
