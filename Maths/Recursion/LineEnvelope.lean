/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Lattice.Prod
public import Maths.Recursion.TransferSummary

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Envelopes of lines with nonnegative slopes

An *envelope* is the pointwise maximum of a nonempty finite family of lines `x ↦ c * x + d`
with nonnegative slopes `c`. A line is stored as its slope-shift pair `(c, d)`, and a family as
a `Finset` of pairs. Envelopes are the convex, nondecreasing piecewise-affine maps with finitely
many pieces, and they form a family closed under the two operations of a backward pass over
max-affine labels:

* pointwise maximum, realized by the union of the line families
  (`Maths.LineEnvelope.envelope_union`);
* composition, realized by the family of composite lines
  `(c', d') ∘ (c, d) = (c' * c, c' * d + d')` (`Maths.LineEnvelope.envelope_compLines`). It
  has at most `|t| * |s|` lines (`Maths.LineEnvelope.card_compLines_le`). A max-affine label
  with nonnegative slopes is itself an envelope, so this covers precomposition with a label:
  `h ∘ f = max_{i,j} (c_j * a_i * x + c_j * b_i + d_j)`.

The equality `h (max_i f_i x) = max_i h (f_i x)` behind the composition law is the exchange of a
nondecreasing map with a finite maximum, `Finset.apply_sup'_eq_sup'_comp` together with
`Monotone.map_max`. Over a product of two families it says that the largest value `F i (p k)`
of nondecreasing maps at points is attained at the largest point
(`Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`).

The envelope family is not closed under an upper clamp: `x ↦ min 5 x` is nondecreasing but not
convex, so it is no envelope (`Maths.LineEnvelope.not_isEnvelope_min`). Clamped affine maps
still compose to nondecreasing clamped affine maps
(`Maths.TransferSummary.ClampedAffineSummary.apply_comp`); it is convexity, not monotonicity,
that a clamp destroys.

## Main definitions

* `Maths.LineEnvelope.line` - the line of a slope-shift pair.
* `Maths.LineEnvelope.envelope` - the pointwise maximum of a nonempty finite family of lines.
* `Maths.LineEnvelope.compLines` - the family of composite lines.
* `Maths.LineEnvelope.IsEnvelope` - a map that is the envelope of a nonempty finite family of
  lines with nonnegative slopes.

## Main results

* `Maths.LineEnvelope.monotone_envelope`, `Maths.LineEnvelope.convexOn_envelope` - envelopes
  are nondecreasing and convex.
* `Maths.LineEnvelope.envelope_union` - the union of families is the pointwise maximum.
* `Maths.LineEnvelope.envelope_compLines`, `Maths.LineEnvelope.card_compLines_le` - the
  composite family represents composition, with at most the product of the sizes.
* `Maths.LineEnvelope.IsEnvelope.monotone`, `Maths.LineEnvelope.IsEnvelope.convexOn`,
  `Maths.LineEnvelope.IsEnvelope.max`, `Maths.LineEnvelope.IsEnvelope.comp` - the closure
  properties of the predicate.
* `Maths.LineEnvelope.isEnvelope_maxAffineSummary` - a max-affine summary with nonnegative slope
  is an envelope.
* `Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'` - the exchange of nondecreasing maps
  with a finite maximum, over a product of families.
* `Maths.LineEnvelope.not_isEnvelope_min` - `x ↦ min 5 x` is no envelope.

## Tags

upper envelope, max-affine, convex piecewise-linear, tropical polynomial, backward pass
-/

@[expose] public section

namespace Maths.LineEnvelope

open Set

section CommRing

variable {𝕜 : Type*} [CommRing 𝕜]

/-- The line `x ↦ c * x + d` of a slope-shift pair `(c, d)`. -/
def line (p : 𝕜 × 𝕜) (x : 𝕜) : 𝕜 := p.1 * x + p.2

/-- Composition of lines is the line of the composite pair. -/
theorem line_line (q p : 𝕜 × 𝕜) (x : 𝕜) :
    line q (line p x) = line (q.1 * p.1, q.1 * p.2 + q.2) x := by
  simp only [line]
  ring

end CommRing

section LinearOrder

variable {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]

/-- The pointwise maximum of a nonempty finite family of lines. -/
def envelope (s : Finset (𝕜 × 𝕜)) (hs : s.Nonempty) (x : 𝕜) : 𝕜 :=
  s.sup' hs fun p => line p x

/-- The family of composite lines: `(c', d') ∘ (c, d) = (c' * c, c' * d + d')` for `(c', d')`
in the outer family `t` and `(c, d)` in the inner family `s`. -/
def compLines (t s : Finset (𝕜 × 𝕜)) : Finset (𝕜 × 𝕜) :=
  (t ×ˢ s).image fun q => (q.1.1 * q.2.1, q.1.1 * q.2.2 + q.1.2)

/-- A map is an *envelope* when it is the pointwise maximum of a nonempty finite family of lines
with nonnegative slopes. -/
def IsEnvelope (h : 𝕜 → 𝕜) : Prop :=
  ∃ (s : Finset (𝕜 × 𝕜)) (hs : s.Nonempty), (∀ p ∈ s, 0 ≤ p.1) ∧ h = envelope s hs

/-- Every line of the family lies below the envelope. -/
theorem line_le_envelope {s : Finset (𝕜 × 𝕜)} (hs : s.Nonempty) {p : 𝕜 × 𝕜} (hp : p ∈ s)
    (x : 𝕜) : line p x ≤ envelope s hs x :=
  Finset.le_sup' (fun p => line p x) hp

/-- The envelope is attained by a line of the family. -/
theorem exists_envelope_eq (s : Finset (𝕜 × 𝕜)) (hs : s.Nonempty) (x : 𝕜) :
    ∃ p ∈ s, envelope s hs x = line p x :=
  Finset.exists_mem_eq_sup' hs _

/-- The envelope of a single line is the line. -/
@[simp] theorem envelope_singleton (p : 𝕜 × 𝕜) (x : 𝕜) :
    envelope {p} (Finset.singleton_nonempty p) x = line p x := rfl

/-- The envelope of a union of families is the pointwise maximum of the two envelopes. -/
theorem envelope_union {s t : Finset (𝕜 × 𝕜)} (hs : s.Nonempty) (ht : t.Nonempty) (x : 𝕜) :
    envelope (s ∪ t) (hs.mono Finset.subset_union_left) x =
      max (envelope s hs x) (envelope t ht x) :=
  Finset.sup'_union hs ht _

/-- The composite family of two nonempty families is nonempty. -/
theorem nonempty_compLines {s t : Finset (𝕜 × 𝕜)} (ht : t.Nonempty) (hs : s.Nonempty) :
    (compLines t s).Nonempty :=
  (ht.product hs).image _

/-- The composite family has at most `|t| * |s|` lines. -/
theorem card_compLines_le (t s : Finset (𝕜 × 𝕜)) :
    (compLines t s).card ≤ t.card * s.card :=
  Finset.card_image_le.trans (Finset.card_product t s).le

end LinearOrder

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A line with nonnegative slope is nondecreasing. -/
theorem monotone_line {p : 𝕜 × 𝕜} (hp : 0 ≤ p.1) : Monotone (line p) := fun _ _ hxy =>
  add_le_add_left (mul_le_mul_of_nonneg_left hxy hp) _

/-- **Monotonicity.** An envelope of lines with nonnegative slopes is nondecreasing. -/
theorem monotone_envelope {s : Finset (𝕜 × 𝕜)} (hs : s.Nonempty) (hslope : ∀ p ∈ s, 0 ≤ p.1) :
    Monotone (envelope s hs) := fun _ y hxy =>
  Finset.sup'_le hs _ fun p hp =>
    (monotone_line (hslope p hp) hxy).trans (line_le_envelope hs hp y)

/-- **Convexity.** An envelope of lines is convex, whatever the signs of the slopes. -/
theorem convexOn_envelope (s : Finset (𝕜 × 𝕜)) (hs : s.Nonempty) :
    ConvexOn 𝕜 univ (envelope s hs) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  obtain ⟨p, hp, hpz⟩ := exists_envelope_eq s hs (a • x + b • y)
  rw [hpz]
  have hline : line p (a • x + b • y) = a • line p x + b • line p y := by
    simp only [line, smul_eq_mul]
    linear_combination (-p.2) * hab
  rw [hline, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hx := line_le_envelope hs hp x
  have hy := line_le_envelope hs hp y
  rename_i ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Composite lines of lines with nonnegative slopes have nonnegative slopes. -/
theorem slope_nonneg_of_mem_compLines {s t : Finset (𝕜 × 𝕜)} (ht : ∀ q ∈ t, 0 ≤ q.1)
    (hs : ∀ p ∈ s, 0 ≤ p.1) {r : 𝕜 × 𝕜} (hr : r ∈ compLines t s) : 0 ≤ r.1 := by
  obtain ⟨⟨q, p⟩, hqp, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨hq, hp⟩ := Finset.mem_product.1 hqp
  exact mul_nonneg (ht q hq) (hs p hp)

/-- **Composition.** When the outer family has nonnegative slopes, the envelope of the composite
family is the composite of the envelopes. The inner slopes may have any sign. -/
theorem envelope_compLines {s t : Finset (𝕜 × 𝕜)} (ht : t.Nonempty) (hs : s.Nonempty)
    (htslope : ∀ q ∈ t, 0 ≤ q.1) (x : 𝕜) :
    envelope (compLines t s) (nonempty_compLines ht hs) x = envelope t ht (envelope s hs x) := by
  simp only [envelope, compLines]
  rw [Finset.sup'_image, Finset.sup'_product_left]
  refine Finset.sup'_congr ht rfl fun q hq => ?_
  rw [Finset.apply_sup'_eq_sup'_comp hs (line q) fun _ _ => (monotone_line (htslope q hq)).map_max]
  refine Finset.sup'_congr hs rfl fun p _ => ?_
  simp only [Function.comp_apply, line_line]

/-! ## The envelope predicate -/

namespace IsEnvelope

variable {f h : 𝕜 → 𝕜}

/-- An envelope is nondecreasing. -/
theorem monotone (hh : IsEnvelope h) : Monotone h := by
  obtain ⟨s, hs, hslope, rfl⟩ := hh
  exact monotone_envelope hs hslope

/-- An envelope is convex. -/
theorem convexOn (hh : IsEnvelope h) : ConvexOn 𝕜 univ h := by
  obtain ⟨s, hs, -, rfl⟩ := hh
  exact convexOn_envelope s hs

omit [IsStrictOrderedRing 𝕜] in
/-- The pointwise maximum of two envelopes is an envelope. -/
theorem max (hh : IsEnvelope h) (hf : IsEnvelope f) : IsEnvelope fun x => max (h x) (f x) := by
  obtain ⟨s, hs, hsslope, rfl⟩ := hh
  obtain ⟨t, ht, htslope, rfl⟩ := hf
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.1 hp with hp | hp
    exacts [hsslope p hp, htslope p hp]
  · funext x
    exact (envelope_union hs ht x).symm

/-- The composite of two envelopes is an envelope. In particular an envelope precomposed with a
max-affine label with nonnegative slopes is an envelope. -/
theorem comp (hh : IsEnvelope h) (hf : IsEnvelope f) : IsEnvelope (h ∘ f) := by
  obtain ⟨t, ht, htslope, rfl⟩ := hh
  obtain ⟨s, hs, hsslope, rfl⟩ := hf
  refine ⟨compLines t s, nonempty_compLines ht hs,
    fun r hr => slope_nonneg_of_mem_compLines htslope hsslope hr, ?_⟩
  funext x
  exact (envelope_compLines ht hs htslope x).symm

omit [IsStrictOrderedRing 𝕜] in
/-- A line with nonnegative slope is an envelope. -/
theorem line {p : 𝕜 × 𝕜} (hp : 0 ≤ p.1) : IsEnvelope (LineEnvelope.line p) :=
  ⟨{p}, Finset.singleton_nonempty p, by simpa using hp, rfl⟩

/-- The identity is an envelope. -/
theorem id : IsEnvelope (_root_.id : 𝕜 → 𝕜) := by
  convert line (p := ((1 : 𝕜), (0 : 𝕜))) zero_le_one using 1
  funext x
  simp [LineEnvelope.line]

omit [IsStrictOrderedRing 𝕜] in
/-- A constant map is an envelope. -/
theorem const (d : 𝕜) : IsEnvelope fun _ : 𝕜 => d := by
  convert line (p := ((0 : 𝕜), d)) le_rfl using 1
  funext x
  simp [LineEnvelope.line]

end IsEnvelope

/-- A max-affine summary `x ↦ max floor (shift + slope * x)` with nonnegative slope is an
envelope, of the two lines `(0, floor)` and `(slope, shift)`. -/
theorem isEnvelope_maxAffineSummary (f : TransferSummary.MaxAffineSummary) (hf : 0 ≤ f.slope) :
    IsEnvelope f.apply := by
  convert (IsEnvelope.const f.floor).max (IsEnvelope.line (p := (f.slope, f.shift)) hf)
    using 1
  funext x
  simp only [TransferSummary.MaxAffineSummary.apply, line]
  rw [add_comm (f.slope * x)]

/-! ## Exchange of a maximum with nondecreasing maps -/

/-- **Exchange.** For nondecreasing maps `F i` and points `p k` of a linear order, the largest
value `F i (p k)` over a product of nonempty families is the largest value of the maps at the
largest point. -/
theorem sup'_product_eq_sup'_apply_sup' {ι κ α β : Type*} [LinearOrder α] [LinearOrder β]
    {S : Finset ι} {P : Finset κ} (h : (S ×ˢ P).Nonempty) (F : ι → α → β) (p : κ → α)
    (hF : ∀ i ∈ S, Monotone (F i)) :
    (S ×ˢ P).sup' h (fun q => F q.1 (p q.2)) = S.sup' h.fst fun i => F i (P.sup' h.snd p) := by
  rw [Finset.sup'_product_left]
  refine Finset.sup'_congr h.fst rfl fun i hi => ?_
  exact (Finset.apply_sup'_eq_sup'_comp h.snd (F i) fun _ _ => (hF i hi).map_max).symm

/-! ## An upper clamp leaves the family -/

/-- **An upper clamp is no envelope.** The nondecreasing map `x ↦ min 5 x` takes the values
`0, 5, 5` at `0, 5, 10`, so it is not convex, and hence not a maximum of lines. -/
theorem not_isEnvelope_min : ¬ IsEnvelope fun x : 𝕜 => min 5 x := by
  intro hh
  have h := hh.convexOn.2 (mem_univ (0 : 𝕜)) (mem_univ (10 : 𝕜))
    (show (0 : 𝕜) ≤ 1 / 2 by norm_num) (show (0 : 𝕜) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h

end OrderedField

end Maths.LineEnvelope
