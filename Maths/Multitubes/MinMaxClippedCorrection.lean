/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxGerm
public import Maths.Recursion.NonexpansiveCrossing

/-!
# Clipped corrections of min-max fixed points

Let `T` be a transport with real fibers on a directed multigraph with finitely many edges in which
every vertex has an incoming edge, and `v` a fixed point of its real min-max operator
`T.realMinMax isMax` (`Maths.Transport.realMinMax`): the join at maximizing and the meet at
minimizing vertices of the values transported in.

**Comparison.**  If every edge map `F` is nondecreasing and *strictly nonexpansive*, `b < a`
implying `F a - F b < a - b`, as for a nondecreasing map with derivative below `1` clamped to an
interval, then on finitely many vertices every post-fixed point lies below every pre-fixed point
(`Maths.Transport.le_of_le_realMinMax_of_realMinMax_le`).  At a vertex where the difference of
the two is largest and positive, the edge attaining the join (or the meet) would carry a smaller
difference, by strictness where the difference at its source is positive and by monotonicity
where it is not.  So a fixed point is the greatest post-fixed and the least pre-fixed point.

**Clipped correction.**  Fix a family `y`, the center, and a radius `H`.  The *translation
transport* (`Maths.Transport.translationTransport`) translates along an edge `e` from `j` to `i`
by the shift `r e = F e (y j) - y i`, and the *clipped translation operator*
(`Maths.Transport.clippedTranslation`) clips its real min-max operator to `[-H, H]`:

  `u i = max (-H) (min H (opt_e (r e + u j)))`.

Let the edge maps be monotone nonexpansive, `v` the greatest post-fixed point and the least
pre-fixed point, and `|y - v| ≤ 2 H`.  Then every fixed point `u` of the clipped translation
operator satisfies `y + u - H ≤ v ≤ y + u + H`
(`Maths.Transport.add_sub_le_of_clippedTranslation_eq`,
`Maths.Transport.le_add_add_of_clippedTranslation_eq`,
`Maths.Transport.abs_sub_le_of_clippedTranslation_eq`).  For the lower bound, `z = y + u - H`
satisfies `F e (z j) - z i ≥ r e + u j - u i` because `u j ≤ H` and `F e` is monotone
nonexpansive, so `z` is post-fixed at every vertex where `u i > -H`; where `u i = -H`,
`z i = y i - 2 H ≤ v i`.  Hence the pointwise maximum of `z` and `v` is a post-fixed point, and
it lies below `v`.  The upper bound is dual.  Only scalar monotonicity and the unit Lipschitz
bound of the edge maps enter, besides the comparison property of `v`.

**Strategy extraction.**  Let the edge maps be nondecreasing and strictly nonexpansive and
`y < v ≤ y + 2 H` everywhere.  The upper bound then forces `u > -H` everywhere.  Let a strategy
of the maximizer choose at each maximizing vertex an edge attaining the real min-max operator of
the translation transport at `u`.  It guarantees `v - 2 H`: every pre-fixed point of the real
min-max operator of the edges it keeps, all edges into minimizing vertices and the chosen edge
into each maximizing vertex, lies above `v - 2 H`
(`Maths.Transport.sub_le_of_realMinMax_restrictEdges_le`).  Dually, when `v < y ≤ v + 2 H`
everywhere, a strategy of the minimizer chosen the same way keeps every post-fixed point of the
operator of its kept edges below `v + 2 H`
(`Maths.Transport.le_add_of_le_realMinMax_restrictEdges`).

## Main definitions

* `Maths.Transport.translationTransport`: the transport translating by the shifts at a center.
* `Maths.Transport.clippedTranslation`: its real min-max operator clipped to `[-H, H]`.

## Main results

* `Maths.Transport.realMinMax_add_le_realMinMax`: termwise comparison of real min-max operators.
* `Maths.Transport.realMinMax_mono`: monotone edge maps give a monotone operator.
* `Maths.Transport.le_of_le_realMinMax_of_realMinMax_le`: **comparison** for strictly
  nonexpansive monotone edge maps.
* `Maths.NonexpansiveCrossing.isMonotoneNonexpansive_of_sub_lt`: strictly nonexpansive
  nondecreasing maps are monotone nonexpansive.
* `Maths.Transport.add_sub_le_of_clippedTranslation_eq`,
  `Maths.Transport.le_add_add_of_clippedTranslation_eq`, and
  `Maths.Transport.abs_sub_le_of_clippedTranslation_eq`: **the clipped correction**.
* `Maths.Transport.sub_le_of_realMinMax_restrictEdges_le` and
  `Maths.Transport.le_add_of_le_realMinMax_restrictEdges`: **strategy extraction** for either
  player.

## Tags

min-max function, deterministic game, clipped update, strategy, nonexpansive map, contraction,
comparison principle, logarithmic coordinates
-/

@[expose] public section

noncomputable section

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

/-- A nondecreasing strictly nonexpansive map, with `F a - F b < a - b` whenever `b < a`, is
monotone nonexpansive. -/
theorem NonexpansiveCrossing.isMonotoneNonexpansive_of_sub_lt {F : ℝ → ℝ} (hmono : Monotone F)
    (hstrict : ∀ a b, b < a → F a - F b < a - b) :
    NonexpansiveCrossing.IsMonotoneNonexpansive F := by
  refine ⟨hmono, fun b a hba => ?_⟩
  rcases hba.lt_or_eq with h | h
  · have := hstrict a b h
    simp only
    linarith
  · rw [h]

namespace Transport

open NonexpansiveCrossing

variable {isMax : V → Prop}

/-! ### Comparison -/

/-- **Termwise comparison.**  At a vertex with an incoming edge, if along every incoming edge the
value transported by `T` from `x`, plus `c`, is at most the value transported by `T'` from `x'`,
then the real min-max operator of `T` at `x`, plus `c`, is at most that of `T'` at `x'`. -/
theorem realMinMax_add_le_realMinMax [Finite E] {T T' : Transport G fun _ => ℝ} {x x' : V → ℝ}
    {vertex : V} [Nonempty (IncomingAt (G := G) vertex)] {c : ℝ}
    (h : ∀ edge : IncomingAt (G := G) vertex,
      T.edgeMap edge.1 (x (G.source edge.1)) + c ≤ T'.edgeMap edge.1 (x' (G.source edge.1))) :
    T.realMinMax isMax x vertex + c ≤ T'.realMinMax isMax x' vertex := by
  by_cases hv : isMax vertex
  · obtain ⟨e, he⟩ := exists_edgeMap_eq_realMinMax (T := T) (isMax := isMax) (vertex := vertex) x
    rw [← he]
    refine (h e).trans ?_
    rw [realMinMax_of_isMax hv]
    exact le_ciSup (f := fun e : IncomingAt (G := G) vertex =>
      (T'.edgeMap e.1 (x' (G.source e.1)) : ℝ)) (Finite.bddAbove_range _) e
  · rw [realMinMax_of_not_isMax hv, realMinMax_of_not_isMax hv]
    exact le_ciInf fun e => (add_le_add_left (ciInf_le (f := fun e : IncomingAt (G := G) vertex =>
      (T.edgeMap e.1 (x (G.source e.1)) : ℝ)) (Finite.bddBelow_range _) e) c).trans (h e)

/-- **Monotonicity.**  If every edge map is monotone, so is the real min-max operator. -/
theorem realMinMax_mono [Finite E] {T : Transport G fun _ => ℝ}
    (hmono : ∀ edge, Monotone (T.edgeMap edge)) {x x' : V → ℝ} (hxx' : x ≤ x') :
    T.realMinMax isMax x ≤ T.realMinMax isMax x' := fun vertex => by
  rcases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with h | h
  · simp [realMinMax_of_isEmpty]
  · simpa using realMinMax_add_le_realMinMax (T := T) (T' := T) (c := 0)
      fun e => by simpa using hmono e.1 (hxx' _)

/-- **Comparison.**  On finitely many vertices, each with an incoming edge, let every edge map be
nondecreasing and strictly nonexpansive: `b < a` implies `F a - F b < a - b`.  Then every
post-fixed point of the real min-max operator lies below every pre-fixed point. -/
theorem le_of_le_realMinMax_of_realMinMax_le [Finite V] [Finite E]
    {T : Transport G fun _ => ℝ} (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b)
    {x x' : V → ℝ} (hx : x ≤ T.realMinMax isMax x) (hx' : T.realMinMax isMax x' ≤ x') :
    x ≤ x' := by
  classical
  cases nonempty_fintype V
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, x' j < x j := by
    by_contra! h
    exact hne h
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun v => x v - x' v) ⟨j, Finset.mem_univ _⟩
  have hM : 0 < x i - x' i := by linarith [hi j (Finset.mem_univ _)]
  have hedge : ∀ edge : E, T.edgeMap edge (x (G.source edge)) -
      T.edgeMap edge (x' (G.source edge)) < x i - x' i := by
    intro edge
    have hsrc := hi (G.source edge) (Finset.mem_univ _)
    rcases lt_or_ge (x' (G.source edge)) (x (G.source edge)) with h | h
    · have := hstrict edge _ _ h
      linarith
    · have := hmono edge h
      linarith
  have := hin i
  have key : T.realMinMax isMax x i < T.realMinMax isMax x' i + (x i - x' i) := by
    by_cases hv : isMax i
    · obtain ⟨e, he⟩ := exists_edgeMap_eq_realMinMax (T := T) (isMax := isMax) (vertex := i) x
      rw [← he]
      have h1 : T.edgeMap e.1 (x' (G.source e.1)) ≤ T.realMinMax isMax x' i := by
        rw [realMinMax_of_isMax hv]
        exact le_ciSup (f := fun e : IncomingAt (G := G) i =>
          (T.edgeMap e.1 (x' (G.source e.1)) : ℝ)) (Finite.bddAbove_range _) e
      linarith [hedge e.1]
    · obtain ⟨e, he⟩ := exists_edgeMap_eq_realMinMax (T := T) (isMax := isMax) (vertex := i) x'
      rw [← he]
      have h1 : T.realMinMax isMax x i ≤ T.edgeMap e.1 (x (G.source e.1)) := by
        rw [realMinMax_of_not_isMax hv]
        exact ciInf_le (f := fun e : IncomingAt (G := G) i =>
          (T.edgeMap e.1 (x (G.source e.1)) : ℝ)) (Finite.bddBelow_range _) e
      linarith [hedge e.1]
  linarith [hx i, hx' i]

/-! ### The clipped translation operator -/

variable (T : Transport G fun _ => ℝ) in
/-- The translation transport of `T` at a center `y`: along an edge `e` it adds the shift
`T.edgeMap e (y (source e)) - y (target e)`. -/
def translationTransport (y : V → ℝ) : Transport G fun _ => ℝ where
  edgeMap edge s := T.edgeMap edge (y (G.source edge)) - y (G.target edge) + s

variable (T : Transport G fun _ => ℝ) in
/-- The clipped translation operator at the center `y` with radius `H`: the real min-max operator
of the translation transport, clipped to `[-H, H]`. -/
def clippedTranslation (isMax : V → Prop) (y : V → ℝ) (H : ℝ) (u : V → ℝ) (vertex : V) : ℝ :=
  max (-H) (min H ((T.translationTransport y).realMinMax isMax u vertex))

variable {T : Transport G fun _ => ℝ}

/-- The edge map of the translation transport adds the shift. -/
@[simp] theorem translationTransport_edgeMap (y : V → ℝ) (edge : E) (s : ℝ) :
    (T.translationTransport y).edgeMap edge s =
      T.edgeMap edge (y (G.source edge)) - y (G.target edge) + s := rfl

section Clipped

variable {y u : V → ℝ} {H : ℝ}

/-- A fixed point of the clipped translation operator is at least `-H`. -/
theorem neg_le_of_clippedTranslation_eq (hu : T.clippedTranslation isMax y H u = u) (i : V) :
    -H ≤ u i := by
  rw [← congrFun hu i]
  exact le_max_left _ _

/-- A fixed point of the clipped translation operator is at most `H`, for `0 ≤ H`. -/
theorem le_of_clippedTranslation_eq (hH : 0 ≤ H) (hu : T.clippedTranslation isMax y H u = u)
    (i : V) : u i ≤ H := by
  rw [← congrFun hu i]
  exact max_le (by linarith) (min_le_left _ _)

/-- Where a fixed point of the clipped translation operator is above `-H`, it is at most the
unclipped value. -/
theorem le_realMinMax_of_clippedTranslation_eq (hu : T.clippedTranslation isMax y H u = u)
    {i : V} (h : -H < u i) : u i ≤ (T.translationTransport y).realMinMax isMax u i := by
  have hui : max (-H) (min H ((T.translationTransport y).realMinMax isMax u i)) = u i :=
    congrFun hu i
  rcases le_total (min H ((T.translationTransport y).realMinMax isMax u i)) (-H) with hm | hm
  · rw [max_eq_left hm] at hui
    linarith
  · rw [max_eq_right hm] at hui
    rw [← hui]
    exact min_le_right _ _

/-- Where a fixed point of the clipped translation operator is below `H`, it is at least the
unclipped value. -/
theorem realMinMax_le_of_clippedTranslation_eq (hu : T.clippedTranslation isMax y H u = u)
    {i : V} (h : u i < H) : (T.translationTransport y).realMinMax isMax u i ≤ u i := by
  have hui : max (-H) (min H ((T.translationTransport y).realMinMax isMax u i)) = u i :=
    congrFun hu i
  have hle : min H ((T.translationTransport y).realMinMax isMax u i) ≤ u i :=
    hui ▸ le_max_right _ _
  rcases le_total ((T.translationTransport y).realMinMax isMax u i) H with h' | h'
  · rwa [min_eq_right h'] at hle
  · rw [min_eq_left h'] at hle
    linarith

/-- The lower estimate along one edge: if `u i` is at most the translated value `r e + u j` along
an edge `e` from `j` to `i`, and `u j ≤ H`, then `y i + u i - H ≤ F e (y j + u j - H)`. -/
private theorem add_sub_le_edgeMap {F : ℝ → ℝ} (hF : IsMonotoneNonexpansive F)
    {yi ui yj uj : ℝ} (hle : ui ≤ F yj - yi + uj) (huj : uj ≤ H) :
    yi + ui - H ≤ F (yj + uj - H) := by
  have := hF.apply_sub_apply_le (by linarith : yj + uj - H ≤ yj)
  linarith

/-- The upper estimate along one edge: if the translated value `r e + u j` along an edge `e` from
`j` to `i` is at most `u i`, and `-H ≤ u j`, then `F e (y j + u j + H) ≤ y i + u i + H`. -/
private theorem edgeMap_le_add_add {F : ℝ → ℝ} (hF : IsMonotoneNonexpansive F)
    {yi ui yj uj : ℝ} (hle : F yj - yi + uj ≤ ui) (huj : -H ≤ uj) :
    F (yj + uj + H) ≤ yi + ui + H := by
  have := hF.apply_sub_apply_le (by linarith : yj ≤ yj + uj + H)
  linarith

/-- **Post-fixed where unclipped below.**  For monotone nonexpansive edge maps and `0 ≤ H`, at a
vertex with an incoming edge where a fixed point `u` of the clipped translation operator is above
`-H`, the family `y + u - H` is post-fixed for the real min-max operator. -/
theorem add_sub_le_realMinMax_of_clippedTranslation_eq [Finite E]
    (hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge)) (hH : 0 ≤ H)
    (hu : T.clippedTranslation isMax y H u = u) {i : V} [Nonempty (IncomingAt (G := G) i)]
    (h : -H < u i) : y i + u i - H ≤ T.realMinMax isMax (fun j => y j + u j - H) i := by
  have hR := le_realMinMax_of_clippedTranslation_eq hu h
  have := realMinMax_add_le_realMinMax (T := T.translationTransport y) (T' := T) (x := u)
    (x' := fun j => y j + u j - H) (vertex := i) (isMax := isMax) (c := y i - H) fun e => by
      have he := e.2
      have := add_sub_le_edgeMap (H := H) (hT e.1) (yi := y i) (ui := T.edgeMap e.1
        (y (G.source e.1)) - y i + u (G.source e.1)) le_rfl
        (le_of_clippedTranslation_eq hH hu (G.source e.1))
      simp only [translationTransport_edgeMap, he]
      linarith
  linarith

/-- **Pre-fixed where unclipped above.**  For monotone nonexpansive edge maps, at a vertex with
an incoming edge where a fixed point `u` of the clipped translation operator is below `H`, the
family `y + u + H` is pre-fixed for the real min-max operator. -/
theorem realMinMax_le_add_add_of_clippedTranslation_eq [Finite E]
    (hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge))
    (hu : T.clippedTranslation isMax y H u = u) {i : V} [Nonempty (IncomingAt (G := G) i)]
    (h : u i < H) : T.realMinMax isMax (fun j => y j + u j + H) i ≤ y i + u i + H := by
  have hR := realMinMax_le_of_clippedTranslation_eq hu h
  have := realMinMax_add_le_realMinMax (T := T) (T' := T.translationTransport y)
    (x := fun j => y j + u j + H) (x' := u) (vertex := i) (isMax := isMax) (c := -(y i + H))
    fun e => by
      have he := e.2
      have := edgeMap_le_add_add (H := H) (hT e.1) (yi := y i) (ui := T.edgeMap e.1
        (y (G.source e.1)) - y i + u (G.source e.1)) le_rfl
        (neg_le_of_clippedTranslation_eq hu (G.source e.1))
      simp only [translationTransport_edgeMap, he]
      linarith
  linarith

/-- **The clipped correction, lower bound.**  Let every vertex have an incoming edge, the edge
maps be monotone nonexpansive, and `v` the greatest post-fixed point of the real min-max operator.
If `0 ≤ H` and `y i - v i ≤ 2 H` everywhere, every fixed point `u` of the clipped translation
operator at the center `y` with radius `H` satisfies `y + u - H ≤ v`. -/
theorem add_sub_le_of_clippedTranslation_eq [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge)) {v : V → ℝ} (hH : 0 ≤ H)
    (hv : IsGreatest {x | x ≤ T.realMinMax isMax x} v) (hyv : ∀ i, y i - v i ≤ 2 * H)
    (hu : T.clippedTranslation isMax y H u = u) (i : V) : y i + u i - H ≤ v i := by
  set z : V → ℝ := fun j => y j + u j - H
  set w : V → ℝ := fun j => max (z j) (v j)
  have hmono : ∀ edge, Monotone (T.edgeMap edge) := fun edge => (hT edge).monotone
  have hzw : z ≤ w := fun j => le_max_left _ _
  have hvw : v ≤ w := fun j => le_max_right _ _
  have hw : w ∈ {x | x ≤ T.realMinMax isMax x} := fun j => by
    have := hin j
    have hv' : v j ≤ T.realMinMax isMax w j := (hv.1 j).trans (realMinMax_mono hmono hvw j)
    refine max_le ?_ hv'
    rcases lt_or_ge (-H) (u j) with h | h
    · exact (add_sub_le_realMinMax_of_clippedTranslation_eq hT hH hu h).trans
        (realMinMax_mono hmono hzw j)
    · have := hyv j
      exact le_trans (by simp only [z]; linarith) hv'
  exact (le_max_left (z i) (v i)).trans (hv.2 hw i)

/-- **The clipped correction, upper bound.**  Let every vertex have an incoming edge, the edge
maps be monotone nonexpansive, and `v` the least pre-fixed point of the real min-max operator.
If `v i - y i ≤ 2 H` everywhere, every fixed point `u` of the clipped translation operator at the
center `y` with radius `H` satisfies `v ≤ y + u + H`. -/
theorem le_add_add_of_clippedTranslation_eq [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge)) {v : V → ℝ}
    (hv : IsLeast {x | T.realMinMax isMax x ≤ x} v) (hvy : ∀ i, v i - y i ≤ 2 * H)
    (hu : T.clippedTranslation isMax y H u = u) (i : V) : v i ≤ y i + u i + H := by
  set z : V → ℝ := fun j => y j + u j + H
  set w : V → ℝ := fun j => min (z j) (v j)
  have hmono : ∀ edge, Monotone (T.edgeMap edge) := fun edge => (hT edge).monotone
  have hwz : w ≤ z := fun j => min_le_left _ _
  have hwv : w ≤ v := fun j => min_le_right _ _
  have hw : w ∈ {x | T.realMinMax isMax x ≤ x} := fun j => by
    have := hin j
    have hv' : T.realMinMax isMax w j ≤ v j := (realMinMax_mono hmono hwv j).trans (hv.1 j)
    refine le_min ?_ hv'
    rcases lt_or_ge (u j) H with h | h
    · exact (realMinMax_mono hmono hwz j).trans
        (realMinMax_le_add_add_of_clippedTranslation_eq hT hu h)
    · have := hvy j
      exact hv'.trans (by simp only [z]; linarith)
  exact (hv.2 hw i).trans (min_le_left (z i) (v i))

/-- A fixed point of a real min-max operator with nondecreasing strictly nonexpansive edge maps
is its greatest post-fixed point. -/
theorem isGreatest_of_realMinMax_eq [Finite V] [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b) {v : V → ℝ}
    (hv : T.realMinMax isMax v = v) : IsGreatest {x | x ≤ T.realMinMax isMax x} v :=
  ⟨hv.symm.le, fun _ hx => le_of_le_realMinMax_of_realMinMax_le hin hmono hstrict hx hv.le⟩

/-- A fixed point of a real min-max operator with nondecreasing strictly nonexpansive edge maps
is its least pre-fixed point. -/
theorem isLeast_of_realMinMax_eq [Finite V] [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b) {v : V → ℝ}
    (hv : T.realMinMax isMax v = v) : IsLeast {x | T.realMinMax isMax x ≤ x} v :=
  ⟨hv.le, fun _ hx => le_of_le_realMinMax_of_realMinMax_le hin hmono hstrict hv.symm.le hx⟩

/-- **The clipped correction.**  On finitely many vertices, each with an incoming edge, let every
edge map be nondecreasing and strictly nonexpansive, and `v` a fixed point of the real min-max
operator.  If `|y - v| ≤ 2 H` everywhere, every fixed point `u` of the clipped translation
operator at the center `y` with radius `H` satisfies `|v - (y + u)| ≤ H`. -/
theorem abs_sub_le_of_clippedTranslation_eq [Finite V] [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b) {v : V → ℝ}
    (hv : T.realMinMax isMax v = v) (hyv : ∀ i, |y i - v i| ≤ 2 * H)
    (hu : T.clippedTranslation isMax y H u = u) (i : V) : |v i - (y i + u i)| ≤ H := by
  have hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge) := fun edge =>
    isMonotoneNonexpansive_of_sub_lt (hmono edge) (hstrict edge)
  have hH : 0 ≤ H := by linarith [abs_nonneg (y i - v i), hyv i]
  have h1 := add_sub_le_of_clippedTranslation_eq hin hT hH
    (isGreatest_of_realMinMax_eq hin hmono hstrict hv) (fun j => (le_abs_self _).trans (hyv j))
    hu i
  have h2 := le_add_add_of_clippedTranslation_eq hin hT
    (isLeast_of_realMinMax_eq hin hmono hstrict hv)
    (fun j => by have := neg_abs_le (y j - v j); linarith [hyv j]) hu i
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Strategy extraction -/

/-- The edge chosen at a vertex by a choice of incoming edges is kept by the strategy that
chooses it. -/
private theorem mem_strategyEdges_choice (P : V → Prop) (σ : ∀ vertex, IncomingAt (G := G) vertex)
    (vertex : V) : (σ vertex).1 ∈ strategyEdges P fun vertex => some (σ vertex) :=
  Or.inr (congrArg some (Subtype.ext (congrArg (fun k => (σ k).1) (σ vertex).2)))

/-- **Strategy extraction for the maximizer.**  On finitely many vertices, each with an incoming
edge, let every edge map be nondecreasing and strictly nonexpansive, `v` a fixed point of the real
min-max operator, `y < v ≤ y + 2 H` everywhere, and `u` a fixed point of the clipped translation
operator at the center `y` with radius `H`.  Let `σ` choose at every maximizing vertex an incoming
edge attaining the real min-max operator of the translation transport at `u`.  Keeping all edges
into minimizing vertices and the chosen edge into each maximizing vertex, every pre-fixed point
`x` of the real min-max operator of the kept edges satisfies `v - 2 H ≤ x`. -/
theorem sub_le_of_realMinMax_restrictEdges_le [Finite V] [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b) {v : V → ℝ}
    (hv : T.realMinMax isMax v = v) (hvy : ∀ i, v i - y i ≤ 2 * H) (hyv : ∀ i, y i < v i)
    (hu : T.clippedTranslation isMax y H u = u) (σ : ∀ vertex, IncomingAt (G := G) vertex)
    (hσ : ∀ i, isMax i → (T.translationTransport y).edgeMap (σ i).1 (u (G.source (σ i).1)) =
      (T.translationTransport y).realMinMax isMax u i)
    {x : V → ℝ} (hx : (T.restrictEdges (strategyEdges (fun i => ¬isMax i)
      fun i => some (σ i))).realMinMax isMax x ≤ x) (i : V) : v i - 2 * H ≤ x i := by
  set S := strategyEdges (fun i => ¬isMax i) fun i => some (σ i)
  have hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge) := fun edge =>
    isMonotoneNonexpansive_of_sub_lt (hmono edge) (hstrict edge)
  have hH : 0 ≤ H := by linarith [hvy i, hyv i]
  have hup := le_add_add_of_clippedTranslation_eq hin hT
    (isLeast_of_realMinMax_eq hin hmono hstrict hv) hvy hu
  have hpos : ∀ j, -H < u j := fun j => by linarith [hup j, hyv j]
  -- every vertex keeps an incoming edge
  have hinS : ∀ j, Nonempty (IncomingAt (G := G.restrictEdges S) j) := fun j => by
    by_cases hj : isMax j
    · exact ⟨⟨⟨(σ j).1, mem_strategyEdges_choice _ σ j⟩, (σ j).2⟩⟩
    · obtain ⟨e⟩ := hin j
      exact ⟨⟨⟨e.1, Or.inl (by simpa only [e.2] using hj)⟩, e.2⟩⟩
  -- `y + u - H` is post-fixed for the kept edges
  set z : V → ℝ := fun j => y j + u j - H
  have hz : z ≤ (T.restrictEdges S).realMinMax isMax z := fun j => by
    have := hin j
    have := hinS j
    have hR := le_realMinMax_of_clippedTranslation_eq hu (hpos j)
    have hedge : ∀ e : IncomingAt (G := G) j,
        (T.translationTransport y).realMinMax isMax u j ≤
          (T.translationTransport y).edgeMap e.1 (u (G.source e.1)) → z j ≤ T.edgeMap e.1
            (z (G.source e.1)) := fun e hle => by
      have he := e.2
      simp only [translationTransport_edgeMap, he] at hle
      exact add_sub_le_edgeMap (hT e.1) (hR.trans hle)
        (le_of_clippedTranslation_eq hH hu (G.source e.1))
    by_cases hj : isMax j
    · rw [realMinMax_of_isMax hj]
      refine (hedge (σ j) (hσ j hj).ge).trans ?_
      exact le_ciSup (f := fun e : IncomingAt (G := G.restrictEdges S) j =>
        (T.restrictEdges S).edgeMap e.1 (z ((G.restrictEdges S).source e.1)))
        (Finite.bddAbove_range _) ⟨⟨(σ j).1, mem_strategyEdges_choice _ σ j⟩, (σ j).2⟩
    · rw [realMinMax_of_not_isMax hj]
      refine le_ciInf fun e => ?_
      have hle : (T.translationTransport y).realMinMax isMax u j ≤
          (T.translationTransport y).edgeMap e.1.1 (u (G.source e.1.1)) := by
        rw [realMinMax_of_not_isMax hj]
        exact ciInf_le (f := fun e : IncomingAt (G := G) j =>
          (T.translationTransport y).edgeMap e.1 (u (G.source e.1)))
          (Finite.bddBelow_range _) ⟨e.1.1, e.2⟩
      exact hedge ⟨e.1.1, e.2⟩ hle
  have hzx := le_of_le_realMinMax_of_realMinMax_le (T := T.restrictEdges S) hinS
    (fun e => hmono e.1) (fun e => hstrict e.1) hz hx
  have := hzx i
  simp only [z] at this
  linarith [hup i]

/-- **Strategy extraction for the minimizer.**  On finitely many vertices, each with an incoming
edge, let every edge map be nondecreasing and strictly nonexpansive, `v` a fixed point of the real
min-max operator, `v < y ≤ v + 2 H` everywhere, and `u` a fixed point of the clipped translation
operator at the center `y` with radius `H`.  Let `τ` choose at every minimizing vertex an incoming
edge attaining the real min-max operator of the translation transport at `u`.  Keeping all edges
into maximizing vertices and the chosen edge into each minimizing vertex, every post-fixed point
`x` of the real min-max operator of the kept edges satisfies `x ≤ v + 2 H`. -/
theorem le_add_of_le_realMinMax_restrictEdges [Finite V] [Finite E]
    (hin : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    (hmono : ∀ edge, Monotone (T.edgeMap edge))
    (hstrict : ∀ edge a b, b < a → T.edgeMap edge a - T.edgeMap edge b < a - b) {v : V → ℝ}
    (hv : T.realMinMax isMax v = v) (hyv : ∀ i, y i - v i ≤ 2 * H) (hvy : ∀ i, v i < y i)
    (hu : T.clippedTranslation isMax y H u = u) (τ : ∀ vertex, IncomingAt (G := G) vertex)
    (hτ : ∀ i, ¬isMax i → (T.translationTransport y).edgeMap (τ i).1 (u (G.source (τ i).1)) =
      (T.translationTransport y).realMinMax isMax u i)
    {x : V → ℝ} (hx : x ≤ (T.restrictEdges (strategyEdges isMax
      fun i => some (τ i))).realMinMax isMax x) (i : V) : x i ≤ v i + 2 * H := by
  set S := strategyEdges isMax fun i => some (τ i)
  have hT : ∀ edge, IsMonotoneNonexpansive (T.edgeMap edge) := fun edge =>
    isMonotoneNonexpansive_of_sub_lt (hmono edge) (hstrict edge)
  have hH : 0 ≤ H := by linarith [hyv i, hvy i]
  have hlo := add_sub_le_of_clippedTranslation_eq hin hT hH
    (isGreatest_of_realMinMax_eq hin hmono hstrict hv) hyv hu
  have hlt : ∀ j, u j < H := fun j => by linarith [hlo j, hvy j]
  -- every vertex keeps an incoming edge
  have hinS : ∀ j, Nonempty (IncomingAt (G := G.restrictEdges S) j) := fun j => by
    by_cases hj : isMax j
    · obtain ⟨e⟩ := hin j
      exact ⟨⟨⟨e.1, Or.inl (by simpa only [e.2] using hj)⟩, e.2⟩⟩
    · exact ⟨⟨⟨(τ j).1, mem_strategyEdges_choice _ τ j⟩, (τ j).2⟩⟩
  -- `y + u + H` is pre-fixed for the kept edges
  set z : V → ℝ := fun j => y j + u j + H
  have hz : (T.restrictEdges S).realMinMax isMax z ≤ z := fun j => by
    have := hin j
    have := hinS j
    have hR := realMinMax_le_of_clippedTranslation_eq hu (hlt j)
    have hedge : ∀ e : IncomingAt (G := G) j,
        (T.translationTransport y).edgeMap e.1 (u (G.source e.1)) ≤
          (T.translationTransport y).realMinMax isMax u j → T.edgeMap e.1
            (z (G.source e.1)) ≤ z j := fun e hle => by
      have he := e.2
      simp only [translationTransport_edgeMap, he] at hle
      exact edgeMap_le_add_add (hT e.1) (hle.trans hR)
        (neg_le_of_clippedTranslation_eq hu (G.source e.1))
    by_cases hj : isMax j
    · rw [realMinMax_of_isMax hj]
      refine ciSup_le fun e => ?_
      have hle : (T.translationTransport y).edgeMap e.1.1 (u (G.source e.1.1)) ≤
          (T.translationTransport y).realMinMax isMax u j := by
        rw [realMinMax_of_isMax hj]
        exact le_ciSup (f := fun e : IncomingAt (G := G) j =>
          (T.translationTransport y).edgeMap e.1 (u (G.source e.1)))
          (Finite.bddAbove_range _) ⟨e.1.1, e.2⟩
      exact hedge ⟨e.1.1, e.2⟩ hle
    · rw [realMinMax_of_not_isMax hj]
      refine le_trans ?_ (hedge (τ j) (hτ j hj).le)
      exact ciInf_le (f := fun e : IncomingAt (G := G.restrictEdges S) j =>
        (T.restrictEdges S).edgeMap e.1 (z ((G.restrictEdges S).source e.1)))
        (Finite.bddBelow_range _) ⟨⟨(τ j).1, mem_strategyEdges_choice _ τ j⟩, (τ j).2⟩
  have hxz := le_of_le_realMinMax_of_realMinMax_le (T := T.restrictEdges S) hinS
    (fun e => hmono e.1) (fun e => hstrict e.1) hx hz
  have := hxz i
  simp only [z] at this
  linarith [hlo i]

end Clipped

end Transport

end Maths
