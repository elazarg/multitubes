/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BackwardRelaxation
public import Maths.Multitubes.ConcaveBellman
public import Maths.Recursion.Subhomogeneous
import Mathlib.Data.Set.Finite.List

/-!
# Least fixed points of subhomogeneous networks

Let `T` be a transport with fibers `[0, ∞]` whose edge maps are nondecreasing, continuous, and
subhomogeneous (`Maths.Subhomogeneous.IsSubhomogeneous`), with lower data `lower`, and let `x*`
be the least lax majorant, the least fixed point of the Bellman operator.  Walk maps and
holonomies are again nondecreasing, continuous, and subhomogeneous, so the threshold theory of
`Maths.Recursion.Subhomogeneous` applies to every holonomy.

* **Positivity reduction.**  An edge map is positive on `(0, ∞]` or vanishes identically, so the
  support of `x*` is the least positivity-closed set, and on it `x*` is the least lax majorant
  of the induced transport, which is positive at every vertex.
* **The decision theorem.**  When `x*` is positive at every vertex, every point above `x* b` is a
  pre-fixed point of every holonomy at `b`, because positive pre-fixed points of a
  subhomogeneous map form an up-set.  So `x* v ≤ ξ` exactly when backward relaxation by the
  upper adjoints of the edge maps, with a bottom element adjoined for the levels that no input
  reaches, becomes stable within `card V` rounds at a family above the lower data.
* **Single-lasso generation.**  On finitely many vertices and edges, `x* v` is the greatest value
  `T.walkMap W (s u)` over the walks `W` from some `u` to `v` visiting pairwise distinct
  vertices, where the *threshold seed* `s u` is the lower data at `u`, joined, when `x* u > 0`,
  with the thresholds of the holonomies of the simple cycles at `u`.  Neither positivity of the
  holonomies at `0` nor finiteness of `x*` is needed.
* **Möbius networks.**  When the edge maps are given on finite values by nonnegative Möbius
  matrices, a simple-cycle threshold is `0`, `∞`, or a positive root of the fixed-point quadratic
  of the walk label of the simple cycle, and that quadratic is not the zero polynomial.  So every
  value of `x*` is the walk map, along a walk visiting pairwise distinct vertices, of lower data,
  of `∞`, or of such a root; on finite values the walk map is the linear-fractional map of the
  walk label.

## Main definitions

* `Maths.Transport.thresholdSeed`: the lower data joined with the thresholds of the simple-cycle
  holonomies at the vertices where the least lax majorant is positive.

## Main results

* `Maths.EdgeGraph.Walk.isSimpleCycle_concat`: a walk visiting pairwise distinct vertices,
  closed by one edge, is a simple cycle.
* `Maths.Transport.isSubhomogeneous_walkMap`: walk maps of subhomogeneous transports are
  subhomogeneous.
* `Maths.Transport.holonomy_le_of_le`: points above a positive value of a lax section are
  pre-fixed points of every holonomy.
* `Maths.Transport.isLeast_setOf_pos_leastLaxMajorant`: **positivity reduction**.
* `Maths.Transport.pos_leastLaxMajorant_induce`: the reduced transport has a positive least lax
  majorant.
* `Maths.Transport.leastLaxMajorant_le_iff_of_isSubhomogeneous`: **the decision theorem**.
* `Maths.Transport.isGreatest_thresholdSeed`: **single-lasso generation with thresholds**.
* `Maths.Transport.thresholdSeed_eq_or_exists`: a threshold seed is the lower data or one
  simple-cycle threshold.
* `Maths.Transport.exists_lasso_of_isNonnegMobius`: for Möbius networks every value of the least
  lax majorant is a walk map, along a walk with distinct vertices, of lower data, of `∞`, or of
  a positive root of the nonzero fixed-point quadratic of a simple-cycle walk label.

## Implementation notes

The statements about visited vertices of walks, ending with
`Maths.EdgeGraph.Walk.isSimpleCycle_concat`, involve no transport.

## Tags

subhomogeneous map, threshold, least fixed point, Bellman operator, backward relaxation,
decision oracle, positivity reduction, lasso, Möbius transformation, quadratic irrationality
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace EdgeGraph.Walk

variable {G : EdgeGraph V E} {start middle finish : V}

/-- The visited vertices of a walk start with its start. -/
theorem visited_eq_cons (walk : G.Walk start finish) :
    walk.visited = start :: walk.visited.tail := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      rw [visited_concat, ih]
      rfl

/-- The visited vertices of a concatenation: those of the first walk, then those of the second
after its start. -/
theorem visited_append (first : G.Walk start middle) (second : G.Walk middle finish) :
    (first.append second).visited = first.visited ++ second.visited.tail := by
  induction second with
  | nil => simp
  | concat edge second ih =>
      rw [append_concat, visited_concat, visited_concat, ih, visited_eq_cons second]
      simp

/-- The finish of a walk is visited. -/
theorem finish_mem_visited (walk : G.Walk start finish) : finish ∈ walk.visited := by
  cases walk with
  | nil => simp
  | concat edge walk => simp

/-- The finish of a nonempty walk is visited after the start. -/
theorem finish_mem_visited_tail (walk : G.Walk start finish) (hpos : 0 < walk.length) :
    finish ∈ walk.visited.tail := by
  cases walk with
  | nil => simp at hpos
  | concat edge walk =>
      rw [visited_concat, visited_eq_cons walk]
      simp

/-- **Closing a walk with distinct vertices.**  A walk visiting pairwise distinct vertices from
the target of an edge to its source, followed by the edge, is a simple cycle. -/
theorem isSimpleCycle_concat {edge : E} (walk : G.Walk (G.target edge) (G.source edge))
    (hnodup : walk.visited.Nodup) : (walk.concat edge).IsSimpleCycle := by
  classical
  refine ⟨by simp, fun vertex before inner after hedges hinner hrest => ?_⟩
  have hcycle : walk.concat edge = (before.append inner).append after := by
    ext1
    simp [hedges]
  have hvisited := congrArg visited hcycle
  rw [visited_append, visited_append, visited_concat] at hvisited
  have hcount : ∀ point, (walk.visited ++ [G.target edge]).count point ≤
      1 + if point = G.target edge then 1 else 0 := by
    intro point
    rw [List.count_append, List.count_singleton]
    have := List.nodup_iff_count_le_one.1 hnodup point
    split_ifs with h <;> simp_all
  have hmid : 2 ≤ (before.visited ++ inner.visited.tail ++ after.visited.tail).count vertex := by
    rw [List.count_append, List.count_append]
    have h1 := List.count_pos_iff.2 (before.finish_mem_visited)
    have h2 := List.count_pos_iff.2 (inner.finish_mem_visited_tail hinner)
    omega
  have hvertex : vertex = G.target edge := by
    by_contra hne
    have := hcount vertex
    rw [hvisited] at this
    simp only [hne, ↓reduceIte] at this
    omega
  subst hvertex
  have hthree :
      3 ≤ (before.visited ++ inner.visited.tail ++ after.visited.tail).count (G.target edge) := by
    rw [List.count_append, List.count_append]
    have h2 := List.count_pos_iff.2 (inner.finish_mem_visited_tail hinner)
    rcases Nat.eq_zero_or_pos before.length with hb | hb
    · have ha := List.count_pos_iff.2 (after.finish_mem_visited_tail (by omega))
      have h1 := List.count_pos_iff.2 (before.finish_mem_visited)
      omega
    · have h1 : 2 ≤ before.visited.count (G.target edge) := by
        rw [visited_eq_cons before, List.count_cons_self]
        have := List.count_pos_iff.2 (before.finish_mem_visited_tail hb)
        omega
      omega
  have hle := hcount (G.target edge)
  rw [hvisited] at hle
  simp only [↓reduceIte] at hle
  omega

end EdgeGraph.Walk

namespace Transport

open Subhomogeneous
open scoped ENNReal

variable {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

/-! ### Subhomogeneous walk maps -/

/-- Walk maps of a monotone transport with subhomogeneous edge maps are subhomogeneous. -/
theorem isSubhomogeneous_walkMap (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {start finish : V}
    (walk : G.Walk start finish) : IsSubhomogeneous (T.walkMap walk) := by
  induction walk with
  | nil => exact isSubhomogeneous_id
  | concat edge walk ih => exact (hsub edge).comp (hmono edge) ih

/-- Walk maps of a transport with continuous edge maps are continuous. -/
theorem continuous_walkMap (hcont : ∀ edge, Continuous (T.edgeMap edge)) {start finish : V}
    (walk : G.Walk start finish) : Continuous (T.walkMap walk) := by
  induction walk with
  | nil => exact continuous_id
  | concat edge walk ih => exact (hcont edge).comp ih

/-- **Up-closure of holonomy pre-fixed points.**  For a monotone transport with subhomogeneous edge
maps, every point above a positive value of a lax section is a pre-fixed point of every
holonomy at that vertex. -/
theorem holonomy_le_of_le (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {family : V → ℝ≥0∞}
    (hfamily : T.IsLaxSection family) {base : V} (hpos : 0 < family base)
    (cycle : G.Walk base base) {point : ℝ≥0∞} (hpoint : family base ≤ point) :
    T.holonomy cycle point ≤ point :=
  (isSubhomogeneous_walkMap hmono hsub cycle).apply_le_of_le hpos
    (hfamily.holonomy_le hmono cycle) hpoint

/-! ### Positivity reduction -/

/-- A nondecreasing, continuous, subhomogeneous edge map is positive on `(0, ∞]` or vanishes
there. -/
theorem pos_or_eq_bot_of_isSubhomogeneous (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (edge : E) :
    (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥ := by
  rcases (hsub edge).pos_or_eq_zero (hmono edge) (hcont edge).continuousAt with hpos | hzero
  · exact Or.inl hpos
  · exact Or.inr fun point _ => hzero point

/-- **Positivity reduction.**  For nondecreasing, continuous, subhomogeneous edge maps of
`[0, ∞]`, the vertices where the least lax majorant is positive form the least positivity-closed
set: the graph closure of the vertices with positive lower data or entered by an edge with
`T.edgeMap e 0 > 0`, under the edges whose maps are positive on `(0, ∞]`. -/
theorem isLeast_setOf_pos_leastLaxMajorant (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞) :
    IsLeast {S | T.IsPositivityClosed lower S} {vertex | 0 < T.leastLaxMajorant lower vertex} :=
  isLeast_setOf_bot_lt_leastLaxMajorant hmono
    (pos_or_eq_bot_of_isSubhomogeneous hmono hcont hsub) lower

/-- **The reduced transport.**  On the support of the least lax majorant, the least lax majorant
of the induced transport, with lower data receiving `T.edgeMap e 0` from every edge entering the
support, is the least lax majorant, and so is positive at every vertex. -/
theorem pos_leastLaxMajorant_induce (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞)
    (vertex : {vertex | 0 < T.leastLaxMajorant lower vertex}) :
    0 < (T.induce {vertex | 0 < T.leastLaxMajorant lower vertex}).leastLaxMajorant
      (T.inducedLower lower {vertex | 0 < T.leastLaxMajorant lower vertex}) vertex := by
  rw [leastLaxMajorant_induce hmono (pos_or_eq_bot_of_isSubhomogeneous hmono hcont hsub)
    (isLeast_setOf_pos_leastLaxMajorant hmono hcont hsub lower).1 vertex]
  exact vertex.2

/-! ### The decision theorem -/

/-- **The decision theorem for subhomogeneous networks.**  Let the edge maps of `T` be
nondecreasing, continuous, and subhomogeneous, and let the least lax majorant `x*` be positive at
every vertex.  Run backward relaxation from `level` at `finish` with the upper adjoints of the
edge maps lifted by an adjoined bottom element, the value `⊥` marking a level that no input
reaches.  Then `x* finish ≤ level` exactly when two consecutive rounds agree, at some round
before `card V`, at a family above the lower data. -/
theorem leastLaxMajorant_le_iff_of_isSubhomogeneous [Fintype V] [DecidableEq V]
    (hmono : T.IsMonotone) (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞)
    (hpos : ∀ vertex, 0 < T.leastLaxMajorant lower vertex) (finish : V) (level : ℝ≥0∞) :
    T.leastLaxMajorant lower finish ≤ level ↔
      ∃ rounds < Fintype.card V,
        backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map (T.edgeMap edge))) finish level
            (rounds + 1) =
          backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map (T.edgeMap edge))) finish level rounds ∧
        (fun vertex => (lower vertex : WithBot ℝ≥0∞)) ≤
          backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map (T.edgeMap edge))) finish level rounds :=
  leastLaxMajorant_le_iff_backwardRelaxation_withBot
    (fun edge => galoisConnection_withBotMap
      (preservesNonemptySSup_of_continuous (hmono edge) (hcont edge))) lower
    fun base cycle _ hpoint => holonomy_le_of_le hmono hsub
      (isLaxSection_leastLaxMajorant hmono lower) (hpos base) cycle hpoint

/-! ### Single-lasso generation -/

variable (T) in
/-- The threshold seed at a vertex: the lower data, joined, when the least lax majorant is
positive at the vertex, with the thresholds of the holonomies of the simple cycles based there. -/
def thresholdSeed (lower : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  lower vertex ⊔ ⨆ (cycle : G.Walk vertex vertex) (_ : cycle.IsSimpleCycle)
    (_ : 0 < T.leastLaxMajorant lower vertex), threshold (T.holonomy cycle)

/-- The threshold seed lies below the least lax majorant. -/
theorem thresholdSeed_le_leastLaxMajorant (hmono : T.IsMonotone) (lower : V → ℝ≥0∞)
    (vertex : V) : T.thresholdSeed lower vertex ≤ T.leastLaxMajorant lower vertex :=
  sup_le (le_leastLaxMajorant lower vertex) (iSup₂_le fun cycle _ => iSup_le fun hpos =>
    threshold_le hpos ((isLaxSection_leastLaxMajorant hmono lower).holonomy_le hmono cycle))

/-- On finitely many vertices and edges there are finitely many walks to a vertex visiting
pairwise distinct vertices, so finitely many values of a family transported along them. -/
theorem finite_walkMap_nodup [Finite V] [Finite E] (seed : V → ℝ≥0∞) (vertex : V) :
    {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      T.walkMap walk (seed start) = y}.Finite := by
  have := Fintype.ofFinite E
  set lists := {l : List E | l.length ≤ Fintype.card E}
  have hlists : lists.Finite := List.finite_length_le E _
  refine ((Set.finite_univ (α := V)).biUnion fun start _ => hlists.biUnion fun l _ =>
    (show {y | ∃ walk : G.Walk start vertex, walk.edges = l ∧
      T.walkMap walk (seed start) = y}.Subsingleton from ?_).finite).subset ?_
  · rintro _ ⟨walk, hl, rfl⟩ _ ⟨walk', hl', rfl⟩
    rw [EdgeGraph.Walk.ext (hl.trans hl'.symm)]
  · rintro _ ⟨start, walk, hnodup, rfl⟩
    exact Set.mem_biUnion (Set.mem_univ start)
      (Set.mem_biUnion (walk.edges_nodup_of_visited_nodup hnodup).length_le_card
        ⟨walk, rfl, rfl⟩)

/-- **Single-lasso generation with thresholds.**  Let the edge maps of `T` be nondecreasing,
continuous, and subhomogeneous, on finitely many vertices and edges.  At every vertex the least
lax majorant is the greatest threshold seed transported along a walk to the vertex visiting
pairwise distinct vertices; the empty walk is allowed. -/
theorem isGreatest_thresholdSeed [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞) (vertex : V) :
    IsGreatest {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        T.walkMap walk (T.thresholdSeed lower start) = y}
      (T.leastLaxMajorant lower vertex) := by
  set seed := T.thresholdSeed lower
  set cand : ∀ vertex : V, Set ℝ≥0∞ := fun vertex => {y | ∃ (start : V)
    (walk : G.Walk start vertex), walk.visited.Nodup ∧ T.walkMap walk (seed start) = y}
  have hlax := isLaxSection_leastLaxMajorant hmono lower
  have hupper : ∀ vertex, ∀ y ∈ cand vertex, y ≤ T.leastLaxMajorant lower vertex := by
    rintro vertex _ ⟨start, walk, -, rfl⟩
    exact (hmono.walkMap walk (thresholdSeed_le_leastLaxMajorant hmono lower start)).trans
      (hlax.walkMap_le hmono walk)
  have hnil : ∀ vertex, seed vertex ∈ cand vertex := fun vertex =>
    ⟨vertex, .nil, List.nodup_singleton _, rfl⟩
  set y : V → ℝ≥0∞ := fun vertex => sSup (cand vertex)
  have hmem : ∀ vertex, y vertex ∈ cand vertex := fun vertex =>
    Set.Nonempty.csSup_mem ⟨_, hnil vertex⟩ (finite_walkMap_nodup seed vertex)
  have hle : ∀ vertex, ∀ z ∈ cand vertex, z ≤ y vertex := fun vertex _ hz => le_sSup hz
  have hylax : T.IsLaxSection y := by
    intro edge
    obtain ⟨start, walk, hnodup, hwalk⟩ := hmem (G.source edge)
    rw [← hwalk]
    by_cases hvisit : G.target edge ∈ walk.visited
    · obtain ⟨first, second, hedges⟩ := walk.exists_split_of_mem_visited hvisit
      have hsplit : walk = first.append second := by
        ext1
        simp [hedges]
      have hnodup' := hnodup
      rw [hsplit, EdgeGraph.Walk.visited_append] at hnodup'
      have hfirst : first.visited.Nodup := hnodup'.sublist (List.sublist_append_left _ _)
      have hsecond : second.visited.Nodup := by
        rw [EdgeGraph.Walk.visited_eq_cons second] at hnodup' ⊢
        refine List.nodup_cons.2 ⟨fun hmem => ?_, hnodup'.sublist
          (List.sublist_append_right _ _)⟩
        exact List.disjoint_of_nodup_append hnodup' (first.finish_mem_visited) hmem
      set cycle := second.concat edge
      have hsimple : cycle.IsSimpleCycle := second.isSimpleCycle_concat hsecond
      set z := T.walkMap first (seed start)
      have hz : z ∈ cand (G.target edge) := ⟨start, first, hfirst, rfl⟩
      have hval : T.edgeMap edge (T.walkMap walk (seed start)) = T.holonomy cycle z := by
        rw [hsplit, walkMap_append]
        rfl
      rw [hval]
      rcases eq_or_ne (T.leastLaxMajorant lower (G.target edge)) 0 with hzero | hne
      · have hzle : z ≤ T.leastLaxMajorant lower (G.target edge) :=
          hupper _ z hz
        refine ((hmono.walkMap cycle hzle).trans (hlax.holonomy_le hmono cycle)).trans ?_
        rw [hzero]
        exact zero_le
      · have hpos := pos_iff_ne_zero.2 hne
        set π := threshold (T.holonomy cycle)
        have hπ : π ≤ y (G.target edge) := by
          refine le_trans ?_ (hle _ _ (hnil (G.target edge)))
          exact le_sup_of_le_right (le_iSup₂_of_le cycle hsimple (le_iSup_of_le hpos le_rfl))
        have hsubcycle := isSubhomogeneous_walkMap hmono hsub cycle
        rcases lt_or_ge π z with hlt | hge
        · exact (hsubcycle.apply_le_of_threshold_lt hlt).trans (hle _ _ hz)
        · exact ((hmono.walkMap cycle hge).trans (hsubcycle.apply_threshold_le
            (continuous_walkMap hcont cycle).continuousAt)).trans hπ
    · have hnodup' : (walk.concat edge).visited.Nodup := by
        rw [EdgeGraph.Walk.visited_concat, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        rintro rfl
        exact hvisit (hb ▸ ha)
      exact hle _ _ ⟨start, walk.concat edge, hnodup', rfl⟩
  have hylower : lower ≤ y := fun vertex =>
    (le_sup_left : lower vertex ≤ seed vertex).trans (hle _ _ (hnil vertex))
  have heq : T.leastLaxMajorant lower vertex = y vertex :=
    le_antisymm (leastLaxMajorant_le hylower hylax vertex) (sSup_le (hupper vertex))
  exact ⟨heq ▸ hmem vertex, hupper vertex⟩

/-- The threshold seed is the lower data, or the threshold of the holonomy of one simple cycle at
a vertex where the least lax majorant is positive. -/
theorem thresholdSeed_eq_or_exists [Finite V] [Finite E] (lower : V → ℝ≥0∞) (vertex : V) :
    T.thresholdSeed lower vertex = lower vertex ∨
      ∃ cycle : G.Walk vertex vertex, cycle.IsSimpleCycle ∧
        0 < T.leastLaxMajorant lower vertex ∧
        T.thresholdSeed lower vertex = threshold (T.holonomy cycle) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set S := {cycle : G.Walk vertex vertex | cycle.IsSimpleCycle}
  have hS : S.Finite := by
    refine ((List.finite_length_le E (Fintype.card V)).preimage
      fun _ _ _ _ h => EdgeGraph.Walk.ext h).subset fun cycle hcycle => ?_
    change cycle.edges.length ≤ _
    rw [EdgeGraph.Walk.edges_length]
    exact EdgeGraph.Walk.IsSimpleCycle.length_le_card hcycle
  by_cases hcase : S.Nonempty ∧ 0 < T.leastLaxMajorant lower vertex
  · obtain ⟨hne, hpos⟩ := hcase
    obtain ⟨cycle, hcycle, hmax⟩ :=
      Set.exists_max_image S (fun cycle => threshold (T.holonomy cycle)) hS hne
    have hsup : (⨆ (other : G.Walk vertex vertex) (_ : other.IsSimpleCycle)
        (_ : 0 < T.leastLaxMajorant lower vertex), threshold (T.holonomy other)) =
          threshold (T.holonomy cycle) :=
      le_antisymm (iSup₂_le fun other hother => iSup_le fun _ => hmax other hother)
        (le_iSup₂_of_le cycle hcycle (le_iSup_of_le hpos le_rfl))
    rcases le_total (lower vertex) (threshold (T.holonomy cycle)) with hle | hle
    · exact Or.inr ⟨cycle, hcycle, hpos, by rw [thresholdSeed, hsup, sup_eq_right.2 hle]⟩
    · exact Or.inl (by rw [thresholdSeed, hsup, sup_eq_left.2 hle])
  · refine Or.inl ?_
    rw [thresholdSeed, sup_eq_left]
    exact iSup₂_le fun cycle hcycle => iSup_le fun hpos => absurd ⟨⟨cycle, hcycle⟩, hpos⟩ hcase

open ConcaveCrossing in
/-- **Lassos of Möbius networks.**  Let the edge maps be nondecreasing, continuous maps of
`[0, ∞]` given on finite values by nonnegative Möbius matrices, on finitely many vertices and
edges.  At every vertex the least lax majorant is the walk map of a walk visiting pairwise
distinct vertices, applied to the lower data at its start, or to the threshold of the holonomy
of a simple cycle at its start.  That threshold is `∞`, or is a positive root of the fixed-point
quadratic of the walk label of the simple cycle, which is not the zero polynomial.  On finite
values the walk map is the linear-fractional map of the walk label
(`Maths.Transport.walkMap_ofMobius`). -/
theorem exists_lasso_of_isNonnegMobius [Finite V] [Finite E]
    {M : E → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : ∀ edge {x : ℝ}, 0 ≤ x →
      T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (mobius (M edge) x))
    (hmono : T.IsMonotone) (hcont : ∀ edge, Continuous (T.edgeMap edge)) (lower : V → ℝ≥0∞)
    (vertex : V) :
    ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      (T.walkMap walk (lower start) = T.leastLaxMajorant lower vertex ∨
        ∃ cycle : G.Walk start start, cycle.IsSimpleCycle ∧
          T.walkMap walk (threshold (T.holonomy cycle)) = T.leastLaxMajorant lower vertex ∧
          (threshold (T.holonomy cycle) = ∞ ∨
            0 < threshold (T.holonomy cycle) ∧ threshold (T.holonomy cycle) ≠ ∞ ∧
            InverseCoordinate.projectiveFixedPolynomial (walkLabel M cycle)
              (threshold (T.holonomy cycle)).toReal = 0 ∧
            (walkLabel M cycle 1 0 ≠ 0 ∨ walkLabel M cycle 1 1 ≠ walkLabel M cycle 0 0 ∨
              walkLabel M cycle 0 1 ≠ 0))) := by
  have hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge) := fun edge =>
    isSubhomogeneous_of_isNonnegMobius (hM edge) fun _ hx => hT edge hx
  have hconc := isConcaveOnFinite_ofMobius hM hT
  obtain ⟨start, walk, hnodup, hwalk⟩ := (isGreatest_thresholdSeed hmono hcont hsub lower vertex).1
  refine ⟨start, walk, hnodup, ?_⟩
  rcases thresholdSeed_eq_or_exists (T := T) lower start with hseed | ⟨cycle, hcycle, -, hseed⟩
  · exact Or.inl (hseed ▸ hwalk)
  rcases eq_or_ne (threshold (T.holonomy cycle)) 0 with hzero | hzero
  · refine Or.inl ?_
    have hlow : T.thresholdSeed lower start = lower start :=
      le_antisymm (by rw [hseed, hzero]; exact zero_le) le_sup_left
    rw [← hlow]
    exact hwalk
  refine Or.inr ⟨cycle, hcycle, hseed ▸ hwalk, ?_⟩
  rcases eq_or_ne (threshold (T.holonomy cycle)) ∞ with htop | htop
  · exact Or.inl htop
  refine Or.inr ⟨pos_iff_ne_zero.2 hzero, htop, threshold_isRoot_of_isNonnegMobius
    (isNonnegMobius_walkLabel hM cycle) (fun x hx => ?_)
    (continuous_walkMap hcont cycle).continuousAt (pos_iff_ne_zero.2 hzero) htop⟩
  rw [holonomy, hconc.walkMap_ofReal cycle hx, walkMap_ofMobius hM cycle hx]

end Transport

end Maths

end
