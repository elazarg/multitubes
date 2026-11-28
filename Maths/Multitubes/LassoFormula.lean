/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ConcaveBellman
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.List

/-!
# The lasso formula for Bellman fixed points

On fibers that are complete linear orders, with finitely many edges, let `y` be a fixed point
of the Bellman operator `Maths.Transport.bellman`.  At every vertex either `y` equals the lower
data or some incoming edge is tight.  Following tight edges backwards from a vertex `v` either
reaches a vertex where `y` equals the lower data, or closes up into a closed walk of tight
edges.  Pruning repeated vertices turns the first outcome into a tight walk visiting pairwise
distinct vertices, and the second into a tight simple cycle followed by such a walk to `v`.  So
`y v` is attained by a *lasso*: it is the lower data transported along a walk with distinct
vertices, or the value at the base of a simple cycle, a fixed point of its holonomy, transported
along a walk with distinct vertices.

For a transport with fibers `[0, ∞]`, concave on finite values, in which the real holonomy `h`
of every simple cycle has `0 < h 0`, the holonomy of a simple cycle has at most one finite fixed
point, and this point lies below every pre-fixed point.  The lasso values at `v` are then all
below `y v` for a finite fixed point `y`, which is therefore their maximum: **the lasso formula**
`y v = max (max_P walkMap P (lower (start P)), max_{C, P} walkMap P (p_C))`, where `P` runs over
walks to `v` with pairwise distinct vertices and `p_C` is the finite fixed point of the holonomy
of a simple cycle `C` at the start of `P`.  On finitely many vertices and edges the lasso values
form a finite set, so a finite Bellman fixed point is a finite maximum of walk values.

## Main definitions

* `Maths.Transport.lassoValues`: the walk values from the lower data along walks visiting
  pairwise distinct vertices, and from finite holonomy fixed points of simple cycles along such
  walks.

## Main results

* `Maths.Transport.exists_lasso_of_bellman_eq`: **attaining lassos**, every value of a Bellman
  fixed point is carried along tight edges from the lower data or from a tight simple cycle.
* `Maths.Transport.mem_lassoValues_of_bellman_eq`: a Bellman fixed point that is nowhere `⊤`
  takes lasso values.
* `Maths.Transport.IsConcaveOnFinite.holonomy_ofReal_eq_iff`: finite holonomy fixed points are
  the nonnegative fixed points of the real holonomy.
* `Maths.Transport.IsConcaveOnFinite.le_of_holonomy_eq_of_holonomy_le`: a finite holonomy fixed
  point lies below every holonomy pre-fixed point when the real holonomy is positive at `0`.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues`: **the lasso formula**.
* `Maths.Transport.IsConcaveOnFinite.finite_lassoValues`: on finitely many vertices and edges the
  lasso values form a finite set.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues_of_mobius`: the lasso formula for
  Möbius networks whose simple cycles have walk labels with positive upper right entry.

## Implementation notes

The two pruning lemmas are statements of the walk calculus and involve no transport.  Finiteness
of the vertex type is used only for the finiteness of the set of lasso values; the attaining
lasso and the lasso formula need finitely many edges alone.

## Tags

Bellman operator, fixed point, lasso, simple cycle, tight edge, standard interference function,
max-coupled network, concave map, Möbius transformation
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

variable {V : Type uV} {E : Type uE}

namespace Transport

section CompleteLinearOrder

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}
variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

/-- **Attaining lassos.**  On chains with finitely many edges, let `family` be a fixed point of
the Bellman operator.  At every vertex, either `family` is the lower data at the start of a
walk with pairwise distinct vertices and tight edges, along which the lower data there is carried
to the value of `family`; or there is a tight simple cycle whose holonomy fixes the value of
`family` at its base, and a walk with pairwise distinct vertices and tight edges from that base,
along which this value is carried to the value of `family`.  No monotonicity is needed. -/
theorem exists_lasso_of_bellman_eq [Finite E] {lower family : ∀ vertex, Fiber vertex}
    (hfamily : T.bellman lower family = family) (vertex : V) :
    (∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        (∀ edge ∈ walk.edges, T.IsTightAt family edge) ∧ family start = lower start ∧
        T.walkMap walk (lower start) = family vertex) ∨
      ∃ (base : V) (cycle : G.Walk base base) (walk : G.Walk base vertex),
        cycle.IsSimpleCycle ∧ walk.visited.Nodup ∧
        (∀ edge ∈ cycle.edges, T.IsTightAt family edge) ∧
        (∀ edge ∈ walk.edges, T.IsTightAt family edge) ∧
        T.holonomy cycle (family base) = family base ∧
        T.walkMap walk (family base) = family vertex := by
  by_cases hfloor : ∃ start, (∃ walk : G.Walk start vertex,
      ∀ edge ∈ walk.edges, T.IsTightAt family edge) ∧ family start = lower start
  · obtain ⟨start, ⟨walk, hwalk⟩, hstart⟩ := hfloor
    obtain ⟨pruned, hnodup, hsub⟩ := walk.exists_visited_nodup_subset
    have htight : ∀ edge ∈ pruned.edges, T.IsTightAt family edge := fun edge hedge =>
      hwalk edge (hsub hedge)
    refine Or.inl ⟨start, pruned, hnodup, htight, hstart, ?_⟩
    rw [← hstart]
    exact walkMap_eq_of_forall_isTightAt pruned htight
  push Not at hfloor
  have hstep : ∀ middle, (∃ walk : G.Walk middle vertex,
      ∀ edge ∈ walk.edges, T.IsTightAt family edge) →
      ∃ edge, G.target edge = middle ∧ T.IsTightAt family edge ∧
        ∃ walk : G.Walk (G.source edge) vertex, ∀ e ∈ walk.edges, T.IsTightAt family e := by
    rintro middle ⟨walk, hwalk⟩
    obtain ⟨edge, rfl, htight⟩ :=
      exists_isTightAt_of_bellman_eq hfamily (hfloor middle ⟨walk, hwalk⟩)
    refine ⟨edge, rfl, htight, (EdgeGraph.Walk.singleton edge).append walk, fun e he => ?_⟩
    rw [EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges_singleton, List.singleton_append,
      List.mem_cons] at he
    rcases he with rfl | he
    · exact htight
    · exact hwalk e he
  obtain ⟨base, ⟨walk, hwalk⟩, cycle, hpos, hcycle⟩ :=
    EdgeGraph.exists_closedWalk_of_forall_exists_incoming
      (P := fun middle => ∃ walk : G.Walk middle vertex,
        ∀ edge ∈ walk.edges, T.IsTightAt family edge)
      (Q := T.IsTightAt family) hstep ⟨.nil, by simp⟩
  obtain ⟨simpleBase, simple, back, hsimple, hsub, hback⟩ := cycle.exists_isSimpleCycle_subset hpos
  obtain ⟨pruned, hnodup, hsub'⟩ := (back.append walk).exists_visited_nodup_subset
  have hsimpleTight : ∀ edge ∈ simple.edges, T.IsTightAt family edge := fun edge hedge =>
    hcycle edge (hsub hedge)
  have hprunedTight : ∀ edge ∈ pruned.edges, T.IsTightAt family edge := by
    intro edge hedge
    have hmem := hsub' hedge
    rw [EdgeGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hcycle edge (hback hmem)
    · exact hwalk edge hmem
  exact Or.inr ⟨simpleBase, simple, pruned, hsimple, hnodup, hsimpleTight, hprunedTight,
    walkMap_eq_of_forall_isTightAt simple hsimpleTight,
    walkMap_eq_of_forall_isTightAt pruned hprunedTight⟩

variable (T) in
/-- The lasso values at a vertex: the lower data at the start of a walk to the vertex visiting
pairwise distinct vertices, transported along the walk; and a fixed point other than `⊤` of the
holonomy of a simple cycle at the start of such a walk, transported along the walk. -/
def lassoValues (lower : ∀ vertex, Fiber vertex) (vertex : V) : Set (Fiber vertex) :=
  {x | (∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      T.walkMap walk (lower start) = x) ∨
    ∃ (base : V) (cycle : G.Walk base base) (walk : G.Walk base vertex) (point : Fiber base),
      cycle.IsSimpleCycle ∧ walk.visited.Nodup ∧ point ≠ ⊤ ∧ T.holonomy cycle point = point ∧
      T.walkMap walk point = x}

/-- On chains with finitely many edges, a Bellman fixed point that is nowhere `⊤` takes lasso
values at every vertex. -/
theorem mem_lassoValues_of_bellman_eq [Finite E] {lower family : ∀ vertex, Fiber vertex}
    (hfamily : T.bellman lower family = family) (hfin : ∀ vertex, family vertex ≠ ⊤)
    (vertex : V) : family vertex ∈ T.lassoValues lower vertex := by
  rcases exists_lasso_of_bellman_eq hfamily vertex with
    ⟨start, walk, hnodup, -, -, hvalue⟩ |
      ⟨base, cycle, walk, hsimple, hnodup, -, -, hfixed, hvalue⟩
  · exact Or.inl ⟨start, walk, hnodup, hvalue⟩
  · exact Or.inr ⟨base, cycle, walk, family base, hsimple, hnodup, hfin base, hfixed, hvalue⟩

end CompleteLinearOrder

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E}

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-- Finite fixed points of a holonomy on `[0, ∞]` are the nonnegative fixed points of the real
holonomy. -/
theorem holonomy_ofReal_eq_iff (hT : IsConcaveOnFinite T R) {base : V}
    (cycle : G.Walk base base) {p : ℝ} (hp : 0 ≤ p) :
    T.holonomy cycle (ENNReal.ofReal p) = ENNReal.ofReal p ↔ R.holonomy cycle p = p := by
  rw [holonomy, hT.walkMap_ofReal cycle hp,
    ENNReal.ofReal_eq_ofReal_iff ((hT.isConcaveMonotoneSelfMap_walkMap cycle).mapsTo hp) hp,
    holonomy]

/-- **Holonomy fixed points below pre-fixed points.**  If the real holonomy of a closed walk is
positive at `0`, then every fixed point other than `∞` of its holonomy on `[0, ∞]` lies below
every pre-fixed point.  In particular the holonomy has at most one fixed point other than
`∞`. -/
theorem le_of_holonomy_eq_of_holonomy_le (hT : IsConcaveOnFinite T R) {base : V}
    (cycle : G.Walk base base) (h0 : 0 < R.holonomy cycle 0) {point other : ℝ≥0∞}
    (hpoint : point ≠ ⊤) (hfixed : T.holonomy cycle point = point)
    (hother : T.holonomy cycle other ≤ other) : point ≤ other := by
  rcases eq_or_ne other ⊤ with htop | htop
  · rw [htop]
    exact le_top
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hp : 0 ≤ point.toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ other.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hpoint, hT.holonomy_ofReal_eq_iff cycle hp] at hfixed
  rw [← ENNReal.ofReal_toReal htop, holonomy, hT.walkMap_ofReal cycle hq,
    ENNReal.ofReal_le_ofReal_iff hq] at hother
  rw [← ENNReal.ofReal_toReal hpoint, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal
    (le_of_le_apply_of_apply_le hcycle.concaveOn h0 hfixed.ge hq hother)

/-- **The lasso formula.**  Let `T` be a monotone transport with fibers `[0, ∞]`, concave on
finite values, with finitely many edges, in which the real holonomy of every simple cycle is
positive at `0`.  Then at every vertex a finite Bellman fixed point is the greatest lasso
value: the greatest of the lower data transported along walks visiting pairwise distinct
vertices, and of the finite holonomy fixed points of simple cycles transported along such
walks. -/
theorem isGreatest_lassoValues [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      0 < R.holonomy cycle 0)
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (vertex : V) : IsGreatest (T.lassoValues lower vertex) (y vertex) := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy.le
  refine ⟨mem_lassoValues_of_bellman_eq hy hyfin vertex, ?_⟩
  rintro x (⟨start, walk, -, rfl⟩ | ⟨base, cycle, walk, point, hsimple, -, hpoint, hfixed, rfl⟩)
  · exact (hmono.walkMap walk (hlower start)).trans (hlax.walkMap_le hmono walk)
  · have hle : point ≤ y base := hT.le_of_holonomy_eq_of_holonomy_le cycle
      (hcycle base cycle hsimple) hpoint hfixed (hlax.holonomy_le hmono cycle)
    exact (hmono.walkMap walk hle).trans (hlax.walkMap_le hmono walk)

/-- **Finitely many lasso values.**  On finitely many vertices and edges, if the real holonomy
of every simple cycle is positive at `0`, the lasso values at a vertex form a finite set: there
are finitely many walks visiting pairwise distinct vertices and finitely many simple cycles,
and each holonomy has at most one fixed point other than `∞`. -/
theorem finite_lassoValues [Finite V] [Finite E] (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      0 < R.holonomy cycle 0)
    (lower : V → ℝ≥0∞) (vertex : V) : (T.lassoValues lower vertex).Finite := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set lists := {l : List E | l.length ≤ Fintype.card V + Fintype.card E}
  have hlists : lists.Finite := List.finite_length_le E _
  have hwalk : ∀ {start : V} (walk : G.Walk start vertex), walk.visited.Nodup →
      walk.edges ∈ lists := fun walk hnodup =>
    (walk.edges_nodup_of_visited_nodup hnodup).length_le_card.trans (Nat.le_add_left _ _)
  have hfloor : {x | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      T.walkMap walk (lower start) = x}.Finite := by
    refine ((finite_univ (α := V)).biUnion fun start _ => hlists.biUnion fun l _ =>
      (show {x | ∃ walk : G.Walk start vertex, walk.edges = l ∧
        T.walkMap walk (lower start) = x}.Subsingleton from ?_).finite).subset ?_
    · rintro _ ⟨walk, hl, rfl⟩ _ ⟨walk', hl', rfl⟩
      rw [EdgeGraph.Walk.ext (hl.trans hl'.symm)]
    · rintro _ ⟨start, walk, hnodup, rfl⟩
      exact mem_biUnion (mem_univ start)
        (mem_biUnion (hwalk walk hnodup) ⟨walk, rfl, rfl⟩)
  have hseed : {x | ∃ (base : V) (cycle : G.Walk base base) (walk : G.Walk base vertex)
      (point : ℝ≥0∞), cycle.IsSimpleCycle ∧ walk.visited.Nodup ∧ point ≠ ⊤ ∧
      T.holonomy cycle point = point ∧ T.walkMap walk point = x}.Finite := by
    refine ((finite_univ (α := V)).biUnion fun base _ => hlists.biUnion fun l _ =>
      hlists.biUnion fun l' _ => (show {x | ∃ (cycle : G.Walk base base)
        (walk : G.Walk base vertex) (point : ℝ≥0∞), cycle.IsSimpleCycle ∧ cycle.edges = l ∧
        walk.edges = l' ∧ point ≠ ⊤ ∧ T.holonomy cycle point = point ∧
        T.walkMap walk point = x}.Subsingleton from ?_).finite).subset ?_
    · rintro _ ⟨cycle, walk, point, hsimple, hl, hl', hpoint, hfixed, rfl⟩ _
        ⟨cycle', walk', point', -, hm, hm', hpoint', hfixed', rfl⟩
      obtain rfl := EdgeGraph.Walk.ext (hl.trans hm.symm)
      obtain rfl := EdgeGraph.Walk.ext (hl'.trans hm'.symm)
      have h0 := hcycle base cycle hsimple
      rw [le_antisymm (hT.le_of_holonomy_eq_of_holonomy_le cycle h0 hpoint hfixed hfixed'.le)
        (hT.le_of_holonomy_eq_of_holonomy_le cycle h0 hpoint' hfixed' hfixed.le)]
    · rintro _ ⟨base, cycle, walk, point, hsimple, hnodup, hpoint, hfixed, rfl⟩
      have hlength : cycle.edges ∈ lists := by
        change cycle.edges.length ≤ _
        rw [EdgeGraph.Walk.edges_length]
        exact hsimple.length_le_card.trans (Nat.le_add_right _ _)
      exact mem_biUnion (mem_univ base) (mem_biUnion hlength (mem_biUnion (hwalk walk hnodup)
        ⟨cycle, walk, point, hsimple, rfl, rfl, hpoint, hfixed, rfl⟩))
  exact (hfloor.union hseed).subset fun x hx => hx

/-- **The lasso formula for Möbius networks.**  Let the edge maps be monotone maps of `[0, ∞]`
given on finite values by nonnegative Möbius matrices, with finitely many edges, and suppose the
walk label of every simple cycle has positive upper right entry.  Then at every vertex a finite
Bellman fixed point is the greatest lasso value. -/
theorem isGreatest_lassoValues_of_mobius [Finite E] {M : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M))
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      0 < walkLabel M cycle 0 1)
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (vertex : V) : IsGreatest (T.lassoValues lower vertex) (y vertex) := by
  refine hT.isGreatest_lassoValues hmono (fun base cycle hsimple => ?_) hy hyfin vertex
  rw [holonomy_ofMobius hM cycle le_rfl]
  exact (isNonnegMobius_walkLabel hM cycle).mobius_zero_pos_iff.2 (hcycle base cycle hsimple)

end IsConcaveOnFinite

end Transport

end Maths
