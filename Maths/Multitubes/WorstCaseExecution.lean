/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.SubhomogeneousNetwork
public import Maths.Recursion.UpperClampedLine

/-!
# Worst-case executions and certificates for least lax majorants

Let `T` be a transport with fibers `[0, ∞]` and nondecreasing edge maps, with lower data `lower`,
and let `x*` be the least lax majorant.  A *seed value* at a vertex `s` is a value that every lax
section above the lower data dominates at `s`, for a reason that can be checked locally: the
lower data at `s`, the value at `0` of an edge map entering `s`, or the threshold of the holonomy
of a closed walk based at `s` when an *activating entry* exists, a walk into `s` carrying the
lower data at its start to a positive value.  A *worst-case execution* attaining a value `r` at
`v` is a walk from a vertex carrying a seed value to `v` whose walk map carries the seed value to
`r`.

**Certificates.**  A family `r` that is a lax section above the lower data, which is checked by
substitution, and that is attained at every vertex by a worst-case execution, is the least lax
majorant (`Maths.Transport.eq_leastLaxMajorant_of_hasWorstCaseExecution`).  No hypothesis on the
edge maps beyond monotonicity is needed: a seed value is a lower bound for every lax section above
the lower data, and the walk map carries it below the value of that section at `v`.  Conversely,
for nondecreasing, continuous, subhomogeneous edge maps on finitely many vertices and edges, every
value of `x*` is attained by a worst-case execution along a walk visiting pairwise distinct
vertices (`Maths.Transport.exists_worstCaseExecution_leastLaxMajorant`), so the certificate is
complete.  This combines single-lasso generation with thresholds with *activation*: a vertex
where `x*` is positive has an activating entry (`Maths.Transport.exists_activatingEntry`).

**Tight executions.**  For the same edge maps, every vertex is reached from a *tight seed* of
`x*` along a walk of edges tight at `x*` visiting pairwise distinct vertices
(`Maths.Transport.exists_tight_worstCaseExecution`).  A tight seed is a vertex where the lower data
attains `x*`, a vertex where `x*` is `∞`, or the base `c` of a simple cycle of tight edges whose
vertices carry positive finite values of `x*` and whose holonomy has threshold `x* c`.  The walk
map then carries the value of `x*` at the seed to its value at the end.  The proof argues by
contradiction on the set `U` of vertices not so reached.  At a vertex `c` of `U` minimal for
reachability along the tight edges inside `U`, every lasso of the transport restricted to these
edges, with lower data `θ * x*` for `θ < 1`, lies strictly below `x* c`: its seed lies below `x*`,
because a cycle threshold equal to `x*` would be a tight seed, and its walk map stays below `x*`,
because an edge reaching `x*` at its target from an input below `x*` at its source closes, with a
return walk, a simple cycle whose threshold is the value of `x*` at its base.  The least lax
majorant of the restriction, used on `U` with `x*` outside, is then a lax section above the lower
data for `θ` close to `1`, and it lies below `x*` at `c`.  Edges whose maps are constant are not
needed as seeds.  A *neutral closed walk*, with holonomy the
identity near the value of `x*`, is the case that rules out tracing tight edges backwards from an
arbitrary vertex: it closes a tight simple cycle whose threshold lies below the value of `x*`.

**Unbounded values.**  When the lower data are finite and the edge maps send finite values to
finite values, every vertex where `x*` is `∞` is reached, along a walk of edges with
`T.edgeMap e ∞ = ∞` through vertices where `x*` is `∞`, from the base of a simple cycle of such
edges whose holonomy has threshold `∞`, and that base has an activating entry
(`Maths.Transport.exists_unbounded_worstCaseExecution`).  For upper-clamped affine edge maps
`y ↦ min cap (shift + slope * y)` the edges with `T.edgeMap e ∞ = ∞` are the uncapped edges of
positive slope, and a closed walk of them has threshold `∞` exactly when it amplifies: the slope of
its composite exceeds `1`, or equals `1` with a positive shift
(`Maths.Transport.exists_amplifying_of_upperClamped`).

## Main definitions

* `Maths.Transport.HasActivatingEntry`: a walk into a vertex carrying the lower data at its start
  to a positive value.
* `Maths.Transport.IsSeedValue`: the lower data, the value at `0` of an entering edge map, or the
  threshold of the holonomy of a closed walk at a vertex with an activating entry.
* `Maths.Transport.HasWorstCaseExecution`: a seed value carried to a given value by a walk map.
* `Maths.Transport.IsTightSeed`: the seeds of tight worst-case executions of a family.
* `Maths.Transport.walkLine`: the coefficients of a walk of upper-clamped affine edge maps.

## Main results

* `Maths.Transport.HasActivatingEntry.pos`: an activating entry forces positivity of every lax
  section above the lower data.
* `Maths.Transport.exists_activatingEntry`: **activation**, a positive value of the least lax
  majorant has an activating entry.
* `Maths.Transport.IsSeedValue.le` and `Maths.Transport.HasWorstCaseExecution.le`: **soundness of
  the seeds**.
* `Maths.Transport.eq_leastLaxMajorant_of_hasWorstCaseExecution`: **the certificate theorem**.
* `Maths.Transport.exists_worstCaseExecution_leastLaxMajorant` and
  `Maths.Transport.eq_leastLaxMajorant_iff_hasWorstCaseExecution`: completeness of the
  certificates.
* `Maths.Transport.exists_tight_worstCaseExecution`: **tight worst-case executions**.
* `Maths.Transport.exists_unbounded_worstCaseExecution`: **unbounded values** come from simple
  cycles with threshold `∞`.
* `Maths.Transport.IsTightSeed.isSeedValue` and `Maths.Transport.exists_tight_seedValue`:
  **tight certificates**, every vertex is reached along tight edges from a vertex where the
  least lax majorant is a seed value.
* `Maths.Transport.walkMap_eq_apply_walkLine`,
  `Maths.Transport.threshold_holonomy_eq_of_upperClamped`: walk maps and cycle thresholds of
  upper-clamped affine transports, computed from the walk coefficients.
* `Maths.Transport.hypotheses_of_upperClamped`,
  `Maths.Transport.exists_tight_seedValue_of_upperClamped` and
  `Maths.Transport.exists_amplifying_of_upperClamped`: tight certificates and amplifying cycles
  for upper-clamped affine transports.

## Implementation notes

The statements about walks of an edge subgraph, `Maths.EdgeGraph.Walk.exists_ofRestrictEdges_eq`,
`Maths.EdgeGraph.Walk.visited_ofRestrictEdges` and
`Maths.EdgeGraph.Walk.IsSimpleCycle.ofRestrictEdges`, and the lemmas
`Maths.EdgeGraph.Walk.source_mem_visited_of_mem_edges` and
`Maths.EdgeGraph.Walk.forall_mem_visited_of_finish` involve no transport.

## Tags

worst-case execution, certificate, seed, least fixed point, threshold, tight edge, lasso,
loop residue, two variables per inequality, switched system, least invariant radius
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace EdgeGraph.Walk

variable {G : EdgeGraph V E} {start finish : V}

/-- A walk of the ambient graph whose edges lie in a set is read from a walk of the edge
subgraph. -/
theorem exists_ofRestrictEdges_eq {S : Set E} (walk : G.Walk start finish)
    (hmem : ∀ e ∈ walk.edges, e ∈ S) :
    ∃ lift : (G.restrictEdges S).Walk start finish, lift.ofRestrictEdges = walk := by
  induction walk with
  | nil => exact ⟨.nil, rfl⟩
  | concat edge walk ih =>
      obtain ⟨lift, hlift⟩ := ih fun e he => hmem e (by simp [he])
      refine ⟨lift.concat (G := G.restrictEdges S) ⟨edge, hmem edge (by simp)⟩, ?_⟩
      subst hlift
      rfl

/-- Reading a walk of an edge subgraph in the ambient graph keeps its visited vertices. -/
@[simp] theorem visited_ofRestrictEdges {S : Set E}
    (walk : (G.restrictEdges S).Walk start finish) :
    walk.ofRestrictEdges.visited = walk.visited := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      change (walk.ofRestrictEdges.concat edge.1).visited = _
      rw [visited_concat, visited_concat, ih]

/-- A simple cycle of an edge subgraph is a simple cycle of the ambient graph. -/
theorem IsSimpleCycle.ofRestrictEdges {S : Set E} {base : V}
    {cycle : (G.restrictEdges S).Walk base base} (hcycle : cycle.IsSimpleCycle) :
    cycle.ofRestrictEdges.IsSimpleCycle := by
  refine ⟨by simpa using hcycle.1, fun vertex before inner after hedges hinner hrest => ?_⟩
  have hmem : ∀ e ∈ cycle.ofRestrictEdges.edges, e ∈ S := by
    intro e he
    rw [edges_ofRestrictEdges] at he
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact e'.2
  obtain ⟨before', hbefore⟩ := exists_ofRestrictEdges_eq before fun e he =>
    hmem e (by rw [hedges]; simp [he])
  obtain ⟨inner', hinner'⟩ := exists_ofRestrictEdges_eq inner fun e he =>
    hmem e (by rw [hedges]; simp [he])
  obtain ⟨after', hafter⟩ := exists_ofRestrictEdges_eq after fun e he =>
    hmem e (by rw [hedges]; simp [he])
  refine hcycle.2 vertex before' inner' after' ?_ ?_ ?_
  · apply List.map_injective_iff.2 Subtype.val_injective
    rw [List.map_append, List.map_append, ← edges_ofRestrictEdges, ← edges_ofRestrictEdges,
      ← edges_ofRestrictEdges, ← edges_ofRestrictEdges, hbefore, hinner', hafter, hedges]
  · rw [← length_ofRestrictEdges, hinner']
    exact hinner
  · rw [← length_ofRestrictEdges, ← length_ofRestrictEdges, hbefore, hafter]
    exact hrest

/-- An edge used by a walk has its source among the walk's visited vertices. -/
theorem source_mem_visited_of_mem_edges (walk : G.Walk start finish) {edge : E}
    (hmem : edge ∈ walk.edges) : G.source edge ∈ walk.visited := by
  induction walk with
  | nil => simp at hmem
  | concat e walk ih =>
      rw [edges_concat, List.mem_append, List.mem_singleton] at hmem
      rw [visited_concat]
      rcases hmem with hmem | rfl
      · exact List.mem_append_left _ (ih hmem)
      · exact List.mem_append_left _ walk.finish_mem_visited

/-- A vertex property propagating backwards along every edge of a walk, from target to source,
and holding at the finish, holds at every visited vertex. -/
theorem forall_mem_visited_of_finish {P : V → Prop} (walk : G.Walk start finish)
    (hedge : ∀ edge ∈ walk.edges, P (G.target edge) → P (G.source edge)) (hfinish : P finish) :
    ∀ vertex ∈ walk.visited, P vertex := by
  induction walk with
  | nil =>
      intro vertex hvertex
      rw [visited_nil, List.mem_singleton] at hvertex
      exact hvertex ▸ hfinish
  | concat edge walk ih =>
      intro vertex hvertex
      rw [visited_concat, List.mem_append, List.mem_singleton] at hvertex
      rcases hvertex with hvertex | rfl
      · exact ih (fun e he => hedge e (by simp [he])) (hedge edge (by simp) hfinish) vertex
          hvertex
      · exact hfinish

end EdgeGraph.Walk

namespace Transport

open Subhomogeneous Filter Topology
open scoped ENNReal

variable {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

/-! ### Seeds and worst-case executions -/

section Executions

variable (T)

/-- An activating entry of a vertex: a walk into it whose walk map carries the lower data at its
start to a positive value.  A walk from a vertex with positive lower data, or starting with an
edge positive at `0`, through edges positive on positive inputs, is one. -/
def HasActivatingEntry (lower : V → ℝ≥0∞) (vertex : V) : Prop :=
  ∃ (start : V) (entry : G.Walk start vertex), 0 < T.walkMap entry (lower start)

/-- A seed value at a vertex: the lower data there, the value at `0` of the map of an edge
entering it, or, when the vertex has an activating entry, the threshold of the holonomy of a
closed walk based there. -/
def IsSeedValue (lower : V → ℝ≥0∞) (vertex : V) (value : ℝ≥0∞) : Prop :=
  value = lower vertex ∨ (∃ edge, G.target edge = vertex ∧ value = T.edgeMap edge 0) ∨
    T.HasActivatingEntry lower vertex ∧
      ∃ cycle : G.Walk vertex vertex, value = threshold (T.holonomy cycle)

/-- A worst-case execution attaining `value` at `vertex`: a walk to `vertex` from a vertex
carrying a seed value, whose walk map carries the seed value to `value`. -/
def HasWorstCaseExecution (lower : V → ℝ≥0∞) (vertex : V) (value : ℝ≥0∞) : Prop :=
  ∃ (start : V) (seed : ℝ≥0∞) (walk : G.Walk start vertex),
    T.IsSeedValue lower start seed ∧ T.walkMap walk seed = value

variable {T}

/-- An activating entry makes every lax section above the lower data positive at the vertex. -/
theorem HasActivatingEntry.pos (hmono : T.IsMonotone) {lower family : V → ℝ≥0∞}
    (hlower : lower ≤ family) (hfamily : T.IsLaxSection family) {vertex : V}
    (hentry : T.HasActivatingEntry lower vertex) : 0 < family vertex :=
  let ⟨start, entry, hpos⟩ := hentry
  hpos.trans_le ((hmono.walkMap entry (hlower start)).trans (hfamily.walkMap_le hmono entry))

/-- **Soundness of the seeds.**  A seed value at a vertex lies below every lax section above the
lower data there.  For a threshold this uses that the section is positive at the base, by the
activating entry, and that its value there is a pre-fixed point of the holonomy. -/
theorem IsSeedValue.le (hmono : T.IsMonotone) {lower family : V → ℝ≥0∞}
    (hlower : lower ≤ family) (hfamily : T.IsLaxSection family) {vertex : V} {value : ℝ≥0∞}
    (hseed : T.IsSeedValue lower vertex value) : value ≤ family vertex := by
  rcases hseed with rfl | ⟨edge, rfl, rfl⟩ | ⟨hentry, cycle, rfl⟩
  · exact hlower _
  · exact (hmono edge zero_le).trans (hfamily edge)
  · exact threshold_le (hentry.pos hmono hlower hfamily) (hfamily.holonomy_le hmono cycle)

/-- A value attained by a worst-case execution lies below every lax section above the lower
data. -/
theorem HasWorstCaseExecution.le (hmono : T.IsMonotone) {lower family : V → ℝ≥0∞}
    (hlower : lower ≤ family) (hfamily : T.IsLaxSection family) {vertex : V} {value : ℝ≥0∞}
    (hexec : T.HasWorstCaseExecution lower vertex value) : value ≤ family vertex := by
  obtain ⟨start, seed, walk, hseed, rfl⟩ := hexec
  exact (hmono.walkMap walk (hseed.le hmono hlower hfamily)).trans
    (hfamily.walkMap_le hmono walk)

/-- **The certificate theorem.**  For nondecreasing edge maps, a lax section above the lower data
whose value at every vertex is attained by a worst-case execution is the least lax majorant.
Both hypotheses are checked from the data: laxity by substitution, and each execution by
evaluating its walk map at its seed value. -/
theorem eq_leastLaxMajorant_of_hasWorstCaseExecution (hmono : T.IsMonotone)
    {lower family : V → ℝ≥0∞} (hlower : lower ≤ family) (hfamily : T.IsLaxSection family)
    (hexec : ∀ vertex, T.HasWorstCaseExecution lower vertex (family vertex)) :
    family = T.leastLaxMajorant lower :=
  le_antisymm
    (fun vertex => (hexec vertex).le hmono (le_leastLaxMajorant lower)
      (isLaxSection_leastLaxMajorant hmono lower))
    (leastLaxMajorant_le hlower hfamily)

/-- **Activation.**  For nondecreasing subhomogeneous edge maps continuous at `∞`, a vertex where
the least lax majorant is positive has an activating entry.  No finiteness is needed: the family
equal to the least lax majorant at the vertices with an activating entry and to `0` elsewhere is a
lax section above the lower data, since an edge map vanishing at one positive input vanishes
identically. -/
theorem exists_activatingEntry (hmono : T.IsMonotone)
    (hcont : ∀ edge, ContinuousAt (T.edgeMap edge) ∞)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞) {vertex : V}
    (hpos : 0 < T.leastLaxMajorant lower vertex) : T.HasActivatingEntry lower vertex := by
  classical
  set x := T.leastLaxMajorant lower
  set y : V → ℝ≥0∞ := fun v => if T.HasActivatingEntry lower v then x v else 0
  have hylower : lower ≤ y := by
    intro v
    by_cases hv : T.HasActivatingEntry lower v
    · simp only [y, ite_eq_left hv]
      exact le_leastLaxMajorant lower v
    · simp only [y, ite_eq_right hv]
      exact not_lt.1 fun hlt => hv ⟨v, .nil, hlt⟩
  have hylax : T.IsLaxSection y := by
    intro edge
    by_cases htarget : T.HasActivatingEntry lower (G.target edge)
    · simp only [y, ite_eq_left htarget]
      refine (hmono edge ?_).trans (isLaxSection_leastLaxMajorant hmono lower edge)
      by_cases hsource : T.HasActivatingEntry lower (G.source edge)
      · simp only [ite_eq_left hsource]
        exact le_rfl
      · simp only [ite_eq_right hsource]
        exact zero_le
    · simp only [y, ite_eq_right htarget]
      refine le_of_eq ?_
      by_cases hsource : T.HasActivatingEntry lower (G.source edge)
      · obtain ⟨start, entry, hentry⟩ := hsource
        rcases (hsub edge).pos_or_eq_zero (hmono edge) (hcont edge) with
          hposMap | hzero
        · exact absurd ⟨start, entry.concat edge, hposMap _ hentry⟩ htarget
        · exact hzero _
      · simp only [ite_eq_right hsource]
        refine le_antisymm ((hmono edge (zero_le (a := lower (G.source edge)))).trans ?_) zero_le
        exact not_lt.1 fun hlt => htarget ⟨G.source edge, .singleton edge, hlt⟩
  have hle := leastLaxMajorant_le hylower hylax vertex
  by_contra hnot
  simp only [y, ite_eq_right hnot] at hle
  exact hpos.ne' (le_antisymm hle zero_le)

/-- **Completeness of the certificates.**  For nondecreasing, continuous, subhomogeneous edge maps
on finitely many vertices and edges, the value of the least lax majorant at every vertex is
attained by a worst-case execution along a walk visiting pairwise distinct vertices, whose seed
value is the lower data or the threshold of the holonomy of a simple cycle. -/
theorem exists_worstCaseExecution_leastLaxMajorant [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞) (vertex : V) :
    ∃ (start : V) (seed : ℝ≥0∞) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      (seed = lower start ∨ T.HasActivatingEntry lower start ∧
        ∃ cycle : G.Walk start start, cycle.IsSimpleCycle ∧
          seed = threshold (T.holonomy cycle)) ∧
      T.walkMap walk seed = T.leastLaxMajorant lower vertex := by
  obtain ⟨⟨start, walk, hnodup, hwalk⟩, -⟩ :=
    isGreatest_thresholdSeed hmono hcont hsub lower vertex
  refine ⟨start, T.thresholdSeed lower start, walk, hnodup, ?_, hwalk⟩
  rcases thresholdSeed_eq_or_exists (T := T) lower start with hseed | ⟨cycle, hcycle, hpos, hseed⟩
  · exact Or.inl hseed
  · exact Or.inr ⟨exists_activatingEntry hmono (fun e => (hcont e).continuousAt) hsub lower hpos,
      cycle, hcycle, hseed⟩

/-- **The certificate is sound and complete.**  For nondecreasing, continuous, subhomogeneous edge
maps on finitely many vertices and edges, a lax section above the lower data is the least lax
majorant exactly when each of its values is attained by a worst-case execution. -/
theorem eq_leastLaxMajorant_iff_hasWorstCaseExecution [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {lower family : V → ℝ≥0∞}
    (hlower : lower ≤ family) (hfamily : T.IsLaxSection family) :
    family = T.leastLaxMajorant lower ↔
      ∀ vertex, T.HasWorstCaseExecution lower vertex (family vertex) := by
  refine ⟨fun heq vertex => ?_, eq_leastLaxMajorant_of_hasWorstCaseExecution hmono hlower hfamily⟩
  obtain ⟨start, seed, walk, -, hseed, hwalk⟩ :=
    exists_worstCaseExecution_leastLaxMajorant hmono hcont hsub lower vertex
  refine ⟨start, seed, walk, ?_, heq ▸ hwalk⟩
  rcases hseed with hseed | ⟨hentry, cycle, -, hseed⟩
  · exact Or.inl hseed
  · exact Or.inr (Or.inr ⟨hentry, cycle, hseed⟩)

end Executions

/-! ### Tight worst-case executions -/

section Tight

variable (T) in
/-- A tight seed of a family `x` for lower data: a vertex where the lower data attain `x`, a vertex
where `x` is `∞`, or the base of a simple cycle of edges tight at `x` whose visited vertices carry
positive finite values of `x` and whose holonomy has the value of `x` at the base as its
threshold. -/
def IsTightSeed (lower family : V → ℝ≥0∞) (vertex : V) : Prop :=
  lower vertex = family vertex ∨ family vertex = ∞ ∨
    ∃ cycle : G.Walk vertex vertex, cycle.IsSimpleCycle ∧
      (∀ edge ∈ cycle.edges, T.IsTightAt family edge) ∧
      (∀ other ∈ cycle.visited, 0 < family other ∧ family other ≠ ∞) ∧
      threshold (T.holonomy cycle) = family vertex

/-- A value below a positive finite one is eventually below its multiples by `θ < 1` close
to `1`. -/
private theorem eventually_le_mul {a b : ℝ≥0∞} (hab : a < b) (hb : b ≠ ∞) :
    ∀ᶠ θ in 𝓝[<] (1 : ℝ≥0∞), a ≤ θ * b := by
  have ht : Tendsto (fun θ : ℝ≥0∞ => θ * b) (𝓝[<] 1) (𝓝 (1 * b)) :=
    ENNReal.Tendsto.mul_const (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr hb)
  rw [one_mul] at ht
  exact (ht.eventually (eventually_gt_nhds hab)).mono fun _ h => h.le

/-- **Tight worst-case executions.**  Let the edge maps of `T` be nondecreasing, continuous, and
subhomogeneous, on finitely many vertices and edges, and let `x*` be the least lax majorant.  Every
vertex is reached from a tight seed of `x*` along a walk of edges tight at `x*` visiting pairwise
distinct vertices.  No edge with a constant map is needed as a seed. -/
theorem exists_tight_worstCaseExecution [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞) (vertex : V) :
    ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      (∀ edge ∈ walk.edges, T.IsTightAt (T.leastLaxMajorant lower) edge) ∧
      T.IsTightSeed lower (T.leastLaxMajorant lower) start := by
  classical
  set x := T.leastLaxMajorant lower with hx
  have hlax : T.IsLaxSection x := isLaxSection_leastLaxMajorant hmono lower
  have hle : lower ≤ x := le_leastLaxMajorant lower
  set R : Set V := {v | ∃ (s : V) (walk : G.Walk s v), walk.visited.Nodup ∧
    (∀ edge ∈ walk.edges, T.IsTightAt x edge) ∧ T.IsTightSeed lower x s} with hR
  by_contra hvertex
  set U : Set V := Rᶜ with hU
  have hseedR : ∀ s, T.IsTightSeed lower x s → s ∈ R := fun s hs =>
    ⟨s, .nil, List.nodup_singleton _, by simp, hs⟩
  -- the reached set is closed under tight edges
  have hext : ∀ edge, T.IsTightAt x edge → G.source edge ∈ R → G.target edge ∈ R := by
    rintro edge htight ⟨s, walk, hnodup, hwalk, hseed⟩
    by_cases hvisit : G.target edge ∈ walk.visited
    · obtain ⟨before, after, hedges⟩ := walk.exists_split_of_mem_visited hvisit
      have hsplit : walk = before.append after := by
        ext1
        simp [hedges]
      have hnodup' := hnodup
      rw [hsplit, EdgeGraph.Walk.visited_append] at hnodup'
      exact ⟨s, before, hnodup'.sublist (List.sublist_append_left _ _),
        fun e he => hwalk e (by rw [hedges]; exact List.mem_append_left _ he), hseed⟩
    · refine ⟨s, walk.concat edge, ?_, fun e he => ?_, hseed⟩
      · rw [EdgeGraph.Walk.visited_concat, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        rintro rfl
        exact hvisit (hb ▸ ha)
      · rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hwalk e he
        · exact htight
  have hUtop : ∀ u ∈ U, x u ≠ ∞ := fun u hu htop => hu (hseedR u (Or.inr (Or.inl htop)))
  have hUlower : ∀ u ∈ U, lower u < x u := fun u hu =>
    lt_of_le_of_ne (hle u) fun heq => hu (hseedR u (Or.inl heq))
  have hUpos : ∀ u ∈ U, 0 < x u := fun u hu => zero_le.trans_lt (hUlower u hu)
  have htightU : ∀ edge, T.IsTightAt x edge → G.target edge ∈ U → G.source edge ∈ U :=
    fun edge htight htarget hsource => htarget (hext edge htight hsource)
  -- the tight edges inside `U`
  set A : Set E := {e | T.IsTightAt x e ∧ G.source e ∈ U ∧ G.target e ∈ U} with hA
  set G' := G.restrictEdges A
  set T' := T.restrictEdges A
  have hmono' : T'.IsMonotone := fun e => hmono e.1
  have hcont' : ∀ e, Continuous (T'.edgeMap e) := fun e => hcont e.1
  have hsub' : ∀ e, IsSubhomogeneous (T'.edgeMap e) := fun e => hsub e.1
  have hwalkU : ∀ {a b : V} (walk : G'.Walk a b), b ∈ U → ∀ w ∈ walk.visited, w ∈ U :=
    fun walk hb => walk.forall_mem_visited_of_finish (fun e _ _ => e.2.2.1) hb
  have hstartU : ∀ {a b : V} (walk : G'.Walk a b), b ∈ U → a ∈ U := fun walk hb =>
    hwalkU walk hb _ (by rw [walk.visited_eq_cons]; exact List.mem_cons_self)
  -- a vertex of `U` minimal for reachability inside `U`
  set Reach : V → V → Prop := fun a b => Nonempty (G'.Walk a b) with hReach
  have htrans : ∀ a b c, Reach a b → Reach b c → Reach a c :=
    fun _ _ _ ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩
  set rel : V → V → Prop := fun a b => Reach a b ∧ ¬Reach b a with hrel
  have : IsTrans V rel := ⟨fun a b c hab hbc =>
    ⟨htrans _ _ _ hab.1 hbc.1, fun hca => hab.2 (htrans _ _ _ hbc.1 hca)⟩⟩
  have : Std.Irrefl rel := ⟨fun a h => h.2 h.1⟩
  obtain ⟨c, hcU, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl rel).has_min U ⟨vertex, hvertex⟩
  have hback : ∀ a, Reach a c → Reach c a := fun a hac => by
    by_contra hca
    obtain ⟨p⟩ := hac
    exact hmin a (hstartU p hcU) ⟨⟨p⟩, hca⟩
  have hvisitedTight : ∀ {a : V} (cycle : G'.Walk a a), a ∈ U →
      (∀ e ∈ cycle.ofRestrictEdges.edges, T.IsTightAt x e) ∧
        ∀ w ∈ cycle.ofRestrictEdges.visited, 0 < x w ∧ x w ≠ ∞ := by
    intro a cycle ha
    refine ⟨fun e he => ?_, fun w hw => ?_⟩
    · rw [EdgeGraph.Walk.edges_ofRestrictEdges] at he
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
      exact e'.2.1
    · rw [EdgeGraph.Walk.visited_ofRestrictEdges] at hw
      have hwU := hwalkU cycle ha w hw
      exact ⟨hUpos w hwU, hUtop w hwU⟩
  -- an edge inside `U` reaching `c` keeps values strictly below `x`
  have hstrict : ∀ e : A, Reach (G.target e.1) c → ∀ s, s < x (G.source e.1) →
      T.edgeMap e.1 s < x (G.target e.1) := by
    intro e hreach s hs
    by_contra hge
    rw [not_lt] at hge
    have hsrcU : G.source e.1 ∈ U := e.2.2.1
    have htgtU : G.target e.1 ∈ U := e.2.2.2
    obtain ⟨back⟩ := htrans _ _ _ hreach
      (hback _ (htrans _ _ _ ⟨EdgeGraph.Walk.singleton (G := G') e⟩ hreach))
    obtain ⟨P, hPnodup, -⟩ := back.exists_visited_nodup_subset
    have hsimple : (P.concat e).IsSimpleCycle := P.isSimpleCycle_concat hPnodup
    set C := (P.concat e).ofRestrictEdges with hC
    set h := T.holonomy C with hh
    have hPmap : T.walkMap P.ofRestrictEdges (x (G.target e.1)) = x (G.source e.1) :=
      walkMap_eq_of_forall_isTightAt _ fun e' he' => by
        rw [EdgeGraph.Walk.edges_ofRestrictEdges] at he'
        obtain ⟨e'', -, rfl⟩ := List.mem_map.1 he'
        exact e''.2.1
    have hPcont := continuous_walkMap hcont P.ofRestrictEdges
    have hnear : ∀ᶠ t in 𝓝[<] (x (G.target e.1)), s < T.walkMap P.ofRestrictEdges t :=
      ((hPcont.tendsto _).eventually (eventually_gt_nhds (hPmap ▸ hs))).filter_mono
        nhdsWithin_le_nhds
    have : (𝓝[<] (x (G.target e.1))).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, hUpos _ htgtU⟩
    obtain ⟨t', ht's, ht'lt⟩ := (hnear.and self_mem_nhdsWithin).exists
    have hht' : x (G.target e.1) ≤ h t' :=
      hge.trans (hmono e.1 (show s ≤ T.walkMap P.ofRestrictEdges t' from ht's.le))
    have hthreshold : threshold h = x (G.target e.1) := by
      refine le_antisymm (threshold_le (hUpos _ htgtU) (hlax.holonomy_le hmono C)) ?_
      refine le_sInf fun t ⟨ht0, hft⟩ => not_lt.1 fun htlt => ?_
      rcases le_total t' t with ht't | htt'
      · exact (hft.trans_lt htlt).not_ge (hht'.trans ((hmono.walkMap C) ht't))
      · have := (isSubhomogeneous_walkMap hmono hsub C).apply_le_of_le ht0 hft htt'
        exact (this.trans_lt (Set.mem_Iio.1 ht'lt)).not_ge hht'
    obtain ⟨htightC, hvisitedC⟩ := hvisitedTight (P.concat e) htgtU
    exact htgtU (hseedR _ (Or.inr (Or.inr ⟨C, hsimple.ofRestrictEdges, htightC, hvisitedC,
      hthreshold⟩)))
  have hstrictWalk : ∀ {a b : V} (walk : G'.Walk a b), Reach b c → ∀ s, s < x a →
      T'.walkMap walk s < x b := by
    intro a b walk
    induction walk with
    | nil => exact fun _ _ hs => hs
    | concat e walk ih =>
        intro hreach s hs
        exact hstrict e hreach _
          (ih (htrans _ _ _ ⟨EdgeGraph.Walk.singleton (G := G') e⟩ hreach) s hs)
  -- the least lax majorants of the restriction below `x`
  have hlax' : T'.IsLaxSection x := fun e => hlax e.1
  set z : ℝ≥0∞ → V → ℝ≥0∞ := fun θ => T'.leastLaxMajorant fun v => θ * x v with hz
  have hzle : ∀ θ ≤ 1, z θ ≤ x := fun θ hθ =>
    leastLaxMajorant_le (fun v => mul_le_of_le_one_left' hθ) hlax'
  have hzc : ∀ θ < 1, z θ c < x c := by
    intro θ hθ
    obtain ⟨⟨u, W, -, hW⟩, -⟩ := isGreatest_thresholdSeed hmono' hcont' hsub'
      (fun v => θ * x v) c
    change T'.leastLaxMajorant (fun v => θ * x v) c < x c
    rw [← hW]
    have huU : u ∈ U := hstartU W hcU
    refine hstrictWalk W ⟨.nil⟩ _ ?_
    rcases thresholdSeed_eq_or_exists (T := T') (fun v => θ * x v) u with
      hseed | ⟨C, hC, -, hseed⟩
    · rw [hseed]
      simpa [mul_comm] using ENNReal.mul_lt_mul_right (hUpos u huU).ne' (hUtop u huU) hθ
    · rw [hseed]
      have hhol : T'.holonomy C = T.holonomy C.ofRestrictEdges :=
        funext fun t => walkMap_restrictEdges (T := T) C t
      rw [hhol]
      refine lt_of_le_of_ne (threshold_le (hUpos u huU) (hlax.holonomy_le hmono _))
        fun heq => huU ?_
      obtain ⟨htightC, hvisitedC⟩ := hvisitedTight C huU
      exact hseedR u (Or.inr (Or.inr ⟨C.ofRestrictEdges, hC.ofRestrictEdges, htightC,
        hvisitedC, heq⟩))
  -- a value of `θ` close to `1` keeps the slack of the lower data and of the loose edges
  have hev : ∀ᶠ θ in 𝓝[<] (1 : ℝ≥0∞), θ < 1 ∧ (∀ u : V, u ∈ U → lower u ≤ θ * x u) ∧
      ∀ edge : E, G.target edge ∈ U → ¬T.IsTightAt x edge →
        T.edgeMap edge (x (G.source edge)) ≤ θ * x (G.target edge) := by
    refine Eventually.and self_mem_nhdsWithin ((eventually_all.2 fun u => ?_).and
      (eventually_all.2 fun edge => ?_))
    · by_cases hu : u ∈ U
      · exact (eventually_le_mul (hUlower u hu) (hUtop u hu)).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h hu
    · by_cases hcase : G.target edge ∈ U ∧ ¬T.IsTightAt x edge
      · exact (eventually_le_mul (lt_of_le_of_ne (hlax edge) hcase.2)
          (hUtop _ hcase.1)).mono fun _ h _ _ => h
      · exact .of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hcase
  have : (𝓝[<] (1 : ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨θ, hθ, hθlower, hθedge⟩ := hev.exists
  set y : V → ℝ≥0∞ := fun v => if v ∈ U then z θ v else x v with hy
  have hyx : y ≤ x := fun v => by
    by_cases hv : v ∈ U
    · simp only [y, ite_eq_left hv]
      exact hzle θ hθ.le v
    · simp only [y, ite_eq_right hv, le_rfl]
  have hylower : lower ≤ y := fun v => by
    by_cases hv : v ∈ U
    · simp only [y, ite_eq_left hv]
      exact (hθlower v hv).trans (le_leastLaxMajorant (fun v => θ * x v) v)
    · simp only [y, ite_eq_right hv]
      exact hle v
  have hylax : T.IsLaxSection y := by
    intro edge
    by_cases htarget : G.target edge ∈ U
    · simp only [y, ite_eq_left htarget]
      by_cases htight : T.IsTightAt x edge
      · have hsource := htightU edge htight htarget
        simp only [ite_eq_left hsource]
        exact isLaxSection_leastLaxMajorant hmono' (fun v => θ * x v)
          ⟨edge, htight, hsource, htarget⟩
      · exact ((hmono edge (hyx _)).trans (hθedge edge htarget htight)).trans
          (le_leastLaxMajorant (fun v => θ * x v) _)
    · simp only [y, ite_eq_right htarget]
      exact (hmono edge (hyx _)).trans (hlax edge)
  have hxy := leastLaxMajorant_le hylower hylax c
  simp only [y, ite_eq_left hcU] at hxy
  exact (hzc θ hθ).not_ge hxy

end Tight

/-! ### Unbounded values -/

section Unbounded

variable {start finish : V}

/-- Walk maps of edge maps sending finite values to finite values send finite values to finite
values. -/
theorem walkMap_ne_top (hfin : ∀ edge y, y ≠ ∞ → T.edgeMap edge y ≠ ∞)
    (walk : G.Walk start finish) {y : ℝ≥0∞} (hy : y ≠ ∞) : T.walkMap walk y ≠ ∞ := by
  induction walk with
  | nil => exact hy
  | concat edge walk ih => exact hfin edge _ ih

/-- Let the edge maps send finite values to finite values, and let a walk map send `∞` to `∞`.
Then every edge map along the walk sends `∞` to `∞`, and a lax section that is `∞` at the start
is `∞` at both endpoints of every edge and at every visited vertex. -/
theorem forall_eq_top_of_walkMap_top (hfin : ∀ edge y, y ≠ ∞ → T.edgeMap edge y ≠ ∞)
    {family : V → ℝ≥0∞} (hfamily : T.IsLaxSection family) (walk : G.Walk start finish)
    (hstart : family start = ∞) (hwalk : T.walkMap walk ∞ = ∞) :
    (∀ edge ∈ walk.edges, T.edgeMap edge ∞ = ∞ ∧ family (G.source edge) = ∞ ∧
      family (G.target edge) = ∞) ∧ ∀ other ∈ walk.visited, family other = ∞ := by
  induction walk with
  | nil =>
      refine ⟨by simp, fun other hother => ?_⟩
      rw [EdgeGraph.Walk.visited_nil, List.mem_singleton] at hother
      exact hother ▸ hstart
  | concat edge walk ih =>
      have hprev : T.walkMap walk ∞ = ∞ := by
        by_contra hne
        exact hfin edge _ hne hwalk
      obtain ⟨hedges, hvisited⟩ := ih hprev
      have hsource : family (G.source edge) = ∞ := hvisited _ walk.finish_mem_visited
      have hedge : T.edgeMap edge ∞ = ∞ := by
        rw [walkMap_concat, hprev] at hwalk
        exact hwalk
      have htarget : family (G.target edge) = ∞ :=
        top_le_iff.1 (hedge ▸ hsource ▸ hfamily edge)
      refine ⟨fun e he => ?_, fun other hother => ?_⟩
      · rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hedges e he
        · exact ⟨hedge, hsource, htarget⟩
      · rw [EdgeGraph.Walk.visited_concat, List.mem_append, List.mem_singleton] at hother
        rcases hother with hother | rfl
        · exact hvisited other hother
        · exact htarget

/-- A nondecreasing map of `[0, ∞]` with threshold `∞` fixes `∞`. -/
theorem apply_top_of_threshold_eq_top {h : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone h)
    (htop : threshold h = ∞) : h ∞ = ∞ := by
  by_contra hne
  have hlt : h ∞ < h ∞ + 1 := ENNReal.lt_add_right hne one_ne_zero
  have hraise := lt_apply_of_lt_threshold (h := h) (t := h ∞ + 1)
    (zero_le.trans_lt hlt)
    (htop ▸ ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, ENNReal.one_lt_top⟩)
  exact (hraise.trans_le (hmono le_top)).not_ge hlt.le

/-- **Unbounded values.**  Let the edge maps of `T` be nondecreasing, continuous, subhomogeneous,
and send finite values to finite values, on finitely many vertices and edges, and let the lower
data be finite.  A vertex where the least lax majorant `x*` is `∞` is reached, along a walk
visiting pairwise distinct vertices, from the base of a simple cycle whose holonomy has threshold
`∞`; every edge of the cycle and of the walk sends `∞` to `∞`, `x*` is `∞` at every vertex they
visit, and the base has an activating entry. -/
theorem exists_unbounded_worstCaseExecution [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge))
    (hfin : ∀ edge y, y ≠ ∞ → T.edgeMap edge y ≠ ∞) {lower : V → ℝ≥0∞}
    (hlower : ∀ vertex, lower vertex ≠ ∞) {vertex : V}
    (htop : T.leastLaxMajorant lower vertex = ∞) :
    ∃ (base : V) (cycle : G.Walk base base) (walk : G.Walk base vertex),
      cycle.IsSimpleCycle ∧ walk.visited.Nodup ∧ threshold (T.holonomy cycle) = ∞ ∧
      (∀ edge ∈ cycle.edges ++ walk.edges, T.edgeMap edge ∞ = ∞) ∧
      (∀ other ∈ cycle.visited ++ walk.visited, T.leastLaxMajorant lower other = ∞) ∧
      T.HasActivatingEntry lower base := by
  set x := T.leastLaxMajorant lower
  have hlax : T.IsLaxSection x := isLaxSection_leastLaxMajorant hmono lower
  obtain ⟨base, seed, walk, hnodup, hseed, hwalk⟩ :=
    exists_worstCaseExecution_leastLaxMajorant hmono hcont hsub lower vertex
  rcases hseed with rfl | ⟨hentry, cycle, hcycle, rfl⟩
  · exact absurd (hwalk.trans htop) (walkMap_ne_top hfin walk (hlower base))
  have hthreshold : threshold (T.holonomy cycle) = ∞ := by
    by_contra hne
    exact walkMap_ne_top hfin walk hne (hwalk.trans htop)
  have hbase : x base = ∞ := top_le_iff.1 (hthreshold ▸ threshold_le
    (hentry.pos hmono (le_leastLaxMajorant lower) hlax) (hlax.holonomy_le hmono cycle))
  obtain ⟨hcycleEdges, hcycleVisited⟩ := forall_eq_top_of_walkMap_top hfin hlax cycle hbase
    (apply_top_of_threshold_eq_top (hmono.walkMap cycle) hthreshold)
  obtain ⟨hwalkEdges, hwalkVisited⟩ := forall_eq_top_of_walkMap_top hfin hlax walk hbase
    (by have h := hwalk.trans htop; rwa [hthreshold] at h)
  refine ⟨base, cycle, walk, hcycle, hnodup, hthreshold, fun edge hedge => ?_,
    fun other hother => ?_, hentry⟩
  · rcases List.mem_append.1 hedge with hedge | hedge
    · exact (hcycleEdges edge hedge).1
    · exact (hwalkEdges edge hedge).1
  · rcases List.mem_append.1 hother with hother | hother
    · exact hcycleVisited other hother
    · exact hwalkVisited other hother

/-- A tight seed of the least lax majorant at which it is finite carries its value there as a
seed value. -/
theorem IsTightSeed.isSeedValue (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {lower : V → ℝ≥0∞} {base : V}
    (hseed : T.IsTightSeed lower (T.leastLaxMajorant lower) base)
    (hfinite : T.leastLaxMajorant lower base ≠ ∞) :
    T.IsSeedValue lower base (T.leastLaxMajorant lower base) := by
  rcases hseed with heq | htop | ⟨cycle, -, -, hvisited, heq⟩
  · exact Or.inl heq.symm
  · exact absurd htop hfinite
  · have hpos := (hvisited base (by rw [cycle.visited_eq_cons]; exact List.mem_cons_self)).1
    exact Or.inr (Or.inr ⟨exists_activatingEntry hmono (fun e => (hcont e).continuousAt) hsub
      lower hpos, cycle, heq.symm⟩)

/-- **Tight certificates.**  Let the edge maps of `T` be nondecreasing, continuous, subhomogeneous,
and send finite values to finite values, on finitely many vertices and edges, and let the lower
data be finite.  Every vertex is reached, along a walk of edges tight at the least lax majorant
`x*` visiting pairwise distinct vertices, from a vertex `s` at which `x* s` is a seed value. -/
theorem exists_tight_seedValue [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge))
    (hfin : ∀ edge y, y ≠ ∞ → T.edgeMap edge y ≠ ∞) {lower : V → ℝ≥0∞}
    (hlower : ∀ vertex, lower vertex ≠ ∞) (vertex : V) :
    ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      (∀ edge ∈ walk.edges, T.IsTightAt (T.leastLaxMajorant lower) edge) ∧
      T.IsSeedValue lower start (T.leastLaxMajorant lower start) := by
  set x := T.leastLaxMajorant lower
  have hlax : T.IsLaxSection x := isLaxSection_leastLaxMajorant hmono lower
  obtain ⟨start, walk, hnodup, htight, hseed⟩ :=
    exists_tight_worstCaseExecution hmono hcont hsub lower vertex
  by_cases hfinite : x start ≠ ∞
  · exact ⟨start, walk, hnodup, htight, hseed.isSeedValue hmono hcont hsub hfinite⟩
  rw [not_ne_iff] at hfinite
  obtain ⟨base, cycle, entry, -, -, hthreshold, hedges, hvisited, hactive⟩ :=
    exists_unbounded_worstCaseExecution hmono hcont hsub hfin hlower hfinite
  have hbase : x base = ∞ := hvisited base
    (List.mem_append_left _ (by rw [cycle.visited_eq_cons]; exact List.mem_cons_self))
  obtain ⟨pruned, hpruned, hsubset⟩ := (entry.append walk).exists_visited_nodup_subset
  refine ⟨base, pruned, hpruned, fun edge hedge => ?_, Or.inr (Or.inr ⟨hactive, cycle, ?_⟩)⟩
  · have hedge' := hsubset hedge
    rw [EdgeGraph.Walk.edges_append, List.mem_append] at hedge'
    rcases hedge' with hedge' | hedge'
    · have hsource := hvisited _ (List.mem_append_right _
        (entry.source_mem_visited_of_mem_edges hedge'))
      have htarget := hvisited _ (List.mem_append_right _
        (entry.mem_visited_of_mem_edges hedge'))
      change T.edgeMap edge (T.leastLaxMajorant lower (G.source edge)) =
        T.leastLaxMajorant lower (G.target edge)
      rw [hsource, htarget]
      exact hedges edge (List.mem_append_right _ hedge')
    · exact htight edge hedge'
  · rw [hthreshold]
    exact hbase

end Unbounded

/-! ### Upper-clamped affine transports -/

section UpperClamped

variable (line : E → UpperClampedLine)

/-- The coefficients of the composite of upper-clamped affine edge maps along a walk, in
chronological order. -/
def walkLine {start : V} : {finish : V} → G.Walk start finish → UpperClampedLine
  | _, .nil => UpperClampedLine.id
  | _, .concat edge walk => (line edge).comp (walkLine walk)

variable {line}

/-- The walk map of a transport with upper-clamped affine edge maps is the upper-clamped affine
map of the walk coefficients. -/
theorem walkMap_eq_apply_walkLine (hT : ∀ edge, T.edgeMap edge = (line edge).apply)
    {start finish : V} (walk : G.Walk start finish) :
    T.walkMap walk = (walkLine line walk).apply := by
  induction walk with
  | nil => exact funext fun y => (UpperClampedLine.apply_id y).symm
  | concat edge walk ih =>
      funext y
      rw [walkMap_concat, ih, hT, walkLine, UpperClampedLine.apply_comp]

/-- **Thresholds of upper-clamped affine closed walks.**  The threshold of the holonomy of a
closed walk of upper-clamped affine edge maps is the minimum of the cap of the walk coefficients
and the threshold of their unclamped line. -/
theorem threshold_holonomy_eq_of_upperClamped (hT : ∀ edge, T.edgeMap edge = (line edge).apply)
    {base : V} (cycle : G.Walk base base) :
    threshold (T.holonomy cycle) = min (walkLine line cycle).cap
      (UpperClampedLine.lineThreshold (walkLine line cycle).slope (walkLine line cycle).shift) := by
  rw [holonomy, walkMap_eq_apply_walkLine hT, UpperClampedLine.threshold_apply]

/-- Upper-clamped affine edge maps satisfy the hypotheses of the theorems on worst-case
executions: they are nondecreasing, continuous, subhomogeneous, and finite on finite inputs. -/
theorem hypotheses_of_upperClamped (hT : ∀ edge, T.edgeMap edge = (line edge).apply) :
    T.IsMonotone ∧ (∀ edge, Continuous (T.edgeMap edge)) ∧
      (∀ edge, IsSubhomogeneous (T.edgeMap edge)) ∧
      ∀ edge y, y ≠ ∞ → T.edgeMap edge y ≠ ∞ :=
  ⟨fun edge => hT edge ▸ (line edge).monotone_apply,
    fun edge => hT edge ▸ (line edge).continuous_apply,
    fun edge => hT edge ▸ (line edge).isSubhomogeneous_apply,
    fun edge _ hy => by
      rw [hT edge]
      exact (line edge).apply_ne_top hy⟩

/-- **Tight certificates for upper-clamped affine transports.**  On finitely many vertices and
edges, with finite lower data, every vertex is reached, along a walk of edges tight at the least
lax majorant `x*` visiting pairwise distinct vertices, from a vertex `s` at which `x* s` is a seed
value; the walk map carries `x* s` to the value at the vertex. -/
theorem exists_tight_seedValue_of_upperClamped [Finite V] [Finite E]
    (hT : ∀ edge, T.edgeMap edge = (line edge).apply) {lower : V → ℝ≥0∞}
    (hlower : ∀ vertex, lower vertex ≠ ∞) (vertex : V) :
    ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
      (∀ edge ∈ walk.edges, T.IsTightAt (T.leastLaxMajorant lower) edge) ∧
      T.IsSeedValue lower start (T.leastLaxMajorant lower start) ∧
      T.walkMap walk (T.leastLaxMajorant lower start) = T.leastLaxMajorant lower vertex := by
  obtain ⟨hmono, hcont, hsub, hfin⟩ := hypotheses_of_upperClamped hT
  obtain ⟨start, walk, hnodup, htight, hseed⟩ :=
    exists_tight_seedValue hmono hcont hsub hfin hlower vertex
  exact ⟨start, walk, hnodup, htight, hseed, walkMap_eq_of_forall_isTightAt walk htight⟩

/-- **Unbounded values of upper-clamped affine transports.**  On finitely many vertices and
edges, with finite lower data, a vertex where the least lax majorant `x*` is `∞` is reached, along
a walk visiting pairwise distinct vertices, from the base of an amplifying simple cycle: its walk
coefficients are uncapped, with slope above `1` or slope `1` and a positive shift.  Every edge of
the cycle and of the walk is uncapped with a positive slope, `x*` is `∞` at every vertex they
visit, and the base has an activating entry. -/
theorem exists_amplifying_of_upperClamped [Finite V] [Finite E]
    (hT : ∀ edge, T.edgeMap edge = (line edge).apply) {lower : V → ℝ≥0∞}
    (hlower : ∀ vertex, lower vertex ≠ ∞) {vertex : V}
    (htop : T.leastLaxMajorant lower vertex = ∞) :
    ∃ (base : V) (cycle : G.Walk base base) (walk : G.Walk base vertex),
      cycle.IsSimpleCycle ∧ walk.visited.Nodup ∧ (walkLine line cycle).cap = ∞ ∧
      (1 < (walkLine line cycle).slope ∨
        (walkLine line cycle).slope = 1 ∧ 0 < (walkLine line cycle).shift) ∧
      (∀ edge ∈ cycle.edges ++ walk.edges, (line edge).cap = ∞ ∧ 0 < (line edge).slope) ∧
      (∀ other ∈ cycle.visited ++ walk.visited, T.leastLaxMajorant lower other = ∞) ∧
      T.HasActivatingEntry lower base := by
  obtain ⟨hmono, hcont, hsub, hfin⟩ := hypotheses_of_upperClamped hT
  obtain ⟨base, cycle, walk, hcycle, hnodup, hthreshold, hedges, hvisited, hentry⟩ :=
    exists_unbounded_worstCaseExecution hmono hcont hsub hfin hlower htop
  rw [holonomy, walkMap_eq_apply_walkLine hT, UpperClampedLine.threshold_apply_eq_top_iff]
    at hthreshold
  refine ⟨base, cycle, walk, hcycle, hnodup, hthreshold.1, hthreshold.2, fun edge hedge => ?_,
    hvisited, hentry⟩
  rw [← UpperClampedLine.apply_top_eq_top_iff, ← hT edge]
  exact hedges edge hedge

end UpperClamped

end Transport

end Maths

end
