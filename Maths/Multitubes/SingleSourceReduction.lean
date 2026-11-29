/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxBellman
public import Maths.Multitubes.SubhomogeneousNetwork
public import Maths.Recursion.ConcavePiecewiseLinear

import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Order.Lattice

/-!
# Minimizing vertices with a single source

Consider a min-max Bellman operator in which the incoming edges of every minimizing vertex `v`
share one source `u`.  Then its value at `v` is `upper v ⊓ ⨅_e T_e (x u)`, a map of the single
value `x u`: the *option meet* `Maths.Transport.minOptionMap` of the vertex, the meet of all its
options as a map of the common source value.  The *single-source reduction*
(`Maths.Transport.singleSourceReduction`) keeps every edge into a maximizing vertex and gives every
edge into a minimizing vertex the option meet of its target; its lower data
(`Maths.Transport.singleSourceLower`) is the lower data at maximizing vertices, `⊥` at minimizing
vertices with an incoming edge, and the upper data at minimizing vertices without one.  Its
Bellman operator is the min-max Bellman operator
(`Maths.Transport.bellman_singleSourceReduction`), so the two have the same fixed points and the
same least fixed point, the least lax majorant of the reduction
(`Maths.Transport.leastLaxMajorant_singleSourceReduction`).  No property of the edge maps is
needed for the identity of the operators; it is the minimizing vertices that become edges.

For affine edge maps `y ↦ a_e * y + b_e` with `a_e, b_e ≥ 0`, the option meet
`y ↦ min (upper v) (min_e (a_e * y + b_e))` is a minimum of lines with nonnegative slopes and
shifts, a concave piecewise-linear map with one piece for each edge into `v` and the piece
`(0, upper v)` when the upper data is finite.  In general, option meets inherit monotonicity and
subhomogeneity from the edge maps, and continuity when there are finitely many edges
(`Maths.Transport.isSubhomogeneous_minOptionMap`,
`Maths.Transport.continuous_minOptionMap`).  So the threshold theory of subhomogeneous networks
applies to the reduction, and the least fixed point of a single-source min-max operator with
monotone, continuous, subhomogeneous edge maps is, at every vertex, the greatest value of a
threshold seed transported along a walk with pairwise distinct vertices of the reduction
(`Maths.Transport.isGreatest_thresholdSeed_singleSourceReduction`).

A second source breaks the reduction: the minimum of two values is no join of maps of one value
each, and the least fixed point of a min-max Bellman operator does not preserve joins of lower
data (`Maths.Transport.exists_lfp_minMaxBellmanOrderHom_sup_ne`), while on chains that of a
Bellman operator does (`Maths.Transport.lfp_bellmanOrderHom_sup`).

## Main definitions

* `Maths.EdgeGraph.HasSingleSource`: the incoming edges of a vertex share one source.
* `Maths.Transport.minOptionMap`: the meet of the upper data with the edge maps of all incoming
  edges, as a map of one value.
* `Maths.Transport.singleSourceReduction` and `Maths.Transport.singleSourceLower`: the max-only
  transport and the lower data replacing each minimizing vertex by its option meet.

## Main results

* `Maths.Transport.minOptionMap_eq_ofPieces`: with affine edge maps, the option meet at a vertex is
  a concave piecewise-linear map.
* `Maths.Transport.bellman_singleSourceReduction`: **the Bellman operator of the reduction is the
  min-max Bellman operator** when every minimizing vertex has a single source.
* `Maths.Transport.IsMonotone.singleSourceReduction`: the reduction has monotone edge maps.
* `Maths.Transport.lfp_bellmanOrderHom_singleSourceReduction` and
  `Maths.Transport.leastLaxMajorant_singleSourceReduction`: the least fixed points agree.
* `Maths.Subhomogeneous.IsSubhomogeneous.iInf`, `Maths.Transport.isSubhomogeneous_minOptionMap`,
  `Maths.Transport.continuous_minOptionMap`,
  `Maths.Transport.isSubhomogeneous_singleSourceReduction`, and
  `Maths.Transport.continuous_singleSourceReduction`: the reduction of a subhomogeneous network is
  subhomogeneous.
* `Maths.Transport.isGreatest_thresholdSeed_singleSourceReduction`: single-lasso generation for
  single-source min-max networks.

## Tags

min-max function, minimizing vertex, single source, concave piecewise-linear map, Bellman
operator, least fixed point, subhomogeneous map, threshold, lasso, mean-payoff game
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uA

variable {V : Type uV} {E : Type uE}

namespace EdgeGraph

/-- The incoming edges of a vertex share one source. -/
def HasSingleSource (G : EdgeGraph V E) (vertex : V) : Prop :=
  ∀ edge other : E, G.target edge = vertex → G.target other = vertex →
    G.source edge = G.source other

end EdgeGraph

namespace Transport

open Subhomogeneous
open scoped ENNReal

variable {G : EdgeGraph V E} {α : Type uA} [CompleteLattice α]

/-! ### The option meet and the reduction -/

variable (T : Transport G fun _ : V => α)

/-- The option meet at a vertex: the meet of the upper data with the edge maps of all incoming
edges, applied to one value.  At a minimizing vertex whose incoming edges share one source it is
the min-max Bellman operator as a map of the value at that source. -/
def minOptionMap (upper : V → α) (vertex : V) (y : α) : α :=
  upper vertex ⊓ ⨅ edge : IncomingAt (G := G) vertex, T.edgeMap edge.1 y

open scoped Classical in
/-- The single-source reduction: every edge into a maximizing vertex keeps its edge map, and every
edge into a minimizing vertex carries the option meet of its target. -/
def singleSourceReduction (isMax : V → Prop) (upper : V → α) : Transport G fun _ : V => α where
  edgeMap edge :=
    if isMax (G.target edge) then T.edgeMap edge else T.minOptionMap upper (G.target edge)

variable (G) in
open scoped Classical in
/-- The lower data of the single-source reduction: the lower data at maximizing vertices, `⊥` at
minimizing vertices with an incoming edge, and the upper data at minimizing vertices without
one. -/
def singleSourceLower (isMax : V → Prop) (lower upper : V → α) (vertex : V) : α :=
  if isMax vertex then lower vertex
  else if Nonempty (IncomingAt (G := G) vertex) then ⊥ else upper vertex

variable {T} {isMax : V → Prop} {lower upper : V → α}

/-- An edge into a maximizing vertex keeps its edge map. -/
theorem singleSourceReduction_edgeMap_of_isMax {edge : E} (hedge : isMax (G.target edge)) :
    (T.singleSourceReduction isMax upper).edgeMap edge = T.edgeMap edge := by
  classical
  simp [singleSourceReduction, hedge]

/-- An edge into a minimizing vertex carries the option meet of its target. -/
theorem singleSourceReduction_edgeMap_of_not_isMax {edge : E} (hedge : ¬isMax (G.target edge)) :
    (T.singleSourceReduction isMax upper).edgeMap edge = T.minOptionMap upper (G.target edge) := by
  classical
  simp [singleSourceReduction, hedge]

/-- **The reduction.**  When the incoming edges of every minimizing vertex share one source, the
Bellman operator of the single-source reduction is the min-max Bellman operator.  No property of
the edge maps is used. -/
theorem bellman_singleSourceReduction
    (hsingle : ∀ vertex, ¬isMax vertex → G.HasSingleSource vertex) (family : V → α) :
    (T.singleSourceReduction isMax upper).bellman (singleSourceLower G isMax lower upper) family =
      T.minMaxBellman isMax lower upper family := by
  classical
  funext vertex
  by_cases hmax : isMax vertex
  · rw [minMaxBellman_of_isMax hmax]
    simp only [bellman, Pi.sup_apply, singleSourceLower, hmax, ↓reduceIte]
    congr 1
    refine iSup_congr fun edge => ?_
    simp only [fiberCast_const]
    rw [singleSourceReduction_edgeMap_of_isMax (by rw [edge.property]; exact hmax)]
  · rw [minMaxBellman_of_not_isMax hmax]
    simp only [bellman, Pi.sup_apply, singleSourceLower, hmax, ↓reduceIte]
    by_cases hne : Nonempty (IncomingAt (G := G) vertex)
    · obtain ⟨first⟩ := hne
      have hsource : ∀ edge : IncomingAt (G := G) vertex,
          G.source edge.1 = G.source first.1 := fun edge =>
        hsingle vertex hmax edge.1 first.1 edge.property first.property
      have hsup : (T.singleSourceReduction isMax upper).incomingSup family vertex =
          T.minOptionMap upper vertex (family (G.source first.1)) := by
        refine le_antisymm (iSup_le fun edge => ?_) (le_iSup_of_le first ?_)
        · simp only [fiberCast_const]
          rw [singleSourceReduction_edgeMap_of_not_isMax (by rw [edge.property]; exact hmax),
            hsource edge, edge.property]
        · simp only [fiberCast_const]
          rw [singleSourceReduction_edgeMap_of_not_isMax (by rw [first.property]; exact hmax),
            first.property]
      rw [ite_eq_left ⟨first⟩, bot_sup_eq, hsup, minOptionMap, incomingInf]
      congr 1
      refine iInf_congr fun edge => ?_
      simp only [fiberCast_const]
      rw [hsource edge]
    · rw [ite_eq_right hne]
      have : IsEmpty (IncomingAt (G := G) vertex) := not_nonempty_iff.1 hne
      rw [incomingSup, incomingInf, iSup_of_empty, iInf_of_empty, sup_bot_eq, inf_top_eq]

/-- The single-source reduction of a transport with monotone edge maps has monotone edge maps. -/
theorem IsMonotone.singleSourceReduction (hmono : T.IsMonotone) (isMax : V → Prop)
    (upper : V → α) : (T.singleSourceReduction isMax upper).IsMonotone := by
  intro edge x y hxy
  by_cases hedge : isMax (G.target edge)
  · rw [singleSourceReduction_edgeMap_of_isMax hedge]
    exact hmono edge hxy
  · rw [singleSourceReduction_edgeMap_of_not_isMax hedge]
    exact inf_le_inf_left _ (iInf_mono fun other => hmono other.1 hxy)

/-- **Least fixed points.**  When every minimizing vertex has a single source, the least fixed
point of the Bellman operator of the single-source reduction is the least fixed point of the
min-max Bellman operator. -/
theorem lfp_bellmanOrderHom_singleSourceReduction (hmono : T.IsMonotone)
    (hsingle : ∀ vertex, ¬isMax vertex → G.HasSingleSource vertex) :
    OrderHom.lfp (bellmanOrderHom (hmono.singleSourceReduction isMax upper)
        (singleSourceLower G isMax lower upper)) =
      OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax lower upper) :=
  congrArg OrderHom.lfp (OrderHom.ext _ _ (funext fun family =>
    bellman_singleSourceReduction hsingle family))

/-- When every minimizing vertex has a single source, the least lax majorant of the single-source
reduction is the least fixed point of the min-max Bellman operator. -/
theorem leastLaxMajorant_singleSourceReduction (hmono : T.IsMonotone)
    (hsingle : ∀ vertex, ¬isMax vertex → G.HasSingleSource vertex) :
    (T.singleSourceReduction isMax upper).leastLaxMajorant (singleSourceLower G isMax lower upper) =
      OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax lower upper) := by
  rw [leastLaxMajorant_eq_lfp (hmono.singleSourceReduction isMax upper),
    lfp_bellmanOrderHom_singleSourceReduction hmono hsingle]

end Transport

/-! ### Subhomogeneous networks -/

namespace Subhomogeneous

open scoped ENNReal

/-- An arbitrary pointwise infimum of subhomogeneous maps of `[0, ∞]` is subhomogeneous. -/
theorem IsSubhomogeneous.iInf {ι : Sort*} {h : ι → ℝ≥0∞ → ℝ≥0∞}
    (hh : ∀ i, IsSubhomogeneous (h i)) : IsSubhomogeneous fun y => ⨅ i, h i y := by
  intro c hc hctop y
  rw [ENNReal.mul_iInf_of_ne (zero_lt_one.trans_le hc).ne' hctop]
  exact iInf_mono fun i => hh i c hc hctop y

end Subhomogeneous

namespace Transport

open Subhomogeneous
open scoped ENNReal NNReal

variable {G : EdgeGraph V E}

variable {T : Transport G fun _ : V => ℝ≥0∞} {upper : V → ℝ≥0∞}

/-- Option meets of subhomogeneous edge maps are subhomogeneous. -/
theorem isSubhomogeneous_minOptionMap (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge))
    (upper : V → ℝ≥0∞) (vertex : V) : IsSubhomogeneous (T.minOptionMap upper vertex) :=
  (IsSubhomogeneous.iInf fun edge : IncomingAt (G := G) vertex => hsub edge.1).const_inf
    (upper vertex)

/-- With finitely many edges, option meets of continuous edge maps are continuous. -/
theorem continuous_minOptionMap [Finite E] (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (upper : V → ℝ≥0∞) (vertex : V) : Continuous (T.minOptionMap upper vertex) := by
  have : Fintype (IncomingAt (G := G) vertex) := Fintype.ofFinite _
  have heq : (fun y => ⨅ edge : IncomingAt (G := G) vertex, T.edgeMap edge.1 y) =
      fun y => Finset.univ.inf fun edge : IncomingAt (G := G) vertex => T.edgeMap edge.1 y :=
    funext fun y => (Finset.inf_univ_eq_iInf _).symm
  exact continuous_const.inf
    (heq ▸ Continuous.finset_inf_apply fun edge _ => hcont edge.1)

/-- The single-source reduction of a transport with subhomogeneous edge maps has subhomogeneous
edge maps. -/
theorem isSubhomogeneous_singleSourceReduction
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (isMax : V → Prop) (upper : V → ℝ≥0∞)
    (edge : E) : IsSubhomogeneous ((T.singleSourceReduction isMax upper).edgeMap edge) := by
  by_cases hedge : isMax (G.target edge)
  · rw [singleSourceReduction_edgeMap_of_isMax hedge]
    exact hsub edge
  · rw [singleSourceReduction_edgeMap_of_not_isMax hedge]
    exact isSubhomogeneous_minOptionMap hsub upper _

/-- With finitely many edges, the single-source reduction of a transport with continuous edge maps
has continuous edge maps. -/
theorem continuous_singleSourceReduction [Finite E]
    (hcont : ∀ edge, Continuous (T.edgeMap edge)) (isMax : V → Prop) (upper : V → ℝ≥0∞)
    (edge : E) : Continuous ((T.singleSourceReduction isMax upper).edgeMap edge) := by
  by_cases hedge : isMax (G.target edge)
  · rw [singleSourceReduction_edgeMap_of_isMax hedge]
    exact hcont edge
  · rw [singleSourceReduction_edgeMap_of_not_isMax hedge]
    exact continuous_minOptionMap hcont upper _

/-- **Single-lasso generation for single-source min-max networks.**  On finitely many vertices and
edges, with monotone, continuous, subhomogeneous edge maps and a single source at every
minimizing vertex, the least fixed point of the min-max Bellman operator is, at every vertex, the
greatest threshold seed of the single-source reduction transported along a walk of it with
pairwise distinct vertices. -/
theorem isGreatest_thresholdSeed_singleSourceReduction [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {isMax : V → Prop}
    (hsingle : ∀ vertex, ¬isMax vertex → G.HasSingleSource vertex) (lower upper : V → ℝ≥0∞)
    (vertex : V) :
    IsGreatest {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        (T.singleSourceReduction isMax upper).walkMap walk
          ((T.singleSourceReduction isMax upper).thresholdSeed
            (singleSourceLower G isMax lower upper) start) = y}
      (OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax lower upper) vertex) := by
  rw [← leastLaxMajorant_singleSourceReduction hmono hsingle]
  exact isGreatest_thresholdSeed (hmono.singleSourceReduction isMax upper)
    (continuous_singleSourceReduction hcont isMax upper)
    (isSubhomogeneous_singleSourceReduction hsub isMax upper) _ vertex


open scoped Classical in
/-- **Affine options give a concave piecewise-linear option meet.**  When every edge map is affine
with nonnegative slope and shift, the option meet at a vertex is the concave piecewise-linear map
whose pieces are the upper data (as a constant piece) and the incoming edge maps. -/
theorem minOptionMap_eq_ofPieces {slope shift : E → ℝ≥0}
    (hT : ∀ edge y, T.edgeMap edge y = slope edge * y + shift edge) (upper : V → ℝ≥0)
    (vertex : V) [Fintype (IncomingAt (G := G) vertex)] :
    T.minOptionMap (fun v => (upper v : ℝ≥0∞)) vertex =
      ConcavePiecewiseLinear.ofPieces (insert (0, upper vertex) (Finset.univ.image
          fun edge : IncomingAt (G := G) vertex => (slope edge.1, shift edge.1)))
        (Finset.insert_nonempty _ _) := by
  funext y
  rw [minOptionMap, ConcavePiecewiseLinear.ofPieces, Finset.inf'_eq_inf, Finset.inf_insert,
    Finset.inf_image, ← Finset.inf_univ_eq_iInf]
  simp [ConcavePiecewiseLinear.line, hT, Function.comp_def]

end Transport

end Maths
