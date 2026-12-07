/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive potentials on a weighted directed multigraph

A directed multigraph is represented by `Maths.EdgeGraph`, so parallel
edges keep their identities, and its finite walks are endpoint-indexed typed
walks. Every edge carries a weight in an additive monoid. A walk sums its edge weights
in traversal order.

A **potential** is a `𝕜`-valued function on vertices satisfying the edge
increment inequality `φ (source e) + weight e ≤ φ (target e)`. On an arbitrary graph with
real weights, a potential above given lower data exists exactly when the starting value plus
walk weight is bounded above at each destination. The supremum at each destination gives the
least such potential. With finitely many edges and linearly ordered weights, a potential
exists exactly when all closed walks have nonpositive weight, provided translations preserve
order and left translations reflect it. A walk visiting distinct vertices uses distinct edges,
so the edge count bounds the length of every pruned walk even when the vertex type is infinite.
The maximum is attained among the finitely many weights of edge-simple walks. The quantitative
form of the duality measures how badly some edge of a positive
closed walk must fail the inequality.

A potential is also called a feasible node potential, a feasible price vector, a
subinvariant or superharmonic function, or a Lyapunov weighting; in the (max, +)
semiring the same object is a subeigenvector, and the duality below is variously
the Bellman--Ford criterion, mean-payoff feasibility, tropical linear-programming
duality, and Farkas' lemma in the (max, +) semiring.  The supremum of the cycle
means is the max cycle mean, the tropical spectral radius, or the max-plus Perron
root.

What this file develops is the potential (subeigenvector) side of max-plus
spectral theory.  The equality side is `Maths.Multitubes.Additive.Eigenvector`,
and the attained cycle-mean characterization is
`Maths.Multitubes.Additive.CycleMean`.  The critical graph as a subgraph in its
own right, the description of the whole eigenspace, and the Kleene-star
(all-pairs longest-walk) operator, of which `maxIncomingWeight` is one row by
`Maths.AdditiveTransport.isGreatest_range_maxRootedWeight`, are
`Maths.Multitubes.Additive.CriticalGraph`, as are the strongly connected
components of the critical graph and both the sufficiency and the *minimality*
of one Kleene-star column per component, the latter once a vertex of the
component in question reaches the whole graph.

## Main definitions

- `Maths.AdditiveTransport.incomingValues`: lower data plus the weights of arriving walks.
- `Maths.translationTransport` - additive edge data acting by translation
- `Maths.AdditiveTransport.IsPotential` - the edge increment inequality, a lax section of the
  translation transport
- `Maths.AdditiveTransport.defect` - the amount by which one edge fails it
- `Maths.AdditiveTransport.incomingWeights`,
  `Maths.AdditiveTransport.nodupIncomingWeights` - the weights of the walks
  arriving at a vertex, and of those among them that repeat no edge
- `Maths.AdditiveTransport.maxIncomingWeight` - the canonical potential, the
  greatest weight of a walk arriving at a vertex without repeating an edge
- `Maths.AdditiveTransport.matrixGraph`,
  `Maths.AdditiveTransport.matrixWeight`,
  `Maths.AdditiveTransport.IsSubeigenvector` - the max-plus matrix reading

## Main results

- `Maths.AdditiveTransport.exists_potential_ge_iff_bddAbove_incomingValues` and
  `Maths.AdditiveTransport.exists_nonnegativePotential_iff_bddAbove_incomingWeights`:
  pointwise bounds characterize existence above prescribed or zero lower data on arbitrary
  graphs with values in a conditionally complete lattice-ordered additive group.
- `Maths.AdditiveTransport.isLeast_potentials_of_isGreatest_incomingValues` and
  `Maths.AdditiveTransport.isLeast_potentials_of_isLUB_incomingValues`: attained maxima
  or preserved suprema of arriving values give the least potential above the lower data.
- `Maths.AdditiveTransport.sSup_incomingValues_le_iff`: the Bellman upper-bound test
  needs boundedness only at the vertex being tested.
- `Maths.AdditiveTransport.exists_isPotential_iff_forall_closedWalk_nonpos` - the
  duality, for finitely many edges, an arbitrary vertex type and linearly ordered
  additive monoid with order-reflecting left translations
- `Maths.AdditiveTransport.exists_isPotential_iff_bddAbove_edgeWeights_and_closedWalk_nonpos`:
  for finitely many vertices, bounded edge weights and nonpositive closed walks characterize
  existence over a conditionally complete lattice-ordered additive group.
- `Maths.AdditiveTransport.exists_isPotential_iff_closedWalk_nonpos_of_semilatticeSup`: on finite
  edge sets, binary joins suffice for weights in a partially ordered additive group.
- `Maths.AdditiveTransport.walkSum_add_le_of_forall_mem_edges` and
  `Maths.AdditiveTransport.IsPotential.walkSum_add_le` - the additive-monoid
  walk propagation inequality, from the edge inequality on one walk's edges
- `Maths.AdditiveTransport.isGreatest_incomingWeights` - with no positive closed
  walk, `maxIncomingWeight` is the greatest weight of a walk arriving at a vertex
- `Maths.AdditiveTransport.isLeast_nonnegativePotentials` - the same envelope is
  the least nonnegative potential
- `Maths.AdditiveTransport.maxIncomingWeight_eq_sSup` - in a conditionally complete linear order,
  the attained maximum equals the supremum of all arriving weights
- `Maths.AdditiveTransport.exists_edge_defect_ge` - a closed walk of weight at
  least `γ` forces some edge to fail the inequality by at least `γ` divided by
  the length of that walk, for every candidate function
- `Maths.AdditiveTransport.exists_subeigenvector_iff_forall_closedWalk_le` - for a
  max-plus matrix, a subeigenvector for `lam` exists exactly when every cycle has
  mean weight at most `lam`

## Implementation notes

The increment orientation `φ (source e) + weight e ≤ φ (target e)` is used
throughout.  The opposite decrement orientation
`φ (target e) + weight e ≤ φ (source e)` is the same notion applied to the
reversed graph.  `Maths.Multitubes.Additive.Budget` studies the potentials of
bounded range, whose existence needs no finiteness of the edge type.

The predicates `IsPotential` and `IsSubeigenvector` themselves need only
addition and a comparison relation. Propagation along walks needs monotonicity of right
translations. Deleting a closed subwalk also uses monotonicity of left translations, and
inferring a closed-walk bound from a potential uses order reflection on the left.
Multiplication is used only in the cycle *means* of the
quantitative and matrix sections; the duality itself is purely additive.  The
candidate potential is a `Finset.max'` over the weights of the walks arriving
at a vertex without repeating an edge, of which `[Finite E]` leaves only
finitely many.  Over `ℝ` this maximum is the supremum of the weights of *all*
arriving walks (`maxIncomingWeight_eq_sSup`), whereas on infinite graphs pointwise bounds give
suprema in conditionally complete fibers. The finite-edge criterion uses no completeness.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and
  Linearity*, Wiley (1992), for max-plus spectral theory.
* M. Akian, S. Gaubert and A. Guterman, *Tropical polyhedra are equivalent to
  mean payoff games*, Internat. J. Algebra Comput. 22 (2012), for the
  mean-payoff reading of the duality.
* S. Gaubert and J. Gunawardena, *The Perron--Frobenius theorem for homogeneous,
  monotone functions*, Trans. Amer. Math. Soc. 356 (2004), 4931-4950, for the
  fixed-point theory of topical maps.

## Tags

potential, subeigenvector, max-plus, tropical, mean payoff, Bellman-Ford, cycle mean,
difference constraints, shortest path, longest path, reduced cost, Johnson reweighting,
feasible potential
-/

@[expose] public section

namespace Maths

noncomputable section

universe uV uE

/-! ### Translation transport -/

section Translation

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {A : Type*}

/-- The constant-fiber transport whose edge `e` acts by translation by `weight e`. -/
def translationTransport [Add A] (G : EdgeGraph V E) (weight : E → A) :
    Transport G (fun _ : V => A) :=
  ofEdgeAct G A fun edge point => point + weight edge

@[simp] theorem translationTransport_edgeMap [Add A] (weight : E → A) (edge : E) (point : A) :
    (translationTransport G weight).edgeMap edge point = point + weight edge := rfl

/-- Transport by additive edge data is translation by the walk sum. -/
@[simp] theorem walkMap_translationTransport [AddMonoid A] (weight : E → A) {start finish : V}
    (walk : G.Walk start finish) (point : A) :
    (translationTransport G weight).walkMap walk point = point + walkSum weight walk := by
  induction walk with
  | nil => simp
  | concat edge walkSoFar ih =>
      rw [Transport.walkMap_concat, ih, walkSum_concat,
        translationTransport_edgeMap, add_assoc]

/-- Every edge map of an ordered translation transport is monotone. -/
theorem monotone_edgeMap_translationTransport [Add A] [Preorder A] [AddRightMono A]
    (weight : E → A) (edge : E) : Monotone ((translationTransport G weight).edgeMap edge) :=
  fun _ _ hle => add_le_add_left hle (weight edge)

end Translation

namespace AdditiveTransport

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

section Potential

variable {𝕜p : Type*} [Add 𝕜p] [LE 𝕜p]

/-- A potential for an edge weighting: traversing an edge increases it by at
least the weight of that edge, `φ (source e) + weight e ≤ φ (target e)`.  It is a lax
section of the translation transport.  Also called a feasible node potential, a feasible
price vector, a subinvariant function, or a Lyapunov weighting; in the (max, +)
semiring it is a subeigenvector of the weight matrix.  The opposite decrement
convention is the same notion on the reversed graph. -/
def IsPotential (G : EdgeGraph V E) (weight : E → 𝕜p) (φ : V → 𝕜p) : Prop :=
  (translationTransport G weight).IsLaxSection φ

/-- The edge inequality of a potential. -/
theorem isPotential_iff {weight : E → 𝕜p} {φ : V → 𝕜p} :
    IsPotential G weight φ ↔ ∀ e : E, φ (G.source e) + weight e ≤ φ (G.target e) :=
  Iff.rfl

/-- The edge inequality of a potential at one edge. -/
theorem IsPotential.le {weight : E → 𝕜p} {φ : V → 𝕜p} (hφ : IsPotential G weight φ) (e : E) :
    φ (G.source e) + weight e ≤ φ (G.target e) :=
  hφ e

end Potential

/-! ### Potentials and their edge defects -/

section AddGroup

variable {𝕜g : Type*}

/-- The amount by which a candidate function fails the increment inequality at
one edge.  Also called the reduced weight of the edge; it is the negative of the
slack of the edge inequality.  A potential is exactly a function whose defects are all
nonpositive. -/
def defect [Add 𝕜g] [Sub 𝕜g] (G : EdgeGraph V E) (weight : E → 𝕜g) (φ : V → 𝕜g) (e : E) : 𝕜g :=
  φ (G.source e) + weight e - φ (G.target e)

/-- A potential is exactly a vertex function with nonpositive edge defects. -/
theorem isPotential_iff_forall_defect_nonpos [AddGroup 𝕜g] [Preorder 𝕜g] [AddRightMono 𝕜g]
    (G : EdgeGraph V E) (weight : E → 𝕜g) (φ : V → 𝕜g) :
    IsPotential G weight φ ↔ ∀ e : E, defect G weight φ e ≤ 0 := by
  simp [isPotential_iff, defect]

/-- Telescoping along a walk: the defects of the traversed edges sum to the
weight of the walk corrected by the endpoint values. -/
theorem sum_defect_eq [AddCommGroup 𝕜g] (weight : E → 𝕜g) (φ : V → 𝕜g) {start finish : V}
    (walk : G.Walk start finish) :
    (walk.edges.map (defect G weight φ)).sum
      = walkSum weight walk + φ start - φ finish := by
  induction walk with
  | nil => simp
  | concat edge walkSoFar ih =>
      simp only [EdgeGraph.Walk.edges_concat, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, defect,
        walkSum_concat]
      abel

end AddGroup

section OrderedMonoid

/-- Edge inequalities propagate along a walk if translation by each traversed weight is monotone. -/
theorem add_walkSum_le_of_monotone_on_edges {A : Type*} [AddMonoid A] [Preorder A]
    {weight : E → A} {φ : V → A} {u v : V} (p : G.Walk u v)
    (hm : ∀ e ∈ p.edges, Monotone (· + weight e))
    (h : ∀ e ∈ p.edges, φ (G.source e) + weight e ≤ φ (G.target e)) :
    φ u + walkSum weight p ≤ φ v := by
  simpa only [Set.mem_Iic, walkMap_translationTransport] using
    (translationTransport G weight).walkMap_mem_of_forall_mem_edges
      (P := fun v => Set.Iic (φ v)) p (fun e he _ hx => (hm e he hx).trans (h e he))
      (x := φ u) le_rfl

/-- Edge inequalities along one walk bound the starting value plus the chronological walk sum. -/
theorem add_walkSum_le_of_forall_mem_edges {A : Type*} [AddMonoid A] [Preorder A] [AddRightMono A]
    {weight : E → A} {φ : V → A} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.edges, φ (G.source e) + weight e ≤ φ (G.target e)) :
    φ u + walkSum weight p ≤ φ v :=
  add_walkSum_le_of_monotone_on_edges p (fun _ _ _ _ hxy => add_le_add_left hxy _) h

/-- A potential bounds the starting value plus the walk sum under right-monotone addition. -/
theorem IsPotential.add_walkSum_le {A : Type*} [AddMonoid A] [Preorder A] [AddRightMono A]
    {weight : E → A} {φ : V → A} (hφ : IsPotential G weight φ) {u v : V} (p : G.Walk u v) :
    φ u + walkSum weight p ≤ φ v :=
  add_walkSum_le_of_forall_mem_edges p fun e _ => hφ e

variable {𝕜o : Type*} [AddCommMonoid 𝕜o] [Preorder 𝕜o] [AddRightMono 𝕜o]

/-- In a commutative monoid the starting value can also be added on the right. -/
theorem walkSum_add_le_of_forall_mem_edges {weight : E → 𝕜o} {φ : V → 𝕜o} {start finish : V}
    (walk : G.Walk start finish)
    (hedge : ∀ e ∈ walk.edges, φ (G.source e) + weight e ≤ φ (G.target e)) :
    walkSum weight walk + φ start ≤ φ finish := by
  rw [add_comm]
  exact add_walkSum_le_of_forall_mem_edges walk hedge

/-- A potential bounds a walk after adding the value at its starting vertex: walk propagation
of the lax section along the translation transport. -/
theorem IsPotential.walkSum_add_le {weight : E → 𝕜o} {φ : V → 𝕜o}
    (hφ : IsPotential G weight φ) {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk + φ start ≤ φ finish :=
  walkSum_add_le_of_forall_mem_edges walk fun e _ => hφ e

/-- A potential dominates the weight of every walk between its endpoints. -/
theorem IsPotential.walkSum_le {𝕜g : Type*} [AddCommGroup 𝕜g] [Preorder 𝕜g]
    [IsOrderedAddMonoid 𝕜g] {weight : E → 𝕜g} {φ : V → 𝕜g}
    (hφ : IsPotential G weight φ) {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk ≤ φ finish - φ start :=
  le_sub_iff_add_le.2 (hφ.walkSum_add_le walk)

end OrderedMonoid

/-- A potential forces nonpositive weight on every closed walk when left translations
reflect the order and right translations preserve it. -/
theorem IsPotential.closedWalk_nonpos {𝕜o : Type*} [AddMonoid 𝕜o] [Preorder 𝕜o]
    [AddRightMono 𝕜o] [AddLeftReflectLE 𝕜o] {weight : E → 𝕜o} {φ : V → 𝕜o}
    (hφ : IsPotential G weight φ) {vertex : V} (cycle : G.Walk vertex vertex) :
    walkSum weight cycle ≤ 0 := by
  apply le_of_add_le_add_left (a := φ vertex)
  simpa only [add_zero] using hφ.add_walkSum_le cycle

/-! ### The duality

The finite-walk calculus this rests on - the visited-vertex list
`Maths.EdgeGraph.Walk.visited`, the split at a visited vertex, and the
closed-subwalk extraction `Maths.EdgeGraph.Walk.exists_closedSubwalk_of_not_nodup`
- lives in `Maths.EdgeGraph`. -/

/-- Weights of the finite walks arriving at a vertex. -/
def incomingWeights {𝕜 : Type*} [AddMonoid 𝕜] (G : EdgeGraph V E) (weight : E → 𝕜)
    (vertex : V) : Set 𝕜 :=
  {r | ∃ (start : V) (walk : G.Walk start vertex), walkSum weight walk = r}

/-- The empty walk has weight zero. -/
theorem zero_mem_incomingWeights {𝕜 : Type*} [AddMonoid 𝕜] (weight : E → 𝕜) (vertex : V) :
    (0 : 𝕜) ∈ incomingWeights G weight vertex :=
  ⟨vertex, .nil, rfl⟩

section WalkBounds

variable {A : Type*} {weight : E → A} {lower φ : V → A}

/-- Values obtained by starting at the prescribed lower data and following a walk to a vertex. -/
def incomingValues [AddMonoid A] (G : EdgeGraph V E) (weight : E → A) (lower : V → A)
    (v : V) : Set A :=
  {a | ∃ (u : V) (p : G.Walk u v), lower u + walkSum weight p = a}

/-- The empty walk contributes the lower datum at its endpoint. -/
theorem lower_mem_incomingValues [AddMonoid A] (v : V) :
    lower v ∈ incomingValues G weight lower v :=
  ⟨v, .nil, add_zero _⟩

/-- From zero lower data the arriving values are exactly the walk weights. -/
@[simp] theorem incomingValues_zero [AddMonoid A] (G : EdgeGraph V E) (weight : E → A)
    (v : V) : incomingValues G weight 0 v = incomingWeights G weight v := by
  simp [incomingValues, incomingWeights]

/-- Appending an edge transports each arriving value to another arriving value. -/
theorem add_mem_incomingValues [AddMonoid A] (e : E) {a : A}
    (ha : a ∈ incomingValues G weight lower (G.source e)) :
    a + weight e ∈ incomingValues G weight lower (G.target e) := by
  obtain ⟨u, p, rfl⟩ := ha
  exact ⟨u, p.concat e, by rw [walkSum_concat, add_assoc]⟩

/-- Monotonicity of the translations by edge weights suffices for a potential to bound
all arrivals from lower data. -/
theorem IsPotential.upperBounds_incomingValues_of_monotone [AddMonoid A] [Preorder A]
    (hφ : IsPotential G weight φ) (hm : ∀ e, Monotone (· + weight e)) (hl : lower ≤ φ) (v : V) :
    φ v ∈ upperBounds (incomingValues G weight lower v) := by
  rintro _ ⟨u, p, rfl⟩
  simpa only [Set.mem_Iic, walkMap_translationTransport] using
    (translationTransport G weight).walkMap_mem_of_forall_mem_edges
      (P := fun w => Set.Iic (φ w)) p (fun e _ _ hx => (hm e hx).trans (hφ e)) (hl u)

/-- A potential above the lower data bounds every arriving value at its endpoint. -/
theorem IsPotential.upperBounds_incomingValues [AddMonoid A] [Preorder A] [AddRightMono A]
    (hφ : IsPotential G weight φ) (hl : lower ≤ φ) (v : V) :
    φ v ∈ upperBounds (incomingValues G weight lower v) :=
  hφ.upperBounds_incomingValues_of_monotone (fun _ _ _ h => add_le_add_left h _) hl v

/-- For monotone edge translations, the arriving suprema form the least potential above the
lower data exactly when they satisfy the edge inequalities. -/
theorem isLeast_potentials_iff_of_isLUB [AddMonoid A] [Preorder A]
    (hm : ∀ e, Monotone (· + weight e)) (h : ∀ v, IsLUB (incomingValues G weight lower v) (φ v)) :
    IsLeast {x | lower ≤ x ∧ IsPotential G weight x} φ ↔ IsPotential G weight φ := by
  refine ⟨fun hx => hx.1.2, fun hx => ⟨⟨fun v => (h v).1 (lower_mem_incomingValues v), hx⟩, ?_⟩⟩
  rintro x ⟨hl, hφ⟩ v
  exact (h v).2 (hφ.upperBounds_incomingValues_of_monotone hm hl v)

/-- Suprema of arrivals satisfy every edge inequality when each translation preserves the
supremum at its source. -/
theorem isPotential_of_isLUB_image [AddMonoid A] [Preorder A]
    (h : ∀ v, IsLUB (incomingValues G weight lower v) (φ v))
    (hedge : ∀ e, IsLUB ((· + weight e) '' incomingValues G weight lower (G.source e))
      (φ (G.source e) + weight e)) : IsPotential G weight φ := by
  intro e
  apply (hedge e).2
  rintro _ ⟨_, ha, rfl⟩
  exact (h _).1 (add_mem_incomingValues e ha)

/-- The arriving suprema give the least potential if translation along each edge preserves
the particular supremum at its source. -/
theorem isLeast_potentials_of_isLUB_image [AddMonoid A] [Preorder A] [AddRightMono A]
    (h : ∀ v, IsLUB (incomingValues G weight lower v) (φ v))
    (hedge : ∀ e, IsLUB ((· + weight e) '' incomingValues G weight lower (G.source e))
      (φ (G.source e) + weight e)) :
    IsLeast {x | lower ≤ x ∧ IsPotential G weight x} φ :=
  (isLeast_potentials_iff_of_isLUB (fun _ _ _ hxy => add_le_add_left hxy _) h).2
    (isPotential_of_isLUB_image h hedge)

/-- Attained greatest arriving values give the least potential above the lower data.
Only right monotonicity of addition is needed. -/
theorem isLeast_potentials_of_isGreatest_incomingValues [AddMonoid A] [Preorder A] [AddRightMono A]
    (h : ∀ v, IsGreatest (incomingValues G weight lower v) (φ v)) :
    IsLeast {x | lower ≤ x ∧ IsPotential G weight x} φ := by
  apply isLeast_potentials_of_isLUB_image (fun v => (h v).isLUB)
  intro e
  exact ((monotone_edgeMap_translationTransport (G := G) weight e).map_isGreatest (h _)).isLUB

/-- Suprema of arriving values give the least potential above the lower data when right
translations are order isomorphisms. The suprema need only exist for these particular sets. -/
theorem isLeast_potentials_of_isLUB_incomingValues [AddGroup A] [Preorder A] [AddRightMono A]
    (h : ∀ v, IsLUB (incomingValues G weight lower v) (φ v)) :
    IsLeast {x | lower ≤ x ∧ IsPotential G weight x} φ := by
  apply isLeast_potentials_of_isLUB_image h
  exact fun e => (OrderIso.addRight (weight e)).isLUB_image'.mpr (h _)

/-- Pointwise bounded arrivals have suprema giving the least potential above the lower data. -/
theorem isLeast_sSup_incomingValues [AddGroup A] [ConditionallyCompleteLattice A] [AddRightMono A]
    (hb : ∀ v, BddAbove (incomingValues G weight lower v)) :
    IsLeast {x | lower ≤ x ∧ IsPotential G weight x}
      (fun v => sSup (incomingValues G weight lower v)) :=
  isLeast_potentials_of_isLUB_incomingValues fun v =>
    isLUB_csSup ⟨_, lower_mem_incomingValues v⟩ (hb v)

/-- Over a conditionally complete lattice-ordered additive group, a potential above given
lower data exists exactly when the arriving values are bounded above at each endpoint. -/
theorem exists_potential_ge_iff_bddAbove_incomingValues [AddGroup A]
    [ConditionallyCompleteLattice A] [AddRightMono A] :
    (∃ φ, lower ≤ φ ∧ IsPotential G weight φ) ↔
      ∀ v, BddAbove (incomingValues G weight lower v) := by
  constructor
  · rintro ⟨φ, hl, hφ⟩ v
    exact ⟨φ v, hφ.upperBounds_incomingValues hl v⟩
  · intro hb
    exact ⟨_, (isLeast_sSup_incomingValues hb).1⟩

/-- With unrestricted signs a potential exists exactly when some choice of starting values
makes the arrivals bounded at every endpoint. -/
theorem exists_potential_iff_exists_bddAbove_incomingValues [AddGroup A]
    [ConditionallyCompleteLattice A] [AddRightMono A] :
    (∃ φ, IsPotential G weight φ) ↔ ∃ lower : V → A,
      ∀ v, BddAbove (incomingValues G weight lower v) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, exists_potential_ge_iff_bddAbove_incomingValues.mp ⟨φ, le_rfl, hφ⟩⟩
  · rintro ⟨_, hb⟩
    obtain ⟨φ, _, hφ⟩ := exists_potential_ge_iff_bddAbove_incomingValues.mpr hb
    exact ⟨φ, hφ⟩

/-- A nonnegative potential exists exactly when walk weights are bounded above separately
at each endpoint. -/
theorem exists_nonnegativePotential_iff_bddAbove_incomingWeights [AddGroup A]
    [ConditionallyCompleteLattice A] [AddRightMono A] :
    (∃ φ : V → A, 0 ≤ φ ∧ IsPotential G weight φ) ↔
      ∀ v, BddAbove (incomingWeights G weight v) := by
  simpa using exists_potential_ge_iff_bddAbove_incomingValues (G := G) (weight := weight)
    (lower := 0)

/-- A bound at the target of an edge gives a bound at its source by subtracting the weight. -/
theorem bddAbove_incomingValues_source [AddGroup A] [Preorder A] [AddRightMono A] (e : E)
    (hb : BddAbove (incomingValues G weight lower (G.target e))) :
    BddAbove (incomingValues G weight lower (G.source e)) := by
  obtain ⟨b, hb⟩ := hb
  exact ⟨b - weight e, fun _ ha => le_sub_iff_add_le.mpr (hb (add_mem_incomingValues e ha))⟩

/-- The Bellman upper-bound test at one vertex needs bounded incoming values only there. -/
theorem sSup_incomingValues_le_iff [AddGroup A] [ConditionallyCompleteLattice A] [AddRightMono A]
    {v : V} (hb : BddAbove (incomingValues G weight lower v)) (c : A) :
    sSup (incomingValues G weight lower v) ≤ c ↔ lower v ≤ c ∧
      ∀ e : E, G.target e = v →
        sSup (incomingValues G weight lower (G.source e)) + weight e ≤ c := by
  constructor
  · intro h
    refine ⟨(le_csSup hb (lower_mem_incomingValues v)).trans h, ?_⟩
    rintro e rfl
    apply le_sub_iff_add_le.mp
    exact csSup_le ⟨_, lower_mem_incomingValues _⟩ fun _ ha =>
      le_sub_iff_add_le.mpr ((le_csSup hb (add_mem_incomingValues e ha)).trans h)
  · rintro ⟨hl, he⟩
    apply csSup_le ⟨_, lower_mem_incomingValues _⟩
    rintro _ ⟨u, p, rfl⟩
    cases p with
    | nil => simpa using hl
    | concat e p =>
      rw [walkSum_concat, ← add_assoc]
      exact (add_le_add_left (le_csSup (bddAbove_incomingValues_source e hb) ⟨u, p, rfl⟩) _).trans
        (he e rfl)

end WalkBounds

section EdgeSimple

variable {𝕜 : Type*} [AddMonoid 𝕜]

/-- Weights of the finite walks arriving at a vertex that traverse pairwise
distinct edges. Nonpositive closed walks make this subfamily cofinal in `incomingWeights`.
With finitely many edges the subfamily is finite. -/
def nodupIncomingWeights (G : EdgeGraph V E) (weight : E → 𝕜) (vertex : V) : Set 𝕜 :=
  {r | ∃ (start : V) (walk : G.Walk start vertex),
    walk.edges.Nodup ∧ walkSum weight walk = r}

/-- Edge-simple walks contribute ordinary incoming weights. -/
theorem nodupIncomingWeights_subset (weight : E → 𝕜) (vertex : V) :
    nodupIncomingWeights G weight vertex ⊆ incomingWeights G weight vertex := by
  rintro r ⟨start, walk, -, rfl⟩
  exact ⟨start, walk, rfl⟩

/-- The empty walk is edge-simple. -/
theorem zero_mem_nodupIncomingWeights (weight : E → 𝕜) (vertex : V) :
    (0 : 𝕜) ∈ nodupIncomingWeights G weight vertex :=
  ⟨vertex, .nil, by simp, rfl⟩

/-- With finitely many edges there are only finitely many weights of walks that
repeat no edge, since such a walk is determined by a duplicate-free list of
edges. -/
theorem finite_nodupIncomingWeights [Finite E] (weight : E → 𝕜) (vertex : V) :
    (nodupIncomingWeights G weight vertex).Finite := by
  cases nonempty_fintype E
  refine Set.Finite.subset
    (((List.finite_length_le E (Fintype.card E)).image fun l => (l.map weight).sum)) ?_
  rintro r ⟨start, walk, hnd, rfl⟩
  exact ⟨walk.edges, hnd.length_le_card, rfl⟩

end EdgeSimple

section Pruning

variable {𝕜 : Type*} [AddMonoid 𝕜] [Preorder 𝕜] [AddLeftMono 𝕜] [AddRightMono 𝕜]

/-- When every closed walk has nonpositive weight, every walk is dominated by
one that visits pairwise distinct vertices. -/
theorem exists_nodup_visited_walkSum_le {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0) :
    ∀ (bound : ℕ) {start finish : V} (walk : G.Walk start finish), walk.length ≤ bound →
      ∃ pruned : G.Walk start finish,
        pruned.visited.Nodup ∧ walkSum weight walk ≤ walkSum weight pruned := by
  intro bound
  induction bound with
  | zero =>
      intro start finish walk hlen
      cases walk with
      | nil => exact ⟨.nil, by simp, le_rfl⟩
      | concat edge walkSoFar => simp at hlen
  | succ bound ih =>
      intro start finish walk hlen
      by_cases hnd : walk.visited.Nodup
      · exact ⟨walk, hnd, le_rfl⟩
      · obtain ⟨vertex, before, cycle, after, hcyclen, hedges⟩ :=
          walk.exists_closedSubwalk_of_not_nodup hnd
        have hlengths : walk.length = before.length + (cycle.length + after.length) := by
          have hcongr := congrArg List.length hedges
          simpa [EdgeGraph.Walk.edges_length] using hcongr
        have hshort : (before.append after).length ≤ bound := by
          simp only [EdgeGraph.Walk.length_append]
          omega
        have hweights : walkSum weight walk
            = walkSum weight before + walkSum weight cycle
              + walkSum weight after := by
          simp only [walkSum, hedges, List.map_append, List.sum_append]
        obtain ⟨pruned, hpruned, hle⟩ := ih (before.append after) hshort
        refine ⟨pruned, hpruned, le_trans ?_ hle⟩
        have := hcyc vertex cycle
        calc
          walkSum weight walk = walkSum weight before + walkSum weight cycle
              + walkSum weight after := hweights
          _ ≤ walkSum weight before + walkSum weight after := by
            apply add_le_add_left
            simpa using add_le_add_right this (walkSum weight before)
          _ ≤ walkSum weight (before.append after) := by
            rw [walkSum_append]

/-- When closed walks have nonpositive weight, edge-simple arrivals have the same
upper bounds as all arrivals, even with infinitely many edges. -/
theorem upperBounds_nodupIncomingWeights_eq {weight : E → 𝕜}
    (hcyc : ∀ v (c : G.Walk v v), walkSum weight c ≤ 0) (v : V) :
    upperBounds (nodupIncomingWeights G weight v) = upperBounds (incomingWeights G weight v) := by
  apply Set.Subset.antisymm _ (upperBounds_mono_set (nodupIncomingWeights_subset weight v))
  rintro b hb _ ⟨u, p, rfl⟩
  obtain ⟨q, hq, hle⟩ := exists_nodup_visited_walkSum_le hcyc p.length p le_rfl
  exact hle.trans (hb ⟨u, q, q.edges_nodup_of_visited_nodup hq, rfl⟩)

/-- An upper bound on edge weights and a length bound on vertex-simple walks give an explicit
bound on every walk when closed walks have nonpositive weight. -/
theorem walkSum_le_of_bounded_simpleWalks {weight : E → 𝕜} {cap : 𝕜} {n : ℕ}
    (hcyc : ∀ v (c : G.Walk v v), walkSum weight c ≤ 0) (hcap : ∀ e, weight e ≤ cap)
    (hc : 0 ≤ cap)
    (hlen : ∀ {u v} (p : G.Walk u v), p.visited.Nodup → p.length ≤ n)
    {u v : V} (walk : G.Walk u v) : walkSum weight walk ≤ n • cap := by
  obtain ⟨pruned, hnd, hle⟩ :=
    exists_nodup_visited_walkSum_le hcyc walk.length walk le_rfl
  have hsum : walkSum weight pruned ≤ pruned.length • cap := by
    have hbound (x : 𝕜) (hx : x ∈ pruned.edges.map weight) : x ≤ cap := by
      rw [List.mem_map] at hx
      obtain ⟨e, _, rfl⟩ := hx
      exact hcap e
    have := List.sum_le_length_nsmul (pruned.edges.map weight) (cap) hbound
    simpa [walkSum, EdgeGraph.Walk.edges_length] using this
  exact hle.trans (hsum.trans (nsmul_le_nsmul_left hc (hlen pruned hnd)))

end Pruning

/-- With finitely many vertices and arbitrary edges, a potential exists exactly when the
edge weights are bounded above and every closed walk has nonpositive weight. -/
theorem exists_isPotential_iff_bddAbove_edgeWeights_and_closedWalk_nonpos {A : Type*}
    [AddGroup A] [ConditionallyCompleteLattice A] [AddLeftMono A] [AddRightMono A] [Finite V]
    (weight : E → A) : (∃ φ, IsPotential G weight φ) ↔ BddAbove (Set.range weight) ∧
      ∀ v (c : G.Walk v v), walkSum weight c ≤ 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨hi, hhi⟩ := (Set.finite_range φ).bddAbove
    obtain ⟨lo, hlo⟩ := (Set.finite_range φ).bddBelow
    refine ⟨⟨-lo + hi, ?_⟩, fun _ c => hφ.closedWalk_nonpos c⟩
    rintro _ ⟨e, rfl⟩
    have h : lo + weight e ≤ hi :=
      (add_le_add_left (hlo (Set.mem_range_self _)) _).trans
        ((hφ e).trans (hhi (Set.mem_range_self _)))
    simpa only [neg_add_cancel_left] using add_le_add_right h (-lo)
  · rintro ⟨⟨cap, hcap⟩, hcyc⟩
    cases nonempty_fintype V
    have hb (v : V) : BddAbove (incomingWeights G weight v) := by
      refine ⟨Fintype.card V • (cap ⊔ 0), ?_⟩
      rintro _ ⟨u, p, rfl⟩
      apply walkSum_le_of_bounded_simpleWalks hcyc
        (fun e => (hcap (Set.mem_range_self e)).trans le_sup_left) le_sup_right _ p
      intro a b q hq
      have hlen := hq.length_le_card
      rw [EdgeGraph.Walk.length_visited] at hlen
      exact Nat.le_of_succ_le hlen
    obtain ⟨φ, _, hφ⟩ := exists_nonnegativePotential_iff_bddAbove_incomingWeights.mpr hb
    exact ⟨φ, hφ⟩

section Finite

variable [Finite E]

section Maximum

variable {𝕜 : Type*} [AddMonoid 𝕜] [LinearOrder 𝕜]

/-- The canonical potential: the greatest weight of a walk arriving at a vertex
without repeating an edge.  With no closed walk of positive weight this is also
the greatest weight of *any* walk arriving there (`isGreatest_incomingWeights`),
so it is the value function of the Bellman--Ford longest-walk recursion; in
max-plus notation it is the largest entry of the row of the Kleene star of the
weight matrix indexed by that vertex.  Taking a maximum over a finite family, not a
supremum, is what keeps the duality free of any completeness assumption on the weights. -/
def maxIncomingWeight (G : EdgeGraph V E) (weight : E → 𝕜) (vertex : V) : 𝕜 :=
  Finset.max' (Set.Finite.toFinset (finite_nodupIncomingWeights (G := G) weight vertex))
    ((Set.Finite.toFinset_nonempty (finite_nodupIncomingWeights (G := G) weight vertex)).2
      ⟨0, zero_mem_nodupIncomingWeights (G := G) weight vertex⟩)

/-- The canonical potential is itself the weight of a walk arriving at the
vertex without repeating an edge. -/
theorem maxIncomingWeight_mem (weight : E → 𝕜) (vertex : V) :
    maxIncomingWeight G weight vertex ∈ nodupIncomingWeights G weight vertex :=
  (Set.Finite.mem_toFinset (finite_nodupIncomingWeights (G := G) weight vertex)).1
    (Finset.max'_mem _ _)

/-- The canonical potential dominates the weight of every walk arriving at the
vertex without repeating an edge. -/
theorem le_maxIncomingWeight {weight : E → 𝕜} {vertex : V} {r : 𝕜}
    (hr : r ∈ nodupIncomingWeights G weight vertex) :
    r ≤ maxIncomingWeight G weight vertex :=
  Finset.le_max' _ _
    ((Set.Finite.mem_toFinset (finite_nodupIncomingWeights (G := G) weight vertex)).2 hr)

end Maximum

section UniformBound

variable {𝕜 : Type*} [AddMonoid 𝕜] [Preorder 𝕜] [IsDirectedOrder 𝕜]
variable [AddLeftMono 𝕜] [AddRightMono 𝕜]

/-- Finite edges bound the lengths of pruned walks and the individual edge weights. -/
theorem exists_bound_walkSum (weight : E → 𝕜)
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0) :
    ∃ bound : 𝕜, ∀ (start finish : V) (walk : G.Walk start finish),
      walkSum weight walk ≤ bound := by
  cases nonempty_fintype E
  obtain ⟨cap, hcap⟩ := Finite.exists_le weight
  obtain ⟨b, hb, hzero⟩ := exists_ge_ge cap 0
  refine ⟨_, fun _ _ p => walkSum_le_of_bounded_simpleWalks hcyc
    (fun e => (hcap e).trans hb) hzero
    (n := Fintype.card E) (fun q hq => ?_) p⟩
  simpa using (q.edges_nodup_of_visited_nodup hq).length_le_card

end UniformBound

/-- With finitely many edges, binary joins of weights suffice for the closed-walk criterion
in an ordered additive group. The join of the edge-simple walk weights need not be attained. -/
theorem exists_isPotential_iff_closedWalk_nonpos_of_semilatticeSup {A : Type*}
    [AddGroup A] [SemilatticeSup A] [AddLeftMono A] [AddRightMono A]
    (weight : E → A) : (∃ φ, IsPotential G weight φ) ↔
      ∀ v (c : G.Walk v v), walkSum weight c ≤ 0 := by
  refine ⟨fun ⟨_, hφ⟩ _ c => hφ.closedWalk_nonpos c, fun hcyc => ?_⟩
  have hex (v : V) : ∃ a, IsLUB (incomingValues G weight 0 v) a := by
    rw [incomingValues_zero]
    have hfin := finite_nodupIncomingWeights (G := G) weight v
    have hne := hfin.toFinset_nonempty.mpr ⟨_, zero_mem_nodupIncomingWeights weight v⟩
    refine ⟨hfin.toFinset.sup' hne id, ?_⟩
    change IsLeast (upperBounds _) _
    rw [← upperBounds_nodupIncomingWeights_eq hcyc v]
    simpa only [IsLUB, Set.Finite.coe_toFinset] using Finset.isLUB_sup' hne
  choose φ hφ using hex
  exact ⟨φ, (isLeast_potentials_of_isLUB_incomingValues hφ).1.2⟩

variable {𝕜 : Type*} [AddMonoid 𝕜] [LinearOrder 𝕜] [AddLeftMono 𝕜] [AddRightMono 𝕜]

/-- Pruning again: with no closed walk of positive weight the canonical
potential dominates the weight of *every* arriving walk, not only of those that
repeat no edge. -/
theorem walkSum_le_maxIncomingWeight {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0)
    {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk ≤ maxIncomingWeight G weight finish := by
  have h : maxIncomingWeight G weight finish ∈ upperBounds (nodupIncomingWeights G weight finish) :=
    fun _ => le_maxIncomingWeight
  rw [upperBounds_nodupIncomingWeights_eq hcyc finish] at h
  exact h ⟨start, walk, rfl⟩

/-- With no closed walk of positive weight, the canonical potential is the
greatest weight of a walk arriving at the vertex - the maximum over walks that
repeat no edge is attained on the whole family. -/
theorem isGreatest_incomingWeights {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0)
    (vertex : V) :
    IsGreatest (incomingWeights G weight vertex) (maxIncomingWeight G weight vertex) :=
  ⟨nodupIncomingWeights_subset weight vertex (maxIncomingWeight_mem weight vertex), by
    rintro r ⟨start, walk, rfl⟩
    exact walkSum_le_maxIncomingWeight hcyc walk⟩

/-- A finite edge set and nonpositive closed walks bound arrivals at each vertex. -/
theorem bddAbove_incomingWeights {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0)
    (vertex : V) : BddAbove (incomingWeights G weight vertex) :=
  ⟨_, (isGreatest_incomingWeights hcyc vertex).2⟩

/-- In a conditionally complete linear order the attained maximum equals the supremum. -/
theorem maxIncomingWeight_eq_sSup {A : Type*} [AddMonoid A] [ConditionallyCompleteLinearOrder A]
    [AddLeftMono A] [AddRightMono A] {weight : E → A}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0)
    (vertex : V) :
    maxIncomingWeight G weight vertex = sSup (incomingWeights G weight vertex) :=
  ((isGreatest_incomingWeights hcyc vertex).csSup_eq).symm

/-- The incoming path closure is the least nonnegative potential.  Thus its
maximum-over-paths description and its minimum-over-feasible-potentials
description are two sides of the same normalization. -/
theorem isLeast_nonnegativePotentials {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0) :
    IsLeast {potential : V → 𝕜 | (0 : V → 𝕜) ≤ potential ∧ IsPotential G weight potential}
      (maxIncomingWeight G weight) := by
  apply isLeast_potentials_of_isGreatest_incomingValues
  simpa only [incomingValues_zero] using isGreatest_incomingWeights hcyc

/-- Finite edges and nonpositive closed walks provide a potential by attained maxima. -/
theorem maxIncomingWeight_isPotential {weight : E → 𝕜}
    (hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0) :
    IsPotential G weight (maxIncomingWeight G weight) :=
  (isLeast_nonnegativePotentials hcyc).1.2

section CancelOrder

variable [AddLeftReflectLE 𝕜]

/-- **Tropical Farkas duality.**  Over finitely many edges a potential exists
exactly when no closed walk has strictly positive weight; the vertex type and
the linearly ordered additive monoid with order-reflecting left translations are arbitrary.
The potential constructed from the cycle bounds is `maxIncomingWeight`.  This is the
Bellman--Ford criterion and the mean-payoff feasibility criterion. -/
theorem exists_isPotential_iff_forall_closedWalk_nonpos (weight : E → 𝕜) :
    (∃ φ : V → 𝕜, IsPotential G weight φ) ↔
      ∀ (vertex : V) (cycle : G.Walk vertex vertex), walkSum weight cycle ≤ 0 :=
  ⟨fun ⟨_, hφ⟩ _ cycle => hφ.closedWalk_nonpos cycle,
    fun hcyc => ⟨maxIncomingWeight G weight, maxIncomingWeight_isPotential hcyc⟩⟩

end CancelOrder

end Finite

/-! ### The quantitative obstruction -/

section Quantitative

variable {𝕜q : Type*} [Field 𝕜q] [LinearOrder 𝕜q] [IsStrictOrderedRing 𝕜q]

/-- **Quantitative infeasibility.**  A closed walk of weight at least `γ` forces
every candidate function to fail the increment inequality at one of its edges by
at least `γ` divided by the length of that walk.  No finiteness is needed. -/
theorem exists_edge_defect_ge {weight : E → 𝕜q} (φ : V → 𝕜q) {vertex : V}
    (cycle : G.Walk vertex vertex) (hlen : 0 < cycle.length) {γ : 𝕜q}
    (hγ : γ ≤ walkSum weight cycle) :
    ∃ e ∈ cycle.edges, γ / cycle.length ≤ defect G weight φ e := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hne : cycle.edges ≠ [] := by
    intro hnil
    rw [← EdgeGraph.Walk.edges_length, hnil] at hlen
    simp at hlen
  have hstrict : (cycle.edges.map (defect G weight φ)).sum
      < (cycle.edges.map (fun _ : E => γ / cycle.length)).sum :=
    List.sum_lt_sum_of_ne_nil hne _ _ hcon
  have hconst : (cycle.edges.map (fun _ : E => γ / cycle.length)).sum
      = cycle.length * (γ / cycle.length) := by
    simp [List.map_const', List.sum_replicate, EdgeGraph.Walk.edges_length,
      nsmul_eq_mul]
  have hpos : (0 : 𝕜q) < cycle.length := by exact_mod_cast hlen
  rw [hconst, mul_div_cancel₀ _ hpos.ne'] at hstrict
  rw [sum_defect_eq] at hstrict
  simp only [add_sub_cancel_right] at hstrict
  linarith

end Quantitative

section CancelPreorder

variable {𝕜c : Type*} [AddMonoid 𝕜c] [Preorder 𝕜c] [AddRightMono 𝕜c] [AddLeftReflectLE 𝕜c]

/-- A closed walk of strictly positive weight excludes every potential. -/
theorem not_exists_isPotential_of_pos_closedWalk {weight : E → 𝕜c} {vertex : V}
    (cycle : G.Walk vertex vertex) (hpos : 0 < walkSum weight cycle) :
    ¬ ∃ φ : V → 𝕜c, IsPotential G weight φ := by
  rintro ⟨φ, hφ⟩
  exact (not_le_of_gt hpos) (hφ.closedWalk_nonpos cycle)

end CancelPreorder

/-! ### The max-plus matrix reading -/

section Matrix

universe uι

variable {ι : Type uι}

/-- The complete digraph on a vertex type, one edge for each ordered pair,
oriented so that the edge `(i, j)` carries the coefficient `A i j` of a max-plus
matrix from the coordinate `j` to the coordinate `i`. -/
def matrixGraph (ι : Type uι) : EdgeGraph ι (ι × ι) where
  source := Prod.snd
  target := Prod.fst

@[simp] theorem matrixGraph_source (e : ι × ι) : (matrixGraph ι).source e = e.2 := rfl

@[simp] theorem matrixGraph_target (e : ι × ι) : (matrixGraph ι).target e = e.1 := rfl

section MatrixGroup

variable {𝕜g : Type*} [AddCommGroup 𝕜g] [LinearOrder 𝕜g] [IsOrderedAddMonoid 𝕜g]

/-- The edge weighting of `matrixGraph` induced by a max-plus matrix, that is, by
a matrix of coefficients in the (max, +) semiring. -/
def matrixWeight (A : ι → ι → 𝕜g) : ι × ι → 𝕜g := fun e => A e.1 e.2

end MatrixGroup

section Subeigenvector

variable {𝕜m : Type*} [Add 𝕜m] [LE 𝕜m]

/-- A subeigenvector of a max-plus matrix for the value `lam`: the max-plus
matrix-vector product `A ⊙ v`, whose `i`-th coordinate is the supremum over `j`
of `A i j + v j`, is dominated coordinatewise by `lam + v`.  Also called a
subinvariant or superharmonic vector.  The infimum of the values `lam` for which a subeigenvector
exists is called the max cycle mean of `A`, the max-plus Perron root, or the
tropical spectral radius. -/
def IsSubeigenvector (A : ι → ι → 𝕜m) (lam : 𝕜m) (v : ι → 𝕜m) : Prop :=
  ∀ i j : ι, A i j + v j ≤ lam + v i

end Subeigenvector

section MatrixGroup

variable {𝕜g : Type*} [AddCommGroup 𝕜g] [LinearOrder 𝕜g] [IsOrderedAddMonoid 𝕜g]

theorem isSubeigenvector_iff_isPotential (A : ι → ι → 𝕜g) (lam : 𝕜g) (v : ι → 𝕜g) :
    IsSubeigenvector A lam v ↔
      IsPotential (matrixGraph ι) (fun e => matrixWeight A e - lam) v := by
  constructor
  · intro hv e
    have := hv e.1 e.2
    simp only [translationTransport_edgeMap, matrixGraph_source, matrixGraph_target,
      matrixWeight]
    rw [show v e.2 + (A e.1 e.2 - lam) =
      (A e.1 e.2 + v e.2) - lam by abel]
    apply (sub_le_iff_le_add).2
    simpa [add_assoc, add_comm, add_left_comm] using this
  · intro hv i j
    have := hv.le (i, j)
    simp only [matrixGraph_source, matrixGraph_target, matrixWeight] at this
    have h' : (A i j + v j) - lam ≤ v i := by
      calc
        (A i j + v j) - lam = v j + (A i j - lam) := by abel
        _ ≤ v i := this
    have h := (sub_le_iff_le_add.mp h')
    simpa [add_assoc, add_comm, add_left_comm] using h

end MatrixGroup

section MatrixQuantitative

variable {𝕜q : Type*} [Field 𝕜q] [LinearOrder 𝕜q] [IsStrictOrderedRing 𝕜q]

/-- **Max-plus subeigenvector criterion.**  A subeigenvector for `lam` exists
exactly when every closed walk has weight at most `lam` times its length, that
is, when every cycle of the matrix has mean weight at most `lam`.  The set of
admissible values of `lam` is thereby identified, so its infimum is the max cycle
mean of `A`. -/
theorem exists_subeigenvector_iff_forall_closedWalk_le [Finite ι]
    (A : ι → ι → 𝕜q) (lam : 𝕜q) :
    (∃ v : ι → 𝕜q, IsSubeigenvector A lam v) ↔
      ∀ (i : ι) (cycle : (matrixGraph ι).Walk i i),
        walkSum (matrixWeight A) cycle ≤ cycle.length * lam := by
  have hshift (i : ι) (cycle : (matrixGraph ι).Walk i i) :
    walkSum (fun e => matrixWeight A e - lam) cycle
      = walkSum (matrixWeight A) cycle - cycle.length * lam :=
    by simpa [nsmul_eq_mul] using walkSum_sub_const (matrixWeight A) lam cycle
  constructor
  · rintro ⟨v, hv⟩ i cycle
    have hpot := (isSubeigenvector_iff_isPotential A lam v).1 hv
    have := hpot.closedWalk_nonpos cycle
    rw [hshift i cycle] at this
    linarith
  · intro hmean
    have : Finite (ι × ι) := inferInstance
    obtain ⟨v, hv⟩ :=
      (exists_isPotential_iff_forall_closedWalk_nonpos
        (G := matrixGraph ι) (fun e => matrixWeight A e - lam)).2
        (by
          intro i cycle
          have := hmean i cycle
          rw [hshift i cycle]
          linarith)
    exact ⟨v, (isSubeigenvector_iff_isPotential A lam v).2 hv⟩

end MatrixQuantitative

end Matrix

end AdditiveTransport

end

end Maths
