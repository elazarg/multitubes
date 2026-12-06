/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.CheapestWitness

/-!
# Filtered closures and cheapest witnesses with weighted seeds

Let `T` be a transport with complete-lattice fibers and natural-number edge weights `weight`.
*Weighted lower data* `lower : ∀ vertex, ℕ → Fiber vertex` assigns to each vertex and each
entry weight the data entering at that vertex at that weight.  The **weighted filtered closure**
`Maths.Transport.weightedFilteredClosure` at a bound is the join of `lower start entry`
transported along the walks from `start` whose weight plus `entry` is at most the bound.

It is the join, over the entry weights at most the bound, of the filtered closures of the data
entering at each entry weight at the bound reduced by that weight
(`Maths.Transport.weightedFilteredClosure_eq_iSup_filteredClosure`), and for lower data not
depending on the entry weight it is the filtered closure
(`Maths.Transport.weightedFilteredClosure_const`).  For edge maps preserving nonempty suprema it
satisfies the graded Bellman equation with the data entering at weights at most the bound in
place of the lower data (`Maths.Transport.weightedFilteredClosure_eq_bellman_of_nonemptySup`).
For maps preserving all suprema the generator criterion holds with seeds entering at their weights
(`Maths.Transport.generatorJoin_eq_weightedFilteredClosure`).

For a linear transport `L` and its subspace transport `T`, take weighted seeds
`seed vertex : Set (W vertex × ℕ)`, pairs of a seed vector and its entry weight.  A *witness* of
weight at most a bound is a walk to `vertex` and a seed at its start whose entry weight plus the
walk's weight is at most the bound, whose vector is carried by the walk outside the kernel of a
functional.  A witness of weight at most a bound exists exactly when the weighted filtered
closure of the seed spans leaves the kernel
(`Maths.Transport.exists_weightedWitness_iff_not_weightedFilteredClosure_le_ker`); the least
witness weight is the least such bound (`Maths.Transport.isLeast_weightedWitnessWeight_iff`);
and under the generator criterion a witness of weight at most a bound exists exactly when an
accepted generator of weight at most the bound leaves the kernel
(`Maths.Transport.exists_weightedWitness_iff_exists_generator`).

## Main definitions

* `Maths.Transport.weightedFilteredClosure`: the join of weighted lower data transported along
  the walks whose weight plus the entry weight is at most a bound.
* `Maths.Transport.seedSpans`: the weighted lower data of the spans of the seed vectors entering
  at each weight.

## Main results

* `Maths.Transport.weightedFilteredClosure_eq_iSup_filteredClosure`: the weighted filtered
  closure is a join of filtered closures.
* `Maths.Transport.weightedFilteredClosure_const`: entry weights that do not matter give the
  filtered closure.
* `Maths.Transport.weightedFilteredClosure_le`: the weighted filtered closure is below every
  graded family dominating the data entered at weights at most the bound on which every edge
  raises the bound by at most its weight.
* `Maths.Transport.weightedFilteredClosure_eq_bellman_of_nonemptySup`: the graded Bellman
  equation for maps preserving nonempty suprema.
* `Maths.Transport.generatorJoin_eq_weightedFilteredClosure`: the generator criterion with
  weighted seeds.
* `Maths.Transport.exists_weightedWitness_iff_not_weightedFilteredClosure_le_ker`: a witness of
  weight at most a bound exists exactly when the weighted filtered closure leaves the kernel.
* `Maths.Transport.isLeast_weightedWitnessWeight_iff`: the least witness weight is the least
  bound at which the weighted filtered closure leaves the kernel.
* `Maths.Transport.exists_weightedWitness_iff_exists_generator`: under the generator criterion,
  witnesses are read off the accepted generators.

## Tags

cheapest distinguishing word, initial weights, weighted automaton, shortest witness, Dijkstra's
algorithm with initial distances, filtered closure, subspace transport
-/

@[expose] public section

namespace Maths
namespace Transport

universe uV uE uF uR uW uM

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

section CompleteLattice

variable {Fiber : V → Type uF} (T : Transport G Fiber)
variable [∀ vertex : V, CompleteLattice (Fiber vertex)] (weight : E → ℕ)

/-! ### The weighted filtered closure -/

/-- The join of the weighted lower data `lower start entry` transported along the walks from
`start` to the selected vertex whose total weight plus `entry` is at most `bound`. -/
def weightedFilteredClosure (lower : ∀ vertex, ℕ → Fiber vertex) (bound : ℕ) (vertex : V) :
    Fiber vertex :=
  ⨆ (start : V) (walk : G.Walk start vertex) (entry : ℕ)
    (_ : entry + walkSum weight walk ≤ bound), T.walkMap walk (lower start entry)

/-- A walk whose weight plus the entry weight is at most the bound contributes to the weighted
filtered closure. -/
theorem walkMap_le_weightedFilteredClosure (lower : ∀ vertex, ℕ → Fiber vertex)
    {start finish : V} (walk : G.Walk start finish) {entry bound : ℕ}
    (hwalk : entry + walkSum weight walk ≤ bound) :
    T.walkMap walk (lower start entry) ≤ T.weightedFilteredClosure weight lower bound finish :=
  le_iSup₂_of_le start walk <| le_iSup₂_of_le entry hwalk le_rfl

/-- The weighted filtered closure dominates the data entering at weights at most the bound,
through the empty walks. -/
theorem le_weightedFilteredClosure (lower : ∀ vertex, ℕ → Fiber vertex) {entry bound : ℕ}
    (hentry : entry ≤ bound) (vertex : V) :
    lower vertex entry ≤ T.weightedFilteredClosure weight lower bound vertex :=
  T.walkMap_le_weightedFilteredClosure weight lower (.nil : G.Walk vertex vertex)
    (by simpa using hentry)

/-- The weighted filtered closure increases with the bound. -/
theorem monotone_weightedFilteredClosure (lower : ∀ vertex, ℕ → Fiber vertex) :
    Monotone (T.weightedFilteredClosure weight lower) := fun _ _ hle _ =>
  iSup₂_mono fun _ _ => iSup₂_mono' fun entry hwalk => ⟨entry, hwalk.trans hle, le_rfl⟩

/-- The weighted filtered closure at a bound is the join, over the entry weights at most the
bound, of the filtered closure of the data entering at that weight at the bound reduced by the
entry weight. -/
theorem weightedFilteredClosure_eq_iSup_filteredClosure (lower : ∀ vertex, ℕ → Fiber vertex)
    (bound : ℕ) (vertex : V) :
    T.weightedFilteredClosure weight lower bound vertex =
      ⨆ (entry : ℕ) (_ : entry ≤ bound),
        T.filteredClosure weight (fun vertex => lower vertex entry) (bound - entry) vertex := by
  apply le_antisymm
  · refine iSup₂_le fun start walk => iSup₂_le fun entry hwalk => ?_
    exact le_iSup₂_of_le entry (le_of_add_le_left hwalk)
      (T.walkMap_le_filteredClosure weight (fun vertex => lower vertex entry) walk
        (by omega))
  · refine iSup₂_le fun entry hentry => iSup₂_le fun start walk => iSup_le fun hwalk => ?_
    exact T.walkMap_le_weightedFilteredClosure weight lower walk (by omega)

/-- If the lower data does not depend on the entry weight, the weighted filtered closure is the
filtered closure. -/
theorem weightedFilteredClosure_const (lower : ∀ vertex, Fiber vertex) :
    T.weightedFilteredClosure weight (fun vertex _ => lower vertex) =
      T.filteredClosure weight lower := by
  funext bound vertex
  apply le_antisymm
  · exact iSup₂_le fun start walk => iSup₂_le fun entry hwalk =>
      T.walkMap_le_filteredClosure weight lower walk (le_of_add_le_right hwalk)
  · exact iSup₂_le fun start walk => iSup_le fun hwalk =>
      T.walkMap_le_weightedFilteredClosure weight (fun vertex _ => lower vertex) walk
        (entry := 0) (by simpa using hwalk)

variable {T}

/-- The weighted filtered closure is below every graded family that dominates the data entering
at weights at most the bound and on which every edge raises the bound by at most its weight.
The graded family need not increase with the bound, and only monotone edge maps are needed. -/
theorem weightedFilteredClosure_le (hmono : T.IsMonotone)
    {lower : ∀ vertex, ℕ → Fiber vertex} {family : ℕ → ∀ vertex, Fiber vertex}
    (hlower : ∀ (vertex : V) (entry bound : ℕ), entry ≤ bound →
      lower vertex entry ≤ family bound vertex)
    (hedge : ∀ (edge : E) (level bound : ℕ), level + weight edge ≤ bound →
      T.edgeMap edge (family level (G.source edge)) ≤ family bound (G.target edge)) :
    T.weightedFilteredClosure weight lower ≤ family := by
  intro bound vertex
  rw [weightedFilteredClosure_eq_iSup_filteredClosure]
  refine iSup₂_le fun entry hentry => ?_
  have := filteredClosure_le (T := T) weight hmono (lower := fun vertex => lower vertex entry)
    (family := fun level => family (level + entry))
    (fun level vertex => hlower vertex entry _ (Nat.le_add_left _ _))
    (fun edge level bound hle => hedge edge _ _ (by omega)) (bound - entry) vertex
  simpa only [Nat.sub_add_cancel hentry] using this

/-- Entry at zero is available at every bound, so preservation of nonempty suprema suffices
to transport the weighted closure across an edge. -/
theorem edgeMap_weightedFilteredClosure_le_of_nonemptySup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, ℕ → Fiber vertex) (bound : ℕ) (edge : E) :
    T.edgeMap edge (T.weightedFilteredClosure weight lower bound (G.source edge)) ≤
      T.weightedFilteredClosure weight lower (bound + weight edge) (G.target edge) := by
  have : Nonempty {entry : ℕ // entry ≤ bound} := ⟨⟨0, Nat.zero_le _⟩⟩
  rw [weightedFilteredClosure_eq_iSup_filteredClosure,
    iSup_subtype' (p := fun entry => entry ≤ bound), hsup.map_iSup,
    weightedFilteredClosure_eq_iSup_filteredClosure]
  refine iSup_le fun ⟨entry, he⟩ => le_iSup₂_of_le entry (he.trans (Nat.le_add_right ..)) ?_
  exact (edgeMap_filteredClosure_le_of_nonemptySup weight hsup
    (fun v => lower v entry) (bound - entry) edge).trans
    (T.monotone_filteredClosure weight _ (by omega) _)

/-- For supremum-preserving edge maps, an edge transports the weighted filtered closure at a
bound below the weighted filtered closure at the bound raised by the edge's weight. -/
theorem edgeMap_weightedFilteredClosure_le (hsup : T.PreservesSSup)
    (lower : ∀ vertex, ℕ → Fiber vertex) (bound : ℕ) (edge : E) :
    T.edgeMap edge (T.weightedFilteredClosure weight lower bound (G.source edge)) ≤
      T.weightedFilteredClosure weight lower (bound + weight edge) (G.target edge) :=
  edgeMap_weightedFilteredClosure_le_of_nonemptySup weight hsup.preservesNonemptySSup
    lower bound edge

/-- For edge maps preserving nonempty suprema, the
weighted filtered closure at a bound is the join of the data entering at weights at most the
bound with the transports along the incoming edges of weight at most the bound of the weighted
filtered closure at the bound reduced by that weight. -/
theorem weightedFilteredClosure_eq_bellman_of_nonemptySup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, ℕ → Fiber vertex) (bound : ℕ) (vertex : V) :
    T.weightedFilteredClosure weight lower bound vertex =
      (⨆ (entry : ℕ) (_ : entry ≤ bound), lower vertex entry) ⊔
        ⨆ (edge : IncomingAt (G := G) vertex) (_ : weight edge.1 ≤ bound),
          fiberCast Fiber edge.2 (T.edgeMap edge.1
            (T.weightedFilteredClosure weight lower (bound - weight edge.1)
              (G.source edge.1))) := by
  apply le_antisymm
  · refine iSup₂_le fun start walk => iSup₂_le fun entry hwalk => ?_
    cases walk with
    | nil => exact le_sup_of_le_left (le_iSup₂_of_le entry (by simpa using hwalk) le_rfl)
    | concat edge walk =>
        rw [walkSum_concat] at hwalk
        refine le_sup_of_le_right <|
          le_iSup₂_of_le (⟨edge, rfl⟩ : IncomingAt (G := G) (G.target edge))
            (show weight edge ≤ bound by omega) ?_
        exact hsup.isMonotone edge
          (T.walkMap_le_weightedFilteredClosure weight lower walk
            (show entry + walkSum weight walk ≤ bound - weight edge by omega))
  · refine sup_le (iSup₂_le fun entry hentry =>
      T.le_weightedFilteredClosure weight lower hentry vertex)
      (iSup_le fun ⟨edge, hedge⟩ => iSup_le fun hle => ?_)
    subst hedge
    exact (edgeMap_weightedFilteredClosure_le_of_nonemptySup weight hsup lower _ edge).trans
      (T.monotone_weightedFilteredClosure weight lower (Nat.sub_add_cancel hle).le _)

/-- **Graded Bellman equation with weighted seeds.**  For supremum-preserving edge maps, the
weighted filtered closure at a bound is the join of the data entering at weights at most the
bound with the transports along the incoming edges of weight at most the bound of the weighted
filtered closure at the bound reduced by that weight. -/
theorem weightedFilteredClosure_eq_bellman (hsup : T.PreservesSSup)
    (lower : ∀ vertex, ℕ → Fiber vertex) (bound : ℕ) (vertex : V) :
    T.weightedFilteredClosure weight lower bound vertex =
      (⨆ (entry : ℕ) (_ : entry ≤ bound), lower vertex entry) ⊔
        ⨆ (edge : IncomingAt (G := G) vertex) (_ : weight edge.1 ≤ bound),
          fiberCast Fiber edge.2 (T.edgeMap edge.1
            (T.weightedFilteredClosure weight lower (bound - weight edge.1)
              (G.source edge.1))) :=
  weightedFilteredClosure_eq_bellman_of_nonemptySup weight hsup.preservesNonemptySSup
    lower bound vertex

/-- **Generator criterion with weighted seeds.**  For supremum-preserving edge maps, suppose
every accepted element lies below the weighted filtered closure at its weight, the data entering
at each weight lies below the join of the accepted generators of at most that weight, and the
image along an edge of every accepted generator lies below the join of the accepted generators
of weight at most the generator's weight plus the edge weight.  Then the joins of the accepted
generators are the weighted filtered closure at every bound. -/
theorem generatorJoin_eq_weightedFilteredClosure (hsup : T.PreservesSSup)
    {lower : ∀ vertex, ℕ → Fiber vertex} {accepted : ∀ vertex, Set (ℕ × Fiber vertex)}
    (hsound : ∀ vertex, ∀ generator ∈ accepted vertex,
      generator.2 ≤ T.weightedFilteredClosure weight lower generator.1 vertex)
    (hlower : ∀ (vertex : V) (entry : ℕ), lower vertex entry ≤ generatorJoin accepted entry vertex)
    (hstep : ∀ (edge : E), ∀ generator ∈ accepted (G.source edge),
      T.edgeMap edge generator.2 ≤
        generatorJoin accepted (generator.1 + weight edge) (G.target edge)) :
    generatorJoin accepted = T.weightedFilteredClosure weight lower := by
  refine le_antisymm (fun bound vertex => iSup₂_le fun generator hgen => iSup_le fun hle =>
    (hsound vertex generator hgen).trans
      (T.monotone_weightedFilteredClosure weight lower hle vertex)) ?_
  refine weightedFilteredClosure_le weight hsup.isMonotone
    (fun vertex entry bound hle => (hlower vertex entry).trans
      (monotone_generatorJoin accepted hle vertex))
    fun edge level bound hle => ?_
  change T.edgeMap edge (⨆ (generator ∈ accepted (G.source edge))
    (_ : generator.1 ≤ level), generator.2) ≤ _
  simp only [hsup.map_iSup]
  exact iSup₂_le fun generator hgen => iSup_le fun hgl =>
    (hstep edge generator hgen).trans (monotone_generatorJoin accepted (by omega) _)

end CompleteLattice

/-! ### Cheapest witnesses with weighted seeds -/

section Linear

variable {R : Type uR} [Semiring R] {W : V → Type uW}
variable [∀ vertex, AddCommMonoid (W vertex)] [∀ vertex, Module R (W vertex)]
variable {L : Transport G W} {T : Transport G fun vertex => Submodule R (W vertex)}
variable {linearMap : ∀ edge : E, W (G.source edge) →ₗ[R] W (G.target edge)}

/-- The weighted lower data of weighted seeds: at a vertex and an entry weight, the span of the
seed vectors entering at that vertex at that weight. -/
def seedSpans (R : Type uR) [Semiring R] {W : V → Type uW} [∀ vertex, AddCommMonoid (W vertex)]
    [∀ vertex, Module R (W vertex)] (seed : ∀ vertex, Set (W vertex × ℕ)) (vertex : V)
    (entry : ℕ) : Submodule R (W vertex) :=
  Submodule.span R {point | (point, entry) ∈ seed vertex}

variable (weight : E → ℕ)

/-- The weighted filtered closure of the seed spans lies in a subspace exactly when every seed
vector transported along a walk whose weight plus the seed's entry weight is at most the bound
lies in it. -/
theorem weightedFilteredClosure_seedSpans_le_iff
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex × ℕ)) (bound : ℕ) {vertex : V}
    (subspace : Submodule R (W vertex)) :
    T.weightedFilteredClosure weight (seedSpans R seed) bound vertex ≤ subspace ↔
      ∀ (start : V) (walk : G.Walk start vertex), ∀ seedPoint ∈ seed start,
        seedPoint.2 + walkSum weight walk ≤ bound → L.walkMap walk seedPoint.1 ∈ subspace := by
  simp only [weightedFilteredClosure, seedSpans, iSup_le_iff,
    walkMap_span_of_edgeMap_eq_map hL hT, Submodule.span_le, Set.image_subset_iff]
  refine forall₂_congr fun start walk => ⟨fun h seedPoint hseed hle => ?_,
    fun h entry hle point hpoint => h (point, entry) hpoint hle⟩
  exact h seedPoint.2 hle (show (seedPoint.1, seedPoint.2) ∈ seed start from hseed)

/-- **Witnesses and the weighted filtered closure.**  Some seed vector, transported along a walk
whose weight plus the seed's entry weight is at most the bound, is not annihilated by a
functional exactly when the weighted filtered closure of the seed spans at that bound is not
contained in the kernel of the functional. -/
theorem exists_weightedWitness_iff_not_weightedFilteredClosure_le_ker
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex × ℕ)) (bound : ℕ) {vertex : V} {M : Type uM}
    [AddCommMonoid M] [Module R M] (functional : W vertex →ₗ[R] M) :
    (∃ (start : V) (walk : G.Walk start vertex), ∃ seedPoint ∈ seed start,
        seedPoint.2 + walkSum weight walk ≤ bound ∧
          functional (L.walkMap walk seedPoint.1) ≠ 0) ↔
      ¬ T.weightedFilteredClosure weight (seedSpans R seed) bound vertex ≤
        LinearMap.ker functional := by
  rw [weightedFilteredClosure_seedSpans_le_iff weight hL hT]
  simp only [LinearMap.mem_ker]
  push Not
  rfl

/-- **Cheapest witness with weighted seeds.**  A natural number is the least total weight, the
entry weight of a seed plus the weight of a walk, along which the seed vector is transported
outside the kernel of the functional exactly when it is the least bound at which the weighted
filtered closure of the seed spans is not contained in that kernel. -/
theorem isLeast_weightedWitnessWeight_iff
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex × ℕ)) {vertex : V} {M : Type uM} [AddCommMonoid M]
    [Module R M] (functional : W vertex →ₗ[R] M) (least : ℕ) :
    IsLeast {cost | ∃ (start : V) (walk : G.Walk start vertex), ∃ seedPoint ∈ seed start,
        seedPoint.2 + walkSum weight walk = cost ∧
          functional (L.walkMap walk seedPoint.1) ≠ 0} least ↔
      IsLeast {bound | ¬ T.weightedFilteredClosure weight (seedSpans R seed) bound vertex ≤
        LinearMap.ker functional} least := by
  refine isLeast_iff_isLeast_upward fun bound => ?_
  rw [Set.mem_ofPred_eq,
    ← exists_weightedWitness_iff_not_weightedFilteredClosure_le_ker weight hL hT]
  constructor
  · rintro ⟨start, walk, seedPoint, hseed, hwalk, hpoint⟩
    exact ⟨_, ⟨start, walk, seedPoint, hseed, rfl, hpoint⟩, hwalk⟩
  · rintro ⟨_, ⟨start, walk, seedPoint, hseed, rfl, hpoint⟩, hwalk⟩
    exact ⟨start, walk, seedPoint, hseed, hwalk, hpoint⟩

/-- **Witnesses from accepted generators with weighted seeds.**  Under the hypotheses of the
generator criterion with weighted seeds for the subspace transport, a seed vector transported
along a walk whose weight plus the seed's entry weight is at most the bound is not annihilated
by a functional exactly when some accepted generator at the vertex of weight at most the bound
is not contained in the kernel of the functional. -/
theorem exists_weightedWitness_iff_exists_generator
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex × ℕ))
    {accepted : ∀ vertex, Set (ℕ × Submodule R (W vertex))}
    (hsound : ∀ vertex, ∀ generator ∈ accepted vertex, generator.2 ≤
      T.weightedFilteredClosure weight (seedSpans R seed) generator.1 vertex)
    (hlower : ∀ (vertex : V) (entry : ℕ),
      seedSpans R seed vertex entry ≤ generatorJoin accepted entry vertex)
    (hstep : ∀ (edge : E), ∀ generator ∈ accepted (G.source edge),
      T.edgeMap edge generator.2 ≤
        generatorJoin accepted (generator.1 + weight edge) (G.target edge))
    (bound : ℕ) {vertex : V} {M : Type uM} [AddCommMonoid M] [Module R M]
    (functional : W vertex →ₗ[R] M) :
    (∃ (start : V) (walk : G.Walk start vertex), ∃ seedPoint ∈ seed start,
        seedPoint.2 + walkSum weight walk ≤ bound ∧
          functional (L.walkMap walk seedPoint.1) ≠ 0) ↔
      ∃ generator ∈ accepted vertex, generator.1 ≤ bound ∧
        ¬ generator.2 ≤ LinearMap.ker functional := by
  rw [exists_weightedWitness_iff_not_weightedFilteredClosure_le_ker weight hL hT,
    ← generatorJoin_eq_weightedFilteredClosure weight
      (preservesSSup_of_edgeMap_eq_map linearMap hT) hsound hlower hstep]
  simp only [generatorJoin, iSup_le_iff]
  push Not
  rfl

end Linear

end Transport
end Maths
