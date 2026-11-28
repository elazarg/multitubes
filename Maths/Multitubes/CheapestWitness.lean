/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.FilteredClosure

/-!
# Cheapest witnesses of a linear transport

Let `L` be a transport whose edge maps are linear maps `linearMap edge`, and let `T` be its
subspace transport, whose edge maps take images `Submodule.map (linearMap edge)` of subspaces.
Fix seed vectors `seed vertex` at each vertex, natural-number edge weights, and a linear
functional `functional` on the fiber at a vertex `vertex`.  A *witness* of weight at most a bound
is a walk to `vertex` of total weight at most the bound, starting at a vertex carrying a seed
vector whose transport along the walk is not annihilated by `functional`.

The subspace transport carries the span of a set of vectors to the span of their transports
(`Maths.Transport.walkMap_span_of_edgeMap_eq_map`), so the filtered closure of the seed spans is
the span of the transported seed vectors along walks of bounded weight.  A functional is nonzero
on a span exactly when it is nonzero on a spanning vector.  Hence a witness of weight at most a
bound exists exactly when the filtered closure at that bound is not contained in the kernel of
the functional (`Maths.Transport.exists_witness_iff_not_filteredClosure_le_ker`), and the least
weight of a witness is the least bound at which the filtered closure leaves the kernel
(`Maths.Transport.isLeast_witnessWeight_iff`).

Combined with the generator criterion `Maths.Transport.generatorJoin_eq_filteredClosure`, a
witness of weight at most a bound exists exactly when some accepted generator of weight at most
the bound is not contained in the kernel
(`Maths.Transport.exists_witness_iff_exists_generator`).  This is the correctness of reading a
cheapest witness off the accepted generators of a greedy computation of the filtered closure.

Seeds here enter at weight zero, through the lower data of the filtered closure.

## Main results

* `Maths.Transport.walkMap_span_of_edgeMap_eq_map`: the subspace transport carries spans to the
  spans of the transported vectors.
* `Maths.Transport.filteredClosure_span_le_iff`: the filtered closure of the seed spans lies in a
  subspace exactly when every transported seed vector along a walk of bounded weight does.
* `Maths.Transport.exists_witness_iff_not_filteredClosure_le_ker`: a witness of weight at most a
  bound exists exactly when the filtered closure leaves the kernel of the functional.
* `Maths.Transport.isLeast_witnessWeight_iff`: the least witness weight is the least bound at
  which the filtered closure leaves the kernel.
* `Maths.Transport.exists_witness_iff_exists_generator`: under the generator criterion, a
  witness of weight at most a bound exists exactly when an accepted generator of weight at most
  the bound leaves the kernel.

## Tags

cheapest distinguishing word, weighted automaton equivalence, shortest witness, linear transport,
subspace transport, filtered closure
-/

@[expose] public section

namespace Maths
namespace Transport

universe uV uE uR uW uM

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
variable {R : Type uR} [Semiring R] {W : V → Type uW}
variable [∀ vertex, AddCommMonoid (W vertex)] [∀ vertex, Module R (W vertex)]
variable {L : Transport G W} {T : Transport G fun vertex => Submodule R (W vertex)}
variable {linearMap : ∀ edge : E, W (G.source edge) →ₗ[R] W (G.target edge)}

/-- The subspace transport of a linear transport carries the span of a set of vectors along a
walk to the span of the transported vectors. -/
theorem walkMap_span_of_edgeMap_eq_map (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    {start finish : V} (walk : G.Walk start finish) (vectors : Set (W start)) :
    T.walkMap walk (Submodule.span R vectors) =
      Submodule.span R (L.walkMap walk '' vectors) := by
  induction walk with
  | nil => exact (congrArg (Submodule.span R) (Set.image_id vectors)).symm
  | concat edge walk ih =>
      rw [walkMap_concat, ih, hT, Submodule.map_span, ← Set.image_comp, hL]
      rfl

variable (weight : E → ℕ)

/-- The filtered closure of the seed spans lies in a subspace exactly when every seed vector
transported along a walk of weight at most the bound lies in it. -/
theorem filteredClosure_span_le_iff (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex)) (bound : ℕ) {vertex : V}
    (subspace : Submodule R (W vertex)) :
    T.filteredClosure weight (fun vertex => Submodule.span R (seed vertex)) bound vertex ≤
        subspace ↔
      ∀ (start : V) (walk : G.Walk start vertex), walkSum weight walk ≤ bound →
        ∀ point ∈ seed start, L.walkMap walk point ∈ subspace := by
  simp only [filteredClosure, iSup_le_iff, walkMap_span_of_edgeMap_eq_map hL hT,
    Submodule.span_le, Set.image_subset_iff]
  rfl

/-- **Witnesses and the filtered closure.**  A seed vector transported along a walk of weight at
most the bound is not annihilated by a functional exactly when the filtered closure of the seed
spans at that bound is not contained in the kernel of the functional. -/
theorem exists_witness_iff_not_filteredClosure_le_ker
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex)) (bound : ℕ) {vertex : V} {M : Type uM}
    [AddCommMonoid M] [Module R M] (functional : W vertex →ₗ[R] M) :
    (∃ (start : V) (walk : G.Walk start vertex), walkSum weight walk ≤ bound ∧
        ∃ point ∈ seed start, functional (L.walkMap walk point) ≠ 0) ↔
      ¬ T.filteredClosure weight (fun vertex => Submodule.span R (seed vertex)) bound vertex ≤
        LinearMap.ker functional := by
  rw [filteredClosure_span_le_iff weight hL hT]
  simp only [LinearMap.mem_ker]
  push Not
  rfl

/-- In a partial order, a set and its upward closure have the same least elements. -/
private theorem isLeast_iff_isLeast_upward {α : Type*} [PartialOrder α] {low up : Set α}
    (hup : ∀ bound, bound ∈ up ↔ ∃ value ∈ low, value ≤ bound) {least : α} :
    IsLeast low least ↔ IsLeast up least := by
  constructor
  · exact fun ⟨hmem, hlow⟩ => ⟨(hup least).2 ⟨least, hmem, le_rfl⟩,
      fun bound hbound => by
        obtain ⟨value, hvalue, hle⟩ := (hup bound).1 hbound
        exact (hlow hvalue).trans hle⟩
  · rintro ⟨hmem, hlow⟩
    obtain ⟨value, hvalue, hle⟩ := (hup least).1 hmem
    have heq : value = least := le_antisymm hle (hlow ((hup value).2 ⟨value, hvalue, le_rfl⟩))
    exact ⟨heq ▸ hvalue, fun other hother => hlow ((hup other).2 ⟨other, hother, le_rfl⟩)⟩

/-- **Cheapest witness.**  A natural number is the least weight of a walk to the vertex along
which some seed vector is transported outside the kernel of the functional exactly when it is
the least bound at which the filtered closure of the seed spans is not contained in that
kernel. -/
theorem isLeast_witnessWeight_iff (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex)) {vertex : V} {M : Type uM} [AddCommMonoid M] [Module R M]
    (functional : W vertex →ₗ[R] M) (least : ℕ) :
    IsLeast {cost | ∃ (start : V) (walk : G.Walk start vertex), walkSum weight walk = cost ∧
        ∃ point ∈ seed start, functional (L.walkMap walk point) ≠ 0} least ↔
      IsLeast {bound | ¬ T.filteredClosure weight (fun vertex => Submodule.span R (seed vertex))
        bound vertex ≤ LinearMap.ker functional} least := by
  refine isLeast_iff_isLeast_upward fun bound => ?_
  rw [Set.mem_ofPred_eq, ← exists_witness_iff_not_filteredClosure_le_ker weight hL hT]
  constructor
  · rintro ⟨start, walk, hwalk, hpoint⟩
    exact ⟨_, ⟨start, walk, rfl, hpoint⟩, hwalk⟩
  · rintro ⟨_, ⟨start, walk, rfl, hpoint⟩, hwalk⟩
    exact ⟨start, walk, hwalk, hpoint⟩

/-- **Witnesses from accepted generators.**  Under the hypotheses of the generator criterion for
the subspace transport, a seed vector transported along a walk of weight at most the bound is
not annihilated by a functional exactly when some accepted generator at the vertex of weight at
most the bound is not contained in the kernel of the functional. -/
theorem exists_witness_iff_exists_generator
    (hL : ∀ edge : E, ⇑(linearMap edge) = L.edgeMap edge)
    (hT : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge))
    (seed : ∀ vertex, Set (W vertex))
    {accepted : ∀ vertex, Set (ℕ × Submodule R (W vertex))}
    (hsound : ∀ vertex, ∀ generator ∈ accepted vertex, generator.2 ≤
      T.filteredClosure weight (fun vertex => Submodule.span R (seed vertex)) generator.1 vertex)
    (hlower : (fun vertex => Submodule.span R (seed vertex)) ≤ generatorJoin accepted 0)
    (hstep : ∀ (edge : E), ∀ generator ∈ accepted (G.source edge),
      T.edgeMap edge generator.2 ≤
        generatorJoin accepted (generator.1 + weight edge) (G.target edge))
    (bound : ℕ) {vertex : V} {M : Type uM} [AddCommMonoid M] [Module R M]
    (functional : W vertex →ₗ[R] M) :
    (∃ (start : V) (walk : G.Walk start vertex), walkSum weight walk ≤ bound ∧
        ∃ point ∈ seed start, functional (L.walkMap walk point) ≠ 0) ↔
      ∃ generator ∈ accepted vertex, generator.1 ≤ bound ∧
        ¬ generator.2 ≤ LinearMap.ker functional := by
  rw [exists_witness_iff_not_filteredClosure_le_ker weight hL hT,
    ← generatorJoin_eq_filteredClosure weight (preservesSSup_of_edgeMap_eq_map linearMap hT)
      hsound hlower hstep]
  simp only [generatorJoin, iSup_le_iff]
  push Not
  rfl

end Transport
end Maths
