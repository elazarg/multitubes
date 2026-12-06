/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.KrullDimension

/-!
# Weight-filtered path closure

Let `T` be a transport with complete-lattice fibers, let `weight : E → ℕ` be natural-number
edge weights, and let `lower` be lower data.  The **weight-filtered path closure**
`Maths.Transport.filteredClosure` at a bound `bound` is the join of the lower data transported
along the walks of total weight at most `bound`.  It increases with the bound, and its join over
all bounds is the path closure `Maths.Transport.pathClosure`.

For supremum-preserving edge maps it satisfies the **graded Bellman equation**
`Maths.Transport.filteredClosure_eq_bellman`: its value at a bound is the lower data joined with
the values transported along each incoming edge from the closure at the bound reduced by that
edge's weight.  It is the least family, graded by the bound, that dominates the lower data and
on which every edge raises the bound by at most its weight
(`Maths.Transport.filteredClosure_isLeast`).  Equivalently, it is the least lax majorant of the
constant lower data for the weight-graded transport `Maths.Transport.graded`, whose fibers are
the sequences `ℕ → Fiber v` (`Maths.Transport.filteredClosure_eq_leastLaxMajorant`).

The **generator criterion** `Maths.Transport.generatorJoin_eq_filteredClosure` is the
correctness invariant of a greedy computation of the filtered closure in order of increasing
weight.  Such a computation keeps, at each vertex, a set of accepted generators: pairs of a
weight and a fiber element.  Each accepted element is sound, lying below the filtered closure at
its weight, and the image along an edge of each accepted generator lies below the join of the
accepted generators of weight at most the generator's weight plus the edge weight.  This is
exactly what the computation maintains when each candidate image is either accepted or
discarded because it already lies below the join of the generators accepted before it, all of
which have no larger weight.  Under these two conditions the joins of the accepted generators
are the filtered closure at every bound.

Each acceptance strictly increases the running join at its vertex, so the number of acceptances
at a vertex is bounded by the height of the fiber
(`Maths.Transport.acceptances_le_height`), and for subspace fibers by the dimension
(`Maths.Transport.acceptances_le_finrank`).  Edge maps given by images of subspaces under
linear maps preserve suprema (`Maths.Transport.preservesSSup_of_edgeMap_eq_map`), so the
subspace transport of a linear transport falls under the criterion.

## Main definitions

* `Maths.Transport.filteredClosure`: the join of the lower data transported along the walks of
  total weight at most a bound.
* `Maths.Transport.graded`: the weight-graded transport on sequences of fiber elements.
* `Maths.Transport.generatorJoin`: the join of the accepted generators of weight at most a bound.

## Main results

* `Maths.Transport.monotone_filteredClosure`: the filtered closure increases with the bound.
* `Maths.Transport.iSup_filteredClosure`: its join over all bounds is the path closure.
* `Maths.Transport.filteredClosure_eq_bellman_of_nonemptySup`: the graded Bellman equation
  holds for maps preserving nonempty suprema, including maps with a positive floor.
* `Maths.Transport.filteredClosure_le`: the filtered closure is below every graded family
  dominating the lower data on which every edge raises the bound by at most its weight.
* `Maths.Transport.filteredClosure_isLeast`: it is the least monotone such family.
* `Maths.Transport.isLaxSection_graded_iff`: lax sections of the weight-graded transport.
* `Maths.Transport.filteredClosure_eq_leastLaxMajorant`: the filtered closure is the least lax
  majorant of the constant lower data for the weight-graded transport.
* `Maths.Transport.generatorJoin_le_filteredClosure` and
  `Maths.Transport.filteredClosure_le_generatorJoin`: the two halves of the generator criterion.
* `Maths.Transport.generatorJoin_eq_filteredClosure`: the generator criterion.
* `Maths.Transport.acceptances_le_height` and `Maths.Transport.acceptances_le_krullDim`: strictly
  increasing acceptances are bounded by the height of their join and by the Krull dimension.
* `Maths.Transport.acceptances_le_finrank`: for subspaces, by the dimension of their join.
* `Maths.Transport.preservesSSup_of_edgeMap_eq_map`: images of subspaces under linear maps
  preserve suprema.

## References

* E. W. Dijkstra, *A note on two problems in connexion with graphs*, Numer. Math. 1 (1959),
  269-271.
* D. E. Knuth, *A generalization of Dijkstra's algorithm*, Inf. Process. Lett. 6 (1977), 1-5.

## Tags

Dijkstra's algorithm, shortest path, graded closure, filtered closure, Bellman equation,
greedy algorithm, generators, height, subspace transport
-/

@[expose] public section

noncomputable section

namespace Maths
namespace Transport

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
variable {Fiber : V → Type uF} (T : Transport G Fiber)

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)] (weight : E → ℕ)

/-! ### The filtered closure -/

/-- The join of the lower data transported along the walks ending at the selected vertex whose
total weight is at most `bound`.  Empty walks are included. -/
def filteredClosure (lower : ∀ vertex, Fiber vertex) (bound : ℕ) (vertex : V) : Fiber vertex :=
  ⨆ (start : V) (walk : G.Walk start vertex) (_ : walkSum weight walk ≤ bound),
    T.walkMap walk (lower start)

/-- A walk of weight at most the bound contributes to the filtered closure. -/
theorem walkMap_le_filteredClosure (lower : ∀ vertex, Fiber vertex) {start finish : V}
    (walk : G.Walk start finish) {bound : ℕ} (hwalk : walkSum weight walk ≤ bound) :
    T.walkMap walk (lower start) ≤ T.filteredClosure weight lower bound finish :=
  le_iSup₂_of_le start walk <| le_iSup_of_le hwalk le_rfl

/-- The filtered closure dominates the lower data at every bound, through the empty walks. -/
theorem le_filteredClosure (lower : ∀ vertex, Fiber vertex) (bound : ℕ) :
    lower ≤ T.filteredClosure weight lower bound := fun vertex =>
  T.walkMap_le_filteredClosure weight lower (.nil : G.Walk vertex vertex) (by simp)

/-- The filtered closure increases with the bound. -/
theorem monotone_filteredClosure (lower : ∀ vertex, Fiber vertex) :
    Monotone (T.filteredClosure weight lower) := fun _ _ hle _ =>
  iSup₂_mono fun _ _ => iSup_le fun hwalk => le_iSup_of_le (hwalk.trans hle) le_rfl

/-- The join of the filtered closures over all bounds is the path closure. -/
theorem iSup_filteredClosure (lower : ∀ vertex, Fiber vertex) :
    ⨆ bound, T.filteredClosure weight lower bound = T.pathClosure lower := by
  refine le_antisymm (iSup_le fun _ _ => iSup₂_mono fun _ _ => iSup_le fun _ => le_rfl)
    fun vertex => ?_
  rw [iSup_apply]
  exact iSup₂_le fun start walk => le_iSup_of_le (walkSum weight walk)
    (T.walkMap_le_filteredClosure weight lower walk le_rfl)

variable {T}

/-- The empty walk is admissible at every bound, so nonempty suprema suffice to transport the
filtered closure across an edge. -/
theorem edgeMap_filteredClosure_le_of_nonemptySup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) (bound : ℕ) (edge : E) :
    T.edgeMap edge (T.filteredClosure weight lower bound (G.source edge)) ≤
      T.filteredClosure weight lower (bound + weight edge) (G.target edge) := by
  let Walks := {p : (Σ start, G.Walk start (G.source edge)) // walkSum weight p.2 ≤ bound}
  have : Nonempty Walks := ⟨⟨⟨_, .nil⟩, by simp⟩⟩
  have heq : T.filteredClosure weight lower bound (G.source edge) =
      ⨆ p : Walks, T.walkMap p.val.2 (lower p.val.1) := by
    simp only [Walks, iSup_subtype, iSup_sigma, filteredClosure]
  rw [heq, hsup.map_iSup]
  refine iSup_le fun p => T.walkMap_le_filteredClosure weight lower (p.val.2.concat edge) ?_
  rw [walkSum_concat]
  exact Nat.add_le_add_right p.property _

/-- For supremum-preserving edge maps, an edge transports the filtered closure at a bound below
the filtered closure at the bound raised by the edge's weight. -/
theorem edgeMap_filteredClosure_le (hsup : T.PreservesSSup) (lower : ∀ vertex, Fiber vertex)
    (bound : ℕ) (edge : E) :
    T.edgeMap edge (T.filteredClosure weight lower bound (G.source edge)) ≤
      T.filteredClosure weight lower (bound + weight edge) (G.target edge) :=
  edgeMap_filteredClosure_le_of_nonemptySup weight hsup.preservesNonemptySSup lower bound edge

/-- For edge maps preserving nonempty suprema, the filtered closure at a
bound is the lower data joined with the transports along the incoming edges of weight at most
the bound of the filtered closure at the bound reduced by that weight. -/
theorem filteredClosure_eq_bellman_of_nonemptySup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex)
    (bound : ℕ) (vertex : V) :
    T.filteredClosure weight lower bound vertex =
      lower vertex ⊔ ⨆ (edge : IncomingAt (G := G) vertex) (_ : weight edge.1 ≤ bound),
        fiberCast Fiber edge.2 (T.edgeMap edge.1
          (T.filteredClosure weight lower (bound - weight edge.1) (G.source edge.1))) := by
  apply le_antisymm
  · refine iSup₂_le fun start walk => iSup_le fun hwalk => ?_
    cases walk with
    | nil => exact le_sup_left
    | concat edge walk =>
        rw [walkSum_concat] at hwalk
        refine le_sup_of_le_right <|
          le_iSup₂_of_le (⟨edge, rfl⟩ : IncomingAt (G := G) (G.target edge))
            (le_add_self.trans hwalk) ?_
        exact hsup.isMonotone edge
          (T.walkMap_le_filteredClosure weight lower walk (Nat.le_sub_of_add_le hwalk))
  · refine sup_le (T.le_filteredClosure weight lower bound vertex)
      (iSup_le fun ⟨edge, hedge⟩ => iSup_le fun hle => ?_)
    subst hedge
    exact (edgeMap_filteredClosure_le_of_nonemptySup weight hsup lower _ edge).trans
      (T.monotone_filteredClosure weight lower (Nat.sub_add_cancel hle).le _)

/-- **Graded Bellman equation.**  For supremum-preserving edge maps, the filtered closure at a
bound is the lower data joined with the transports along the incoming edges of weight at most
the bound of the filtered closure at the bound reduced by that weight. -/
theorem filteredClosure_eq_bellman (hsup : T.PreservesSSup) (lower : ∀ vertex, Fiber vertex)
    (bound : ℕ) (vertex : V) :
    T.filteredClosure weight lower bound vertex =
      lower vertex ⊔ ⨆ (edge : IncomingAt (G := G) vertex) (_ : weight edge.1 ≤ bound),
        fiberCast Fiber edge.2 (T.edgeMap edge.1
          (T.filteredClosure weight lower (bound - weight edge.1) (G.source edge.1))) :=
  filteredClosure_eq_bellman_of_nonemptySup weight hsup.preservesNonemptySSup lower bound vertex

/-- The filtered closure is below every graded family that dominates the lower data at every
bound and on which every edge raises the bound by at most its weight.  The graded family need
not increase with the bound, and only monotone edge maps are needed. -/
theorem filteredClosure_le (hmono : T.IsMonotone) {lower : ∀ vertex, Fiber vertex}
    {family : ℕ → ∀ vertex, Fiber vertex} (hlower : ∀ bound, lower ≤ family bound)
    (hedge : ∀ (edge : E) (level bound : ℕ), level + weight edge ≤ bound →
      T.edgeMap edge (family level (G.source edge)) ≤ family bound (G.target edge)) :
    T.filteredClosure weight lower ≤ family := by
  have key : ∀ {start finish : V} (walk : G.Walk start finish) (bound : ℕ),
      walkSum weight walk ≤ bound → T.walkMap walk (lower start) ≤ family bound finish := by
    intro start finish walk
    induction walk with
    | nil => exact fun bound _ => hlower bound start
    | concat edge walk ih =>
        intro bound hbound
        rw [walkSum_concat] at hbound
        rw [walkMap_concat]
        exact (hmono edge (ih _ le_rfl)).trans (hedge edge _ bound hbound)
  exact fun bound vertex => iSup₂_le fun start walk => iSup_le (key walk bound)

/-- **Least graded lax section.**  For supremum-preserving edge maps, the filtered closure is
the least family graded by the bound that increases with the bound, dominates the lower data at
bound zero, and on which every edge raises the bound by at most its weight. -/
theorem filteredClosure_isLeast (hsup : T.PreservesSSup) (lower : ∀ vertex, Fiber vertex) :
    IsLeast {family : ℕ → ∀ vertex, Fiber vertex | Monotone family ∧ lower ≤ family 0 ∧
        ∀ (bound : ℕ) (edge : E), T.edgeMap edge (family bound (G.source edge)) ≤
          family (bound + weight edge) (G.target edge)}
      (T.filteredClosure weight lower) :=
  ⟨⟨T.monotone_filteredClosure weight lower, T.le_filteredClosure weight lower 0,
      edgeMap_filteredClosure_le weight hsup lower⟩,
    fun _ ⟨hfamily, hlower, hedge⟩ => filteredClosure_le weight hsup.isMonotone
      (fun bound => hlower.trans (hfamily (Nat.zero_le bound)))
      fun edge level _ hle => (hedge level edge).trans (hfamily hle _)⟩

/-! ### The weight-graded transport -/

variable (T)

/-- The weight-graded transport.  Its fiber at a vertex is the sequences of fiber elements
indexed by a bound, and an edge carries a sequence to the sequence whose value at a bound is the
join of the edge images of its values at the levels at most the bound reduced by the edge's
weight. -/
def graded : Transport G (fun vertex => ℕ → Fiber vertex) where
  edgeMap edge family bound :=
    ⨆ (level : ℕ) (_ : level + weight edge ≤ bound), T.edgeMap edge (family level)

variable {T}

/-- The weight-graded transport of a transport with monotone edge maps has monotone edge
maps. -/
theorem IsMonotone.graded (hmono : T.IsMonotone) : (T.graded weight).IsMonotone :=
  fun edge _ _ hle _ => iSup₂_mono fun level _ => hmono edge (hle level)

/-- A lax section of the weight-graded transport is a graded family on which every edge raises
the bound by at most its weight. -/
theorem isLaxSection_graded_iff {family : ∀ vertex, ℕ → Fiber vertex} :
    (T.graded weight).IsLaxSection family ↔
      ∀ (edge : E) (level bound : ℕ), level + weight edge ≤ bound →
        T.edgeMap edge (family (G.source edge) level) ≤ family (G.target edge) bound :=
  ⟨fun h edge level bound hle => (le_iSup₂_of_le level hle le_rfl).trans (h edge bound),
    fun h edge bound => iSup₂_le fun level hle => h edge level bound hle⟩

/-- For supremum-preserving edge maps, the filtered closure is the least lax majorant of the
constant lower data for the weight-graded transport. -/
theorem filteredClosure_eq_leastLaxMajorant (hsup : T.PreservesSSup)
    (lower : ∀ vertex, Fiber vertex) :
    (fun vertex bound => T.filteredClosure weight lower bound vertex) =
      (T.graded weight).leastLaxMajorant fun vertex _ => lower vertex := by
  refine ((leastLaxMajorant_isLeast (hsup.isMonotone.graded weight) _).unique
    ⟨⟨fun vertex bound => T.le_filteredClosure weight lower bound vertex,
      isLaxSection_graded_iff weight |>.2 fun edge level bound hle =>
        (edgeMap_filteredClosure_le weight hsup lower level edge).trans
          (T.monotone_filteredClosure weight lower hle _)⟩, fun family hfamily => ?_⟩).symm
  have := filteredClosure_le (T := T) weight hsup.isMonotone
    (family := fun bound vertex => family vertex bound) (lower := lower)
    (fun bound vertex => hfamily.1 vertex bound) ((isLaxSection_graded_iff weight).1 hfamily.2)
  exact fun vertex bound => this bound vertex

/-! ### The generator criterion -/

/-- The join, at a vertex, of the accepted generators of weight at most `bound`.  An accepted
generator is a pair of a weight and a fiber element. -/
def generatorJoin (accepted : ∀ vertex, Set (ℕ × Fiber vertex)) (bound : ℕ) (vertex : V) :
    Fiber vertex :=
  ⨆ (generator ∈ accepted vertex) (_ : generator.1 ≤ bound), generator.2

/-- The join of the accepted generators increases with the bound. -/
theorem monotone_generatorJoin (accepted : ∀ vertex, Set (ℕ × Fiber vertex)) :
    Monotone (generatorJoin accepted) := fun _ _ hle _ =>
  iSup₂_mono fun _ _ => iSup_le fun hgen => le_iSup_of_le (hgen.trans hle) le_rfl

/-- **Soundness half of the generator criterion.**  If every accepted element lies below the
filtered closure at its weight, the joins of the accepted generators lie below the filtered
closure.  No hypothesis on the edge maps is needed. -/
theorem generatorJoin_le_filteredClosure {lower : ∀ vertex, Fiber vertex}
    {accepted : ∀ vertex, Set (ℕ × Fiber vertex)}
    (hsound : ∀ vertex, ∀ generator ∈ accepted vertex,
      generator.2 ≤ T.filteredClosure weight lower generator.1 vertex) :
    generatorJoin accepted ≤ T.filteredClosure weight lower := fun _ vertex =>
  iSup₂_le fun generator hgen => iSup_le fun hle =>
    (hsound vertex generator hgen).trans (T.monotone_filteredClosure weight lower hle vertex)

/-- **Completeness half of the generator criterion.**  For supremum-preserving edge maps, if
the accepted generators of weight zero dominate the lower data and the image along an edge of
every accepted generator lies below the join of the accepted generators of weight at most the
generator's weight plus the edge weight, the filtered closure lies below the joins of the
accepted generators. -/
theorem filteredClosure_le_generatorJoin (hsup : T.PreservesSSup)
    {lower : ∀ vertex, Fiber vertex} {accepted : ∀ vertex, Set (ℕ × Fiber vertex)}
    (hlower : lower ≤ generatorJoin accepted 0)
    (hstep : ∀ (edge : E), ∀ generator ∈ accepted (G.source edge),
      T.edgeMap edge generator.2 ≤
        generatorJoin accepted (generator.1 + weight edge) (G.target edge)) :
    T.filteredClosure weight lower ≤ generatorJoin accepted := by
  refine filteredClosure_le weight hsup.isMonotone
    (fun bound => hlower.trans (monotone_generatorJoin accepted (Nat.zero_le bound)))
    fun edge level bound hle => ?_
  change T.edgeMap edge (⨆ (generator ∈ accepted (G.source edge))
    (_ : generator.1 ≤ level), generator.2) ≤ _
  simp only [hsup.map_iSup]
  exact iSup₂_le fun generator hgen => iSup_le fun hgl =>
    (hstep edge generator hgen).trans (monotone_generatorJoin accepted (by omega) _)

/-- **Generator criterion.**  For supremum-preserving edge maps, suppose every accepted element
lies below the filtered closure at its weight, the accepted generators of weight zero dominate
the lower data, and the image along an edge of every accepted generator lies below the join of
the accepted generators of weight at most the generator's weight plus the edge weight.  Then the
joins of the accepted generators are the filtered closure at every bound.  These are the
invariants of a greedy computation in order of increasing weight that accepts a candidate
image exactly when it is not below the join of the generators already accepted. -/
theorem generatorJoin_eq_filteredClosure (hsup : T.PreservesSSup)
    {lower : ∀ vertex, Fiber vertex} {accepted : ∀ vertex, Set (ℕ × Fiber vertex)}
    (hsound : ∀ vertex, ∀ generator ∈ accepted vertex,
      generator.2 ≤ T.filteredClosure weight lower generator.1 vertex)
    (hlower : lower ≤ generatorJoin accepted 0)
    (hstep : ∀ (edge : E), ∀ generator ∈ accepted (G.source edge),
      T.edgeMap edge generator.2 ≤
        generatorJoin accepted (generator.1 + weight edge) (G.target edge)) :
    generatorJoin accepted = T.filteredClosure weight lower :=
  le_antisymm (generatorJoin_le_filteredClosure weight hsound)
    (filteredClosure_le_generatorJoin weight hsup hlower hstep)

end CompleteLattice

/-! ### Bounds on the number of acceptances -/

/-- **Acceptances are bounded by height.**  If each of `count` successive elements is not below
the join of the elements before it, then `count` is at most the height of the join of all of
them. -/
theorem acceptances_le_height {α : Type*} [SemilatticeSup α] [OrderBot α] (accepted : ℕ → α)
    {count : ℕ} (hnew : ∀ step < count, ¬ accepted step ≤ (Finset.range step).sup accepted) :
    (count : ℕ∞) ≤ Order.height ((Finset.range count).sup accepted) := by
  have hmono : StrictMono fun step : Fin (count + 1) => (Finset.range step).sup accepted :=
    Fin.strictMono_iff_lt_succ.2 fun step => by
      simp only [Fin.val_castSucc, Fin.val_succ, Finset.range_add_one, Finset.sup_insert]
      exact right_lt_sup.2 (hnew step step.2)
  exact Order.length_le_height (p := LTSeries.mk count _ hmono) le_rfl

/-- Acceptances, each not below the join of the earlier ones, are bounded by the Krull
dimension. -/
theorem acceptances_le_krullDim {α : Type*} [SemilatticeSup α] [OrderBot α] (accepted : ℕ → α)
    {count : ℕ} (hnew : ∀ step < count, ¬ accepted step ≤ (Finset.range step).sup accepted) :
    (count : WithBot ℕ∞) ≤ Order.krullDim α :=
  (WithBot.coe_le_coe.2 (acceptances_le_height accepted hnew)).trans
    (Order.height_le_krullDim _)

/-- **Acceptances of subspaces are bounded by dimension.**  If each of `count` successive
subspaces of a finite-dimensional space is not contained in the join of the subspaces before
it, then `count` is at most the dimension of the join of all of them, and so at most the
dimension of the space (`Submodule.finrank_le`). -/
theorem acceptances_le_finrank {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (accepted : ℕ → Submodule K W) {count : ℕ}
    (hnew : ∀ step < count, ¬ accepted step ≤ (Finset.range step).sup accepted) :
    count ≤ Module.finrank K ↥((Finset.range count).sup accepted) := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ count ih =>
      have hlt : (Finset.range count).sup accepted < (Finset.range (count + 1)).sup accepted := by
        rw [Finset.range_add_one, Finset.sup_insert]
        exact right_lt_sup.2 (hnew count (Nat.lt_succ_self count))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih fun step hstep => hnew step (Nat.lt_succ_of_lt hstep)
      omega

/-! ### Subspace transports -/

/-- A transport whose edge maps take images of subspaces under linear maps preserves
suprema. -/
theorem preservesSSup_of_edgeMap_eq_map {R : Type*} [Semiring R] {W : V → Type*}
    [∀ vertex, AddCommMonoid (W vertex)] [∀ vertex, Module R (W vertex)]
    {T : Transport G fun vertex => Submodule R (W vertex)}
    (linearMap : ∀ edge : E, W (G.source edge) →ₗ[R] W (G.target edge))
    (hedge : ∀ edge : E, T.edgeMap edge = Submodule.map (linearMap edge)) :
    T.PreservesSSup := by
  intro edge points
  rw [hedge, (Submodule.gc_map_comap (linearMap edge)).l_sSup, sSup_image]

end Transport
end Maths

end
