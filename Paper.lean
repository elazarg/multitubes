/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Additive.CriticalGraph
public import Maths.Multitubes.Additive.Mixed
public import Maths.Multitubes.Category
public import Maths.Multitubes.ConvexLoopResidues
public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.Mixed.AdjointOrder
public import Maths.Multitubes.Mixed.Bellman
public import Maths.Multitubes.Mixed.Closure
public import Maths.Multitubes.RelationalCycles
public import Maths.Multitubes.SCC
public import Maths.Multitubes.Switching
public import Maths.Multitubes.Symmetric
public import Mathlib.Basic.ENNReal.Basic
import Maths.Multitubes.Examples
import Maths.Multitubes.MaxAffine.Farkas
import Paper.Audit
import Paper.Counting
import Paper.Equilibria
import Paper.Mobius

/-!
# Closed-walk criteria for equations and inequalities on graphs: the statements

This file restates the statements of the paper *Closed-walk criteria for equations and
inequalities on graphs*, in the order in which the paper makes them: its numbered statements,
and the examples, counterexamples and remarks that make a mathematical claim. Each docstring
gives the number and the label of the statement, and each proof cites the library declarations
that establish it, with a few lines of glue at most.

To audit the formalization of the paper, read each statement here against the printed one, and
each `def_…` theorem against the definition it restates; the proofs need not be read. The rest is
checked by the build: the file ends with `#audit_namespace Maths.Paper`, which fails unless every
declaration of this file depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. A `sorry` would add the axiom `sorryAx`.

## Implementation notes

The statements are written in the library's vocabulary, whose definitions stay in the library,
where the rest of the theory uses them. Every definition the paper makes is restated, as the
paper prints it, by a theorem `def_…` proved by `rfl`, or for the Bellman operator by
unfolding, placed where the paper makes the definition. The kernel thus checks that the
library's definition says what the paper's says, and a numbered statement can be read against
the paper with this file and mathlib alone. Two primitives are shared by all of them: a graph
`G : EdgeGraph V E` is a pair of maps `G.source` and `G.target` from edges to vertices, and a
walk `w : G.Walk u v` is built from the empty walk `.nil` by appending edges, `.concat e w`,
with `w.edges` the list of its edges in order of traversal and `w.length` their number. A
family is a dependent function `x : ∀ v, Fiber v`, ordered pointwise.

An object that the paper defines by a property needs no `def_` theorem when the statement
that introduces it states that property: the least lax section above `low`, written
`T.leastLaxMajorant low`, is introduced by `Maths.Paper.least_lax_section`, which says that it
is the least lax section above `low` and the least fixed point of the Bellman operator. Where
the library names an object that the paper does not, such as a rooted section or the path
closure, the statement spells the object out.

The library's names differ from the paper's in three places: the least lax section above `low`
is its *least lax majorant*, the join over walks of Theorem 4.1(c) is the *path closure* of
`low`, and the seed of Definition 6.1 is `Maths.Transport.tightCycleLower`. A tight edge is
`Maths.Transport.IsTightAt`, and `Maths.Transport.IsTightCycleVertex x` is the set `S(x)`.

A formal statement more general than the printed one is stated in its general form, and the
docstring says how it differs. The examples and remarks are stated as the library states them;
a construction that they use and the paper does not define, such as the symmetrization of a
graph, is described in the docstring.

## Main results

* `Maths.Paper.difference_constraints`: Theorem 1.1.
* `Maths.Paper.propagation_section`, `Maths.Paper.propagation_lax`,
  `Maths.Paper.propagation_oplax`: Observation 2.7.
* `Maths.Paper.rooted_sections`: Theorem 3.1.
* `Maths.Paper.injective_returns`: Proposition 3.2.
* `Maths.Paper.flat_transports_are_constant_on_components`: Theorem 3.5.
* `Maths.Paper.flat_sections`: Corollary 3.6.
* `Maths.Paper.balance_is_switching`: Corollary 3.7.
* `Maths.Paper.least_lax_section`: Theorem 4.1.
* `Maths.Paper.lax_sections_through_a_point`: Theorem 4.2.
* `Maths.Paper.laxification`, `Maths.Paper.least_mixed_sections`: the reversal of edges before
  Theorem 5.1.
* `Maths.Paper.cycle_criterion`: Theorem 5.1.
* `Maths.Paper.residues_and_paths`, `Maths.Paper.residues_and_paths_of_convex`: Theorem 5.3.
* `Maths.Paper.residues_and_paths_maximal`: the remark after Theorem 5.3, maximal intervals.
* `Maths.Paper.maximal_intervals_fail`: the paragraph after it, in terms of maximal intervals.
* `Maths.Paper.maximal_intervals_fail_edges`: there, the test each maximal interval fails.
* `Maths.Paper.all_or_none`: Corollary 5.4.
* `Maths.Paper.holonomy_generation`: Theorem 6.2.
* `Maths.Paper.uniqueness`: Corollary 6.3.
-/

@[expose] public section

open scoped ENNReal

namespace Maths.Paper

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {Fiber : V → Type uF}

/-! ## §1 Introduction -/

/-- **Theorem 1.1** (`thm:classical`), difference constraints. On a graph with finitely many
edges and weights `d`, there is a family `x` with `x u + d e ≤ x v` on every edge `e : u → v`
exactly when no closed walk has positive total weight, `walkSum d c` being the sum of the weights
of the edges of `c` (`Maths.Paper.translations`). The paper takes real weights; here they lie in
any linearly ordered cancellative commutative monoid, which need not have negatives. This is
also the case of Theorem 5.1 in which every edge is lax. -/
theorem difference_constraints {A : Type*} [AddCommMonoid A] [LinearOrder A]
    [IsOrderedCancelAddMonoid A] [Finite E] (d : E → A) :
    (∃ x : V → A, ∀ e, x (G.source e) + d e ≤ x (G.target e)) ↔
      ∀ (v : V) (c : G.Walk v v), walkSum d c ≤ 0 :=
  AdditiveTransport.exists_isPotential_iff_forall_closedWalk_nonpos d

/-! ## §2 Transports and sections -/

/-- The definitions of §2.1: a *cycle* is a nonempty closed walk that repeats no vertex other
than its base, `IsSimpleCycle`: no nonempty closed walk occurs in it as a proper segment. -/
theorem def_cycle {b : V} (c : G.Walk b b) :
    c.IsSimpleCycle ↔ 0 < c.length ∧
      ∀ (v : V) (before : G.Walk b v) (inner : G.Walk v v) (after : G.Walk v b),
        c.edges = before.edges ++ inner.edges ++ after.edges → 0 < inner.length →
          0 < before.length + after.length → False :=
  Iff.rfl

/-- **Definition 2.1** (`def:transport`). A transport `T : Transport G Fiber` has a fiber
`Fiber v` at every vertex and an edge map `T.edgeMap e : Fiber (G.source e) → Fiber (G.target e)`
on every edge. The walk map of the empty walk is the identity, a walk extended by an edge has
the walk map followed by the edge map, and the holonomy of a closed walk is its walk map. -/
theorem def_transport (T : Transport G Fiber) :
    (∀ u : V, T.walkMap (.nil : G.Walk u u) = id) ∧
    (∀ {u : V} (e : E) (w : G.Walk u (G.source e)),
      T.walkMap (.concat e w) = T.edgeMap e ∘ T.walkMap w) ∧
    ∀ {b : V} (c : G.Walk b b), T.holonomy c = T.walkMap c :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **Definition 2.2** (`def:sections`), sections. -/
theorem def_sections (T : Transport G Fiber) (x : ∀ v, Fiber v) :
    T.IsSection x ↔ ∀ e, T.edgeMap e (x (G.source e)) = x (G.target e) :=
  Iff.rfl

/-- **Definition 2.2** (`def:sections`), lax and oplax sections. Only an order relation on
each fiber is needed to state them. -/
theorem def_lax_sections [∀ v, LE (Fiber v)] (T : Transport G Fiber) (x : ∀ v, Fiber v) :
    (T.IsLaxSection x ↔ ∀ e, T.edgeMap e (x (G.source e)) ≤ x (G.target e)) ∧
    (T.IsOplaxSection x ↔ ∀ e, x (G.target e) ≤ T.edgeMap e (x (G.source e))) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- A transport is *monotone* when its edge maps are. The order on the fibers is a preorder
throughout the library. -/
theorem def_monotone [∀ v, Preorder (Fiber v)] (T : Transport G Fiber) :
    T.IsMonotone ↔ ∀ e, Monotone (T.edgeMap e) :=
  Iff.rfl

/-- **Example 2.3** (`ex:translations`), translations. The edge map adds the weight `d e`, the
weight `walkSum d w` of a walk is the sum of the weights of its edges, and the walk map adds
it. The weights lie in any additive monoid. -/
theorem translations {A : Type*} [AddMonoid A] (d : E → A) :
    (∀ (e : E) (t : A), (translationTransport G d).edgeMap e t = t + d e) ∧
    (∀ {u v : V} (w : G.Walk u v), walkSum d w = (w.edges.map d).sum) ∧
    ∀ {u v : V} (w : G.Walk u v) (t : A),
      (translationTransport G d).walkMap w t = t + walkSum d w :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun w t => walkMap_translationTransport d w t⟩

/-- **Example 2.4** (`ex:gains`), gains. The edge map acts by the label `g e`, the walk label
`walkLabel g w` is the product of the labels with the last edge on the left, and the walk map
acts by it. -/
theorem gains {M X : Type*} [Monoid M] [MulAction M X] (g : E → M) :
    (∀ (e : E) (t : X), (ofSMul G X g).edgeMap e t = g e • t) ∧
    (∀ u : V, walkLabel g (.nil : G.Walk u u) = 1) ∧
    (∀ {u : V} (e : E) (w : G.Walk u (G.source e)),
      walkLabel g (.concat e w) = g e * walkLabel g w) ∧
    ∀ {u v : V} (w : G.Walk u v) (t : X),
      (ofSMul G X g).walkMap w t = walkLabel g w • t :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun w t => walkMap_ofSMul_eq_walkLabel_smul g w t⟩

/-- **Observation 2.7(a)** (`obs:propagation`). Only the edges of the walk are consulted. -/
theorem propagation_section (T : Transport G Fiber) (x : ∀ v, Fiber v) {u v : V}
    (w : G.Walk u v) (hw : ∀ e ∈ w.edges, T.edgeMap e (x (G.source e)) = x (G.target e)) :
    T.walkMap w (x u) = x v :=
  Transport.walkMap_rel_of_forall_mem_edges (T := T) (family := x) (R := fun _ => Eq)
    (fun _ => rfl) (fun _ => Eq.trans) w (fun _ _ => congrArg _) hw

/-- **Observation 2.7(b)** (`obs:propagation`). -/
theorem propagation_lax [∀ v, Preorder (Fiber v)] (T : Transport G Fiber) (hT : T.IsMonotone)
    (x : ∀ v, Fiber v) {u v : V} (w : G.Walk u v)
    (hw : ∀ e ∈ w.edges, T.edgeMap e (x (G.source e)) ≤ x (G.target e)) :
    T.walkMap w (x u) ≤ x v :=
  Transport.walkMap_rel_of_forall_mem_edges (T := T) (family := x) (R := fun _ a b => a ≤ b)
    (fun _ => le_rfl) (fun _ => le_trans) w (fun e _ => fun h => hT e h) hw

/-- **Observation 2.7(c)** (`obs:propagation`). -/
theorem propagation_oplax [∀ v, Preorder (Fiber v)] (T : Transport G Fiber)
    (hT : T.IsMonotone) (x : ∀ v, Fiber v) {u v : V} (w : G.Walk u v)
    (hw : ∀ e ∈ w.edges, x (G.target e) ≤ T.edgeMap e (x (G.source e))) :
    x v ≤ T.walkMap w (x u) :=
  Transport.walkMap_rel_of_forall_mem_edges (T := T) (family := x) (R := fun _ a b => b ≤ a)
    (fun _ => le_rfl) (fun _ => fun hab hbc => le_trans hbc hab) w
    (fun e _ => fun h => hT e h) hw

/-- **Remark 2.8** (`rem:categories`), sections. A section is an element of the limit of the
functor `T.toPathFunctor` from the free category on `G`, the path category, to types. -/
theorem categories_section (T : Transport G Fiber) (x : ∀ v, Fiber v) :
    T.IsSection x ↔ pathFunctorFamily T x ∈ T.toPathFunctor.sections :=
  Transport.isSection_iff_pathFunctor_section T x

/-- **Remark 2.8** (`rem:categories`), lax sections. For a monotone transport a lax section is a
lax cone over the same functor, with the one-point apex: an ordered naturality condition
`Maths.Transport.IsLaxPathSection` along every walk. -/
theorem categories_lax_section [∀ v, Preorder (Fiber v)] (T : Transport G Fiber)
    (hT : T.IsMonotone) (x : ∀ v, Fiber v) :
    T.IsLaxSection x ↔ T.IsLaxPathSection x :=
  Transport.isLaxSection_iff_isLaxPathSection T hT x

/-! ## §3 Exact sections -/

/-- **Theorem 3.1** (`thm:rooted`), rooted sections. If `b` reaches every vertex, there is a
section with value `p` at `b` exactly when walk maps from `b` to a common vertex agree at `p`,
and the section is then `x v = T.walkMap w p` for any walk `w` from `b` to `v`. -/
theorem rooted_sections (T : Transport G Fiber) {b : V} (hb : ∀ v, Nonempty (G.Walk b v))
    (p : Fiber b) :
    ((∃ x, T.IsSection x ∧ x b = p) ↔
      ∀ (v : V) (w w' : G.Walk b v), T.walkMap w p = T.walkMap w' p) ∧
    ∀ x, T.IsSection x → x b = p → ∀ (v : V) (w : G.Walk b v), x v = T.walkMap w p := by
  refine ⟨⟨?_, fun h => ?_⟩, fun x hx hxb v w => ?_⟩
  · rintro ⟨x, hx, rfl⟩ v w w'
    rw [hx.walkMap_eq, hx.walkMap_eq]
  · obtain ⟨x, hx, -⟩ :=
      (Transport.existsUnique_isRootedSection_iff_pointwise_path_independence hb p).2 h
    exact ⟨x, hx⟩
  · rw [← hxb, hx.walkMap_eq]

/-- **Proposition 3.2** (`prop:returns`), injective returns. If `b` reaches every vertex and
every vertex `v` has a walk `r v` to `b` with an injective walk map, then `p` is the value at
`b` of a section exactly when every holonomy at `b` fixes `p`, and that section is unique. -/
theorem injective_returns (T : Transport G Fiber) {b : V} (hb : ∀ v, Nonempty (G.Walk b v))
    (r : ∀ v, G.Walk v b) (hr : ∀ v, Function.Injective (T.walkMap (r v))) (p : Fiber b) :
    ((∃ x, T.IsSection x ∧ x b = p) ↔ ∀ c : G.Walk b b, T.holonomy c p = p) ∧
    ((∀ c : G.Walk b b, T.holonomy c p = p) → ∃! x, T.IsSection x ∧ x b = p) := by
  have hunique (h : ∀ c : G.Walk b b, T.holonomy c p = p) : ∃! x, T.IsSection x ∧ x b = p :=
    Transport.existsUnique_section_of_base_fixed_of_injective_returns hb p h r hr
  refine ⟨⟨?_, fun h => (hunique h).exists⟩, hunique⟩
  rintro ⟨x, hx, rfl⟩ c
  exact hx.holonomy_eq c

/-- **Example 3.3** (`ex:failures`), returns must exist and be injective. On the left, `false`
reaches every vertex and every holonomy is the identity, but there is no section. On the right,
every vertex also returns to `false` and every holonomy at `false` fixes `p`, but there is no
section. -/
theorem both_hypotheses_are_needed :
    (∃ (H : EdgeGraph Bool Bool) (T : Transport H fun _ => ℤ),
      (∀ v, Nonempty (H.Walk false v)) ∧ T.HasTrivialHolonomy ∧ ¬∃ x, T.IsSection x) ∧
    ∃ (H : EdgeGraph Bool (Option Bool)) (Fiber : Bool → Type) (T : Transport H Fiber)
      (p : Fiber false), (∀ v, Nonempty (H.Walk false v)) ∧ (∀ v, Nonempty (H.Walk v false)) ∧
        (∀ c : H.Walk false false, T.holonomy c p = p) ∧ ¬∃ x, T.IsSection x :=
  ⟨Transport.exists_hasTrivialHolonomy_and_not_exists_isSection,
    Transport.exists_isHolonomyFixedAt_and_not_exists_isSection⟩

/-- **Definition 3.4** (`def:flat`). A transport is flat if every holonomy is the identity. -/
theorem def_flat (T : Transport G Fiber) :
    T.HasTrivialHolonomy ↔ ∀ (b : V) (c : G.Walk b b), T.holonomy c = id :=
  Iff.rfl

/-- **Theorem 3.5** (`thm:flat`), flat transports are constant on components. `T` is flat
exactly when, for every vertex `b`, there are bijections `φ v` from `Fiber b` to `Fiber v`, one
for each vertex `v` of the strongly connected component of `b`, through which every edge map
inside the component factors as `φ (G.target e) ∘ (φ (G.source e))⁻¹`. -/
theorem flat_transports_are_constant_on_components (T : Transport G Fiber) :
    T.HasTrivialHolonomy ↔ ∀ b : V,
      ∃ φ : ∀ v, Nonempty (G.Walk b v) ∧ Nonempty (G.Walk v b) → (Fiber b ≃ Fiber v),
        ∀ (e : E) (hs : Nonempty (G.Walk b (G.source e)) ∧ Nonempty (G.Walk (G.source e) b))
          (ht : Nonempty (G.Walk b (G.target e)) ∧ Nonempty (G.Walk (G.target e) b)),
          T.edgeMap e = (φ (G.target e) ht : Fiber b → Fiber (G.target e)) ∘
            (φ (G.source e) hs).symm :=
  Transport.hasTrivialHolonomy_iff_hasSCCTrivializations

/-- **Corollary 3.6** (`cor:flat-sections`). On a strongly connected graph a flat transport has,
for every vertex `b`, exactly one section through each point of `Fiber b`: `x ↦ x b` is a
bijection from the sections to `Fiber b`. -/
theorem flat_sections (T : Transport G Fiber) (hT : T.HasTrivialHolonomy)
    (hG : ∀ u v : V, Nonempty (G.Walk u v)) (b : V) (p : Fiber b) :
    ∃! x, T.IsSection x ∧ x b = p :=
  Transport.existsUnique_section_of_trivialHolonomy_of_stronglyConnected hT hG p

/-- **Corollary 3.7** (`cor:switching`), balance is switching. When every edge lies on a closed
walk, the labels of a monoid labelling multiply to `1` around every closed walk exactly when
they switch to `1`: `g e = η (G.target e) * (η (G.source e))⁻¹` for units `η`. -/
theorem balance_is_switching {M : Type*} [Monoid M] (g : E → M)
    (hG : ∀ e, Nonempty (G.Walk (G.target e) (G.source e))) :
    (∀ (b : V) (c : G.Walk b b), walkLabel g c = 1) ↔
      ∃ η : V → Mˣ, ∀ e, g e = η (G.target e) * ↑(η (G.source e))⁻¹ := by
  refine (hasTrivialCycleLabels_iff_exists_switch_one_of_hasEdgeReturns hG).trans ?_
  exact exists_congr fun η => by simp [funext_iff, switch_apply]

/-- The paragraph after Corollary 3.7: for a group labelling, traversed backwards along the
inverse labels, balance is decided by the circles, the cycles (`Maths.Paper.def_cycle`) that are
not a backtrack. The symmetrization `G.symmetrization` has an edge `(e, false)` along `e` and an
edge `(e, true)` against it, and `symmetricGain` labels them by `g e` and its inverse. -/
theorem circles_decide_balance {M : Type*} [Monoid M] (g : E → Mˣ) :
    (∀ (b : V) (c : G.symmetrization.Walk b b), walkLabel (symmetricGain g) c = 1) ↔
      ∀ (b : V) (c : G.symmetrization.Walk b b), c.IsSimpleCycle →
        (∀ (e : E) (o : Bool), c.edges ≠ [(e, o), (e, !o)]) →
          walkLabel (symmetricGain g) c = 1 :=
  hasTrivialCycleLabels_symmetricGain_iff_forall_isSimpleCycle g

/-- **Remark 3.8** (`rem:unique-games`), fixed points are weaker than flatness. For bijections
`φ e` traversed both ways, on a graph whose symmetrization is strongly connected, evaluation at
`b` is a bijection from the sections onto the points fixed by every holonomy at `b`; and a loop
labelled by a transposition of `Fin 3` is not flat but has a section. -/
theorem fixed_points_are_weaker_than_flatness
    (φ : ∀ e, Fiber (G.source e) ≃ Fiber (G.target e))
    (hG : ∀ u v : V, Nonempty (G.symmetrization.Walk u v)) (b : V) :
    (∃ f : {x // (Transport.ofEquivs φ).IsSection x} ≃
        {p : Fiber b // ∀ c : G.symmetrization.Walk b b, (Transport.ofEquivs φ).holonomy c p = p},
      ∀ x, (f x : Fiber b) = x.1 b) ∧
    ∃ (H : EdgeGraph Unit Unit) (T : Transport H fun _ => Fin 3),
      (∀ e, Function.Bijective (T.edgeMap e)) ∧ ¬T.HasTrivialHolonomy ∧ ∃ x, T.IsSection x :=
  ⟨⟨Transport.ofEquivsSectionEquiv φ (base := b) hG, fun _ => rfl⟩,
    Transport.exists_isSection_and_not_hasTrivialHolonomy⟩

/-! ## §4 Lax sections -/

section Lax

variable [∀ v, CompleteLattice (Fiber v)]

/-- The Bellman operator `(eq:bellman)`,
`T.bellman low x v = low v ⊔ ⨆ (e : G.target e = v), T.edgeMap e (x (G.source e))`, stated by
its universal property, which determines it: it is the least family above `low` and above
everything that arrives along one edge. The pointwise join itself needs a cast along
`G.target e = v`, since `T.edgeMap e` lands in `Fiber (G.target e)`. -/
theorem def_bellman (T : Transport G Fiber) (low x y : ∀ v, Fiber v) :
    T.bellman low x ≤ y ↔ low ≤ y ∧ ∀ e, T.edgeMap e (x (G.source e)) ≤ y (G.target e) :=
  sup_le_iff.trans (and_congr_right' Transport.incomingSup_le_iff)

/-- **Theorem 4.1** (`thm:least`), the least lax section. For a monotone transport with
complete-lattice fibers:
(a) meets of lax sections are lax sections, and `T.leastLaxMajorant low` is the least lax
section above `low`;
(b) the lax sections above `low` are the pre-fixed points of the Bellman operator, and the least
lax section above `low` is its least fixed point;
(c) if every edge map preserves nonempty joins, the least lax section above `low` is the join of
`T.walkMap w (low u)` over all walks `w` ending at `v`, from any `u`, the empty walk included. -/
theorem least_lax_section (T : Transport G Fiber) (hT : T.IsMonotone) (low : ∀ v, Fiber v) :
    (∀ S : Set (∀ v, Fiber v), (∀ x ∈ S, T.IsLaxSection x) → T.IsLaxSection (sInf S)) ∧
    IsLeast {x | low ≤ x ∧ T.IsLaxSection x} (T.leastLaxMajorant low) ∧
    (∀ x, T.bellman low x ≤ x ↔ low ≤ x ∧ T.IsLaxSection x) ∧
    IsLeast {x | T.bellman low x = x} (T.leastLaxMajorant low) ∧
    ((∀ (e : E) (S : Set (Fiber (G.source e))), S.Nonempty →
        T.edgeMap e (sSup S) = sSup (T.edgeMap e '' S)) →
      ∀ v, T.leastLaxMajorant low v = ⨆ (u : V) (w : G.Walk u v), T.walkMap w (low u)) := by
  refine ⟨fun _ hS => Transport.isLaxSection_sInf hT hS, Transport.leastLaxMajorant_isLeast hT low,
    fun _ => Transport.bellman_le_iff, ?_, fun hsup v => ?_⟩
  · rw [Transport.leastLaxMajorant_eq_lfp hT low]
    exact ⟨(Transport.bellmanOrderHom hT low).map_lfp, fun _ hx => OrderHom.lfp_le_fixed _ hx⟩
  · exact (congrFun (Transport.pathClosure_eq_leastLaxMajorant (T := T) hsup low) v).symm

/-- The paragraph after Theorem 4.1: a lax section between `low` and `upp` exists exactly when
the least lax section above `low` lies below `upp`. -/
theorem lax_sections_between_bounds (T : Transport G Fiber) (hT : T.IsMonotone)
    (low upp : ∀ v, Fiber v) :
    (∃ x, T.IsLaxSection x ∧ low ≤ x ∧ x ≤ upp) ↔ T.leastLaxMajorant low ≤ upp :=
  Transport.exists_isLaxSection_between_iff_leastLaxMajorant_le hT low upp

/-- **Theorem 4.2** (`thm:synchronized`), lax sections through a point. If every edge map
preserves arbitrary joins, there is a lax section with value `p` at `b` exactly when `p` is a
pre-fixed point of every holonomy at `b`, and the least such section is the join of
`T.walkMap w p` over the walks `w` from `b`. -/
theorem lax_sections_through_a_point [DecidableEq V] (T : Transport G Fiber)
    (hT : ∀ (e : E) (S : Set (Fiber (G.source e))), T.edgeMap e (sSup S) = sSup (T.edgeMap e '' S))
    (b : V) (p : Fiber b) :
    ((∃ x, T.IsLaxSection x ∧ x b = p) ↔ ∀ c : G.Walk b b, T.holonomy c p ≤ p) ∧
    ((∀ c : G.Walk b b, T.holonomy c p ≤ p) →
      IsLeast {x | T.IsLaxSection x ∧ x b = p} fun v => ⨆ w : G.Walk b v, T.walkMap w p) := by
  have hleast := Transport.rooted_pathClosure_isLeast
    (Transport.PreservesSSup.preservesNonemptySSup (T := T) hT) b p
  have hat (hc : ∀ c : G.Walk b b, T.holonomy c p ≤ p) :=
    Transport.pathClosure_update_bot_self (T := T) hT b p hc
  -- The library's least section joins over all walks the data `p` at `b` and `⊥` elsewhere;
  -- the walks that do not start at `b` contribute `⊥`.
  have hbot {u v : V} (w : G.Walk u v) : T.walkMap w ⊥ = ⊥ := by
    induction w with
    | nil => rfl
    | concat e w ih => simpa [ih] using hT e ∅
  have hjoin : T.pathClosure (Function.update ⊥ b p) = fun v => ⨆ w : G.Walk b v, T.walkMap w p :=
    funext fun v => le_antisymm
      (iSup₂_le fun u w => by
        by_cases hu : u = b
        · subst hu
          rw [Function.update_self]
          exact le_iSup (fun w : G.Walk u v => T.walkMap w p) w
        · rw [Function.update_of_ne hu, Pi.bot_apply, hbot]
          exact bot_le)
      (iSup_le fun w => le_iSup₂_of_le b w (by rw [Function.update_self]))
  rw [hjoin] at hleast hat
  refine ⟨⟨?_, fun hc => ⟨_, hleast.1.2, hat hc⟩⟩, fun hc => ⟨⟨hleast.1.2, hat hc⟩, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ c
    exact hx.holonomy_le (Transport.PreservesSSup.isMonotone (T := T) hT) c
  · rintro x ⟨hx, rfl⟩
    exact hleast.2 ⟨le_rfl, hx⟩

/-- **Remark 4.3** (`rem:bottom`), the empty join. With edge maps that preserve nonempty joins
only, `⊥` can pass the test of every closed walk at `true` and still be the value of no lax
section. -/
theorem the_empty_join (α : Type*) [CompleteLattice α] [Nontrivial α] :
    ∃ (H : EdgeGraph Bool Unit) (T : Transport H fun _ => α),
      (∀ (e : Unit) (S : Set α), S.Nonempty → T.edgeMap e (sSup S) = sSup (T.edgeMap e '' S)) ∧
      (∀ c : H.Walk true true, T.holonomy c ⊥ ≤ ⊥) ∧
        ¬∃ x, T.IsLaxSection x ∧ x true = ⊥ :=
  Transport.exists_preservesNonemptySSup_and_not_exists_isLaxSection α

end Lax

/-! ## §5 Testing closed walks one at a time -/

/-- The paragraph before Theorem 5.1 (`sec:translations`): a *mixed section* meets on every edge
the condition of its mode, a lower condition, an equation or an upper condition. -/
theorem def_mixed_section [∀ v, LE (Fiber v)] (T : Transport G Fiber) (m : E → EdgeMode)
    (x : ∀ v, Fiber v) :
    T.IsMixedSection m x ↔ ∀ e, match m e with
      | .lax => T.edgeMap e (x (G.source e)) ≤ x (G.target e)
      | .exact => T.edgeMap e (x (G.source e)) = x (G.target e)
      | .oplax => x (G.target e) ≤ T.edgeMap e (x (G.source e)) :=
  Iff.rfl

/-- The graph `G♭` of the paragraph before Theorem 5.1 and its transport. The library calls it
the laxification graph. It has
an edge `.inl e` from `G.source e` to `G.target e`, carrying `T.edgeMap e`, for every edge of
lax or exact mode, and an edge `.inr e` from `G.target e` to `G.source e`, carrying the lower
adjoint `adj e`, for every edge of oplax or exact mode. In Theorem 5.1 the first kind has the
weight `d e` and the second `-d e`. -/
theorem def_laxification (T : Transport G Fiber) (m : E → EdgeMode)
    (adj : ∀ e : {e : E // m e = .oplax ∨ m e = .exact},
      Fiber (G.target e.1) → Fiber (G.source e.1))
    {A : Type*} [AddCommGroup A] (d : E → A) :
    (∀ e : {e : E // m e = .lax ∨ m e = .exact},
      (Transport.laxificationGraph G m).source (.inl e) = G.source e.1 ∧
      (Transport.laxificationGraph G m).target (.inl e) = G.target e.1 ∧
      (T.laxification m adj).edgeMap (.inl e) = T.edgeMap e.1 ∧
      AdditiveTransport.laxificationWeight m d (.inl e) = d e.1) ∧
    ∀ e : {e : E // m e = .oplax ∨ m e = .exact},
      (Transport.laxificationGraph G m).source (.inr e) = G.target e.1 ∧
      (Transport.laxificationGraph G m).target (.inr e) = G.source e.1 ∧
      (T.laxification m adj).edgeMap (.inr e) = adj e ∧
      AdditiveTransport.laxificationWeight m d (.inr e) = -d e.1 :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The paragraph before Theorem 5.1 (`sec:translations`), reversing edges. If `adj e` is a lower
adjoint of `T.edgeMap e` for every edge of oplax or exact mode, the mixed sections of `(T, m)`
are the lax sections of the transport on `G♭`. -/
theorem laxification [∀ v, PartialOrder (Fiber v)] (T : Transport G Fiber) (m : E → EdgeMode)
    (adj : ∀ e : {e : E // m e = .oplax ∨ m e = .exact},
      Fiber (G.target e.1) → Fiber (G.source e.1))
    (hadj : ∀ e, GaloisConnection (adj e) (T.edgeMap e.1)) (x : ∀ v, Fiber v) :
    T.IsMixedSection m x ↔ (T.laxification m adj).IsLaxSection x :=
  Transport.isMixedSection_iff_laxification_of_galoisConnection T hadj

section CompleteLattice

variable [∀ v, CompleteLattice (Fiber v)]

/-- The paragraph before Theorem 5.1, with Theorem 4.1: least mixed sections. With lower adjoints
on the edges of oplax or exact mode, complete-lattice fibers and monotone maps on the lax edges,
the least mixed section above `low` is the least lax section on `G♭` above `low`, as printed.
The statement adds that meets of mixed sections are mixed sections, and that a mixed section
between `low` and `upp` exists exactly when that least section lies below `upp`. -/
theorem least_mixed_sections (T : Transport G Fiber) (m : E → EdgeMode)
    (adj : ∀ e : {e : E // m e = .oplax ∨ m e = .exact},
      Fiber (G.target e.1) → Fiber (G.source e.1))
    (hadj : ∀ e, GaloisConnection (adj e) (T.edgeMap e.1))
    (hlax : ∀ e, m e = .lax → Monotone (T.edgeMap e)) (low upp : ∀ v, Fiber v) :
    (∀ S : Set (∀ v, Fiber v), (∀ x ∈ S, T.IsMixedSection m x) → T.IsMixedSection m (sInf S)) ∧
    IsLeast {x | low ≤ x ∧ T.IsMixedSection m x} ((T.laxification m adj).leastLaxMajorant low) ∧
    ((∃ x, T.IsMixedSection m x ∧ low ≤ x ∧ x ≤ upp) ↔
      (T.laxification m adj).leastLaxMajorant low ≤ upp) := by
  have heq := Transport.leastMixedMajorant_eq_leastLaxMajorant (T := T) hadj low
  refine ⟨fun _ hS => T.isMixedSection_sInf hlax hadj hS, ?_, ?_⟩
  · rw [← heq]
    exact T.leastMixedMajorant_isLeast hlax hadj low
  · rw [← heq]
    exact T.exists_isMixedSection_between_iff_leastMixedMajorant_le hlax hadj low upp

end CompleteLattice

/-- The paragraph after the proof of Theorem 1.1: when no closed walk has positive weight, the
solution built in the proof, the greatest weight `AdditiveTransport.maxIncomingWeight G d v` of
a walk ending at `v` that repeats no edge, is the least solution with nonnegative values. The
weights lie in any linearly ordered cancellative monoid. -/
theorem least_nonnegative_solution {A : Type*} [AddCommMonoid A] [LinearOrder A]
    [IsOrderedCancelAddMonoid A] [Finite E] (d : E → A)
    (hd : ∀ (v : V) (c : G.Walk v v), walkSum d c ≤ 0) :
    IsLeast {x : V → A | 0 ≤ x ∧ ∀ e, x (G.source e) + d e ≤ x (G.target e)}
      (AdditiveTransport.maxIncomingWeight G d) :=
  AdditiveTransport.isLeast_nonnegativePotentials hd

/-- **Theorem 5.1** (`thm:translations`), the cycle criterion. With weights in a linearly ordered
abelian group on finitely many edges, the translation transport has a mixed section exactly
when no closed walk of the laxification graph has positive weight, the reversed edges weighted
by `-d e` (`Maths.Paper.def_laxification`). -/
theorem cycle_criterion {A : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    [Finite E] (d : E → A) (m : E → EdgeMode) :
    (∃ x : V → A, (translationTransport G d).IsMixedSection m x) ↔
      ∀ (v : V) (c : (Transport.laxificationGraph G m).Walk v v),
        walkSum (AdditiveTransport.laxificationWeight m d) c ≤ 0 :=
  AdditiveTransport.exists_isMixedSection_iff_forall_laxification_closedWalk_nonpos G m d

/-- **Example 5.2** (`ex:two-loops`), two loops. One vertex with the loops `t ↦ 10` and
`t ↦ 2 t` on `ℝ` has no lax section, yet every holonomy has a pre-fixed point. -/
theorem two_loops :
    ∃ (H : EdgeGraph Unit Bool) (T : Transport H fun _ => ℝ),
      (∀ t, T.edgeMap false t = 10) ∧ (∀ t, T.edgeMap true t = 2 * t) ∧
      (¬∃ x, T.IsLaxSection x) ∧ ∀ c : H.Walk () (), ∃ t, T.holonomy c t ≤ t := by
  refine ⟨MaxAffineTransport.loopGraph,
    MaxAffineTransport.toTransport _ MaxAffineTransport.loopLabel, fun _ => by simp,
    fun _ => by simp, MaxAffineTransport.not_exists_isLaxSection_loopLabel, fun c => ?_⟩
  obtain ⟨t, ht⟩ := MaxAffineTransport.exists_apply_compList_le_self_loopLabel () c
  rw [MaxAffineTransport.apply_compList_edges MaxAffineTransport.slope_loopLabel_nonneg] at ht
  exact ⟨t, ht⟩

/-- The paragraph after Example 5.2: two monotone bijections of the line on one vertex, the loops
`t ↦ 2 t` and `t ↦ t / 3 + 1`, give holonomies that all have fixed points, and no lax
section. -/
theorem two_bijective_loops :
    ∃ (H : EdgeGraph Unit Bool) (T : Transport H fun _ => ℝ), T.IsMonotone ∧
      (∀ e, Function.Bijective (T.edgeMap e)) ∧
      (∀ (b : Unit) (c : H.Walk b b), ∃ t, T.holonomy c t = t) ∧ ¬∃ x, T.IsLaxSection x :=
  Transport.exists_forall_exists_holonomy_eq_and_not_exists_isLaxSection

open RelationTransport in
/-- The paragraph after Example 5.2: colouring the complete graph on four vertices with three
colours is path-consistent and unsatisfiable. In the relation-labelled transport
`threeColoring` on `cliqueFour`, every edge relation is contained in the relation of every
nonempty walk between its endpoints, and there is no section. -/
theorem three_colours_on_four_vertices :
    (∀ (e : {p : Fin 4 × Fin 4 // p.1 ≠ p.2})
      (w : cliqueFour.Walk (cliqueFour.source e) (cliqueFour.target e)), 0 < w.length →
        threeColoring.edgeRelation e ⊆ threeColoring.walkRelation w) ∧
    ¬∃ x : Fin 4 → Fin 3, threeColoring.IsSection x :=
  ⟨threeColoring_edgeRelation_subset_walkRelation, not_exists_isSection_threeColoring⟩

/-- The definitions before Theorem 5.3: the *residue* `R v` at a vertex `v` is the set of points
that are pre-fixed by the holonomy of every cycle at `v` (`Maths.Paper.def_cycle`). A *path* is
a walk `w` that repeats no vertex, `w.visited.Nodup`, the list `w.visited` holding the vertices
of `w` in order, the first included. -/
theorem def_residue [∀ v, LinearOrder (Fiber v)] (T : Transport G Fiber) (v : V) :
    T.loopResidue v = {a | ∀ c : G.Walk v v, c.IsSimpleCycle → T.holonomy c a ≤ a} :=
  rfl

/-- The definitions before Theorem 5.3: an *interval* of a chain is a subset that contains every
point between two of its points, which mathlib calls an order-connected subset. -/
theorem def_interval {α : Type*} [LinearOrder α] (I : Set α) :
    I.OrdConnected ↔ ∀ ⦃p⦄, p ∈ I → ∀ ⦃q⦄, q ∈ I → Set.Icc p q ⊆ I :=
  Set.ordConnected_def

/-- **Theorem 5.3** (`thm:residues`), residues and paths. A monotone transport whose fibers are
chains, on finitely many edges, has a lax section exactly when there is an interval `I v` inside
the residue at each vertex such that, for every path `w` from `u` to `v`, some point of `I u` is
carried by `w` below some point of `I v`. -/
theorem residues_and_paths [∀ v, LinearOrder (Fiber v)] [Finite E] (T : Transport G Fiber)
    (hT : T.IsMonotone) :
    (∃ x, T.IsLaxSection x) ↔ ∃ I : ∀ v, Set (Fiber v),
      (∀ v, (I v).OrdConnected ∧ I v ⊆ T.loopResidue v) ∧
        ∀ (u v : V) (w : G.Walk u v), w.visited.Nodup →
          ∃ a ∈ I u, ∃ b ∈ I v, T.walkMap w a ≤ b :=
  Transport.exists_isLaxSection_iff_exists_ordConnected_subset hT

/-- **Theorem 5.3** (`thm:residues`), residues and paths, for convex maps. When every fiber is the
same linearly ordered field and the edge maps are monotone and convex, every residue is an
interval, and a lax section exists exactly when, for every path `w` from `u` to `v`, some point
of the residue at `u` is carried by `w` below some point of the residue at `v`. -/
theorem residues_and_paths_of_convex {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite E] {T : Transport G fun _ => K} (hT : T.IsMonotone)
    (hc : ∀ e, ConvexOn K Set.univ (T.edgeMap e)) :
    (∀ v, (T.loopResidue v).OrdConnected) ∧
      ((∃ x, T.IsLaxSection x) ↔ ∀ (u v : V) (w : G.Walk u v), w.visited.Nodup →
        ∃ a ∈ T.loopResidue u, ∃ b ∈ T.loopResidue v, T.walkMap w a ≤ b) :=
  ⟨Transport.ordConnected_loopResidue_of_convexOn hT hc,
    Transport.exists_isLaxSection_iff_simplePaths_of_convexOn hT hc⟩

/-- The remark after Theorem 5.3: the intervals may be taken maximal. A lax section exists exactly
when one maximal interval of the residue at each vertex, the order-connected component of some
point `p v`, passes every path test. -/
theorem residues_and_paths_maximal [∀ v, LinearOrder (Fiber v)] [Finite E]
    (T : Transport G Fiber) (hT : T.IsMonotone) :
    (∃ x, T.IsLaxSection x) ↔ ∃ p : ∀ v, Fiber v, ∀ (u v : V) (w : G.Walk u v), w.visited.Nodup →
      ∃ a ∈ (T.loopResidue u).ordConnectedComponent (p u),
        ∃ b ∈ (T.loopResidue v).ordConnectedComponent (p v), T.walkMap w a ≤ b :=
  Transport.exists_isLaxSection_iff_loopResidue_components hT

/-- The paragraph after Theorem 5.3: the intervals cannot be replaced by the residues. On the
vertices `0 → 1 → 2` of `ℝ`, with edges `t ↦ t + 5` and `t ↦ t` and loops `t ↦ 0`,
`t ↦ max t (min (2 t) 10)` and `t ↦ 2 t - 7`, every path passes its test between the residues,
and there is no lax section. -/
theorem intervals_are_needed :
    ∃ (H : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2)) (T : Transport H fun _ => ℝ), T.IsMonotone ∧
      (∀ (u v : Fin 3) (w : H.Walk u v), w.visited.Nodup →
        ∃ a ∈ T.loopResidue u, ∃ b ∈ T.loopResidue v, T.walkMap w a ≤ b) ∧
      ¬∃ x, T.IsLaxSection x :=
  Transport.exists_forall_simplePath_loopResidue_and_not_exists_isLaxSection

/-- The paragraph after Theorem 5.3, in terms of maximal intervals: in its example every path
passes its test between the residues, yet no choice of one maximal interval of each residue
passes every path test. -/
theorem maximal_intervals_fail :
    ∃ (H : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2)) (T : Transport H fun _ => ℝ), T.IsMonotone ∧
      (∀ (u v : Fin 3) (w : H.Walk u v), w.visited.Nodup →
        ∃ a ∈ T.loopResidue u, ∃ b ∈ T.loopResidue v, T.walkMap w a ≤ b) ∧
      ∀ p : Fin 3 → ℝ, ¬∀ (u v : Fin 3) (w : H.Walk u v), w.visited.Nodup →
        ∃ a ∈ (T.loopResidue u).ordConnectedComponent (p u),
          ∃ b ∈ (T.loopResidue v).ordConnectedComponent (p v), T.walkMap w a ≤ b := by
  obtain ⟨H, T, hm, hp, hn⟩ :=
    Transport.exists_forall_simplePath_loopResidue_and_not_exists_isLaxSection
  exact ⟨H, T, hm, hp, fun p hq =>
    hn ((Transport.exists_isLaxSection_iff_loopResidue_components hm).2 ⟨p, hq⟩)⟩

/-- The paragraph after Theorem 5.3: in its example the residue at `v` lies in
`(-∞, 0] ∪ [10, ∞)` and meets both; the edge from `u` carries every point of the residue at `u`
above `(-∞, 0]`, and no point of `[10, ∞)` is carried by the edge to `z` below a point of the
residue at `z`. -/
theorem maximal_intervals_fail_edges :
    ∃ (H : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2)) (T : Transport H fun _ => ℝ), T.IsMonotone ∧
      (∀ p ∈ T.loopResidue 1, p ≤ 0 ∨ 10 ≤ p) ∧ (0 : ℝ) ∈ T.loopResidue 1 ∧
      (10 : ℝ) ∈ T.loopResidue 1 ∧
      (∀ a ∈ T.loopResidue 0, ∀ b : ℝ, b ≤ 0 → ¬T.edgeMap (.inr 0) a ≤ b) ∧
      ∀ a : ℝ, 10 ≤ a → ∀ b ∈ T.loopResidue 2, ¬T.edgeMap (.inr 1) a ≤ b :=
  Transport.exists_loopResidue_components_fail

/-- **Corollary 5.4** (`cor:all-or-none`), all or none. Let `T` be monotone, with nonempty chains
as fibers, on finitely many edges, and let the holonomy of every cycle pre-fix every point or
none. Then `T` has a lax section exactly when the holonomy of every cycle has a pre-fixed
point. -/
theorem all_or_none [∀ v, LinearOrder (Fiber v)] [∀ v, Nonempty (Fiber v)] [Finite E]
    (T : Transport G Fiber) (hT : T.IsMonotone)
    (h : ∀ v (c : G.Walk v v), c.IsSimpleCycle →
      (∀ a, T.holonomy c a ≤ a) ∨ ∀ a, ¬T.holonomy c a ≤ a) :
    (∃ x, T.IsLaxSection x) ↔
      ∀ v (c : G.Walk v v), c.IsSimpleCycle → ∃ a, T.holonomy c a ≤ a :=
  Transport.exists_isLaxSection_iff_cyclewise hT h

/-! ## §6 Holonomy generation -/

open scoped Classical in
/-- **Definition 6.1** (`def:tight`). An edge is tight at `x` when its edge map carries the source
value to the target value; `S(x)` is the set of bases of nonempty closed walks of tight edges;
the seed of `x` over `low` is `x` on `S(x)` and `low` elsewhere. -/
theorem def_tight (T : Transport G Fiber) (low x : ∀ v, Fiber v) :
    (∀ e, T.IsTightAt x e ↔ T.edgeMap e (x (G.source e)) = x (G.target e)) ∧
    (∀ v, T.IsTightCycleVertex x v ↔
      ∃ c : G.Walk v v, 0 < c.length ∧ ∀ e ∈ c.edges, T.IsTightAt x e) ∧
    ∀ v, T.tightCycleLower low x v = if T.IsTightCycleVertex x v then x v else low v :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩

/-- The max-equations of §6 ask that `x v` be the greatest of `low v` and the values
`T.edgeMap e (x (G.source e))` over the edges `e` into `v`, carried to `Fiber v` by
`fiberCast` along `G.target e = v`. For preordered fibers this says that `x` is a lax section
above `low` each of whose values is its lower bound or is attained along an incoming edge, the
form in which Theorem 6.2 is stated. -/
theorem max_equations [∀ v, Preorder (Fiber v)] (T : Transport G Fiber) (low x : ∀ v, Fiber v) :
    (∀ v, IsGreatest (insert (low v) (Set.range fun e : {e : E // G.target e = v} =>
      fiberCast Fiber e.2 (T.edgeMap e.1 (x (G.source e.1))))) (x v)) ↔
    low ≤ x ∧ T.IsLaxSection x ∧ ∀ v, x v ≠ low v → ∃ e, G.target e = v ∧ T.IsTightAt x e :=
  Transport.forall_isGreatest_iff_forall_exists_isTightAt

/-- **Theorem 6.2** (`thm:generation`), holonomy generation. Let `T` be monotone on finitely many
edges and `x` a solution of the max-equations for `low`, with seed `σ = T.tightCycleLower low x`.
(a) For every `b ∈ S(x)`, `x b` is a fixed point of the holonomy of a nonempty closed walk at `b`.
(b) Every `x v` is the greatest of the values `T.walkMap w (σ u)` over the paths `w : u → v`,
the walks whose vertices are pairwise distinct.
(c) `x` is the least lax section above `σ`.
(d) is `Maths.Paper.holonomy_generation_rounds`, on chains, where a round takes the right-hand
side of the max-equations.
Parts (a)–(c) are stated in the generality noted after the proof: the fibers are preordered,
and a solution is a lax section above `low` each of whose values is its lower bound or is
attained along an incoming edge (`Maths.Paper.max_equations`). -/
theorem holonomy_generation [∀ v, Preorder (Fiber v)] [Finite E] (T : Transport G Fiber)
    (hT : T.IsMonotone) (low x : ∀ v, Fiber v)
    (hx : low ≤ x ∧ T.IsLaxSection x ∧ ∀ v, x v ≠ low v → ∃ e, G.target e = v ∧ T.IsTightAt x e) :
    (∀ b, T.IsTightCycleVertex x b → ∃ c : G.Walk b b, 0 < c.length ∧ T.holonomy c (x b) = x b) ∧
    (∀ v, IsGreatest {t | ∃ (u : V) (w : G.Walk u v), w.visited.Nodup ∧
      T.walkMap w (T.tightCycleLower low x u) = t} (x v)) ∧
    IsLeast {y | T.tightCycleLower low x ≤ y ∧ T.IsLaxSection y} x :=
  ⟨fun _ hb => hb.exists_holonomy_eq,
    Transport.isGreatest_walkMap_tightCycleLower_path hT hx.1 hx.2.1 hx.2.2,
    Transport.isLeast_tightCycleLower hT hx.1 hx.2.1 hx.2.2⟩

/-- Theorem 6.2(d) on complete chains, with the remark before Theorem 6.2: the solutions of the
max-equations are the fixed points of the Bellman operator, and `|E|` rounds of
`y ↦ T.bellman σ y`, started at the seed `σ`, reach the solution. On chains in general see
`Maths.Paper.holonomy_generation_rounds`. -/
theorem holonomy_generation_bellman [∀ v, CompleteLinearOrder (Fiber v)] [Finite E]
    (T : Transport G Fiber) (hT : T.IsMonotone) (low x : ∀ v, Fiber v) :
    (T.bellman low x = x ↔
      low ≤ x ∧ T.IsLaxSection x ∧ ∀ v, x v ≠ low v → ∃ e, G.target e = v ∧ T.IsTightAt x e) ∧
    (T.bellman low x = x →
      (T.bellman (T.tightCycleLower low x))^[Nat.card E] (T.tightCycleLower low x) = x) :=
  ⟨Transport.bellman_eq_iff_forall_exists_isTightAt, Transport.iterate_bellman_tightCycleLower hT⟩

/-- **Theorem 6.2(d)** (`thm:generation`) and its proof, on chains, complete or not, such as
`ℝ`. A round `y ↦ T.finiteBellman σ y` takes at each vertex the greatest of `σ` there and the values
transported in, the right-hand side of the max-equations
(`Maths.Transport.finiteBellman_apply_le_iff`). `k` rounds started at `σ` give at `v` the greatest
`T.walkMap w (σ u)` over the walks `w : u → v` with at most `k` edges. A path has at most `|E|`
edges, and at most `|V| - 1` when `V` is finite, so that many rounds started at the seed of a
solution `x` reach `x`. -/
theorem holonomy_generation_rounds [∀ v, LinearOrder (Fiber v)] [Finite E]
    (T : Transport G Fiber) (hT : T.IsMonotone) (low x : ∀ v, Fiber v)
    (hx : low ≤ x ∧ T.IsLaxSection x ∧ ∀ v, x v ≠ low v → ∃ e, G.target e = v ∧ T.IsTightAt x e) :
    (∀ (σ : ∀ v, Fiber v) (k : ℕ) (v : V), IsGreatest {t | ∃ (u : V) (w : G.Walk u v),
      w.length ≤ k ∧ T.walkMap w (σ u) = t} ((T.finiteBellman σ)^[k] σ v)) ∧
    (T.finiteBellman (T.tightCycleLower low x))^[Nat.card E] (T.tightCycleLower low x) = x ∧
    (Finite V →
      (T.finiteBellman (T.tightCycleLower low x))^[Nat.card V - 1] (T.tightCycleLower low x) = x) :=
  ⟨Transport.isGreatest_iterate_finiteBellman hT,
    Transport.iterate_finiteBellman_tightCycleLower hT hx.1 hx.2.1 hx.2.2,
    fun _ => Transport.iterate_card_sub_one_finiteBellman_tightCycleLower hT hx.1 hx.2.1 hx.2.2⟩

/-- The remarks after Theorem 6.2: no continuity is involved. On `[0, ∞]` with `low = 0`, a loop
sending `t < 1` to `(t + 1) / 2` and `t ≥ 1` to `2` has Bellman iterates increasing to `1`,
which is not a solution; the only solution is `2`. -/
theorem no_continuity_is_involved :
    ∃ (H : EdgeGraph Unit Unit) (T : Transport H fun _ => ℝ≥0∞), T.IsMonotone ∧
      (⨆ n, (T.bellman ⊥)^[n] ⊥) = (fun _ => 1) ∧ T.bellman ⊥ (fun _ => 1) = (fun _ => 2) ∧
        ∀ x, T.bellman ⊥ x = x ↔ x = fun _ => 2 :=
  Transport.exists_iSup_iterate_bellman_ne_fixedPoint

/-- The remarks after Theorem 6.2: an identity loop beside a loop of constant value `⊤` on any
complete lattice leaves the single solution `⊤`, though the identity loop fixes every point. -/
theorem identity_and_constant_loops (α : Type*) [CompleteLattice α] :
    ∃ (H : EdgeGraph Unit Bool) (T : Transport H fun _ => α), T.IsMonotone ∧
      (∃ c : H.Walk () (), 0 < c.length ∧ T.holonomy c = id) ∧
        ∀ x, T.bellman ⊥ x = x ↔ x = ⊤ :=
  Transport.exists_holonomy_eq_id_and_bellman_eq_iff α

/-- The remarks after Theorem 6.2: on `ℝ` a single loop `t ↦ t + 1` leaves no lax section. -/
theorem no_lax_section_on_the_line :
    ∃ (H : EdgeGraph Unit Unit) (T : Transport H fun _ => ℝ),
      T.IsMonotone ∧ ¬∃ x, T.IsLaxSection x :=
  Transport.exists_isMonotone_and_not_exists_isLaxSection

/-- The remarks after Theorem 6.2: finitely many edges are needed. On an infinite path with
identity maps, any chain of two points `a < b`, `low = a` and `x = b`, the family `x` is a
solution that is not the least lax section above its seed. -/
theorem finitely_many_edges_are_needed {α : Type*} [Preorder α] {a b : α} (hab : a < b) :
    ∃ (H : EdgeGraph ℕ ℕ) (T : Transport H fun _ => α) (low x : ℕ → α), T.IsMonotone ∧
      low ≤ x ∧ T.IsLaxSection x ∧
      (∀ v, x v ≠ low v → ∃ e, H.target e = v ∧ T.IsTightAt x e) ∧
      ¬IsLeast {y | T.tightCycleLower low x ≤ y ∧ T.IsLaxSection y} x :=
  Transport.exists_forall_exists_isTightAt_and_not_isLeast_tightCycleLower hab

/-- The remarks after Theorem 6.2: the total order is needed. On the subsets of `Bool` with the
loops `X ↦ X ∩ {false}` and `X ↦ X ∩ {true}`, which preserve all joins, every family solves the
Bellman equation for `low = ⊥`, but no loop is tight at `⊤`, which is not the least lax section
above its seed. -/
theorem chains_are_needed :
    ∃ (H : EdgeGraph Unit Bool) (T : Transport H fun _ => Set Bool),
      (∀ (e : Bool) (S : Set (Set Bool)), T.edgeMap e (sSup S) = sSup (T.edgeMap e '' S)) ∧
      (∀ x, T.bellman ⊥ x = x) ∧ (∀ e, ¬T.IsTightAt ⊤ e) ∧
        ¬IsLeast {y | T.tightCycleLower ⊥ ⊤ ≤ y ∧ T.IsLaxSection y} ⊤ :=
  Transport.exists_bellman_eq_and_not_isLeast_tightCycleLower

/-- The paragraph after Corollary 6.3: the proof of Corollary 6.3 uses its hypothesis only in the
form that each fixed point of the holonomy of a cycle lies below each of its pre-fixed
points. -/
theorem uniqueness_in_the_form_used [∀ v, CompleteLinearOrder (Fiber v)] [Finite E]
    (T : Transport G Fiber) (hT : T.IsMonotone)
    (hc : ∀ (b : V) (c : G.Walk b b), c.IsSimpleCycle →
      ∀ t s : Fiber b, T.holonomy c t = t → T.holonomy c s ≤ s → t ≤ s)
    (low x : ∀ v, Fiber v) :
    T.bellman low x = x ↔ x = T.leastLaxMajorant low := by
  refine ⟨Transport.eq_leastLaxMajorant_of_bellman_eq_of_isSimpleCycle_holonomy hT hc, ?_⟩
  rintro rfl
  exact (least_lax_section T hT low).2.2.2.1.1

/-- **Corollary 6.3** (`cor:uniqueness`), uniqueness. On complete chains and finitely many edges,
if the holonomy of every cycle (`Maths.Paper.def_cycle`) has exactly one fixed point, the
max-equations have exactly one solution, the least lax section. -/
theorem uniqueness [∀ v, CompleteLinearOrder (Fiber v)] [Finite E] (T : Transport G Fiber)
    (hT : T.IsMonotone) (hc : ∀ (b : V) (c : G.Walk b b), c.IsSimpleCycle →
      ∃! t, T.holonomy c t = t)
    (low x : ∀ v, Fiber v) :
    T.bellman low x = x ↔ x = T.leastLaxMajorant low :=
  uniqueness_in_the_form_used T hT
    (fun b c hcycle => (Transport.existsUnique_holonomy_eq_iff hT c).1 (hc b c hcycle)) low x

/-- The paragraph after Corollary 6.3: a monotone map of a complete chain has exactly one fixed
point exactly when each of its fixed points lies below each of its pre-fixed points. -/
theorem one_fixed_point [∀ v, CompleteLattice (Fiber v)] (T : Transport G Fiber)
    (hT : T.IsMonotone) {b : V} (c : G.Walk b b) :
    (∃! t, T.holonomy c t = t) ↔
      ∀ t s : Fiber b, T.holonomy c t = t → T.holonomy c s ≤ s → t ≤ s :=
  Transport.existsUnique_holonomy_eq_iff hT c

/-- The paragraph after Corollary 6.3: completeness is needed. On `ℝ` with `low = -1`, the loop
sending `t < 0` to `t - 1` and `t ≥ 0` to `t / 2` has nonempty iterates with exactly one fixed
point, and the max-equation has the two solutions `-1` and `0`. -/
theorem completeness_is_needed :
    ∃ (H : EdgeGraph Unit Unit) (T : Transport H fun _ => ℝ) (low : Unit → ℝ), T.IsMonotone ∧
      (∀ (b : Unit) (c : H.Walk b b), 0 < c.length → ∃! t, T.holonomy c t = t) ∧
      ∀ x : Unit → ℝ, (low ≤ x ∧ T.IsLaxSection x ∧
        ∀ v, x v ≠ low v → ∃ e, H.target e = v ∧ T.IsTightAt x e) ↔
        x = (fun _ => -1) ∨ x = fun _ => 0 :=
  Transport.exists_existsUnique_holonomy_eq_and_two_solutions

/-- **Example 6.4** (`ex:maxplus`), max-plus eigenvectors: a closed walk of tight edges of a
translation transport has weight zero. -/
theorem max_plus_tight_closed_walks {A : Type*} [AddMonoid A] [IsLeftCancelAdd A] (d : E → A)
    (x : V → A) {b : V} (c : G.Walk b b)
    (hc : ∀ e ∈ c.edges, (translationTransport G d).IsTightAt x e) :
    walkSum d c = 0 :=
  walkSum_eq_zero_of_forall_isTightAt c hc

/-- **Example 6.4** (`ex:maxplus`), max-plus eigenvectors: an eigenvector `φ` with eigenvalue
`lam` (`AdditiveTransport.IsGraphEigenvector`), with weights in a linearly ordered field, is,
at every vertex `v`, the greatest of `φ b + maxRootedWeight G (d - lam) b v` over the critical
vertices `b` that reach `v`, where `maxRootedWeight` is the greatest weight of a walk from `b` to
`v`. -/
theorem max_plus_eigenvectors {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype V] [Finite E] {d : E → 𝕜} {lam : 𝕜} {φ : V → 𝕜}
    (hφ : AdditiveTransport.IsGraphEigenvector G d lam φ) (v : V) :
    IsGreatest {r : 𝕜 | ∃ b : V, AdditiveTransport.IsCriticalVertex G d lam b ∧
      Nonempty (G.Walk b v) ∧
      r = φ b + AdditiveTransport.maxRootedWeight G (fun e => d e - lam) b v} (φ v) :=
  AdditiveTransport.isGreatest_criticalColumns hφ v

/-- **Example 6.5** (`ex:latch`), saturating feedback: with saturating amplifiers
`t ↦ min 1 (a e * t + b e)` on `[0, 1]`, if the slopes multiply to less than `1` around every
cycle (`Maths.Paper.def_cycle`), every solution of
the max-equations is the least lax section. -/
theorem saturating_feedback [Finite E] {T : Transport G fun _ => Set.Icc (0 : ℝ) 1}
    {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hT : ∀ (e : E) (t : Set.Icc (0 : ℝ) 1), (T.edgeMap e t : ℝ) = min 1 (a e * (t : ℝ) + b e))
    (hprod : ∀ (v : V) (c : G.Walk v v), c.IsSimpleCycle → walkProd a c < 1)
    {low x : V → Set.Icc (0 : ℝ) 1} (hx : T.bellman low x = x) :
    x = T.leastLaxMajorant low :=
  Transport.eq_leastLaxMajorant_of_bellman_eq_of_walkProd_slope_lt_one ha hT hprod hx

/-- **Example 6.5** (`ex:latch`), saturating feedback: one vertex with the loop
`t ↦ min 1 (2 t)` on `[0, 1]` and `low = ⊥` has the two solutions `⊥` and `⊤`. -/
theorem saturating_feedback_latch :
    ∃ (H : EdgeGraph Unit Unit) (T : Transport H fun _ => Set.Icc (0 : ℝ) 1), T.IsMonotone ∧
      (∀ t : Set.Icc (0 : ℝ) 1, (T.edgeMap () t : ℝ) = min 1 (2 * (t : ℝ))) ∧
        ∀ x, T.bellman ⊥ x = x ↔ x = ⊥ ∨ x = ⊤ :=
  Transport.exists_bellman_eq_iff_eq_bot_or_eq_top

end Maths.Paper

/-- info: every declaration below Maths.Paper depends only on propext, Classical.choice and
Quot.sound -/
#guard_msgs (whitespace := lax) in
#audit_namespace Maths.Paper
