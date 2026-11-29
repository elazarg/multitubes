/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxGermHigher
public import Maths.Graph.Morphism

import Maths.Multitubes.MinMaxLeastFixedPoint
import Mathlib.Algebra.Order.Group.PiLex

/-!
# Tight strategy pairs and germs of min-max fixed points

Let every edge `e` of a finite directed multigraph carry a real map `F e : ℝ × ℝ → ℝ`, read as
`x ↦ F e (x, θ)` (`Maths.parametricTransport`), let the vertices be split into maximizing and
minimizing vertices, and let `x₀` be a fixed point at `θ₀` of the real min-max operator
(`Maths.Transport.realMinMax`).  Constant options, such as floors, ceilings and the bottom value,
are edges whose maps ignore the state.

**Strategy pairs.**  A choice of an edge of a set `S` into every vertex (`Maths.EdgeChoice`) is,
with `S` the edges tight at `x₀`, a tight strategy of either player.  A pair `(σ, τ)` follows `σ`
at maximizing and `τ` at minimizing vertices (`Maths.strategyPairEdge`); its operator is the real
min-max operator of the edge subgraph of the chosen edges (`Maths.strategyPairEdges`), which
transports along the chosen edge
(`Maths.Transport.realMinMax_restrictEdges_strategyPairEdges`).

**The min-max formula.**  Assume every vertex has an incoming edge, every edge map is continuous at
`(x₀ (source e), θ₀)`, every tight edge map is strictly differentiable there and nondecreasing in
the state on a common neighbourhood, and the tight edges satisfy the cycle condition: every
nonempty closed walk of tight edges has product of absolute slopes below one.  Let `x θ` be fixed
points of the real min-max operator and `P σ τ θ` fixed points of the operators of the tight
strategy pairs, all tending to `x₀` along a filter `l ≤ 𝓝 θ₀`.  Then eventually along `l` some
tight strategy `s` gives a saddle point, `P σ s θ ≤ x θ = P s s θ ≤ P s τ θ`
(`Maths.eventually_exists_strategyPair_saddlePoint`), so that
`x θ = ⨅ τ, ⨆ σ, P σ τ θ = ⨆ σ, ⨅ τ, P σ τ θ` coordinatewise
(`Maths.eventually_eq_ciInf_ciSup_strategyPair`).  The proof compares fixed points of monotone
local contractions on a box around `x₀`: the strategy `s` attains the operator at `x θ`, and a
post-fixed point of the operator of a pair lies below its fixed point.  Such families `P σ τ`
exist, with germs of every order: for every tight
pair, `x₀` is a fixed point of the operator of the pair, whose tight closed walks are tight closed
walks of the network (`Maths.exists_strategyPair_branch`).

**Germs of min-max values.**  If `z` agrees on a right neighbourhood of `θ₀` with
`⨅ j, ⨆ i, f i j` for finitely many functions with right germs `c i j`, the right germ of `z` is
the lexicographic minimum over `j` of the lexicographic maximum over `i` of the `c i j`
(`Maths.hasRightGerm_of_eventually_eq_ciInf_ciSup`), on the left in the alternating order
(`Maths.hasLeftGerm_of_eventually_eq_ciInf_ciSup`).  So the right germ of `x θ` at every vertex is
the lexicographic min-max of the jets of the tight strategy pairs
(`Maths.hasRightGerm_of_strategyPair`), and the left germ the same in the alternating order
(`Maths.hasLeftGerm_of_strategyPair`).  With `C^k` tight edge maps and the local branches of the
pairs this holds at every order (`Maths.exists_hasRightGerm_eq_lexMinMax`,
`Maths.exists_hasLeftGerm_eq_lexMinMax`).  The strategies must be tight: a minimizing vertex with
ceiling `1` and loop `(1 - θ) y + 1` has the fixed point `1`, while the pair following the loop
has the value `1 / θ`, which has no germ (`Maths.not_hasRightGerm_one_div`).

**Discounted games.**  A deterministic discounted game with discounts `λ e ∈ [0, 1)` and real
rewards `s e` is the first-order system of the network with edge maps
`T e (y, θ) = λ e * y + (1 - λ e) + s e * θ` (`Maths.discountedGameMap`) at `θ₀ = 0`.  For `θ`
near `0` the edge maps are nonnegative Möbius maps
(`Maths.eventually_isNonnegMobius_discountedGameMap`); at `0` the all-ones family is a fixed point
(`Maths.realMinMax_discountedGameMap_one`) at which every edge is tight
(`Maths.tightEdges_discountedGameMap`), the map of every nonempty walk is positive at `0`
(`Maths.walkMap_discountedGameMap_pos`), and the cycle condition holds
(`Maths.walkProd_discountedGameDeriv_lt_one`).  For every `θ` the real min-max operator has
exactly one fixed point (`Maths.existsUnique_realMinMax_discountedGameMap`), and its right germ at
`0` is `(1, δ)`, with `δ` the values of the game, the unique solution of
`δ v = opt_e (s e + λ e * δ (source e))` (`Maths.hasRightGerm_discountedGameMap`).  For `θ` near
`0` this fixed point is also the least fixed point on `[0, ∞]` of the min-max Bellman operator of
the same edge maps (`Maths.eventually_lfp_discountedGameTransport`), whose real values therefore
have the same germs (`Maths.hasRightGerm_lfp_discountedGameTransport`).  So computing
first-order germs of min-max networks is at least as hard as solving deterministic discounted
games, even with affine edge maps and the fixed point at `θ₀` known.

## Main definitions

* `Maths.EdgeChoice`: a choice of an edge of a set into every vertex; a tight strategy.
* `Maths.strategyPairEdge`, `Maths.strategyPairEdges`: the edges chosen by a pair of strategies.
* `Maths.discountedGameMap`, `Maths.discountedGameDeriv`: the network of a discounted game and the
  derivatives of its edge maps.
* `Maths.discountedGameTransport`: the same edge maps on `[0, ∞]`.

## Main results

* `Maths.hasRightGerm_of_eventually_eq_ciSup`, `Maths.hasRightGerm_of_eventually_eq_ciInf`,
  `Maths.hasRightGerm_of_eventually_eq_ciInf_ciSup`,
  `Maths.hasLeftGerm_of_eventually_eq_ciInf_ciSup`, `Maths.exists_lexMinMax`: germs of finite
  joins, meets and min-max values.
* `Maths.Transport.realMinMax_restrictEdges_strategyPairEdges`: the operator of a pair of
  strategies.
* `Maths.eventually_exists_strategyPair_saddlePoint`: the saddle point of tight strategy pairs.
* `Maths.eventually_eq_ciInf_ciSup_strategyPair`: the min-max formula.
* `Maths.hasRightGerm_of_strategyPair`, `Maths.hasLeftGerm_of_strategyPair`: the germs as
  lexicographic min-max values of the jets of tight strategy pairs.
* `Maths.exists_strategyPair_branch`: the local branch of a tight strategy pair.
* `Maths.exists_hasRightGerm_eq_lexMinMax`, `Maths.exists_hasLeftGerm_eq_lexMinMax`: germs of
  every order as lexicographic min-max values of the jets of the local branches of the pairs.
* `Maths.existsUnique_realMinMax_discountedGameMap`, `Maths.hasRightGerm_discountedGameMap`:
  discounted games as first-order systems.
* `Maths.eventually_lfp_discountedGameTransport`,
  `Maths.hasRightGerm_lfp_discountedGameTransport`: the same for the least fixed point on
  `[0, ∞]`.

## Implementation notes

A strategy is a choice of an edge at every vertex, also at the vertices of the other player,
where it is ignored; so the two players range over the same type, and the pair `(s, s)` of the
saddle point is one choice.  The families `P σ τ` are hypotheses rather than definitions, so the
min-max formula holds for any converging families of fixed points, among them the local branches
of `Maths.exists_strategyPair_branch` and, on `[0, ∞]`, the least fixed points
(`Maths.exists_lfp_minMaxBellman_eq_branch`).

## Tags

min-max function, strategy, saddle point, lexicographic order, Taylor jet, one-sided derivative,
deterministic discounted game, mean-payoff game, Shapley equation, Danskin's theorem
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics Set

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

open Transport

/-! ### Germs of finite min-max values -/

section GermMinMax

variable {k : ℕ} {θ₀ : ℝ}

/-- Right germs negate. -/
theorem HasRightGerm.neg {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ c) :
    HasRightGerm (fun θ => -f θ) θ₀ (-c) := by
  unfold HasRightGerm at hf ⊢
  refine hf.neg_left.congr_left fun θ => ?_
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Negation reverses the lexicographic order of jets. -/
theorem toLex_neg_le_neg_iff {a b : Fin (k + 1) → ℝ} :
    toLex (-a) ≤ toLex (-b) ↔ toLex b ≤ toLex a :=
  neg_le_neg_iff (a := toLex a) (b := toLex b)

/-- The negative of a finite real meet is the join of the negatives. -/
private theorem neg_ciInf_eq {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → ℝ) :
    -(⨅ i, a i) = ⨆ i, -a i :=
  Antitone.map_ciInf_of_continuousAt (f := fun y : ℝ => -y) continuous_neg.continuousAt
    (fun _ _ h => neg_le_neg h) (Finite.bddBelow_range a)

/-- **Germ of a finite join.**  If `z` agrees on a right neighbourhood of `θ₀` with the join of
finitely many functions `f i` with right germs `c i`, its right germ is `c i₀` for any `i₀` whose
germ is lexicographically largest. -/
theorem hasRightGerm_of_eventually_eq_ciSup {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i, HasRightGerm (f i) θ₀ (c i)) {z : ℝ → ℝ}
    (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = ⨆ i, f i θ) {i₀ : ι}
    (hmax : ∀ i, toLex (c i) ≤ toLex (c i₀)) : HasRightGerm z θ₀ (c i₀) := by
  have : Nonempty ι := ⟨i₀⟩
  have := Fintype.ofFinite ι
  refine hasRightGerm_of_eventually_eq_sup' Finset.univ_nonempty (fun i _ => hf i)
    (hz.mono fun θ hθ => ?_) (Finset.mem_univ i₀) fun i _ => hmax i
  rw [hθ, Finset.sup'_univ_eq_ciSup]

/-- **Germ of a finite meet.**  If `z` agrees on a right neighbourhood of `θ₀` with the meet of
finitely many functions `f i` with right germs `c i`, its right germ is `c i₀` for any `i₀` whose
germ is lexicographically smallest. -/
theorem hasRightGerm_of_eventually_eq_ciInf {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i, HasRightGerm (f i) θ₀ (c i)) {z : ℝ → ℝ}
    (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = ⨅ i, f i θ) {i₀ : ι}
    (hmin : ∀ i, toLex (c i₀) ≤ toLex (c i)) : HasRightGerm z θ₀ (c i₀) := by
  have : Nonempty ι := ⟨i₀⟩
  have h := hasRightGerm_of_eventually_eq_ciSup (f := fun i θ => -f i θ) (c := fun i => -c i)
    (fun i => (hf i).neg) (z := fun θ => -z θ)
    (hz.mono fun θ hθ => by
      show -z θ = ⨆ i, -f i θ
      rw [hθ, neg_ciInf_eq])
    (i₀ := i₀) fun i => toLex_neg_le_neg_iff.2 (hmin i)
  simpa using h.neg

/-- **Germ of a finite min-max.**  Let `z` agree on a right neighbourhood of `θ₀` with
`⨅ j, ⨆ i, f i j`, a finite meet of finite joins of functions with right germs `c i j`.  Let
`(i₀, j₀)` be a lexicographic min-max position: `c i₀ j₀` is lexicographically largest among the
`c i j₀`, and for every `j` some `c i j` is lexicographically at least `c i₀ j₀`.  Then the right
germ of `z` is `c i₀ j₀`, the lexicographic minimum over `j` of the lexicographic maximum over
`i` of the germs. -/
theorem hasRightGerm_of_eventually_eq_ciInf_ciSup {ι κ : Type*} [Finite ι] [Finite κ]
    {f : ι → κ → ℝ → ℝ} {c : ι → κ → Fin (k + 1) → ℝ}
    (hf : ∀ i j, HasRightGerm (f i j) θ₀ (c i j)) {z : ℝ → ℝ}
    (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = ⨅ j, ⨆ i, f i j θ) {i₀ : ι} {j₀ : κ}
    (hmax : ∀ i, toLex (c i j₀) ≤ toLex (c i₀ j₀))
    (hmin : ∀ j, ∃ i, toLex (c i₀ j₀) ≤ toLex (c i j)) : HasRightGerm z θ₀ (c i₀ j₀) := by
  have : Nonempty ι := ⟨i₀⟩
  choose m hm using fun j => Finite.exists_max fun i => toLex (c i j)
  have hg : ∀ j, HasRightGerm (fun θ => ⨆ i, f i j θ) θ₀ (c (m j) j) := fun j =>
    hasRightGerm_of_eventually_eq_ciSup (fun i => hf i j) (Eventually.of_forall fun _ => rfl)
      (hm j)
  have hm₀ : c (m j₀) j₀ = c i₀ j₀ := toLex_inj.1 (le_antisymm (hmax _) (hm j₀ i₀))
  rw [← hm₀]
  refine hasRightGerm_of_eventually_eq_ciInf hg hz fun j => ?_
  obtain ⟨i, hi⟩ := hmin j
  rw [hm₀]
  exact hi.trans (hm j i)

/-- Finite nonempty families of jets have a lexicographic min-max position. -/
theorem exists_lexMinMax {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (c : ι → κ → Fin (k + 1) → ℝ) :
    ∃ i₀ j₀, (∀ i, toLex (c i j₀) ≤ toLex (c i₀ j₀)) ∧
      ∀ j, ∃ i, toLex (c i₀ j₀) ≤ toLex (c i j) := by
  choose m hm using fun j => Finite.exists_max fun i => toLex (c i j)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => toLex (c (m j) j)
  exact ⟨m j₀, j₀, hm j₀, fun j => ⟨m j, hj₀ j⟩⟩

/-- The reflection about `θ₀` maps the right neighborhoods to the left ones. -/
private theorem tendsto_reflect_nhdsGT_nhdsLT' :
    Tendsto (fun θ => 2 * θ₀ - θ) (𝓝[>] θ₀) (𝓝[<] θ₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto' θ₀ θ₀ (by simp [two_mul])).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ₀ < θ) => show 2 * θ₀ - θ < θ₀ by linarith)

/-- **Left germ of a finite min-max.**  Let `z` agree on a left neighbourhood of `θ₀` with
`⨅ j, ⨆ i, f i j`, with left germs `c i j`, and let `(i₀, j₀)` be a lexicographic min-max
position for the alternating jets.  Then the left germ of `z` is `c i₀ j₀`: on the left the
comparison is in the alternating order. -/
theorem hasLeftGerm_of_eventually_eq_ciInf_ciSup {ι κ : Type*} [Finite ι] [Finite κ]
    {f : ι → κ → ℝ → ℝ} {c : ι → κ → Fin (k + 1) → ℝ}
    (hf : ∀ i j, HasLeftGerm (f i j) θ₀ (c i j)) {z : ℝ → ℝ}
    (hz : ∀ᶠ θ in 𝓝[<] θ₀, z θ = ⨅ j, ⨆ i, f i j θ) {i₀ : ι} {j₀ : κ}
    (hmax : ∀ i, toLex (alternatingJet (c i j₀)) ≤ toLex (alternatingJet (c i₀ j₀)))
    (hmin : ∀ j, ∃ i, toLex (alternatingJet (c i₀ j₀)) ≤ toLex (alternatingJet (c i j))) :
    HasLeftGerm z θ₀ (c i₀ j₀) :=
  hasLeftGerm_iff_hasRightGerm_reflect.2 <| hasRightGerm_of_eventually_eq_ciInf_ciSup
    (f := fun i j θ => f i j (2 * θ₀ - θ)) (c := fun i j => alternatingJet (c i j))
    (fun i j => hasLeftGerm_iff_hasRightGerm_reflect.1 (hf i j))
    (tendsto_reflect_nhdsGT_nhdsLT'.eventually hz) hmax hmin

end GermMinMax

/-! ### Strategy pairs of the real min-max operator -/

section StrategyPair

variable {S : Set E}

variable (G) in
/-- A choice of an edge of `S` into every vertex.  With `S` the edges tight at a family, this is a
tight strategy of either player; the values at the vertices of the other player are ignored. -/
abbrev EdgeChoice (S : Set E) : Type _ := ∀ vertex : V, IncomingAt (G := G.restrictEdges S) vertex

variable (G) in
open scoped Classical in
/-- The edge into `vertex` chosen by a pair of strategies: the edge chosen by `σ` at a maximizing
vertex, and the one chosen by `τ` at a minimizing vertex. -/
def strategyPairEdge (isMax : V → Prop) (σ τ : EdgeChoice G S) (vertex : V) : E :=
  ((if isMax vertex then σ vertex else τ vertex).1 : E)

variable {isMax : V → Prop} {σ τ : EdgeChoice G S} {vertex : V}

/-- The edge chosen by a pair of strategies lies in `S`. -/
theorem strategyPairEdge_mem : strategyPairEdge G isMax σ τ vertex ∈ S := by
  unfold strategyPairEdge
  split_ifs <;> exact Subtype.property _

/-- The edge chosen by a pair of strategies at a vertex enters that vertex. -/
@[simp] theorem target_strategyPairEdge :
    G.target (strategyPairEdge G isMax σ τ vertex) = vertex := by
  unfold strategyPairEdge
  split_ifs
  · exact (σ vertex).2
  · exact (τ vertex).2

/-- At a maximizing vertex the pair follows the strategy of the maximizer. -/
theorem strategyPairEdge_of_isMax (h : isMax vertex) :
    strategyPairEdge G isMax σ τ vertex = (σ vertex).1.1 := by
  simp [strategyPairEdge, h]

/-- At a minimizing vertex the pair follows the strategy of the minimizer. -/
theorem strategyPairEdge_of_not_isMax (h : ¬isMax vertex) :
    strategyPairEdge G isMax σ τ vertex = (τ vertex).1.1 := by
  simp [strategyPairEdge, h]

/-- A pair made of one choice twice follows that choice. -/
@[simp] theorem strategyPairEdge_self : strategyPairEdge G isMax σ σ vertex = (σ vertex).1.1 := by
  simp [strategyPairEdge]

variable (G) in
/-- The edges chosen by a pair of strategies, exactly one into every vertex. -/
def strategyPairEdges (isMax : V → Prop) (σ τ : EdgeChoice G S) : Set E :=
  Set.range (strategyPairEdge G isMax σ τ)

/-- The edges chosen by a pair of strategies lie in `S`. -/
theorem strategyPairEdges_subset : strategyPairEdges G isMax σ τ ⊆ S := by
  rintro _ ⟨v, rfl⟩
  exact strategyPairEdge_mem

/-- **The operator of a pair of strategies.**  The real min-max operator of the edge subgraph of
the edges chosen by a pair of strategies, for any assignment of players, transports along the
chosen edge. -/
theorem Transport.realMinMax_restrictEdges_strategyPairEdges (T : Transport G fun _ => ℝ)
    (isMax' : V → Prop) (family : V → ℝ) (vertex : V) :
    (T.restrictEdges (strategyPairEdges G isMax σ τ)).realMinMax isMax' family vertex =
      T.edgeMap (strategyPairEdge G isMax σ τ vertex)
        (family (G.source (strategyPairEdge G isMax σ τ vertex))) := by
  set e₀ : IncomingAt (G := G.restrictEdges (strategyPairEdges G isMax σ τ)) vertex :=
    ⟨⟨_, vertex, rfl⟩, target_strategyPairEdge⟩
  have huniq : ∀ e : IncomingAt (G := G.restrictEdges (strategyPairEdges G isMax σ τ)) vertex,
      e = e₀ := by
    rintro ⟨⟨e, v', rfl⟩, he⟩
    have : v' = vertex := (target_strategyPairEdge (isMax := isMax) (σ := σ) (τ := τ)).symm.trans he
    subst this
    rfl
  let _ : Unique (IncomingAt (G := G.restrictEdges (strategyPairEdges G isMax σ τ)) vertex) :=
    ⟨⟨e₀⟩, huniq⟩
  by_cases hv : isMax' vertex
  · rw [realMinMax_of_isMax hv, ciSup_unique]
    rfl
  · rw [realMinMax_of_not_isMax hv, ciInf_unique]
    rfl

/-- If every edge lies in `S`, the real min-max operator of the edge subgraph on `S` is the real
min-max operator. -/
theorem Transport.realMinMax_restrictEdges_of_forall_mem (T : Transport G fun _ => ℝ)
    (hS : ∀ edge, edge ∈ S) (isMax' : V → Prop) (family : V → ℝ) :
    (T.restrictEdges S).realMinMax isMax' family = T.realMinMax isMax' family := by
  funext v
  let eqv : IncomingAt (G := G) v ≃ IncomingAt (G := G.restrictEdges S) v :=
    { toFun := fun e => ⟨⟨e.1, hS e.1⟩, e.2⟩
      invFun := fun e => ⟨e.1.1, e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  by_cases hv : isMax' v
  · rw [realMinMax_of_isMax hv, realMinMax_of_isMax hv, ← eqv.iSup_comp]
    rfl
  · rw [realMinMax_of_not_isMax hv, realMinMax_of_not_isMax hv, ← eqv.iInf_comp]
    rfl

/-- A morphism of graphs carries the product of edge data along a walk to the product of the
pulled-back data. -/
private theorem walkProd_walk_map {V' E' : Type*} {H : EdgeGraph V' E'} (f : EdgeGraph.Hom G H)
    (wt : E' → ℝ) {a b : V} (walk : G.Walk a b) :
    walkProd wt (walk.map f) = walkProd (fun e => wt (f.edgeMap e)) walk := by
  simp only [walkProd, EdgeGraph.Walk.edges_map, List.map_map]
  rfl

/-- The inclusion of the edge subgraph of a pair of strategies, further restricted, into the
edge subgraph on `S`. -/
private def strategyPairHom {S : Set E} (isMax : V → Prop) (σ τ : EdgeChoice G S) (T : Set _) :
    EdgeGraph.Hom ((G.restrictEdges (strategyPairEdges G isMax σ τ)).restrictEdges T)
      (G.restrictEdges S) where
  vertexMap v := v
  edgeMap e := ⟨e.1.1, strategyPairEdges_subset e.1.2⟩
  source_edgeMap _ := rfl
  target_edgeMap _ := rfl

end StrategyPair

/-! ### Local estimates -/

section Local

/-- A continuous linear functional on `ℝ × ℝ` at a point of the first axis. -/
private theorem clm_apply_fst_axis (L : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ) : L (a, 0) = a * L (1, 0) := by
  have : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [this, map_smul, smul_eq_mul]

/-- **Bound propagation.**  If every weighted bound `|d u| ≤ C * w u` improves to
`|d v| ≤ (μ * C + K) * w v`, with `μ < 1`, then `|d v| ≤ K / (1 - μ) * w v`. -/
private theorem abs_le_div_of_bound_imp'' [Finite V] {d w : V → ℝ} (hw : ∀ v, 0 < w v)
    {μ K : ℝ} (hμ : μ < 1)
    (h : ∀ C, 0 ≤ C → (∀ u, |d u| ≤ C * w u) → ∀ v, |d v| ≤ (μ * C + K) * w v) (v : V) :
    |d v| ≤ K / (1 - μ) * w v := by
  have : Nonempty V := ⟨v⟩
  have hbdd := Finite.bddAbove_range fun u => |d u| / w u
  have hle : ∀ u, |d u| ≤ (⨆ u, |d u| / w u) * w u :=
    fun u => (div_le_iff₀ (hw u)).1 (le_ciSup hbdd u)
  have hB0 : 0 ≤ ⨆ u, |d u| / w u :=
    (div_nonneg (abs_nonneg _) (hw v).le).trans (le_ciSup hbdd v)
  have hstep := h _ hB0 hle
  have hBle : (⨆ u, |d u| / w u) ≤ μ * (⨆ u, |d u| / w u) + K :=
    ciSup_le fun u => (div_le_iff₀ (hw u)).2 (hstep u)
  have hB : (⨆ u, |d u| / w u) ≤ K / (1 - μ) := by
    rw [le_div_iff₀ (sub_pos.2 hμ)]
    linarith
  exact (hle v).trans (mul_le_mul_of_nonneg_right hB (hw v).le)

/-- **Local gauge contraction.**  Let the maps of the edges of `S` be strictly differentiable at
`(x₀ (source e), θ₀)` with derivatives `F' e`, whose absolute slopes `|F' e (1, 0)|` admit a
contractive gauge `w` with rate `μ < 1` on the edge subgraph on `S`.  Then near `(x₀, θ₀)` the
maps of the edges of `S` contract weighted distances by `(1 + max μ 0) / 2`. -/
private theorem exists_local_gauge_bound [Fintype V] [Finite E] {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ}
    {x₀ : V → ℝ} {S : Set E} {F' : E → ℝ × ℝ →L[ℝ] ℝ}
    (hstrict : ∀ edge ∈ S, HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges S)
      (fun edge => |F' edge.1 (1, 0)|) μ w) :
    ∃ ρ > 0, ∀ θ (y y' : V → ℝ), |θ - θ₀| < ρ → (∀ u, |y u - x₀ u| < ρ) →
      (∀ u, |y' u - x₀ u| < ρ) → ∀ C, 0 ≤ C → (∀ u, |y u - y' u| ≤ C * w u) → ∀ edge ∈ S,
        |F edge (y (G.source edge), θ) - F edge (y' (G.source edge), θ)| ≤
          (1 + max μ 0) / 2 * C * w (G.target edge) := by
  have hw := hgauge.1
  set ρg := max μ 0
  have hgaugeρ : ∀ edge : S, |F' edge.1 (1, 0)| * w (G.source edge.1) ≤
      ρg * w (G.target edge.1) := fun edge =>
    (hgauge.2 edge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ edge _ => isEmptyElim (G.source edge)⟩
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  set m := w vmin
  set W := w vmax
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  have h1 : 0 < 1 - ρg := sub_pos.2 (max_lt hμ zero_lt_one)
  set ε := (1 - ρg) * m / (2 * W) with hε_def
  have hε : 0 < ε := by positivity
  have hεW : ε * W = (1 - ρg) / 2 * m := by
    rw [hε_def]
    field_simp
  have hL : ∀ᶠ p in 𝓝 (θ₀, x₀, x₀), ∀ edge : S,
      |F edge.1 (p.2.1 (G.source edge.1), p.1) - F edge.1 (p.2.2 (G.source edge.1), p.1) -
        (p.2.1 (G.source edge.1) - p.2.2 (G.source edge.1)) * F' edge.1 (1, 0)| ≤
        ε * |p.2.1 (G.source edge.1) - p.2.2 (G.source edge.1)| := by
    refine eventually_all.2 fun edge => ?_
    set u := G.source edge.1
    have hQ : Tendsto (fun p : ℝ × (V → ℝ) × (V → ℝ) => ((p.2.1 u, p.1), (p.2.2 u, p.1)))
        (𝓝 (θ₀, x₀, x₀)) (𝓝 ((x₀ u, θ₀), (x₀ u, θ₀))) := by
      have hc : Continuous fun p : ℝ × (V → ℝ) × (V → ℝ) => ((p.2.1 u, p.1), (p.2.2 u, p.1)) := by
        fun_prop
      exact hc.tendsto _
    filter_upwards [((hstrict edge.1 edge.2).isLittleO.comp_tendsto hQ).def hε] with p hp
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Real.norm_eq_abs,
      abs_zero] at hp
    rwa [clm_apply_fst_axis, max_eq_left (abs_nonneg _)] at hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hL
  refine ⟨ρ, hρ, fun θ y y' hθρ hyρ hy'ρ C hC hyy' edge hedge => ?_⟩
  have hdist : dist (θ, y, y') (θ₀, x₀, x₀) < ρ := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_pi_lt_iff hρ]
    exact ⟨hθρ, hyρ, hy'ρ⟩
  have hle := hball hdist ⟨edge, hedge⟩
  set u := G.source edge
  set v := G.target edge
  change |F edge (y u, θ) - F edge (y' u, θ) - (y u - y' u) * F' edge (1, 0)| ≤
    ε * |y u - y' u| at hle
  have hyu : |y u - y' u| ≤ C * W := (hyy' u).trans (mul_le_mul_of_nonneg_left (hvmax u) hC)
  have hg : |F' edge (1, 0)| * w u ≤ ρg * w v := hgaugeρ ⟨edge, hedge⟩
  have htri := abs_add_le (F edge (y u, θ) - F edge (y' u, θ) - (y u - y' u) * F' edge (1, 0))
    ((y u - y' u) * F' edge (1, 0))
  rw [sub_add_cancel, abs_mul, mul_comm |y u - y' u|] at htri
  calc |F edge (y u, θ) - F edge (y' u, θ)|
      ≤ ε * (C * W) + |F' edge (1, 0)| * (C * w u) :=
        htri.trans (add_le_add (hle.trans (mul_le_mul_of_nonneg_left hyu hε.le))
          (mul_le_mul_of_nonneg_left (hyy' u) (abs_nonneg _)))
    _ = (1 - ρg) / 2 * m * C + C * (|F' edge (1, 0)| * w u) := by rw [← hεW]; ring
    _ ≤ (1 - ρg) / 2 * w v * C + C * (ρg * w v) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hvmin v) (by linarith)) hC)
          (mul_le_mul_of_nonneg_left hg hC)
    _ = (1 + ρg) / 2 * C * w v := by ring

variable [Finite V] {Ψ : (V → ℝ) → V → ℝ} {x₀ w : V → ℝ} {ρ q : ℝ}

/-- **Comparison for a monotone local contraction.**  Let `Ψ` be monotone and contract weighted
distances by `q < 1` on the box of radius `ρ` around `x₀`.  A post-fixed point in the box lies
below every fixed point in the box. -/
private theorem le_of_le_of_eq_box (hw : ∀ v, 0 < w v) (hq : q < 1)
    (hmono : ∀ a b : V → ℝ, (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) → a ≤ b →
      Ψ a ≤ Ψ b)
    (hcontr : ∀ a b : V → ℝ, (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) → ∀ C, 0 ≤ C →
      (∀ u, |a u - b u| ≤ C * w u) → ∀ v, |Ψ a v - Ψ b v| ≤ q * C * w v)
    {x y : V → ℝ} (hx : ∀ u, |x u - x₀ u| < ρ) (hy : ∀ u, |y u - x₀ u| < ρ)
    (hxΨ : x ≤ Ψ x) (hyΨ : Ψ y = y) : x ≤ y := by
  set z := x ⊔ y with hz_def
  have hz : ∀ u, |z u - x₀ u| < ρ := fun u => by
    have := abs_max_sub_max_le_max (x u) (y u) (x₀ u) (x₀ u)
    rw [max_self] at this
    exact this.trans_lt (max_lt (hx u) (hy u))
  have hzΨ : z ≤ Ψ z := sup_le (hxΨ.trans (hmono x z hx hz le_sup_left))
    (hyΨ.symm.le.trans (hmono y z hy hz le_sup_right))
  intro v
  have hd := abs_le_div_of_bound_imp'' hw hq (d := fun u => z u - y u) (K := 0)
    (fun C hC hb u => ?_) v
  · have h0 : z v - y v ≤ 0 := by simpa using (le_abs_self _).trans hd
    exact ((le_sup_left : x ≤ z) v).trans (by linarith)
  · have h1 : 0 ≤ z u - y u := sub_nonneg.2 ((le_sup_right : y ≤ z) u)
    have h2 : z u - y u ≤ Ψ z u - Ψ y u := by
      have := hzΨ u
      have := congrFun hyΨ u
      linarith
    have h3 := hcontr z y hz hy C hC hb u
    rw [abs_of_nonneg h1, add_zero]
    linarith [le_abs_self (Ψ z u - Ψ y u)]

/-- **Comparison for a monotone local contraction, dual form.**  Under the hypotheses of
`le_of_le_of_eq_box`, a pre-fixed point in the box lies above every fixed point in the box. -/
private theorem le_of_le_of_eq_box' (hw : ∀ v, 0 < w v) (hq : q < 1)
    (hmono : ∀ a b : V → ℝ, (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) → a ≤ b →
      Ψ a ≤ Ψ b)
    (hcontr : ∀ a b : V → ℝ, (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) → ∀ C, 0 ≤ C →
      (∀ u, |a u - b u| ≤ C * w u) → ∀ v, |Ψ a v - Ψ b v| ≤ q * C * w v)
    {x y : V → ℝ} (hx : ∀ u, |x u - x₀ u| < ρ) (hy : ∀ u, |y u - x₀ u| < ρ)
    (hxΨ : Ψ x ≤ x) (hyΨ : Ψ y = y) : y ≤ x := by
  set z := x ⊓ y with hz_def
  have hz : ∀ u, |z u - x₀ u| < ρ := fun u => by
    have := abs_min_sub_min_le_max (x u) (y u) (x₀ u) (x₀ u)
    rw [min_self] at this
    exact this.trans_lt (max_lt (hx u) (hy u))
  have hzΨ : Ψ z ≤ z := le_inf ((hmono z x hz hx inf_le_left).trans hxΨ)
    ((hmono z y hz hy inf_le_right).trans hyΨ.le)
  intro v
  have hd := abs_le_div_of_bound_imp'' hw hq (d := fun u => y u - z u) (K := 0)
    (fun C hC hb u => ?_) v
  · have h0 : y v - z v ≤ 0 := by simpa using (le_abs_self _).trans hd
    exact (by linarith : y v ≤ z v).trans ((inf_le_left : z ≤ x) v)
  · have h1 : 0 ≤ y u - z u := sub_nonneg.2 ((inf_le_right : z ≤ y) u)
    have h2 : y u - z u ≤ Ψ y u - Ψ z u := by
      have := hzΨ u
      have := congrFun hyΨ u
      linarith
    have h3 := hcontr y z hy hz C hC hb u
    rw [abs_of_nonneg h1, add_zero]
    linarith [le_abs_self (Ψ y u - Ψ z u)]

end Local

/-! ### Tight strategy pairs -/

section TightPairs

variable [Fintype V] [Finite E] {isMax : V → Prop} {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {x₀ : V → ℝ}

/-- **Saddle point of tight strategy pairs.**  Let `x₀` be a fixed point at `θ₀` of the real
min-max operator of the edge maps `x ↦ F e (x, θ₀)`, on a graph where every vertex has an incoming
edge.  Assume every edge map continuous at `(x₀ (source e), θ₀)`; every tight edge map strictly
differentiable there, with derivative `F' e`, and nondecreasing in the state on a common
neighbourhood; and the cycle condition on the tight edges.  Let `x θ` be fixed points of the real
min-max operator at `θ`, and for every pair `(σ, τ)` of tight strategies let `P σ τ θ` be fixed
points of the operator of the pair, all tending to `x₀` along a filter `l ≤ 𝓝 θ₀`.  Then
eventually along `l` there is a tight strategy `s` with
`P σ s θ ≤ x θ = P s s θ ≤ P s τ θ` for all `σ` and `τ`: the pair `(s, s)` is a saddle point. -/
theorem eventually_exists_strategyPair_saddlePoint
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    {l : Filter ℝ} (hl : l ≤ 𝓝 θ₀) {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in l, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x l (𝓝 x₀))
    {P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ}
    (hP : ∀ σ τ, ∀ᶠ θ in l, ((parametricTransport G F θ).restrictEdges
      (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ)
    (hPlim : ∀ σ τ, Tendsto (P σ τ) l (𝓝 x₀)) :
    ∀ᶠ θ in l, ∃ s, P s s θ = x θ ∧ (∀ σ, P σ s θ ≤ x θ) ∧ ∀ τ, x θ ≤ P s τ θ := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  have hw := hgauge.1
  obtain ⟨ρ₁, hρ₁, hbound⟩ := exists_local_gauge_bound hstrict hμ hgauge
  set ρ := min ρ₁ ε with hρ_def
  have hρ : 0 < ρ := lt_min hρ₁ hε
  set q := (1 + max μ 0) / 2 with hq_def
  have hq : q < 1 := by
    have := max_lt hμ zero_lt_one
    rw [hq_def]
    linarith
  have hneS : ∀ v, Nonempty (IncomingAt (G := G.restrictEdges (tightEdges G F θ₀ x₀)) v) :=
    fun v => by
    have := hne v
    obtain ⟨edge, hedge⟩ := exists_mem_tightEdges hfix (vertex := v)
    exact ⟨⟨⟨edge.1, hedge⟩, edge.2⟩⟩
  have hball : ∀ {f : ℝ → V → ℝ}, Tendsto f l (𝓝 x₀) → ∀ᶠ θ in l, ∀ u, |f θ u - x₀ u| < ρ :=
    fun hf => (hf.eventually_mem (Metric.ball_mem_nhds x₀ hρ)).mono fun θ hθ u => by
      have := (dist_pi_lt_iff hρ).1 hθ u
      rwa [Real.dist_eq] at this
  have hθ : ∀ᶠ θ in l, |θ - θ₀| < ρ :=
    ((tendsto_id'.2 hl).eventually_mem (Metric.ball_mem_nhds θ₀ hρ)).mono fun θ hθ => by
      rwa [id, Metric.mem_ball, Real.dist_eq] at hθ
  have hA := eventually_realMinMax_eq_restrictEdges (θ := fun θ => θ) hfix hcont
    (tendsto_id'.2 hl) hlim
  filter_upwards [hθ, hmono.filter_mono hl, hx, hball hlim, hA, eventually_all.2 fun σ =>
    eventually_all.2 fun τ => (hP σ τ).and (hball (hPlim σ τ))]
    with θ hθθ hmonoθ hxθ hxN hAθ hPθ
  set Ψ : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) →
      (V → ℝ) → V → ℝ := fun σ τ y v =>
    F (strategyPairEdge G isMax σ τ v) (y (G.source (strategyPairEdge G isMax σ τ v)), θ)
    with hΨ_def
  have hΨ : ∀ σ τ y, ((parametricTransport G F θ).restrictEdges
      (strategyPairEdges G isMax σ τ)).realMinMax isMax y = Ψ σ τ y := fun σ τ y =>
    funext fun v => Transport.realMinMax_restrictEdges_strategyPairEdges _ _ _ _
  have hmonoΨ : ∀ σ τ (a b : V → ℝ), (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) →
      a ≤ b → Ψ σ τ a ≤ Ψ σ τ b := fun σ τ a b ha hb hab v => by
    refine hmonoθ _ strategyPairEdge_mem ?_ ?_ (hab _)
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (ha _).trans_le (min_le_right _ _)
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (hb _).trans_le (min_le_right _ _)
  have hcontrΨ : ∀ σ τ (a b : V → ℝ), (∀ u, |a u - x₀ u| < ρ) → (∀ u, |b u - x₀ u| < ρ) →
      ∀ C, 0 ≤ C → (∀ u, |a u - b u| ≤ C * w u) → ∀ v,
        |Ψ σ τ a v - Ψ σ τ b v| ≤ q * C * w v := fun σ τ a b ha hb C hC hab v => by
    have := hbound θ a b (hθθ.trans_le (min_le_left _ _))
      (fun u => (ha u).trans_le (min_le_left _ _)) (fun u => (hb u).trans_le (min_le_left _ _))
      C hC hab _ (strategyPairEdge_mem (isMax := isMax) (σ := σ) (τ := τ) (vertex := v))
    rwa [target_strategyPairEdge] at this
  have hxv : ∀ v, ((parametricTransport G F θ).restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax isMax (x θ) v =
      x θ v := fun v => by
    rw [← hAθ v]
    exact congrFun hxθ v
  have hatt : ∀ v, ∃ e : IncomingAt (G := G.restrictEdges (tightEdges G F θ₀ x₀)) v,
      F e.1.1 (x θ (G.source e.1.1), θ) = x θ v := fun v => by
    have := hneS v
    obtain ⟨e, he⟩ := ((parametricTransport G F θ).restrictEdges
      (tightEdges G F θ₀ x₀)).exists_edgeMap_eq_realMinMax
      (isMax := isMax) (vertex := v) (x θ)
    exact ⟨e, he.trans (hxv v)⟩
  choose s hs using hatt
  have hss : Ψ s s (x θ) = x θ := funext fun v => by
    simp only [hΨ_def, strategyPairEdge_self]
    exact hs v
  have hup : ∀ τ, x θ ≤ Ψ s τ (x θ) := fun τ v => by
    by_cases hv : isMax v
    · simp only [hΨ_def, strategyPairEdge_of_isMax hv]
      exact (hs v).ge
    · simp only [hΨ_def, strategyPairEdge_of_not_isMax hv]
      rw [← hxv v, realMinMax_of_not_isMax hv]
      exact ciInf_le (Finite.bddBelow_range _) (τ v)
  have hdown : ∀ σ, Ψ σ s (x θ) ≤ x θ := fun σ v => by
    by_cases hv : isMax v
    · simp only [hΨ_def, strategyPairEdge_of_isMax hv]
      rw [← hxv v, realMinMax_of_isMax hv]
      exact le_ciSup (f := fun e : IncomingAt (G := G.restrictEdges (tightEdges G F θ₀ x₀)) v =>
        F e.1.1 (x θ (G.source e.1.1), θ)) (Finite.bddAbove_range _) (σ v)
    · simp only [hΨ_def, strategyPairEdge_of_not_isMax hv]
      exact (hs v).le
  have hPfix : ∀ σ τ, Ψ σ τ (P σ τ θ) = P σ τ θ := fun σ τ => by
    rw [← hΨ]
    exact (hPθ σ τ).1
  refine ⟨s, le_antisymm ?_ ?_, fun σ => ?_, fun τ => ?_⟩
  · exact le_of_le_of_eq_box hw hq (hmonoΨ s s) (hcontrΨ s s) (hPθ s s).2 hxN
      (hPfix s s).ge hss
  · exact le_of_le_of_eq_box hw hq (hmonoΨ s s) (hcontrΨ s s) hxN (hPθ s s).2 hss.ge
      (hPfix s s)
  · exact le_of_le_of_eq_box' hw hq (hmonoΨ σ s) (hcontrΨ σ s) hxN (hPθ σ s).2 (hdown σ)
      (hPfix σ s)
  · exact le_of_le_of_eq_box hw hq (hmonoΨ s τ) (hcontrΨ s τ) hxN (hPθ s τ).2 (hup τ)
      (hPfix s τ)

/-- **The min-max formula for tight strategy pairs.**  Under the hypotheses of
`Maths.eventually_exists_strategyPair_saddlePoint`, eventually along `l`, at every vertex,
`x θ = ⨅ τ, ⨆ σ, P σ τ θ = ⨆ σ, ⨅ τ, P σ τ θ`, where `σ` and `τ` range over the tight
strategies. -/
theorem eventually_eq_ciInf_ciSup_strategyPair
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    {l : Filter ℝ} (hl : l ≤ 𝓝 θ₀)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in l, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x l (𝓝 x₀))
    {P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ}
    (hP : ∀ σ τ, ∀ᶠ θ in l, ((parametricTransport G F θ).restrictEdges
      (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ)
    (hPlim : ∀ σ τ, Tendsto (P σ τ) l (𝓝 x₀)) :
    ∀ᶠ θ in l, ∀ v, x θ v = ⨅ τ, ⨆ σ, P σ τ θ v ∧ x θ v = ⨆ σ, ⨅ τ, P σ τ θ v := by
  filter_upwards [eventually_exists_strategyPair_saddlePoint hfix hcont hstrict hcycle hε hmono
    hne hl hx hlim hP hPlim] with θ hθ v
  obtain ⟨s, -, hσ, hτ⟩ := hθ
  have : Nonempty (EdgeChoice G (tightEdges G F θ₀ x₀)) := ⟨s⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact le_ciInf fun τ => (hτ τ v).trans
      (le_ciSup (f := fun σ => P σ τ θ v) (Finite.bddAbove_range _) s)
  · exact (ciInf_le (Finite.bddBelow_range _) s).trans (ciSup_le fun σ => hσ σ v)
  · exact (le_ciInf fun τ => hτ τ v).trans
      (le_ciSup (f := fun σ => ⨅ τ, P σ τ θ v) (Finite.bddAbove_range _) s)
  · exact ciSup_le fun σ => (ciInf_le (Finite.bddBelow_range _) s).trans (hσ σ v)

/-- **Right germs from tight strategy pairs.**  Under the hypotheses of
`Maths.eventually_exists_strategyPair_saddlePoint` on the right of `θ₀`, let `c σ τ v` be the
right `k`-germ of `P σ τ θ v`.  Then the right `k`-germ of `x θ v` is the lexicographic minimum
over `τ` of the lexicographic maximum over `σ` of `c σ τ v`: it is `c σ₀ τ₀ v` for every
lexicographic min-max position `(σ₀, τ₀)`, which exists by `Maths.exists_lexMinMax`. -/
theorem hasRightGerm_of_strategyPair
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀))
    {P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ}
    (hP : ∀ σ τ, ∀ᶠ θ in 𝓝[>] θ₀, ((parametricTransport G F θ).restrictEdges
      (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ)
    (hPlim : ∀ σ τ, Tendsto (P σ τ) (𝓝[>] θ₀) (𝓝 x₀))
    {k : ℕ} {c : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) →
      V → Fin (k + 1) → ℝ}
    (hc : ∀ σ τ v, HasRightGerm (fun θ => P σ τ θ v) θ₀ (c σ τ v)) {v : V}
    {σ₀ τ₀ : EdgeChoice G (tightEdges G F θ₀ x₀)}
    (hmax : ∀ σ, toLex (c σ τ₀ v) ≤ toLex (c σ₀ τ₀ v))
    (hmin : ∀ τ, ∃ σ, toLex (c σ₀ τ₀ v) ≤ toLex (c σ τ v)) :
    HasRightGerm (fun θ => x θ v) θ₀ (c σ₀ τ₀ v) :=
  hasRightGerm_of_eventually_eq_ciInf_ciSup (fun σ τ => hc σ τ v)
    ((eventually_eq_ciInf_ciSup_strategyPair hfix hcont hstrict hcycle hε hmono hne
      nhdsWithin_le_nhds hx hlim hP hPlim).mono fun _ h => (h v).1) hmax hmin

/-- **Left germs from tight strategy pairs.**  Under the hypotheses of
`Maths.eventually_exists_strategyPair_saddlePoint` on the left of `θ₀`, let `c σ τ v` be the left
`k`-germ of `P σ τ θ v`.  Then the left `k`-germ of `x θ v` is `c σ₀ τ₀ v` for every
lexicographic min-max position `(σ₀, τ₀)` of the alternating jets. -/
theorem hasLeftGerm_of_strategyPair
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex))
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀))
    {P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ}
    (hP : ∀ σ τ, ∀ᶠ θ in 𝓝[<] θ₀, ((parametricTransport G F θ).restrictEdges
      (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ)
    (hPlim : ∀ σ τ, Tendsto (P σ τ) (𝓝[<] θ₀) (𝓝 x₀))
    {k : ℕ} {c : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) →
      V → Fin (k + 1) → ℝ}
    (hc : ∀ σ τ v, HasLeftGerm (fun θ => P σ τ θ v) θ₀ (c σ τ v)) {v : V}
    {σ₀ τ₀ : EdgeChoice G (tightEdges G F θ₀ x₀)}
    (hmax : ∀ σ, toLex (alternatingJet (c σ τ₀ v)) ≤ toLex (alternatingJet (c σ₀ τ₀ v)))
    (hmin : ∀ τ, ∃ σ, toLex (alternatingJet (c σ₀ τ₀ v)) ≤ toLex (alternatingJet (c σ τ v))) :
    HasLeftGerm (fun θ => x θ v) θ₀ (c σ₀ τ₀ v) :=
  hasLeftGerm_of_eventually_eq_ciInf_ciSup (fun σ τ => hc σ τ v)
    ((eventually_eq_ciInf_ciSup_strategyPair hfix hcont hstrict hcycle hε hmono hne
      nhdsWithin_le_nhds hx hlim hP hPlim).mono fun _ h => (h v).1) hmax hmin

/-- **The local branch of a tight strategy pair.**  Let every edge map be continuous at
`(x₀ (source e), θ₀)`, every edge map tight at `x₀` be `C^k` there for some `k ≠ 0`, and the
tight edges satisfy the cycle condition.  Then for every pair of tight strategies, `x₀` is a fixed
point at `θ₀` of the operator of the pair, which has a family of fixed points tending to `x₀`, the
only fixed points in a neighbourhood of `x₀` for `θ` near `θ₀`, with right and left `k`-germs at
every vertex.  That `x₀` is a fixed point of the min-max operator itself is not used. -/
theorem exists_strategyPair_branch
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀)) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀, ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1)
    (σ τ : EdgeChoice G (tightEdges G F θ₀ x₀)) :
    ∃ U ∈ 𝓝 x₀, ∃ p : ℝ → V → ℝ,
      (∀ᶠ θ in 𝓝 θ₀, ((parametricTransport G F θ).restrictEdges
        (strategyPairEdges G isMax σ τ)).realMinMax isMax (p θ) = p θ ∧ p θ ∈ U ∧
        ∀ y ∈ U, ((parametricTransport G F θ).restrictEdges
          (strategyPairEdges G isMax σ τ)).realMinMax isMax y = y → y = p θ) ∧
      Tendsto p (𝓝 θ₀) (𝓝 x₀) ∧
      ∀ v, (∃ c : Fin (k + 1) → ℝ, HasRightGerm (fun θ => p θ v) θ₀ c) ∧
        ∃ c : Fin (k + 1) → ℝ, HasLeftGerm (fun θ => p θ v) θ₀ c := by
  set Pe := strategyPairEdges G isMax σ τ
  have hpar : ∀ θ, parametricTransport (G.restrictEdges Pe) (fun e => F e.1) θ =
      (parametricTransport G F θ).restrictEdges Pe := fun _ => rfl
  have hfix' : (parametricTransport (G.restrictEdges Pe) (fun e => F e.1) θ₀).realMinMax
      isMax x₀ = x₀ := by
    rw [hpar]
    funext v
    rw [Transport.realMinMax_restrictEdges_strategyPairEdges]
    have h := strategyPairEdge_mem (G := G) (isMax := isMax) (σ := σ) (τ := τ) (vertex := v)
    rw [mem_tightEdges, target_strategyPairEdge] at h
    exact h
  have hT : ∀ e : Pe, e.1 ∈ tightEdges G F θ₀ x₀ := fun e => strategyPairEdges_subset e.2
  obtain ⟨U, hU, p, hp, hlim, ⟨a, -, -, ha⟩, ⟨b, -, -, hb⟩⟩ :=
    exists_realMinMax_branch_higherOrder (G := G.restrictEdges Pe) (F := fun e => F e.1)
      (isMax := isMax) hk hfix' (fun e => hcont e.1) (fun e _ => hreg e.1 (hT e))
      (fun v cycle hlen => by
        have h := hcycle v (cycle.map (strategyPairHom isMax σ τ _))
          ((EdgeGraph.Walk.length_map _ cycle).symm ▸ hlen)
        exact lt_of_eq_of_lt (walkProd_walk_map (strategyPairHom isMax σ τ _)
          (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle).symm h)
  exact ⟨U, hU, p, hp, hlim, fun v => ⟨⟨_, ha v⟩, ⟨_, hb v⟩⟩⟩

/-- **Right germs of every order from tight strategy pairs.**  Let `x₀` be a fixed point at `θ₀`
of the real min-max operator, on a graph where every vertex has an incoming edge, with every edge
map continuous at `(x₀ (source e), θ₀)`, every tight edge map `C^k` there for some `k ≠ 0` and
nondecreasing in the state on a common neighbourhood, and the cycle condition on the tight edges.
For every pair `(σ, τ)` of tight strategies let `P σ τ` be the local branch of the operator of
the pair (`Maths.exists_strategyPair_branch`) and `c σ τ v` its right `k`-germ at `v`.  Then
every family `x θ` of fixed points at `θ > θ₀` tending to `x₀` has at every vertex the right
`k`-germ `c σ₀ τ₀ v`, for every lexicographic min-max position `(σ₀, τ₀)`: the lexicographic
minimum over `τ` of the lexicographic maximum over `σ` of the jets of the tight strategy pairs. -/
theorem exists_hasRightGerm_eq_lexMinMax
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀)) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀, ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀)) :
    ∃ (P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ)
      (c : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → V →
        Fin (k + 1) → ℝ),
      (∀ σ τ, (∀ᶠ θ in 𝓝 θ₀, ((parametricTransport G F θ).restrictEdges
          (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ) ∧
        Tendsto (P σ τ) (𝓝 θ₀) (𝓝 x₀) ∧ ∀ v, HasRightGerm (fun θ => P σ τ θ v) θ₀ (c σ τ v)) ∧
      ∀ v σ₀ τ₀, (∀ σ, toLex ((c σ τ₀ v)) ≤ toLex ((c σ₀ τ₀ v))) →
        (∀ τ, ∃ σ, toLex ((c σ₀ τ₀ v)) ≤ toLex ((c σ τ v))) →
        HasRightGerm (fun θ => x θ v) θ₀ (c σ₀ τ₀ v) := by
  choose U hU P hP hPlim hgerm using fun σ τ =>
    exists_strategyPair_branch (isMax := isMax) hcont hk hreg hcycle σ τ
  choose c hc using fun σ τ v => (hgerm σ τ v).1
  refine ⟨P, c, fun σ τ => ⟨(hP σ τ).mono fun _ h => h.1, hPlim σ τ, hc σ τ⟩,
    fun v σ₀ τ₀ hmax hmin => ?_⟩
  exact hasRightGerm_of_strategyPair hfix hcont
    (F' := fun e => fderiv ℝ (F e) (x₀ (G.source e), θ₀))
    (fun e he => (hreg e he).hasStrictFDerivAt_fderiv (by exact_mod_cast hk)) hcycle hε hmono
    hne hx hlim (fun σ τ => ((hP σ τ).mono fun _ h => h.1).filter_mono nhdsWithin_le_nhds)
    (fun σ τ => (hPlim σ τ).mono_left nhdsWithin_le_nhds) (fun σ τ v => hc σ τ v) hmax hmin

/-- **Left germs of every order from tight strategy pairs.**  Under the hypotheses of
`Maths.exists_hasRightGerm_eq_lexMinMax`, every family `x θ` of fixed points at `θ < θ₀` tending
to `x₀` has at every vertex the left `k`-germ `c σ₀ τ₀ v`, where `c σ τ v` is the left germ of the
local branch of the pair `(σ, τ)` and `(σ₀, τ₀)` is a lexicographic min-max position of the
alternating jets. -/
theorem exists_hasLeftGerm_eq_lexMinMax
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀)) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀, ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1)
    {ε : ℝ} (hε : 0 < ε) (hmono : ∀ᶠ θ in 𝓝 θ₀, ∀ edge ∈ tightEdges G F θ₀ x₀,
      MonotoneOn (fun a => F edge (a, θ)) (Metric.ball (x₀ (G.source edge)) ε))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀)) :
    ∃ (P : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → ℝ → V → ℝ)
      (c : EdgeChoice G (tightEdges G F θ₀ x₀) → EdgeChoice G (tightEdges G F θ₀ x₀) → V →
        Fin (k + 1) → ℝ),
      (∀ σ τ, (∀ᶠ θ in 𝓝 θ₀, ((parametricTransport G F θ).restrictEdges
          (strategyPairEdges G isMax σ τ)).realMinMax isMax (P σ τ θ) = P σ τ θ) ∧
        Tendsto (P σ τ) (𝓝 θ₀) (𝓝 x₀) ∧ ∀ v, HasLeftGerm (fun θ => P σ τ θ v) θ₀ (c σ τ v)) ∧
      ∀ v σ₀ τ₀, (∀ σ, toLex (alternatingJet (c σ τ₀ v)) ≤ toLex (alternatingJet (c σ₀ τ₀ v))) →
        (∀ τ, ∃ σ, toLex (alternatingJet (c σ₀ τ₀ v)) ≤ toLex (alternatingJet (c σ τ v))) →
        HasLeftGerm (fun θ => x θ v) θ₀ (c σ₀ τ₀ v) := by
  choose U hU P hP hPlim hgerm using fun σ τ =>
    exists_strategyPair_branch (isMax := isMax) hcont hk hreg hcycle σ τ
  choose c hc using fun σ τ v => (hgerm σ τ v).2
  refine ⟨P, c, fun σ τ => ⟨(hP σ τ).mono fun _ h => h.1, hPlim σ τ, hc σ τ⟩,
    fun v σ₀ τ₀ hmax hmin => ?_⟩
  exact hasLeftGerm_of_strategyPair hfix hcont
    (F' := fun e => fderiv ℝ (F e) (x₀ (G.source e), θ₀))
    (fun e he => (hreg e he).hasStrictFDerivAt_fderiv (by exact_mod_cast hk)) hcycle hε hmono
    hne hx hlim (fun σ τ => ((hP σ τ).mono fun _ h => h.1).filter_mono nhdsWithin_le_nhds)
    (fun σ τ => (hPlim σ τ).mono_left nhdsWithin_le_nhds) (fun σ τ v => hc σ τ v) hmax hmin

end TightPairs

/-! ### Discounted games as first-order systems -/

section Discounted

variable {isMax : V → Prop} {discount reward : E → ℝ}

variable (discount reward) in
/-- The edge maps `(y, θ) ↦ λ e * y + (1 - λ e) + s e * θ` of the network of a deterministic
discounted game with discounts `λ` and rewards `s`: a move from `v` to `u` with discount `λ e`
and reward `s e` is an edge `e : u → v`. -/
def discountedGameMap (edge : E) (p : ℝ × ℝ) : ℝ :=
  discount edge * p.1 + (1 - discount edge) + reward edge * p.2

variable (discount reward) in
/-- The derivative `(z, t) ↦ λ e * z + s e * t` of the edge map `Maths.discountedGameMap`. -/
def discountedGameDeriv (edge : E) : ℝ × ℝ →L[ℝ] ℝ :=
  discount edge • ContinuousLinearMap.fst ℝ ℝ ℝ + reward edge • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The edge maps of a discounted game are strictly differentiable, with the derivative
`Maths.discountedGameDeriv`. -/
theorem hasStrictFDerivAt_discountedGameMap (edge : E) (p : ℝ × ℝ) :
    HasStrictFDerivAt (discountedGameMap discount reward edge)
      (discountedGameDeriv discount reward edge) p := by
  have : discountedGameMap discount reward edge =
      fun q => discountedGameDeriv discount reward edge q + (1 - discount edge) := by
    funext q
    simp only [discountedGameMap, discountedGameDeriv, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  rw [this]
  exact (discountedGameDeriv discount reward edge).hasStrictFDerivAt.add_const _

/-- At `θ = 0` every edge map of a discounted game sends `1` to `1`. -/
theorem discountedGameMap_one_zero (edge : E) :
    discountedGameMap discount reward edge (1, 0) = 1 := by
  simp [discountedGameMap]

/-- **The all-ones family is a fixed point at `0`.**  When every vertex has an incoming edge, the
real min-max operator of a discounted game at `θ = 0` fixes the all-ones family. -/
theorem realMinMax_discountedGameMap_one [Finite E]
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) :
    (parametricTransport G (discountedGameMap discount reward) 0).realMinMax isMax 1 = 1 := by
  funext v
  have := hne v
  have h : ∀ edge : IncomingAt (G := G) v,
      (parametricTransport G (discountedGameMap discount reward) 0).edgeMap edge.1 1 = 1 :=
    fun edge => discountedGameMap_one_zero edge.1
  by_cases hv : isMax v
  · rw [realMinMax_of_isMax hv]
    simp only [Pi.one_apply, h, ciSup_const]
  · rw [realMinMax_of_not_isMax hv]
    simp only [Pi.one_apply, h, ciInf_const]

/-- **Every edge is tight.**  At `θ = 0` every edge of a discounted game is tight at the
all-ones family. -/
theorem tightEdges_discountedGameMap :
    tightEdges G (discountedGameMap discount reward) 0 1 = univ :=
  eq_univ_of_forall fun edge => by
    rw [mem_tightEdges]
    exact discountedGameMap_one_zero edge

/-- Discounts below `1` on finitely many edges lie below a common rate `μ ∈ (0, 1)`. -/
private theorem exists_discount_le [Finite E]
    (hdisc1 : ∀ edge, discount edge < 1) : ∃ μ, 0 < μ ∧ μ < 1 ∧ ∀ edge, discount edge ≤ μ := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨1 / 2, by norm_num, by norm_num, fun edge => isEmptyElim edge⟩
  · obtain ⟨e₀, he₀⟩ := Finite.exists_max discount
    exact ⟨max (discount e₀) (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt (hdisc1 e₀) (by norm_num), fun edge => (he₀ edge).trans (le_max_left _ _)⟩

/-- **Uniqueness of real fixed points.**  With discounts in `[0, 1)`, for every `θ` the real
min-max operator of a discounted game has exactly one fixed point: its edge maps contract the sup
distance. -/
theorem existsUnique_realMinMax_discountedGameMap [Fintype V] [Finite E]
    (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) (θ : ℝ) :
    ∃! y : V → ℝ,
      (parametricTransport G (discountedGameMap discount reward) θ).realMinMax isMax y = y := by
  obtain ⟨μ, -, hμ1, hμ⟩ := exists_discount_le hdisc1
  refine existsUnique_realMinMax_eq (L := discount) (fun edge a b => ?_) hdisc0 hμ1 (w := 1)
    ⟨fun _ => one_pos, fun edge => by simpa using hμ edge⟩ isMax
  change |discountedGameMap discount reward edge (a, θ) -
    discountedGameMap discount reward edge (b, θ)| ≤ _
  simp only [discountedGameMap]
  rw [show discount edge * a + (1 - discount edge) + reward edge * θ -
      (discount edge * b + (1 - discount edge) + reward edge * θ) = discount edge * (a - b) by
    ring, abs_mul, abs_of_nonneg (hdisc0 edge)]

/-- The cycle condition holds on the tight edges of a discounted game: every nonempty closed walk
has product of discounts below one. -/
theorem walkProd_discountedGameDeriv_lt_one [Fintype V] [Finite E]
    (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) (vertex : V)
    (cycle : (G.restrictEdges (tightEdges G (discountedGameMap discount reward) 0 1)).Walk
      vertex vertex) (hlen : 0 < cycle.length) :
    walkProd (fun edge => |discountedGameDeriv discount reward edge.1 (1, 0)|) cycle < 1 := by
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_discount_le hdisc1
  refine (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one _
    (fun _ => abs_nonneg _)).1 ⟨μ, 1, hμ0, hμ1, fun _ => one_pos, fun edge => ?_⟩ vertex cycle hlen
  simp only [discountedGameDeriv, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
    add_zero, Pi.one_apply]
  rw [abs_of_nonneg (hdisc0 _)]
  exact hμ _

/-- The first-order system of a discounted game, on its tight edges, is the min-max affine
system of the game with shifts the rewards and slopes the discounts. -/
theorem realMinMax_firstOrder_discountedGameDeriv [Finite E] (isMax' : V → Prop) (z : V → ℝ) :
    ((firstOrderTransport G (discountedGameDeriv discount reward)).restrictEdges
      (tightEdges G (discountedGameMap discount reward) 0 1)).realMinMax isMax' z =
      (affineTransport G reward discount).realMinMax isMax' z := by
  rw [Transport.realMinMax_restrictEdges_of_forall_mem _
    (fun edge => by rw [tightEdges_discountedGameMap]; trivial)]
  congr 1
  change Transport.mk _ = Transport.mk _
  congr 1
  funext edge a
  simp only [discountedGameDeriv, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
  ring

/-- **First-order germs of min-max networks are values of discounted games.**  Let
a deterministic discounted game have discounts `λ e ∈ [0, 1)` and real rewards `s e`, a move from
`v` to `u` being an edge `u → v`, every vertex having a move, and let the network have the edge
maps `T e (y, θ) = λ e * y + (1 - λ e) + s e * θ` (`Maths.discountedGameMap`).  At `θ = 0` the
all-ones family is a fixed point at which every edge is tight with slope `λ e` and first-order
shift `s e`; for every `θ` the real min-max operator has exactly one fixed point `x θ`
(`Maths.existsUnique_realMinMax_discountedGameMap`).  Then `x 0 = 1`, and `x θ v` has right germ
`(1, δ v)`, where `δ` is the unique solution of `δ v = opt_e (s e + λ e * δ (source e))` with the
join at maximizing and the meet at minimizing vertices: the values of the discounted game.  The
left germ is `(1, δ' v)`, with `δ'` the values of the game with the players exchanged. -/
theorem hasRightGerm_discountedGameMap [Fintype V] [Finite E]
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {x : ℝ → V → ℝ}
    (hx : ∀ θ, (parametricTransport G (discountedGameMap discount reward) θ).realMinMax isMax
      (x θ) = x θ) {δ δ' : V → ℝ}
    (hδ : (affineTransport G reward discount).realMinMax isMax δ = δ)
    (hδ' : (affineTransport G reward discount).realMinMax (fun vertex => ¬isMax vertex) δ' = δ') :
    x 0 = 1 ∧ ∀ v, HasRightGerm (fun θ => x θ v) 0 ![1, δ v] ∧
      HasLeftGerm (fun θ => x θ v) 0 ![1, δ' v] := by
  have huniq := existsUnique_realMinMax_discountedGameMap (G := G) (reward := reward)
    (isMax := isMax) hdisc0 hdisc1
  have hx0 : x 0 = 1 :=
    (huniq 0).unique (hx 0) (realMinMax_discountedGameMap_one hne)
  obtain ⟨δr, δl, hδr, hδl, U, -, y, hy, hylim, hgerm⟩ :=
    exists_realMinMax_branch_of_walkProd_lt_one (G := G) (isMax := isMax)
      (F := discountedGameMap discount reward) (θ₀ := 0) (x₀ := 1)
      (F' := discountedGameDeriv discount reward)
      (realMinMax_discountedGameMap_one hne)
      (fun edge => (hasStrictFDerivAt_discountedGameMap edge _).continuousAt)
      (fun edge _ => hasStrictFDerivAt_discountedGameMap edge _)
      (walkProd_discountedGameDeriv_lt_one hdisc0 hdisc1)
  have hxy : ∀ᶠ θ in 𝓝 0, y θ = x θ := hy.mono fun θ h => (huniq θ).unique h.1 (hx θ)
  have hδδ : δ = δr := (hδr δ).1 (by rw [realMinMax_firstOrder_discountedGameDeriv]; exact hδ)
  have hδδ' : δ' = δl := (hδl δ').1 (by rw [realMinMax_firstOrder_discountedGameDeriv]; exact hδ')
  subst hδδ hδδ'
  refine ⟨hx0, fun v => ⟨?_, ?_⟩⟩
  · exact (hgerm v).1.congr ((hxy.filter_mono nhdsWithin_le_nhds).mono fun θ h => by rw [h])
  · exact (hgerm v).2.congr' ((hxy.filter_mono nhdsWithin_le_nhds).mono fun θ h => by
      simp only [h, Pi.one_apply]) EventuallyEq.rfl

/-- **Validity.**  With discounts below `1`, for `θ` near `0` every edge map of a discounted game
is a nonnegative Möbius map, that of the matrix `!![λ e, 1 - λ e + s e * θ; 0, 1]`. -/
theorem eventually_isNonnegMobius_discountedGameMap [Finite E]
    (hdisc0 : ∀ edge, 0 ≤ discount edge) (hdisc1 : ∀ edge, discount edge < 1) :
    ∀ᶠ θ in 𝓝 0, ∀ edge,
      ConcaveCrossing.IsNonnegMobius !![discount edge, 1 - discount edge + reward edge * θ; 0, 1] ∧
      ∀ y, ConcaveCrossing.mobius !![discount edge, 1 - discount edge + reward edge * θ; 0, 1] y =
        discountedGameMap discount reward edge (y, θ) := by
  refine eventually_all.2 fun edge => ?_
  have hlim : Tendsto (fun θ : ℝ => 1 - discount edge + reward edge * θ) (𝓝 0)
      (𝓝 (1 - discount edge + reward edge * 0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
  filter_upwards [hlim.eventually_const_lt (show (0 : ℝ) < 1 - discount edge + reward edge * 0 by
    simpa using hdisc1 edge)] with θ hθ
  refine ⟨⟨by simpa using hdisc0 edge, by simpa using hθ.le, by simp, by simp, ?_⟩, fun y => ?_⟩
  · simpa [Matrix.det_fin_two_of] using hdisc0 edge
  · simp only [ConcaveCrossing.mobius, discountedGameMap, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      zero_mul, zero_add, div_one]
    ring

/-- At `θ = 0` the maps of a discounted game send nonnegative values along any walk to
nonnegative values. -/
theorem walkMap_discountedGameMap_nonneg (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {start finish : V} (walk : G.Walk start finish)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (parametricTransport G (discountedGameMap discount reward) 0).walkMap walk y := by
  induction walk with
  | nil => exact hy
  | concat edge walk ih =>
      rw [walkMap_concat]
      change 0 ≤ discount edge * _ + (1 - discount edge) + reward edge * 0
      have := hdisc1 edge
      have := mul_nonneg (hdisc0 edge) ih
      linarith

/-- **The strict cycle condition.**  At `θ = 0` the map of every nonempty walk of a discounted
game is positive at every nonnegative value; in particular every holonomy `h` of a nonempty closed
walk has `h 0 > 0`. -/
theorem walkMap_discountedGameMap_pos (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {start finish : V} (walk : G.Walk start finish)
    (hlen : 0 < walk.length) {y : ℝ} (hy : 0 ≤ y) :
    0 < (parametricTransport G (discountedGameMap discount reward) 0).walkMap walk y := by
  cases walk with
  | nil => exact absurd hlen (lt_irrefl 0)
  | concat edge walk =>
      rw [walkMap_concat]
      change 0 < discount edge * _ + (1 - discount edge) + reward edge * 0
      have := hdisc1 edge
      have := mul_nonneg (hdisc0 edge)
        (walkMap_discountedGameMap_nonneg (reward := reward) hdisc0 hdisc1 walk hy)
      linarith

/-- With discounts in `[0, 1)` and nonnegative constant terms `1 - λ e + s e * θ`, the real
fixed point of a discounted game is nonnegative: at a vertex where it is smallest and negative,
the attaining edge would give a larger value. -/
theorem nonneg_of_realMinMax_discountedGameMap [Finite V] [Finite E]
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {θ : ℝ}
    (hc : ∀ edge, 0 ≤ 1 - discount edge + reward edge * θ) {y : V → ℝ}
    (hy : (parametricTransport G (discountedGameMap discount reward) θ).realMinMax isMax y = y)
    (v : V) : 0 ≤ y v := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min y
  refine le_trans (le_of_not_gt fun hneg => ?_) (hv₀ v)
  have := hne v₀
  obtain ⟨edge, hedge⟩ := (parametricTransport G (discountedGameMap discount reward)
    θ).exists_edgeMap_eq_realMinMax (isMax := isMax) (vertex := v₀) y
  rw [congrFun hy v₀] at hedge
  change discount edge.1 * y (G.source edge.1) + (1 - discount edge.1) +
    reward edge.1 * θ = y v₀ at hedge
  have h1 := mul_le_mul_of_nonneg_left (hv₀ (G.source edge.1)) (hdisc0 edge.1)
  have h2 := hc edge.1
  have h3 := hdisc1 edge.1
  nlinarith

variable (discount reward) in
/-- The edge maps of a discounted game on `[0, ∞]`: `a ↦ λ e * a + (1 - λ e + s e * θ)`, with
the constant term cut off at `0`. -/
def discountedGameTransport (θ : ℝ) : Transport G fun _ => ENNReal where
  edgeMap edge a :=
    ENNReal.ofReal (discount edge) * a + ENNReal.ofReal (1 - discount edge + reward edge * θ)

/-- The edge maps of a discounted game on `[0, ∞]` are monotone. -/
theorem isMonotone_discountedGameTransport (θ : ℝ) :
    (discountedGameTransport (G := G) discount reward θ).IsMonotone :=
  fun _ _ _ h => by
    change _ * _ + _ ≤ _ * _ + _
    gcongr

/-- **The least fixed point on `[0, ∞]`.**  With discounts in `[0, 1)` and every vertex having a
move, for `θ` near `0` the least fixed point of the min-max Bellman operator of the discounted
game on `[0, ∞]`, with lower data `⊥` and upper data `⊤`, is the real fixed point `x θ`.  No
uniqueness of fixed points on `[0, ∞]` is used: the cast of `x θ` is a finite fixed point, so the
least fixed point is finite, and its real values form a real fixed point, which is unique. -/
theorem eventually_lfp_discountedGameTransport [Fintype V] [Finite E]
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {x : ℝ → V → ℝ}
    (hx : ∀ θ, (parametricTransport G (discountedGameMap discount reward) θ).realMinMax isMax
      (x θ) = x θ) :
    ∀ᶠ θ in 𝓝 0, OrderHom.lfp (minMaxBellmanOrderHom
      (isMonotone_discountedGameTransport (G := G) (discount := discount) (reward := reward) θ)
        isMax ⊥ ⊤) = fun v => ENNReal.ofReal (x θ v) := by
  have hc : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ edge, 0 ≤ 1 - discount edge + reward edge * θ := by
    refine eventually_all.2 fun edge => ?_
    have hlim : Tendsto (fun θ : ℝ => 1 - discount edge + reward edge * θ) (𝓝 0)
        (𝓝 (1 - discount edge + reward edge * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    exact (hlim.eventually_const_lt (show (0 : ℝ) < 1 - discount edge + reward edge * 0 by
      simpa using hdisc1 edge)).mono fun _ h => h.le
  filter_upwards [hc] with θ hθ
  set T := discountedGameTransport (G := G) discount reward θ
  set R := parametricTransport G (discountedGameMap discount reward) θ
  have hagree : ∀ edge (a : ℝ), 0 ≤ a →
      T.edgeMap edge (ENNReal.ofReal a) = ENNReal.ofReal (R.edgeMap edge a) := fun edge a ha => by
    change ENNReal.ofReal (discount edge) * ENNReal.ofReal a +
      ENNReal.ofReal (1 - discount edge + reward edge * θ) =
      ENNReal.ofReal (discount edge * a + (1 - discount edge) + reward edge * θ)
    rw [← ENNReal.ofReal_mul (hdisc0 edge), ← ENNReal.ofReal_add
      (mul_nonneg (hdisc0 edge) ha) (hθ edge)]
    ring_nf
  have hRnn : ∀ edge (a : ℝ), 0 ≤ a → 0 ≤ R.edgeMap edge a := fun edge a ha => by
    change 0 ≤ discount edge * a + (1 - discount edge) + reward edge * θ
    have := mul_nonneg (hdisc0 edge) ha
    linarith [hθ edge]
  have hbridge : ∀ y : V → ℝ, (∀ u, 0 ≤ y u) →
      T.minMaxBellman isMax ⊥ ⊤ (fun v => ENNReal.ofReal (y v)) =
        fun v => ENNReal.ofReal (R.realMinMax isMax y v) := fun y hy =>
    minMaxBellman_ofReal (fun edge => hagree edge _ (hy _)) fun v _ => hne v
  have hx0 : ∀ u, 0 ≤ x θ u :=
    nonneg_of_realMinMax_discountedGameMap hne hdisc0 hdisc1 hθ (hx θ)
  set B := minMaxBellmanOrderHom (isMonotone_discountedGameTransport (G := G)
    (discount := discount) (reward := reward) θ) isMax ⊥ ⊤
  have hfixx : B (fun v => ENNReal.ofReal (x θ v)) = fun v => ENNReal.ofReal (x θ v) := by
    change T.minMaxBellman isMax ⊥ ⊤ _ = _
    rw [hbridge _ hx0, hx θ]
  have hle : OrderHom.lfp B ≤ fun v => ENNReal.ofReal (x θ v) := OrderHom.lfp_le _ hfixx.le
  have hfin : ∀ v, OrderHom.lfp B v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle v)
  set y : V → ℝ := fun v => (OrderHom.lfp B v).toReal
  have hy : OrderHom.lfp B = fun v => ENNReal.ofReal (y v) :=
    funext fun v => (ENNReal.ofReal_toReal (hfin v)).symm
  have hyfix : R.realMinMax isMax y = y := by
    have h := OrderHom.map_lfp B
    rw [hy] at h
    change T.minMaxBellman isMax ⊥ ⊤ _ = _ at h
    rw [hbridge _ fun u => ENNReal.toReal_nonneg] at h
    funext v
    exact (ENNReal.ofReal_eq_ofReal_iff (Transport.realMinMax_nonneg
      (fun edge => hRnn edge _ ENNReal.toReal_nonneg) v) ENNReal.toReal_nonneg).1
      (congrFun h v)
  rw [hy, (existsUnique_realMinMax_discountedGameMap (G := G) (reward := reward) (isMax := isMax)
    hdisc0 hdisc1 θ).unique hyfix (hx θ)]

/-- **Discounted games and the least fixed point.**  Under the hypotheses of
`Maths.hasRightGerm_discountedGameMap`, the real values of the least fixed point on `[0, ∞]` of
the discounted game have right germ `(1, δ v)` at `0`, the values of the game, and left germ
`(1, δ' v)`, the values with the players exchanged. -/
theorem hasRightGerm_lfp_discountedGameTransport [Fintype V] [Finite E]
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (hdisc0 : ∀ edge, 0 ≤ discount edge)
    (hdisc1 : ∀ edge, discount edge < 1) {δ δ' : V → ℝ}
    (hδ : (affineTransport G reward discount).realMinMax isMax δ = δ)
    (hδ' : (affineTransport G reward discount).realMinMax (fun vertex => ¬isMax vertex) δ' = δ')
    (v : V) :
    HasRightGerm (fun θ => (OrderHom.lfp (minMaxBellmanOrderHom
      (isMonotone_discountedGameTransport (G := G) (discount := discount) (reward := reward) θ)
        isMax ⊥ ⊤) v).toReal) 0 ![1, δ v] ∧
    HasLeftGerm (fun θ => (OrderHom.lfp (minMaxBellmanOrderHom
      (isMonotone_discountedGameTransport (G := G) (discount := discount) (reward := reward) θ)
        isMax ⊥ ⊤) v).toReal) 0 ![1, δ' v] := by
  choose x hx using fun θ => (existsUnique_realMinMax_discountedGameMap (G := G)
    (reward := reward) (isMax := isMax) hdisc0 hdisc1 θ).exists
  obtain ⟨-, hgerm⟩ := hasRightGerm_discountedGameMap hne hdisc0 hdisc1 hx hδ hδ'
  have hlfp := eventually_lfp_discountedGameTransport hne hdisc0 hdisc1 (isMax := isMax) hx
  have hc : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ edge, 0 ≤ 1 - discount edge + reward edge * θ := by
    refine eventually_all.2 fun edge => ?_
    have hlim : Tendsto (fun θ : ℝ => 1 - discount edge + reward edge * θ) (𝓝 0)
        (𝓝 (1 - discount edge + reward edge * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    exact (hlim.eventually_const_lt (show (0 : ℝ) < 1 - discount edge + reward edge * 0 by
      simpa using hdisc1 edge)).mono fun _ h => h.le
  have heq : ∀ᶠ θ in 𝓝 (0 : ℝ), x θ v = (OrderHom.lfp (minMaxBellmanOrderHom
      (isMonotone_discountedGameTransport (G := G) (discount := discount) (reward := reward) θ)
        isMax ⊥ ⊤) v).toReal := by
    filter_upwards [hlfp, hc] with θ h hθ
    rw [h, ENNReal.toReal_ofReal (nonneg_of_realMinMax_discountedGameMap hne hdisc0 hdisc1 hθ
      (hx θ) v)]
  exact ⟨(hgerm v).1.congr (heq.filter_mono nhdsWithin_le_nhds),
    (hgerm v).2.congr' ((heq.filter_mono nhdsWithin_le_nhds).mono fun θ h => by simp only [h])
      EventuallyEq.rfl⟩

end Discounted

end Maths
