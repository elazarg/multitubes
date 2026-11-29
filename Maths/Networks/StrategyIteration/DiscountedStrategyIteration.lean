/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.MaxStrategyIteration
public import Maths.Networks.MeanPayoffEncoding

/-!
# Strategy iteration for deterministic discounted problems

A deterministic discounted problem on a directed multigraph gives every move `v → t` a reward
`r > 0`, and fixes a discount `γ < 1`.  The discounted value of a positional strategy `π` is the
value of its play, `∑ⱼ γ^j r_j` along the moves `e₀, e₁, …` of the play
(`Maths.EdgeGraph.PositionalStrategy.playValue` with constant slope `γ`); it solves
`V(v) = r(e_v) + γ V(next v)`.

Reverse every move into an edge from its target to its source with the affine map `y ↦ γ y + r`
of `[0, ∞]`, the transport `Maths.Transport.reverseAffine` with constant slope `γ`, and take
lower data `0`.  The strategy operator of a positional strategy, read as the strategy of the
maximizer choosing its move at every vertex, is `y ↦ γ y (next v) + r(e_v)`, and its value above
every post-fixed point below the least lax majorant is the discounted value of the strategy
(`Maths.Transport.maxStrategyValue_reverseAffine_eq_playValue`).  Every option's value is at
least `r > 0`, so a strategy tight at any family chooses a move at every vertex that has one
(`Maths.Transport.IsTightMaxStrategy.ne_none_of_reverseAffine`).  Strategy iteration with any tight
improvement rule, for instance Howard's rule that switches a vertex to a move maximizing
`r + γ V(t)` when its own move does not attain the maximum, is therefore Howard's algorithm on the
discounted problem: each iterate whose strategy is positional is the discounted value of that
strategy (`Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`), and the run may
start at any positional strategy with its discounted value
(`Maths.Transport.playValue_le_bellman_reverseAffine`,
`Maths.Transport.playValue_le_leastLaxMajorant_reverseAffine`).

These transports meet every hypothesis of
`Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`: the maps are affine,
hence concave on finite values (`Maths.Transport.isConcaveOnFinite_reverseAffine_const`), every
nonempty closed walk has a real holonomy positive at `0`
(`Maths.Transport.discountedReal_walkMap_pos`), and the least lax majorant is finite since
`γ < 1` (`Maths.Transport.leastLaxMajorant_reverseAffine_const_ne_top`).  So the run reaches the
least lax majorant after at most as many steps as there are strategies of the maximizer
(`Maths.Transport.maxStrategyIterate_reverseAffine_eq_leastLaxMajorant`).

## Main definitions

* `Maths.Transport.discountedReal`: the real transport `y ↦ γ y + r` on the reversed moves.

## Main results

* `Maths.Transport.isConcaveOnFinite_reverseAffine_const`,
  `Maths.Transport.discountedReal_walkMap_pos`, and
  `Maths.Transport.leastLaxMajorant_reverseAffine_const_ne_top`: the hypotheses of the
  termination theorem.
* `Maths.Transport.maxStrategyIterate_reverseAffine_eq_leastLaxMajorant`: **termination within
  the number of strategies**.
* `Maths.Transport.IsTightMaxStrategy.ne_none_of_reverseAffine`: tight strategies choose moves.
* `Maths.Transport.maxStrategyValue_reverseAffine_bot_eq_playValue`,
  `Maths.Transport.maxStrategyValue_reverseAffine_eq_playValue`, and
  `Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`: **evaluation is the
  discounted value of the positional strategy**.

## Tags

Howard's algorithm, policy iteration, discounted problem, deterministic Markov decision process,
strategy iteration, affine map
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open EdgeGraph EdgeGraph.PositionalStrategy
open scoped ENNReal NNReal

universe uV uE

variable {V : Type uV} {E : Type uE}

section Discounted

variable (G : EdgeGraph V E) (discount : ℝ≥0) (reward : E → ℝ≥0)

/-- The real transport of a discounted problem on the reverse of a game graph: the edge map of a
move `e` is `y ↦ γ y + r e`. -/
def discountedReal : Transport G.reverse fun _ => ℝ where
  edgeMap edge y := discount * y + reward edge

/-- The edge maps of the real transport of a discounted problem. -/
@[simp] theorem discountedReal_edgeMap (edge : E) (y : ℝ) :
    (discountedReal G discount reward).edgeMap edge y = discount * y + reward edge := rfl

/-- The affine transport of a discounted problem is concave on finite values, with the real
transport `Maths.Transport.discountedReal`. -/
theorem isConcaveOnFinite_reverseAffine_const :
    IsConcaveOnFinite (reverseAffine G (fun _ => discount) reward)
      (discountedReal G discount reward) where
  isConcaveMonotoneSelfMap edge :=
    { concaveOn := ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
        simp only [discountedReal_edgeMap, smul_eq_mul]
        exact le_of_eq (by linear_combination (reward edge : ℝ) * hab)⟩
      monotoneOn := fun x _ y _ hxy => by
        simp only [discountedReal_edgeMap]
        gcongr
      mapsTo := fun x hx => by
        simp only [Set.mem_Ici, discountedReal_edgeMap] at hx ⊢
        positivity }
  edgeMap_ofReal edge x hx := by
    simp only [reverseAffine_edgeMap, discountedReal_edgeMap]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- The real walk maps of a discounted problem preserve nonnegativity. -/
theorem discountedReal_walkMap_nonneg {start finish : V} (walk : G.reverse.Walk start finish)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (discountedReal G discount reward).walkMap walk y := by
  induction walk with
  | nil => exact hy
  | concat edge walk ih =>
    rw [walkMap_concat, discountedReal_edgeMap]
    exact add_nonneg (mul_nonneg discount.2 ih) (reward edge).2

/-- With positive rewards, the real walk map of a nonempty walk is positive on `[0, ∞)`; in
particular every nonempty closed walk has a real holonomy positive at `0`. -/
theorem discountedReal_walkMap_pos {reward : E → ℝ≥0} (hreward : ∀ edge, 0 < reward edge)
    {start finish : V} (walk : G.reverse.Walk start finish) (hlength : 0 < walk.length) {y : ℝ}
    (hy : 0 ≤ y) : 0 < (discountedReal G discount reward).walkMap walk y := by
  cases walk with
  | nil => exact absurd hlength (lt_irrefl 0)
  | concat edge walk =>
    rw [walkMap_concat, discountedReal_edgeMap]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg discount.2 (discountedReal_walkMap_nonneg G discount reward walk hy))
      (by exact_mod_cast hreward edge)

/-- **The least lax majorant of a discounted problem is finite.**  With finitely many moves and
a discount below `1`, the constant `R / (1 - γ)`, for `R` the largest reward, is a lax section
above the lower data `0`. -/
theorem leastLaxMajorant_reverseAffine_const_ne_top [Finite E] (hdiscount : discount < 1)
    (vertex : V) :
    (reverseAffine G (fun _ => discount) reward).leastLaxMajorant 0 vertex ≠ ∞ := by
  obtain ⟨bound, hbound⟩ := (Set.finite_range reward).bddAbove
  have hreward : ∀ edge, reward edge ≤ bound := fun edge => hbound ⟨edge, rfl⟩
  have hsub : (0 : ℝ) < 1 - discount := by
    have : (discount : ℝ) < 1 := by exact_mod_cast hdiscount
    linarith
  have hfix : discount * (bound / (1 - discount)) + bound = bound / (1 - discount) := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hdiscount.le,
      NNReal.coe_one]
    field_simp
    ring
  have hlax : (reverseAffine G (fun _ => discount) reward).IsLaxSection
      fun _ => ((bound / (1 - discount) : ℝ≥0) : ℝ≥0∞) := by
    intro edge
    simp only [reverseAffine_edgeMap]
    have hle : discount * (bound / (1 - discount)) + reward edge ≤ bound / (1 - discount) :=
      calc discount * (bound / (1 - discount)) + reward edge
          ≤ discount * (bound / (1 - discount)) + bound := by
            gcongr
            exact hreward edge
        _ = bound / (1 - discount) := hfix
    exact_mod_cast hle
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    (leastLaxMajorant_le (fun _ => zero_le) hlax vertex)

/-- **Termination of strategy iteration on a discounted problem.**  With finitely many vertices
and moves, positive rewards and a discount below `1`, strategy iteration with any tight
improvement rule, started at a post-fixed point of the Bellman operator below the least lax
majorant, reaches the least lax majorant after at most as many steps as there are strategies of
the maximizer. -/
theorem maxStrategyIterate_reverseAffine_eq_leastLaxMajorant [Finite V] [Finite E]
    (hdiscount : discount < 1) (hreward : ∀ edge, 0 < reward edge)
    {next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext : ∀ strategy family, (reverseAffine G (fun _ => discount) reward).IsTightMaxStrategy 0
      (next strategy family) family)
    {start : MaxStrategy G.reverse × (V → ℝ≥0∞)}
    (hstart : start.2 ≤ (reverseAffine G (fun _ => discount) reward).bellman 0 start.2)
    (hstart' : start.2 ≤ (reverseAffine G (fun _ => discount) reward).leastLaxMajorant 0)
    {n : ℕ} (hn : Nat.card (MaxStrategy G.reverse) ≤ n) :
    ((reverseAffine G (fun _ => discount) reward).maxStrategyIterate
        (isMonotone_reverseAffine G _ reward) 0 next start n).2 =
      (reverseAffine G (fun _ => discount) reward).leastLaxMajorant 0 :=
  IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant (isMonotone_reverseAffine G _ reward)
    (isConcaveOnFinite_reverseAffine_const G discount reward)
    (fun _ cycle hpos => Or.inl (discountedReal_walkMap_pos G discount hreward cycle hpos le_rfl))
    (leastLaxMajorant_reverseAffine_const_ne_top G discount reward hdiscount) hnext hstart
    hstart' hn

end Discounted

/-! ### Positional strategies as strategies of the maximizer -/

variable {G : EdgeGraph V E} {slope shift : E → ℝ≥0}

/-- **Tight strategies choose moves.**  With positive shifts, a strategy of the maximizer tight
at any family chooses an edge, not the lower data `0`, at every vertex with a move. -/
theorem IsTightMaxStrategy.ne_none_of_reverseAffine (hshift : ∀ edge, 0 < shift edge)
    {strategy : MaxStrategy G.reverse} {family : V → ℝ≥0∞}
    (htight : (reverseAffine G slope shift).IsTightMaxStrategy 0 strategy family) (edge : E) :
    strategy (G.source edge) ≠ none := by
  intro hnone
  have h1 := htight (G.source edge)
  rw [hnone] at h1
  have h2 := minOptionValue_le_bellman (T := reverseAffine G slope shift) (lower := 0) family
    (G.source edge) (some ⟨edge, rfl⟩)
  rw [← h1] at h2
  change slope edge * family (G.target edge) + shift edge ≤ 0 at h2
  have hpos : (0 : ℝ≥0∞) < shift edge := ENNReal.coe_pos.2 (hshift edge)
  exact absurd (hpos.trans_le (le_add_self.trans h2)) (lt_irrefl 0)

/-- The strategy operator of a positional strategy, read as a strategy of the maximizer, applies
the affine map of the chosen move to the value at its target. -/
theorem maxStrategyBellman_reverseAffine_some (choice : G.PositionalStrategy)
    (family : V → ℝ≥0∞) (vertex : V) :
    (reverseAffine G slope shift).maxStrategyBellman 0 (fun vertex => some (choice vertex))
        family vertex =
      slope (choice vertex).1 * family (choice.next vertex) + shift (choice vertex).1 := by
  rw [maxStrategyBellman_apply]
  rfl

/-- The least fixed point of the strategy operator of a positional strategy is the value of its
play. -/
theorem maxStrategyValue_reverseAffine_bot_eq_playValue (choice : G.PositionalStrategy) :
    (reverseAffine G slope shift).maxStrategyValue 0 (fun vertex => some (choice vertex)) ⊥ =
      choice.playValue slope shift := by
  have hfix := maxStrategyBellman_maxStrategyValue (lower := 0)
    (isMonotone_reverseAffine G slope shift)
    (strategy := fun vertex => some (choice vertex)) (family := ⊥) bot_le
  refine le_antisymm (maxStrategyValue_le_of_maxStrategyBellman_le bot_le fun vertex => ?_)
    fun vertex => playValue_le (fun vertex => ?_) vertex
  · rw [maxStrategyBellman_reverseAffine_some]
    exact (playValue_eq choice vertex).ge
  · rw [← maxStrategyBellman_reverseAffine_some]
    exact (congrFun hfix vertex).le

/-- The discounted value of a positional strategy is a post-fixed point of the Bellman operator.
-/
theorem playValue_le_bellman_reverseAffine (choice : G.PositionalStrategy) :
    choice.playValue slope shift ≤
      (reverseAffine G slope shift).bellman 0 (choice.playValue slope shift) := fun vertex => by
  rw [playValue_eq choice vertex, ← maxStrategyBellman_reverseAffine_some]
  exact maxStrategyBellman_le_bellman _ _ vertex

/-- The discounted value of a positional strategy lies below the least lax majorant. -/
theorem playValue_le_leastLaxMajorant_reverseAffine (choice : G.PositionalStrategy) :
    choice.playValue slope shift ≤ (reverseAffine G slope shift).leastLaxMajorant 0 :=
  fun vertex => playValue_le (fun vertex => by
    rw [← maxStrategyBellman_reverseAffine_some]
    exact (maxStrategyBellman_le_bellman _ _ vertex).trans
      (congrFun (bellman_leastLaxMajorant (isMonotone_reverseAffine G slope shift) 0) vertex).le)
    vertex

/-- **Evaluation above the current iterate is the discounted value.**  With finitely many moves,
positive rewards and a discount below `1`, the value of a positional strategy above a post-fixed
point of its operator below the least lax majorant is the discounted value of the strategy. -/
theorem maxStrategyValue_reverseAffine_eq_playValue [Finite E] {discount : ℝ≥0}
    {reward : E → ℝ≥0} (hdiscount : discount < 1) (hreward : ∀ edge, 0 < reward edge)
    (choice : G.PositionalStrategy) {family : V → ℝ≥0∞}
    (hpost : family ≤ (reverseAffine G (fun _ => discount) reward).maxStrategyBellman 0
      (fun vertex => some (choice vertex)) family)
    (hle : family ≤ (reverseAffine G (fun _ => discount) reward).leastLaxMajorant 0) :
    (reverseAffine G (fun _ => discount) reward).maxStrategyValue 0
        (fun vertex => some (choice vertex)) family =
      choice.playValue (fun _ => discount) reward := by
  rw [IsConcaveOnFinite.maxStrategyValue_eq_maxStrategyValue_bot
    (isMonotone_reverseAffine G _ reward) (isConcaveOnFinite_reverseAffine_const G discount reward)
    (fun _ cycle hpos => Or.inl (discountedReal_walkMap_pos G discount hreward cycle hpos le_rfl))
    hpost (fun vertex => ne_top_of_le_ne_top
      (leastLaxMajorant_reverseAffine_const_ne_top G discount reward hdiscount vertex)
      (maxStrategyValue_le_leastLaxMajorant (isMonotone_reverseAffine G _ reward) _ hle vertex)),
    maxStrategyValue_reverseAffine_bot_eq_playValue]

/-- **Strategy iteration is Howard's algorithm on a discounted problem.**  With finitely many
moves, positive rewards and a discount below `1`, a tight improvement rule, and a start at a
post-fixed point of the Bellman operator below the least lax majorant, every iterate whose
strategy is a positional strategy is the discounted value of that strategy. -/
theorem maxStrategyIterate_reverseAffine_succ_eq_playValue [Finite E] {discount : ℝ≥0}
    {reward : E → ℝ≥0} (hdiscount : discount < 1) (hreward : ∀ edge, 0 < reward edge)
    {next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext : ∀ strategy family, (reverseAffine G (fun _ => discount) reward).IsTightMaxStrategy 0
      (next strategy family) family)
    {start : MaxStrategy G.reverse × (V → ℝ≥0∞)}
    (hstart : start.2 ≤ (reverseAffine G (fun _ => discount) reward).bellman 0 start.2)
    (hstart' : start.2 ≤ (reverseAffine G (fun _ => discount) reward).leastLaxMajorant 0)
    (k : ℕ) {choice : G.PositionalStrategy}
    (hchoice : ((reverseAffine G (fun _ => discount) reward).maxStrategyIterate
      (isMonotone_reverseAffine G _ reward) 0 next start (k + 1)).1 =
        fun vertex => some (choice vertex)) :
    ((reverseAffine G (fun _ => discount) reward).maxStrategyIterate
        (isMonotone_reverseAffine G _ reward) 0 next start (k + 1)).2 =
      choice.playValue (fun _ => discount) reward := by
  set T := reverseAffine G (fun _ => discount) reward with hT
  have hmono := isMonotone_reverseAffine G (fun _ => discount) reward
  have hpostF : (T.maxStrategyIterate hmono 0 next start k).2 ≤
      T.bellman 0 (T.maxStrategyIterate hmono 0 next start k).2 :=
    StrategyIteration.le_map_iterate (F := bellmanOrderHom hmono 0)
      (fun strategy family => maxStrategyBellman_le_bellman strategy family)
      (maxStrategyBellmanOrderHom_next hmono hnext) hstart k
  have hlow := maxStrategyIterate_le_leastLaxMajorant (next := next) hmono hstart' k
  have hstrategy : next (T.maxStrategyIterate hmono 0 next start k).1
      (T.maxStrategyIterate hmono 0 next start k).2 = fun vertex => some (choice vertex) := by
    rw [← hchoice, maxStrategyIterate_succ]
  have hpost := (hnext (T.maxStrategyIterate hmono 0 next start k).1
    (T.maxStrategyIterate hmono 0 next start k).2).le_maxStrategyBellman hpostF
  rw [hstrategy] at hpost
  rw [maxStrategyIterate_succ, hstrategy]
  exact maxStrategyValue_reverseAffine_eq_playValue hdiscount hreward choice hpost hlow

end Maths.Transport
