/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MeanPayoffEncoding
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted values of positional strategies and Howard's rule

A finite directed multigraph is read as a game graph whose edges are the moves, with real weights
on the moves and a discount `γ` with `|γ| < 1`.  The *discounted value* of a positional strategy
`π` at a vertex is the sum `∑ⱼ γ^j w(eⱼ)` along the moves `e₀, e₁, …` of its play
(`Maths.EdgeGraph.PositionalStrategy.discountedValue`).  It solves
`V(v) = w(e_v) + γ V(next v)` (`Maths.EdgeGraph.PositionalStrategy.discountedValue_eq`), and it is
the only real solution (`Maths.EdgeGraph.PositionalStrategy.eq_discountedValue`): on a finite set
of vertices, a family with `f v = γ f (next v) + g v` and `|g| ≤ B` is bounded by
`B / (1 - |γ|)` (`Maths.EdgeGraph.PositionalStrategy.abs_le_of_eq_mul_add`).  For nonnegative
weights and `0 ≤ γ < 1` it is the play value with constant slope `γ`
(`Maths.EdgeGraph.PositionalStrategy.playValue_const_eq_ofReal`), and adding a constant `c` to
every weight adds `c / (1 - γ)` to every discounted value
(`Maths.EdgeGraph.PositionalStrategy.discountedValue_add_const`).

The *discounted value of a move* `v → t` of weight `w` is `w + γ V(t)`
(`Maths.EdgeGraph.PositionalStrategy.discountedMoveValue`); the moves of the strategy have the
discounted value of their source.  *Howard's rule* for a deterministic discounted problem switches
exactly the vertices having a move whose discounted value exceeds their own, each to a move of
largest discounted value (`Maths.DiscountedHoward.IsStep`).  Steps are relations, admitting every
choice the rule allows; a step is *forced* when every switching vertex has a unique move of
largest discounted value (`Maths.DiscountedHoward.IsForcedStep`), and then every step leads to
the same strategy (`Maths.DiscountedHoward.IsStep.eq_of_isForcedStep`).  A *run*
(`Maths.DiscountedHoward.IsRun`) is a sequence of steps; it *stops* at a strategy without
improving moves.  Adding a constant to every weight changes no step
(`Maths.DiscountedHoward.isStep_add_const_iff`), so a run stays a run when every weight is
shifted by the same constant, for instance to make the weights positive.

## Main definitions

* `Maths.EdgeGraph.PositionalStrategy.discountedValue`: the discounted value of a positional
  strategy.
* `Maths.EdgeGraph.PositionalStrategy.discountedMoveValue`: the discounted value of a move.
* `Maths.DiscountedHoward.HasImprovingMove`: a vertex having a move of larger discounted value.
* `Maths.DiscountedHoward.IsStep`, `Maths.DiscountedHoward.IsForcedStep`, and
  `Maths.DiscountedHoward.IsRun`: steps, forced steps and runs of Howard's rule.

## Main results

* `Maths.EdgeGraph.PositionalStrategy.discountedValue_eq` and
  `Maths.EdgeGraph.PositionalStrategy.eq_discountedValue`: **the discounted value is the unique
  solution of the discounted equation**.
* `Maths.EdgeGraph.PositionalStrategy.abs_le_of_eq_mul_add`: the bound for solutions of a
  discounted equation along a self-map of a finite type.
* `Maths.EdgeGraph.PositionalStrategy.discountedValue_add_const` and
  `Maths.EdgeGraph.PositionalStrategy.discountedMoveValue_add_const`: a common shift of the
  weights.
* `Maths.EdgeGraph.PositionalStrategy.playValue_const_eq_ofReal`: the discounted value is the play
  value with constant slope.
* `Maths.DiscountedHoward.IsStep.eq_of_isForcedStep`: forced steps have one successor.
* `Maths.DiscountedHoward.isStep_and_isForcedStep_of_forall_lt` and
  `Maths.DiscountedHoward.not_hasImprovingMove_of_forall_lt`: steps and stopping when every vertex
  has a unique move of largest discounted value.
* `Maths.DiscountedHoward.isStep_add_const_iff`,
  `Maths.DiscountedHoward.isForcedStep_add_const_iff`, and
  `Maths.DiscountedHoward.isRun_add_const_iff`: Howard's rule ignores a common shift of the
  weights.

## Tags

discounted problem, deterministic Markov decision process, discounted value, policy iteration,
Howard's algorithm, positional strategy
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

open Finset Function
open scoped ENNReal NNReal

namespace EdgeGraph.PositionalStrategy

variable {G : EdgeGraph V E}

/-! ### Discounted equations along a self-map -/

/-- **Bound for discounted equations.**  On a finite type, a family with
`f v = γ f (next v) + g v` for a discount `|γ| < 1` and `|g| ≤ B` is bounded by
`B / (1 - |γ|)`. -/
theorem abs_le_of_eq_mul_add [Finite V] {next : V → V} {discount bound : ℝ}
    (hdiscount : |discount| < 1) {f g : V → ℝ}
    (hf : ∀ vertex, f vertex = discount * f (next vertex) + g vertex)
    (hg : ∀ vertex, |g vertex| ≤ bound) (vertex : V) :
    |f vertex| ≤ bound / (1 - |discount|) := by
  have : Nonempty V := ⟨vertex⟩
  obtain ⟨u, hu⟩ := Finite.exists_max fun vertex => |f vertex|
  have hpos : 0 < 1 - |discount| := by linarith
  have hu' : |f u| ≤ |discount| * |f u| + bound := by
    calc |f u| = |discount * f (next u) + g u| := by rw [← hf u]
      _ ≤ |discount * f (next u)| + |g u| := abs_add_le _ _
      _ = |discount| * |f (next u)| + |g u| := by rw [abs_mul]
      _ ≤ |discount| * |f u| + bound :=
        add_le_add (mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)) (hg u)
  rw [le_div_iff₀ hpos]
  nlinarith [hu vertex, abs_nonneg discount]

/-! ### The discounted value of a positional strategy -/

variable (weight : E → ℝ) (discount : ℝ)

/-- The *discounted value* of a positional strategy at a vertex: the sum `∑ⱼ γ^j w(eⱼ)` along
the moves `e₀, e₁, …` of its play. -/
def discountedValue (choice : G.PositionalStrategy) (vertex : V) : ℝ :=
  ∑' k, discount ^ k * weight (choice.playEdge vertex k)

/-- The *discounted value of a move* `v → t` of weight `w`: `w + γ V(t)`, for the discounted
value `V` of a positional strategy. -/
def discountedMoveValue (choice : G.PositionalStrategy) (edge : E) : ℝ :=
  weight edge + discount * choice.discountedValue weight discount (G.target edge)

variable {weight discount}

/-- The series of the discounted value is summable. -/
theorem summable_discountedValue [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (vertex : V) :
    Summable fun k => discount ^ k * weight (choice.playEdge vertex k) := by
  obtain ⟨bound, hbound⟩ :=
    (Set.finite_range fun vertex => |weight (choice vertex).1|).bddAbove
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg discount) hdiscount).mul_right bound) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr
  exact hbound ⟨_, rfl⟩

/-- **The discounted equation.**  The discounted value at a vertex is the weight of its move plus
the discount times the discounted value at the target. -/
theorem discountedValue_eq [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (vertex : V) :
    choice.discountedValue weight discount vertex =
      weight (choice vertex).1 + discount * choice.discountedValue weight discount
        (choice.next vertex) := by
  rw [discountedValue, (summable_discountedValue hdiscount choice vertex).tsum_eq_zero_add,
    discountedValue, ← tsum_mul_left]
  congr 1
  · simp [playEdge, playVertex]
  · refine tsum_congr fun k => ?_
    rw [pow_succ, add_comm k 1, playEdge_add]
    simp only [playVertex, iterate_one]
    ring

/-- The moves of a positional strategy have the discounted value of their source. -/
theorem discountedMoveValue_self [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (vertex : V) :
    choice.discountedMoveValue weight discount (choice vertex).1 =
      choice.discountedValue weight discount vertex :=
  (discountedValue_eq hdiscount choice vertex).symm

/-- **Uniqueness of the discounted value.**  Every real solution of the discounted equation of a
positional strategy is its discounted value. -/
theorem eq_discountedValue [Finite V] (hdiscount : |discount| < 1)
    {choice : G.PositionalStrategy} {family : V → ℝ}
    (hfamily : ∀ vertex,
      family vertex = weight (choice vertex).1 + discount * family (choice.next vertex)) :
    family = choice.discountedValue weight discount := by
  funext vertex
  have hbound := abs_le_of_eq_mul_add (next := choice.next) hdiscount
    (f := fun vertex => family vertex - choice.discountedValue weight discount vertex)
    (g := fun _ => 0) (bound := 0) (fun vertex => by
      rw [hfamily vertex, discountedValue_eq hdiscount choice vertex]
      ring) (fun _ => by simp) vertex
  rw [zero_div] at hbound
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hbound)

/-- **A common shift of the weights.**  Adding a constant `c` to every weight adds
`c / (1 - γ)` to every discounted value. -/
theorem discountedValue_add_const [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (c : ℝ) (vertex : V) :
    choice.discountedValue (fun edge => weight edge + c) discount vertex =
      choice.discountedValue weight discount vertex + c / (1 - discount) := by
  have hne : 1 - discount ≠ 0 := by
    have := (abs_lt.1 hdiscount).2
    linarith
  have h := eq_discountedValue (weight := fun edge => weight edge + c) hdiscount
    (choice := choice)
    (family := fun vertex => choice.discountedValue weight discount vertex + c / (1 - discount))
    fun vertex => by
      rw [discountedValue_eq hdiscount choice vertex]
      field_simp
      ring
  exact (congrFun h vertex).symm

/-- Adding a constant `c` to every weight adds `c / (1 - γ)` to the discounted value of every
move. -/
theorem discountedMoveValue_add_const [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (c : ℝ) (edge : E) :
    choice.discountedMoveValue (fun edge => weight edge + c) discount edge =
      choice.discountedMoveValue weight discount edge + c / (1 - discount) := by
  have hne : 1 - discount ≠ 0 := by
    have := (abs_lt.1 hdiscount).2
    linarith
  rw [discountedMoveValue, discountedMoveValue, discountedValue_add_const hdiscount]
  field_simp
  ring

/-- With nonnegative weights and discount, the discounted value is nonnegative. -/
theorem discountedValue_nonneg (hweight : ∀ edge, 0 ≤ weight edge) (hdiscount : 0 ≤ discount)
    (choice : G.PositionalStrategy) (vertex : V) :
    0 ≤ choice.discountedValue weight discount vertex :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg hdiscount _) (hweight _)

/-- **The discounted value is the play value with constant slope.**  For nonnegative weights and
a discount `0 ≤ γ < 1`, the play value with constant slope `γ` is the discounted value. -/
theorem playValue_const_eq_ofReal [Finite V] {discount : ℝ≥0} (hdiscount : discount < 1)
    (reward : E → ℝ≥0) (choice : G.PositionalStrategy) (vertex : V) :
    choice.playValue (fun _ => discount) reward vertex =
      ENNReal.ofReal (choice.discountedValue (fun edge => reward edge) discount vertex) := by
  have habs : |(discount : ℝ)| < 1 := by
    rw [abs_of_nonneg (NNReal.coe_nonneg discount)]
    exact_mod_cast hdiscount
  have hsum : Summable fun k => (discount : ℝ) ^ k * (reward (choice.playEdge vertex k) : ℝ) :=
    summable_discountedValue (weight := fun edge => (reward edge : ℝ)) habs choice vertex
  have hterm : ∀ k, ENNReal.ofReal ((discount : ℝ) ^ k * reward (choice.playEdge vertex k)) =
      playSlope (fun _ => discount) choice vertex k * reward (choice.playEdge vertex k) := by
    intro k
    rw [playSlope, prod_const, card_range, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (NNReal.coe_nonneg discount), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [discountedValue, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
    ENNReal.tsum_eq_iSup_nat, playValue]
  simp_rw [hterm]
  rfl

end EdgeGraph.PositionalStrategy

/-! ### Howard's rule for deterministic discounted problems -/

namespace DiscountedHoward

open EdgeGraph EdgeGraph.PositionalStrategy

variable {G : EdgeGraph V E} (weight : E → ℝ) (discount : ℝ)

/-- A vertex *has an improving move* for a positional strategy when some move out of it has a
discounted value strictly above the discounted value of the vertex. -/
def HasImprovingMove (choice : G.PositionalStrategy) (vertex : V) : Prop :=
  ∃ edge, G.source edge = vertex ∧
    choice.discountedValue weight discount vertex < choice.discountedMoveValue weight discount edge

/-- A *step of Howard's rule* for a deterministic discounted problem: some vertex has an improving
move, exactly those vertices switch, and each switches to a move of largest discounted value. -/
structure IsStep (choice choice' : G.PositionalStrategy) : Prop where
  /-- Some vertex has an improving move. -/
  exists_hasImprovingMove : ∃ vertex, HasImprovingMove weight discount choice vertex
  /-- A vertex with an improving move switches to a move of largest discounted value. -/
  le_of_hasImprovingMove : ∀ vertex, HasImprovingMove weight discount choice vertex →
    ∀ edge, G.source edge = vertex →
      choice.discountedMoveValue weight discount edge ≤
        choice.discountedMoveValue weight discount (choice' vertex).1
  /-- The other vertices keep their moves. -/
  eq_of_not_hasImprovingMove : ∀ vertex, ¬HasImprovingMove weight discount choice vertex →
    choice' vertex = choice vertex

/-- A step from `choice` to `choice'` is *forced* when at every vertex with an improving move,
every other move has a discounted value strictly below that of the move of `choice'`. -/
def IsForcedStep (choice choice' : G.PositionalStrategy) : Prop :=
  ∀ vertex, HasImprovingMove weight discount choice vertex → ∀ edge, G.source edge = vertex →
    edge ≠ (choice' vertex).1 →
      choice.discountedMoveValue weight discount edge <
        choice.discountedMoveValue weight discount (choice' vertex).1

/-- A *run* of Howard's rule with `n` steps: consecutive strategies are related by a step. -/
def IsRun (choice : ℕ → G.PositionalStrategy) (n : ℕ) : Prop :=
  ∀ t < n, IsStep weight discount (choice t) (choice (t + 1))

variable {weight discount}

/-- **Forced steps have one successor.**  If the step to `choice'` is forced, every step leads
to `choice'`. -/
theorem IsStep.eq_of_isForcedStep {choice choice' choice'' : G.PositionalStrategy}
    (hstep : IsStep weight discount choice choice'')
    (hstep' : IsStep weight discount choice choice')
    (hforced : IsForcedStep weight discount choice choice') : choice'' = choice' := by
  funext vertex
  by_cases hvertex : HasImprovingMove weight discount choice vertex
  · by_contra hne
    have hne' : (choice'' vertex).1 ≠ (choice' vertex).1 := fun h => hne (Subtype.ext h)
    have hlt := hforced vertex hvertex _ (choice'' vertex).2 hne'
    have hle := hstep.le_of_hasImprovingMove vertex hvertex _ (choice' vertex).2
    exact absurd hle (not_le.2 hlt)
  · rw [hstep.eq_of_not_hasImprovingMove vertex hvertex,
      hstep'.eq_of_not_hasImprovingMove vertex hvertex]

/-- At a vertex where the move of `choice'` has a discounted value strictly above every other
move, `choice` has an improving move exactly when it differs from `choice'` there. -/
theorem hasImprovingMove_iff_of_forall_lt [Finite V] (hdiscount : |discount| < 1)
    {choice choice' : G.PositionalStrategy} {vertex : V}
    (hlt : ∀ edge, G.source edge = vertex → edge ≠ (choice' vertex).1 →
      choice.discountedMoveValue weight discount edge <
        choice.discountedMoveValue weight discount (choice' vertex).1) :
    HasImprovingMove weight discount choice vertex ↔ choice' vertex ≠ choice vertex := by
  constructor
  · rintro ⟨edge, hedge, hlt'⟩ heq
    rw [← discountedMoveValue_self hdiscount, ← heq] at hlt'
    by_cases he : edge = (choice' vertex).1
    · subst he
      exact lt_irrefl _ hlt'
    · exact lt_asymm hlt' (hlt edge hedge he)
  · intro hne
    refine ⟨(choice' vertex).1, (choice' vertex).2, ?_⟩
    rw [← discountedMoveValue_self hdiscount]
    exact hlt _ (choice vertex).2 fun h => hne (Subtype.ext h).symm

/-- **Steps with a unique best move everywhere.**  If at every vertex the move of `choice'` has a
discounted value strictly above every other move out of it, and `choice'` differs from `choice`,
then `choice'` is a forced step of Howard's rule from `choice`. -/
theorem isStep_and_isForcedStep_of_forall_lt [Finite V] (hdiscount : |discount| < 1)
    {choice choice' : G.PositionalStrategy}
    (hlt : ∀ edge, edge ≠ (choice' (G.source edge)).1 →
      choice.discountedMoveValue weight discount edge <
        choice.discountedMoveValue weight discount (choice' (G.source edge)).1)
    (hne : choice' ≠ choice) :
    IsStep weight discount choice choice' ∧ IsForcedStep weight discount choice choice' := by
  have hlt' : ∀ vertex edge, G.source edge = vertex → edge ≠ (choice' vertex).1 →
      choice.discountedMoveValue weight discount edge <
        choice.discountedMoveValue weight discount (choice' vertex).1 := by
    rintro vertex edge rfl hedge
    exact hlt edge hedge
  have hiff := fun vertex => hasImprovingMove_iff_of_forall_lt hdiscount (hlt' vertex)
  refine ⟨⟨?_, fun vertex _ edge hedge => ?_, fun vertex hvertex => ?_⟩,
    fun vertex _ edge hedge hne => hlt' vertex edge hedge hne⟩
  · obtain ⟨vertex, hvertex⟩ := Function.ne_iff.1 hne
    exact ⟨vertex, (hiff vertex).2 hvertex⟩
  · by_cases he : edge = (choice' vertex).1
    · rw [he]
    · exact (hlt' vertex edge hedge he).le
  · by_contra hne'
    exact hvertex ((hiff vertex).2 hne')

/-- **Stopping with a unique best move everywhere.**  If at every vertex the move of a positional
strategy has a discounted value strictly above every other move out of it, no vertex has an
improving move. -/
theorem not_hasImprovingMove_of_forall_lt [Finite V] (hdiscount : |discount| < 1)
    {choice : G.PositionalStrategy}
    (hlt : ∀ edge, edge ≠ (choice (G.source edge)).1 →
      choice.discountedMoveValue weight discount edge <
        choice.discountedMoveValue weight discount (choice (G.source edge)).1)
    (vertex : V) : ¬HasImprovingMove weight discount choice vertex := by
  rw [hasImprovingMove_iff_of_forall_lt (choice' := choice) hdiscount (by
    rintro edge rfl hedge
    exact hlt edge hedge)]
  exact fun h => h rfl

/-- Adding a constant to every weight changes no improving move. -/
theorem hasImprovingMove_add_const_iff [Finite V] (hdiscount : |discount| < 1)
    (choice : G.PositionalStrategy) (c : ℝ) (vertex : V) :
    HasImprovingMove (fun edge => weight edge + c) discount choice vertex ↔
      HasImprovingMove weight discount choice vertex := by
  simp only [HasImprovingMove, discountedValue_add_const hdiscount,
    discountedMoveValue_add_const hdiscount, add_lt_add_iff_right]

/-- **Howard's rule ignores a common shift of the weights.** -/
theorem isStep_add_const_iff [Finite V] (hdiscount : |discount| < 1)
    (choice choice' : G.PositionalStrategy) (c : ℝ) :
    IsStep (fun edge => weight edge + c) discount choice choice' ↔
      IsStep weight discount choice choice' := by
  have hmove := hasImprovingMove_add_const_iff (weight := weight) hdiscount choice c
  have hvalue : ∀ edge edge', choice.discountedMoveValue (fun edge => weight edge + c) discount
      edge ≤ choice.discountedMoveValue (fun edge => weight edge + c) discount edge' ↔
      choice.discountedMoveValue weight discount edge ≤
        choice.discountedMoveValue weight discount edge' := fun edge edge' => by
    rw [discountedMoveValue_add_const hdiscount, discountedMoveValue_add_const hdiscount,
      add_le_add_iff_right]
  constructor
  · intro h
    obtain ⟨vertex, hvertex⟩ := h.exists_hasImprovingMove
    exact ⟨⟨vertex, (hmove vertex).1 hvertex⟩, fun vertex hvertex edge hedge =>
      (hvalue _ _).1 (h.le_of_hasImprovingMove vertex ((hmove vertex).2 hvertex) edge hedge),
      fun vertex hvertex => h.eq_of_not_hasImprovingMove vertex (by rwa [hmove])⟩
  · intro h
    obtain ⟨vertex, hvertex⟩ := h.exists_hasImprovingMove
    exact ⟨⟨vertex, (hmove vertex).2 hvertex⟩, fun vertex hvertex edge hedge =>
      (hvalue _ _).2 (h.le_of_hasImprovingMove vertex ((hmove vertex).1 hvertex) edge hedge),
      fun vertex hvertex => h.eq_of_not_hasImprovingMove vertex (by rwa [← hmove])⟩

/-- Adding a constant to every weight keeps a step forced. -/
theorem isForcedStep_add_const_iff [Finite V] (hdiscount : |discount| < 1)
    (choice choice' : G.PositionalStrategy) (c : ℝ) :
    IsForcedStep (fun edge => weight edge + c) discount choice choice' ↔
      IsForcedStep weight discount choice choice' := by
  simp only [IsForcedStep, hasImprovingMove_add_const_iff hdiscount,
    discountedMoveValue_add_const hdiscount, add_lt_add_iff_right]

/-- Adding a constant to every weight keeps a run. -/
theorem isRun_add_const_iff [Finite V] (hdiscount : |discount| < 1)
    (choice : ℕ → G.PositionalStrategy) (n : ℕ) (c : ℝ) :
    IsRun (fun edge => weight edge + c) discount choice n ↔ IsRun weight discount choice n := by
  simp only [IsRun, isStep_add_const_iff hdiscount]

end DiscountedHoward

end Maths
