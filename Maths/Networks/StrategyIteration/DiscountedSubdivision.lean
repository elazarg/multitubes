/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.DiscountedStrategyIteration
public import Maths.Networks.StrategyIteration.DiscountedValue
public import Maths.Networks.StrategyIteration.MaxStrategyHowardRule

/-!
# Installing a start strategy by subdivision

Strategy iteration for a Bellman operator (`Maths.Transport.maxStrategyIterate`) starts at a
strategy and a family, and the natural start is the all-floor one: every vertex takes its lower
data, with value `0`.  This file shows how to make the run of the library's strategy iteration
from the all-floor start reproduce the run of Howard's rule (`Maths.DiscountedHoward.IsStep`) on
a deterministic discounted problem from an arbitrary start strategy, after one installing
improvement.

Let `G` be a finite directed multigraph read as a game graph, with a start strategy `π`,
rewards `r e` on its moves, and a slope `0 < a < 1`.  The *subdivision* of `G`
(`Maths.EdgeGraph.subdivision`) has a vertex for every vertex of `G` and a private vertex `y_e`
for every move `e : v → u`, which is replaced by the moves `v → y_e` and `y_e → u`.  The
*subdivided network* (`Maths.Transport.subdivisionNetwork`) is the affine transport on its
reverse with constant slope `a` (`Maths.Transport.reverseAffine`): its edges are `u → y_e` and
`y_e → v`, with the maps `y_e ← (r e - c e) / a + a x_u` and `x_v ← c e + a y_e`, where the
*installing shift* `c e` (`Maths.Transport.installShift`) is `2` on the moves of `π` and `1` on
the others; the lower data are `0`.  Every result asks `c e < r e`, which holds when every reward
exceeds `2` (`Maths.Transport.installShift_lt_of_two_lt`), so that every shift is positive.  The
effective discount is `γ = a²`: substituting the equation of `y_e`, the value of the edge into
`v` through `y_e` is `c e + a y_e = r e + γ x_u`, the discounted value of the move
(`Maths.Transport.minOptionValue_subdivision_inl`).

**Installation.**  At the all-floor start every vertex `y_e` sees only its edge, of value
`(r e - c e) / a > 0`, and every original vertex `v` sees `c e`, which is `2` exactly on the move
`π v`.  So under Howard's rule for strategy iteration (`Maths.Transport.IsHowardRule`) the first
improvement switches every vertex, the original vertices to the subdivision of `π`
(`Maths.Transport.next_subdivision_floor`).

**Simulation.**  Each later iterate is, at the original vertices, the discounted value of a
positional strategy of `G`, by the evaluation theorem
`Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`.  A vertex `y_e` has one
incoming edge and never switches, and an original vertex switches exactly when some move has a
strictly larger discounted value than its own, to a move of largest discounted value: a step of
Howard's rule on `G` (`Maths.Transport.exists_maxStrategyIterate_subdivision`).  The run stops
exactly when Howard's rule stops.  Hence, if Howard's rule from `π` makes `T` forced steps and
stops, strategy iteration on the subdivided network strictly raises its iterate `T + 1` times and
is stationary from then on (`Maths.Transport.maxStrategyIterate_subdivision_of_isRun`).

## Main definitions

* `Maths.EdgeGraph.subdivision`: the subdivision of a directed multigraph.
* `Maths.EdgeGraph.PositionalStrategy.subdivide`: the subdivision of a positional strategy.
* `Maths.Transport.installShift` and `Maths.Transport.subdivisionShift`: the shifts of the
  subdivided network.
* `Maths.Transport.subdivisionNetwork`, `Maths.Transport.subdivisionIterate`, and
  `Maths.Transport.subdivisionValue`: the subdivided network, strategy iteration on it from the
  all-floor start, and the discounted values of a subdivided strategy.

## Main results

* `Maths.Transport.discountedValue_subdivide_inl` and
  `Maths.Transport.discountedValue_subdivide_inr`: discounted values on the subdivision.
* `Maths.Transport.minOptionValue_subdivision_inl`: the value of an option of an original vertex
  is the discounted value of the move.
* `Maths.Transport.next_subdivision_floor`: **the installing improvement**.
* `Maths.Transport.exists_maxStrategyIterate_subdivision`: **strategy iteration on the subdivided
  network follows Howard's rule on the discounted problem**.
* `Maths.Transport.maxStrategyIterate_subdivision_of_isRun`: **one more improvement than
  Howard's rule**.
* `Maths.Transport.exists_slope_of_eventually`: a slope whose square is a discount close enough
  to `1`.

## Tags

discounted problem, deterministic Markov decision process, policy iteration, Howard's algorithm,
strategy iteration, subdivision, start strategy
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

open Function Set
open scoped ENNReal NNReal Topology

namespace EdgeGraph

variable (G : EdgeGraph V E)

/-- The *subdivision* of a directed multigraph: a vertex for every vertex and one for every
edge, and every edge `e : v → u` replaced by the edges `Sum.inl e : v → e` and
`Sum.inr e : e → u`. -/
abbrev subdivision : EdgeGraph (V ⊕ E) (E ⊕ E) where
  source
    | Sum.inl edge => Sum.inl (G.source edge)
    | Sum.inr edge => Sum.inr edge
  target
    | Sum.inl edge => Sum.inr edge
    | Sum.inr edge => Sum.inl (G.target edge)

variable {G}

/-- The first half of an edge leaves its source. -/
@[simp] theorem subdivision_source_inl (edge : E) :
    G.subdivision.source (Sum.inl edge) = Sum.inl (G.source edge) := rfl

/-- The second half of an edge leaves the vertex of the edge. -/
@[simp] theorem subdivision_source_inr (edge : E) :
    G.subdivision.source (Sum.inr edge) = Sum.inr edge := rfl

/-- The first half of an edge enters the vertex of the edge. -/
@[simp] theorem subdivision_target_inl (edge : E) :
    G.subdivision.target (Sum.inl edge) = Sum.inr edge := rfl

/-- The second half of an edge enters its target. -/
@[simp] theorem subdivision_target_inr (edge : E) :
    G.subdivision.target (Sum.inr edge) = Sum.inl (G.target edge) := rfl

/-- The subdivision of a positional strategy: an original vertex takes the first half of its
move, and the vertex of an edge takes the second half of that edge. -/
def PositionalStrategy.subdivide (choice : G.PositionalStrategy) :
    G.subdivision.PositionalStrategy
  | Sum.inl vertex => ⟨Sum.inl (choice vertex).1, congrArg Sum.inl (choice vertex).2⟩
  | Sum.inr edge => ⟨Sum.inr edge, rfl⟩

end EdgeGraph

namespace Transport

open EdgeGraph EdgeGraph.PositionalStrategy DiscountedHoward

variable {G : EdgeGraph V E}

/-- The value of the option `none` is the lower data. -/
private theorem minOptionValue_none_eq {Fiber : V → Type*} {T : Transport G Fiber}
    (lower family : ∀ vertex, Fiber vertex) (vertex : V) :
    T.minOptionValue lower family vertex none = lower vertex := rfl

/-! ### The subdivided network -/

/-- The options of an original vertex of the subdivision: the lower data, or the first half of
one of its moves. -/
theorem subdivision_option_inl {vertex : V}
    (option : Option (IncomingAt (G := G.subdivision.reverse) (Sum.inl vertex))) :
    option = none ∨ ∃ edge : {edge : E // G.source edge = vertex},
      option = some ⟨Sum.inl edge.1, congrArg Sum.inl edge.2⟩ := by
  rcases option with _ | ⟨edge | edge, hedge⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨edge, Sum.inl_injective hedge⟩, rfl⟩
  · exact absurd hedge Sum.inr_ne_inl

/-- The options of the vertex of an edge: the lower data, or the second half of the edge. -/
theorem subdivision_option_inr {edge : E}
    (option : Option (IncomingAt (G := G.subdivision.reverse) (Sum.inr edge))) :
    option = none ∨ option = some ⟨Sum.inr edge, rfl⟩ := by
  rcases option with _ | ⟨edge' | edge', hedge⟩
  · exact Or.inl rfl
  · exact absurd hedge Sum.inl_ne_inr
  · obtain rfl : edge' = edge := Sum.inr_injective hedge
    exact Or.inr rfl

open scoped Classical in
/-- The *installing shift* of a move for a start strategy: `2` on the moves of the strategy and
`1` on the other moves. -/
def installShift (start : G.PositionalStrategy) (edge : E) : ℝ≥0 :=
  if (start (G.source edge)).1 = edge then 2 else 1

/-- The shifts of the subdivided network: the installing shift `c e` on the first half of a move
`e`, and `(r e - c e) / a` on its second half. -/
def subdivisionShift (slope : ℝ≥0) (reward : E → ℝ≥0) (start : G.PositionalStrategy) :
    E ⊕ E → ℝ≥0 :=
  Sum.elim (installShift start) fun edge => (reward edge - installShift start edge) / slope

/-- The *subdivided network* of a deterministic discounted problem with rewards `reward`, start
strategy `start` and slope `slope`: the affine transport with constant slope on the reverse of the
subdivision, with the shifts `Maths.Transport.subdivisionShift`. -/
abbrev subdivisionNetwork (slope : ℝ≥0) (reward : E → ℝ≥0) (start : G.PositionalStrategy) :
    Transport G.subdivision.reverse fun _ => ℝ≥0∞ :=
  reverseAffine G.subdivision (fun _ => slope) (subdivisionShift slope reward start)

/-- Strategy iteration on the subdivided network with lower data `0`, from the all-floor start:
every vertex takes its lower data, with value `0`. -/
abbrev subdivisionIterate (slope : ℝ≥0) (reward : E → ℝ≥0) (start : G.PositionalStrategy)
    (next : MaxStrategy G.subdivision.reverse → (V ⊕ E → ℝ≥0∞) → MaxStrategy G.subdivision.reverse)
    : ℕ → MaxStrategy G.subdivision.reverse × (V ⊕ E → ℝ≥0∞) :=
  (subdivisionNetwork slope reward start).maxStrategyIterate (isMonotone_reverseAffine _ _ _) 0
    next (fun _ => none, 0)

/-- The family of discounted values of a subdivided strategy on the subdivided network, as a
family of `[0, ∞]`. -/
def subdivisionValue (slope : ℝ≥0) (reward : E → ℝ≥0) (start : G.PositionalStrategy)
    (choice : G.PositionalStrategy) (vertex : V ⊕ E) : ℝ≥0∞ :=
  ENNReal.ofReal (choice.subdivide.discountedValue
    (fun edge => (subdivisionShift slope reward start edge : ℝ)) slope vertex)

variable {start : G.PositionalStrategy}

/-- The installing shift is at most `2`. -/
theorem installShift_le_two (edge : E) : installShift start edge ≤ 2 := by
  unfold installShift
  split_ifs <;> norm_num

/-- The installing shift is `2` exactly on the moves of the start strategy. -/
theorem installShift_eq_two_iff (edge : E) :
    installShift start edge = 2 ↔ (start (G.source edge)).1 = edge := by
  unfold installShift
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

/-- The installing shift is `1` off the moves of the start strategy. -/
theorem installShift_eq_one {edge : E} (hedge : (start (G.source edge)).1 ≠ edge) :
    installShift start edge = 1 := by
  unfold installShift
  rw [ite_eq_right hedge]

/-- The installing shift is positive. -/
theorem installShift_pos (edge : E) : 0 < installShift start edge := by
  unfold installShift
  split_ifs <;> norm_num

/-- Rewards above `2` exceed every installing shift. -/
theorem installShift_lt_of_two_lt {reward : E → ℝ≥0} (hreward : ∀ edge, 2 < reward edge)
    (edge : E) : installShift start edge < reward edge :=
  (installShift_le_two edge).trans_lt (hreward edge)

variable {slope : ℝ≥0} {reward : E → ℝ≥0}

/-- With rewards above the installing shifts and a positive slope, every shift of the
subdivided network is positive. -/
theorem subdivisionShift_pos (hslope : 0 < slope)
    (hreward : ∀ edge, installShift start edge < reward edge) (edge : E ⊕ E) :
    0 < subdivisionShift slope reward start edge := by
  rcases edge with edge | edge
  · exact installShift_pos edge
  · change 0 < (reward edge - installShift start edge) / slope
    exact div_pos (tsub_pos_of_lt (hreward edge)) hslope

/-- The shift of the second half of a move, as a real number. -/
theorem coe_subdivisionShift_inr (hreward : ∀ edge, installShift start edge < reward edge)
    (edge : E) :
    (subdivisionShift slope reward start (Sum.inr edge) : ℝ) =
      ((reward edge : ℝ) - installShift start edge) / slope := by
  change ((((reward edge - installShift start edge) / slope : ℝ≥0)) : ℝ) = _
  rw [NNReal.coe_div, NNReal.coe_sub (hreward edge).le]

/-- The value of the option of an original vertex taking the first half of a move `e`:
`a y_e + c e`. -/
theorem minOptionValue_subdivisionNetwork_inl (lower family : V ⊕ E → ℝ≥0∞) {vertex : V}
    (edge : E) (hedge : G.subdivision.reverse.target (Sum.inl edge) = Sum.inl vertex) :
    (subdivisionNetwork slope reward start).minOptionValue lower family (Sum.inl vertex)
        (some ⟨Sum.inl edge, hedge⟩) =
      slope * family (Sum.inr edge) + installShift start edge := rfl

/-- The value of the option of the vertex of a move `e` taking the second half of `e`:
`a x_u + (r e - c e) / a`. -/
theorem minOptionValue_subdivisionNetwork_inr (lower family : V ⊕ E → ℝ≥0∞) (edge : E) :
    (subdivisionNetwork slope reward start).minOptionValue lower family (Sum.inr edge)
        (some ⟨Sum.inr edge, rfl⟩) =
      slope * family (Sum.inl (G.target edge)) +
        subdivisionShift slope reward start (Sum.inr edge) := rfl

/-- The discounted value of a move is positive when the rewards are. -/
theorem discountedMoveValue_pos (hreward : ∀ edge, installShift start edge < reward edge)
    (choice : G.PositionalStrategy) (edge : E) :
    0 < choice.discountedMoveValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) edge := by
  have hnonneg := discountedValue_nonneg (weight := fun edge => (reward edge : ℝ))
    (fun _ => NNReal.coe_nonneg _) (sq_nonneg (slope : ℝ)) choice (G.target edge)
  have hr : (0 : ℝ) < reward edge := by
    exact_mod_cast (installShift_pos edge).trans (hreward edge)
  rw [discountedMoveValue]
  positivity

section Values

variable [Finite V] [Finite E]

/-- The discounted equation of a subdivided strategy at the vertex of a move `e : v → u`: the
shift of the second half of `e`, plus the slope times the discounted value at `u`. -/
theorem discountedValue_subdivide_inr' (hslope1 : slope < 1) (choice : G.PositionalStrategy)
    (edge : E) :
    choice.subdivide.discountedValue (fun edge => (subdivisionShift slope reward start edge : ℝ))
        slope (Sum.inr edge) =
      (subdivisionShift slope reward start (Sum.inr edge) : ℝ) +
        slope * choice.subdivide.discountedValue
          (fun edge => (subdivisionShift slope reward start edge : ℝ)) slope
          (Sum.inl (G.target edge)) := by
  have habs : |(slope : ℝ)| < 1 := by
    rw [abs_of_nonneg slope.coe_nonneg]
    exact_mod_cast hslope1
  exact discountedValue_eq habs _ _

/-- **Discounted values at the original vertices.**  On the subdivided network with slope `a`,
the discounted value of a subdivided strategy at an original vertex is the discounted value of
the strategy on `G` with discount `a²`. -/
theorem discountedValue_subdivide_inl (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge) (choice : G.PositionalStrategy)
    (vertex : V) :
    choice.subdivide.discountedValue (fun edge => (subdivisionShift slope reward start edge : ℝ))
        slope (Sum.inl vertex) =
      choice.discountedValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) vertex := by
  have habs : |(slope : ℝ)| < 1 := by
    rw [abs_of_nonneg slope.coe_nonneg]
    exact_mod_cast hslope1
  have habs2 : |(slope : ℝ) ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) habs two_ne_zero
  have hne : (slope : ℝ) ≠ 0 := by exact_mod_cast hslope.ne'
  have h := eq_discountedValue (weight := fun edge => (reward edge : ℝ)) habs2 (choice := choice)
    (family := fun vertex => choice.subdivide.discountedValue
      (fun edge => (subdivisionShift slope reward start edge : ℝ)) slope (Sum.inl vertex))
    fun vertex => by
      rw [discountedValue_eq habs choice.subdivide (Sum.inl vertex)]
      change (installShift start (choice vertex).1 : ℝ) + slope *
          choice.subdivide.discountedValue _ slope (Sum.inr (choice vertex).1) = _
      rw [discountedValue_subdivide_inr' hslope1, coe_subdivisionShift_inr hreward]
      change _ = _ + _ * choice.subdivide.discountedValue _ slope
        (Sum.inl (G.target (choice vertex).1))
      field_simp
      ring
  exact congrFun h vertex

/-- The discounted value of a subdivided strategy at the vertex of a move `e`, in terms of the
discounted value `V` on `G` with discount `a²`: `(r e - c e) / a + a V(u)`. -/
theorem discountedValue_subdivide_inr (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge) (choice : G.PositionalStrategy)
    (edge : E) :
    choice.subdivide.discountedValue (fun edge => (subdivisionShift slope reward start edge : ℝ))
        slope (Sum.inr edge) =
      ((reward edge : ℝ) - installShift start edge) / slope +
        slope * choice.discountedValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
          (G.target edge) := by
  rw [discountedValue_subdivide_inr' hslope1, coe_subdivisionShift_inr hreward,
    discountedValue_subdivide_inl hslope hslope1 hreward]

/-- **The value of a move of an original vertex.**  At the family of discounted values of a
subdivided strategy, the option of an original vertex taking the first half of a move `e` has the
discounted value `r e + a² V(u)` of the move on `G`. -/
theorem minOptionValue_subdivision_inl (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge) (choice : G.PositionalStrategy)
    {vertex : V} (edge : E) (hedge : G.subdivision.reverse.target (Sum.inl edge) = Sum.inl vertex) :
    (subdivisionNetwork slope reward start).minOptionValue 0
        (subdivisionValue slope reward start choice) (Sum.inl vertex)
        (some ⟨Sum.inl edge, hedge⟩) =
      ENNReal.ofReal (choice.discountedMoveValue (fun edge => (reward edge : ℝ))
        ((slope : ℝ) ^ 2) edge) := by
  rw [minOptionValue_subdivisionNetwork_inl _ _ edge hedge, subdivisionValue]
  have hnonneg := discountedValue_nonneg (weight := fun edge =>
    (subdivisionShift slope reward start edge : ℝ)) (fun _ => NNReal.coe_nonneg _)
    slope.coe_nonneg choice.subdivide (Sum.inr edge)
  have hne : (slope : ℝ) ≠ 0 := by exact_mod_cast hslope.ne'
  rw [← ENNReal.ofReal_coe_nnreal (p := slope), ← ENNReal.ofReal_mul slope.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := installShift start edge),
    ← ENNReal.ofReal_add (mul_nonneg slope.coe_nonneg hnonneg) (NNReal.coe_nonneg _),
    discountedValue_subdivide_inr hslope hslope1 hreward, discountedMoveValue]
  congr 1
  field_simp
  ring

end Values

/-! ### Installation and simulation -/

section Simulation

variable {next : MaxStrategy G.subdivision.reverse → (V ⊕ E → ℝ≥0∞) →
  MaxStrategy G.subdivision.reverse}

/-- The installing shift of the move of the start strategy is `2`. -/
theorem installShift_self (vertex : V) : installShift start (start vertex).1 = 2 :=
  (installShift_eq_two_iff _).2 (congrArg (fun vertex => (start vertex).1) (start vertex).2)

/-- **The installing improvement.**  Under Howard's rule, the first improvement from the
all-floor start switches every vertex: the original vertices to the first halves of the moves of
the start strategy, and the vertex of every move to the second half of the move. -/
theorem next_subdivision_floor (hslope : 0 < slope)
    (hreward : ∀ edge, installShift start edge < reward edge)
    (hnext : (subdivisionNetwork slope reward start).IsHowardRule 0 next) :
    next (fun _ => none) 0 = fun vertex => some (start.subdivide vertex) := by
  funext vertex
  have htight := minOptionValue_eq_bellman_iff.1 (hnext.isTightMaxStrategy (fun _ => none) 0 vertex)
  rcases vertex with vertex | edge
  · have hstart := htight (some ⟨Sum.inl (start vertex).1, congrArg Sum.inl (start vertex).2⟩)
    rw [minOptionValue_subdivisionNetwork_inl, installShift_self] at hstart
    rcases subdivision_option_inl (next (fun _ => none) 0 (Sum.inl vertex)) with
      hnone | ⟨edge, hedge⟩
    · rw [hnone, minOptionValue_none_eq] at hstart
      simp at hstart
    · rw [hedge, minOptionValue_subdivisionNetwork_inl] at hstart
      rw [hedge]
      have h2 : (2 : ℝ≥0) ≤ installShift start edge.1 := by
        simp only [Pi.zero_apply, mul_zero, zero_add] at hstart
        exact_mod_cast hstart
      have heq := (installShift_eq_two_iff edge.1).1 (le_antisymm (installShift_le_two _) h2)
      rw [edge.2] at heq
      exact congrArg some (Subtype.ext (congrArg Sum.inl heq.symm))
  · rcases subdivision_option_inr (next (fun _ => none) 0 (Sum.inr edge)) with hnone | hedge
    · exfalso
      have hpos := htight (some ⟨Sum.inr edge, rfl⟩)
      rw [hnone, minOptionValue_none_eq, minOptionValue_subdivisionNetwork_inr] at hpos
      have := subdivisionShift_pos (start := start) hslope hreward (Sum.inr edge)
      simp only [Pi.zero_apply, mul_zero, zero_add, nonpos_iff_eq_zero, ENNReal.coe_eq_zero]
        at hpos
      exact this.ne' hpos
    · exact hedge

/-- **A slope for a discount close to `1`.**  A property of discounts that holds for every
discount close enough to `1` holds for the effective discount `a²` of some slope `0 < a < 1`. -/
theorem exists_slope_of_eventually {p : ℝ → Prop} (hp : ∀ᶠ discount in 𝓝[<] 1, p discount) :
    ∃ slope : ℝ≥0, 0 < slope ∧ slope < 1 ∧ p ((slope : ℝ) ^ 2) := by
  have htend : Filter.Tendsto (fun a : ℝ => a ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto (fun a : ℝ => a ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) :=
        (continuous_pow 2).tendsto 1
      rw [one_pow] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with a ha
      exact pow_lt_one₀ ha.1.le ha.2 two_ne_zero
  obtain ⟨a, hpa, ha⟩ := ((htend.eventually hp).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨⟨a, ha.1.le⟩, ha.1, by exact_mod_cast ha.2, hpa⟩

variable [Finite V] [Finite E]

/-- **One improvement of the simulation.**  At the subdivision of a positional strategy with its
family of discounted values, Howard's rule returns the subdivision of a positional strategy that
switches, at every original vertex having an improving move, to a move of largest discounted
value with discount `a²`, and keeps the move of every other vertex. -/
theorem exists_next_subdivisionValue (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge)
    (hnext : (subdivisionNetwork slope reward start).IsHowardRule 0 next)
    (choice : G.PositionalStrategy) :
    ∃ choice' : G.PositionalStrategy,
      next (fun vertex => some (choice.subdivide vertex))
          (subdivisionValue slope reward start choice) =
        (fun vertex => some (choice'.subdivide vertex)) ∧
      (∀ vertex, HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) choice vertex →
        ∀ edge, G.source edge = vertex →
          choice.discountedMoveValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) edge ≤
            choice.discountedMoveValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
              (choice' vertex).1) ∧
      ∀ vertex, ¬HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) choice vertex →
        choice' vertex = choice vertex := by
  set s : MaxStrategy G.subdivision.reverse := fun vertex => some (choice.subdivide vertex)
  set X := subdivisionValue slope reward start choice
  have habs2 : |(slope : ℝ) ^ 2| < 1 := by
    rw [abs_pow, abs_of_nonneg slope.coe_nonneg]
    exact pow_lt_one₀ slope.coe_nonneg (by exact_mod_cast hslope1) two_ne_zero
  have hval := fun vertex => minOptionValue_subdivision_inl (start := start) (vertex := vertex)
    hslope hslope1 hreward choice
  have hpos := discountedMoveValue_pos (slope := slope) hreward choice
  have key : ∀ vertex, ∃ edge : {edge : E // G.source edge = vertex},
      next s X (Sum.inl vertex) = some ⟨Sum.inl edge.1, congrArg Sum.inl edge.2⟩ ∧
      (HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) choice vertex →
        ∀ e, G.source e = vertex →
          choice.discountedMoveValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) e ≤
            choice.discountedMoveValue (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
              edge.1) ∧
      (¬HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) choice vertex →
        edge = choice vertex) := by
    intro vertex
    by_cases himp : HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) choice
      vertex
    · have htight := minOptionValue_eq_bellman_iff.1
        (hnext.isTightMaxStrategy s X (Sum.inl vertex))
      rcases subdivision_option_inl (next s X (Sum.inl vertex)) with hnone | ⟨edge, hedge⟩
      · exfalso
        have h1 := htight (some ⟨Sum.inl (choice vertex).1, congrArg Sum.inl (choice vertex).2⟩)
        rw [hnone, hval, minOptionValue_none_eq] at h1
        exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 (hpos _)))
      · refine ⟨edge, hedge, fun _ e he => ?_, fun h => absurd himp h⟩
        have h1 := htight (some ⟨Sum.inl e, congrArg Sum.inl he⟩)
        rw [hedge, hval, hval] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (hpos _).le).1 h1
    · refine ⟨choice vertex, ?_, fun h => absurd h himp, fun _ => rfl⟩
      refine hnext.eq_of_minOptionValue_eq s X (Sum.inl vertex)
        (minOptionValue_eq_bellman_iff.2 fun option => ?_)
      rcases subdivision_option_inl option with rfl | ⟨e, rfl⟩
      · exact zero_le
      · change _ ≤ (subdivisionNetwork slope reward start).minOptionValue 0 X (Sum.inl vertex)
          (some ⟨Sum.inl (choice vertex).1, congrArg Sum.inl (choice vertex).2⟩)
        rw [hval, hval, discountedMoveValue_self habs2]
        exact ENNReal.ofReal_le_ofReal (not_lt.1 fun h => himp ⟨e.1, e.2, h⟩)
  choose edgeOf hedgeOf using key
  refine ⟨edgeOf, ?_, fun vertex himp => (hedgeOf vertex).2.1 himp,
    fun vertex himp => (hedgeOf vertex).2.2 himp⟩
  funext vertex
  rcases vertex with vertex | edge
  · exact (hedgeOf vertex).1
  · refine hnext.eq_of_minOptionValue_eq s X (Sum.inr edge)
      (minOptionValue_eq_bellman_iff.2 fun option => ?_)
    rcases subdivision_option_inr option with rfl | rfl
    · exact zero_le
    · exact le_rfl

/-- The iterate after an improvement to a subdivided strategy is its family of discounted
values. -/
theorem subdivisionIterate_succ_snd (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge)
    (hnext : (subdivisionNetwork slope reward start).IsHowardRule 0 next) (k : ℕ)
    {choice : G.PositionalStrategy}
    (hchoice : (subdivisionIterate slope reward start next (k + 1)).1 =
      fun vertex => some (choice.subdivide vertex)) :
    (subdivisionIterate slope reward start next (k + 1)).2 =
      subdivisionValue slope reward start choice := by
  rw [subdivisionIterate, maxStrategyIterate_reverseAffine_succ_eq_playValue hslope1
    (subdivisionShift_pos hslope hreward) hnext.isTightMaxStrategy (fun _ => zero_le)
    (fun _ => zero_le) k hchoice]
  funext vertex
  exact playValue_const_eq_ofReal hslope1 _ _ vertex

/-- **Strategy iteration on the subdivided network follows Howard's rule.**  Let `G` be finite,
with a start strategy `π`, rewards `r e` above the installing shifts `c e`, and a slope
`0 < a < 1`, and let `next` be Howard's rule for the subdivided network.  Then there are
positional strategies `σ 0 = π`, `σ 1`, … of `G` such that, after `k + 1` improvements of
strategy iteration from the all-floor start:

* the strategy is the subdivision of `σ k`;
* the iterate is the discounted value of `σ k` with discount `a²` at the original vertices, and
  `(r e - c e) / a + a V(u)` at the vertex of a move `e : v → u`;
* `σ (k + 1)` is a step of Howard's rule from `σ k` when some vertex has an improving move, and
  `σ k` itself otherwise;
* the next improvement leaves the iterate unchanged exactly when no vertex has an improving move
  for `σ k`. -/
theorem exists_maxStrategyIterate_subdivision (hslope : 0 < slope) (hslope1 : slope < 1)
    (hreward : ∀ edge, installShift start edge < reward edge)
    (hnext : (subdivisionNetwork slope reward start).IsHowardRule 0 next) :
    ∃ choice : ℕ → G.PositionalStrategy, choice 0 = start ∧ ∀ k,
      (subdivisionIterate slope reward start next (k + 1)).1 =
          (fun vertex => some ((choice k).subdivide vertex)) ∧
        (∀ vertex, (subdivisionIterate slope reward start next (k + 1)).2 (Sum.inl vertex) =
          ENNReal.ofReal ((choice k).discountedValue (fun edge => (reward edge : ℝ))
            ((slope : ℝ) ^ 2) vertex)) ∧
        (∀ edge, (subdivisionIterate slope reward start next (k + 1)).2 (Sum.inr edge) =
          ENNReal.ofReal (((reward edge : ℝ) - installShift start edge) / slope +
            slope * (choice k).discountedValue (fun edge => (reward edge : ℝ))
              ((slope : ℝ) ^ 2) (G.target edge))) ∧
        ((∃ vertex, HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
            (choice k) vertex) →
          IsStep (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) (choice k)
            (choice (k + 1))) ∧
        ((∀ vertex, ¬HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
            (choice k) vertex) → choice (k + 1) = choice k) ∧
        ((subdivisionIterate slope reward start next (k + 2)).2 =
            (subdivisionIterate slope reward start next (k + 1)).2 ↔
          ∀ vertex, ¬HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2)
            (choice k) vertex) := by
  have hmono := isMonotone_reverseAffine G.subdivision (fun _ => slope)
    (subdivisionShift slope reward start)
  choose step hstepMap hstepLe hstepEq using
    exists_next_subdivisionValue hslope hslope1 hreward hnext
  have habs2 : |(slope : ℝ) ^ 2| < 1 := by
    rw [abs_pow, abs_of_nonneg slope.coe_nonneg]
    exact pow_lt_one₀ slope.coe_nonneg (by exact_mod_cast hslope1) two_ne_zero
  have hiter : ∀ k, step^[k + 1] start = step (step^[k] start) := fun k =>
    iterate_succ_apply' step k start
  have hstrat : ∀ k, (subdivisionIterate slope reward start next (k + 1)).1 =
      fun vertex => some ((step^[k] start).subdivide vertex) := by
    intro k
    induction k with
    | zero =>
      rw [subdivisionIterate, maxStrategyIterate_succ hmono 0]
      exact next_subdivision_floor hslope hreward hnext
    | succ k ih =>
      rw [subdivisionIterate, maxStrategyIterate_succ hmono (k + 1)]
      change next (subdivisionIterate slope reward start next (k + 1)).1
        (subdivisionIterate slope reward start next (k + 1)).2 = _
      rw [subdivisionIterate_succ_snd hslope hslope1 hreward hnext k ih, ih, hiter]
      exact hstepMap _
  have hval := fun k => subdivisionIterate_succ_snd hslope hslope1 hreward hnext k (hstrat k)
  refine ⟨fun k => step^[k] start, rfl, fun k => ⟨hstrat k, fun vertex => ?_, fun edge => ?_,
    fun ⟨vertex, hvertex⟩ => ?_, fun hnone => ?_, ?_⟩⟩
  · rw [hval k, subdivisionValue, discountedValue_subdivide_inl hslope hslope1 hreward]
  · rw [hval k, subdivisionValue, discountedValue_subdivide_inr hslope hslope1 hreward]
  · simp only [hiter]
    exact ⟨⟨vertex, hvertex⟩, hstepLe _, hstepEq _⟩
  · simp only [hiter]
    exact funext fun vertex => hstepEq _ vertex (hnone vertex)
  · constructor
    · intro heq vertex ⟨edge, hedge, hlt⟩
      -- An improving move strictly raises the iterate at its source.
      set X := (subdivisionIterate slope reward start next (k + 1)).2
      set s := (subdivisionIterate slope reward start next (k + 1)).1
      have hgt : X (Sum.inl vertex) <
          (subdivisionIterate slope reward start next (k + 2)).2 (Sum.inl vertex) := by
        rw [subdivisionIterate, maxStrategyIterate_succ hmono (k + 1)]
        change X (Sum.inl vertex) < (subdivisionNetwork slope reward start).maxStrategyValue 0
          (next s X) X (Sum.inl vertex)
        have hopt := minOptionValue_subdivision_inl (start := start) hslope hslope1 hreward
          (step^[k] start) edge (congrArg Sum.inl hedge)
        rw [← hval k] at hopt
        calc X (Sum.inl vertex)
            = ENNReal.ofReal ((step^[k] start).discountedValue (fun edge => (reward edge : ℝ))
                ((slope : ℝ) ^ 2) vertex) := by
              rw [show X = _ from hval k, subdivisionValue,
                discountedValue_subdivide_inl hslope hslope1 hreward]
          _ < ENNReal.ofReal ((step^[k] start).discountedMoveValue
                (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) edge) :=
              (ENNReal.ofReal_lt_ofReal_iff
                (discountedMoveValue_pos hreward (step^[k] start) edge)).2 hlt
          _ = (subdivisionNetwork slope reward start).minOptionValue 0 X (Sum.inl vertex)
                (some ⟨Sum.inl edge, congrArg Sum.inl hedge⟩) := hopt.symm
          _ ≤ (subdivisionNetwork slope reward start).bellman 0 X (Sum.inl vertex) :=
              minOptionValue_le_bellman X (Sum.inl vertex) _
          _ = (subdivisionNetwork slope reward start).maxStrategyBellman 0 (next s X) X
                (Sum.inl vertex) := by
              rw [maxStrategyBellman_eq_of_isTightMaxStrategy (hnext.isTightMaxStrategy s X)]
          _ ≤ (subdivisionNetwork slope reward start).maxStrategyValue 0 (next s X) X
                (Sum.inl vertex) :=
              maxStrategyBellman_le_maxStrategyValue hmono (next s X) X (Sum.inl vertex)
      rw [heq] at hgt
      exact lt_irrefl _ hgt
    · intro hnone
      have hsame : step^[k + 1] start = step^[k] start := by
        rw [hiter]
        exact funext fun vertex => hstepEq _ vertex (hnone vertex)
      rw [hval (k + 1), hval k, hsame]

/-- **One more improvement than Howard's rule.**  Let `G` be finite and nonempty, with a start
strategy `π`, rewards `r e` above the installing shifts `c e`, and a slope `0 < a < 1`, and let
`next` be Howard's rule for the subdivided network.  Suppose Howard's rule on `G` with discount
`a²` makes `n` forced steps `π = run 0`, …, `run n` and stops at `run n`.  Then strategy iteration
on the subdivided network from the all-floor start takes the subdivision of `run t` after `t + 1`
improvements, with the discounted values of `run t` at the original vertices; it strictly raises
its iterate at each of these `n + 1` improvements; and it is stationary from then on. -/
theorem maxStrategyIterate_subdivision_of_isRun [Nonempty V] (hslope : 0 < slope)
    (hslope1 : slope < 1) (hreward : ∀ edge, installShift start edge < reward edge)
    (hnext : (subdivisionNetwork slope reward start).IsHowardRule 0 next)
    {run : ℕ → G.PositionalStrategy} {n : ℕ} (hrun0 : run 0 = start)
    (hrun : IsRun (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) run n)
    (hforced : ∀ t < n,
      IsForcedStep (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) (run t) (run (t + 1)))
    (hstop : ∀ vertex,
      ¬HasImprovingMove (fun edge => (reward edge : ℝ)) ((slope : ℝ) ^ 2) (run n) vertex) :
    (∀ t ≤ n, (subdivisionIterate slope reward start next (t + 1)).1 =
        (fun vertex => some ((run t).subdivide vertex)) ∧
      ∀ vertex, (subdivisionIterate slope reward start next (t + 1)).2 (Sum.inl vertex) =
        ENNReal.ofReal ((run t).discountedValue (fun edge => (reward edge : ℝ))
          ((slope : ℝ) ^ 2) vertex)) ∧
    (∀ k ≤ n, (subdivisionIterate slope reward start next k).2 <
      (subdivisionIterate slope reward start next (k + 1)).2) ∧
    ∀ k, subdivisionIterate slope reward start next (n + 1 + k) =
      subdivisionIterate slope reward start next (n + 1) := by
  have hmono := isMonotone_reverseAffine G.subdivision (fun _ => slope)
    (subdivisionShift slope reward start)
  have habs2 : |(slope : ℝ) ^ 2| < 1 := by
    rw [abs_pow, abs_of_nonneg slope.coe_nonneg]
    exact pow_lt_one₀ slope.coe_nonneg (by exact_mod_cast hslope1) two_ne_zero
  obtain ⟨choice, hchoice0, hchoice⟩ :=
    exists_maxStrategyIterate_subdivision hslope hslope1 hreward hnext
  have heq : ∀ t ≤ n, choice t = run t := by
    intro t
    induction t with
    | zero => exact fun _ => hchoice0.trans hrun0.symm
    | succ t ih =>
      intro ht
      have ht' : t < n := ht
      have hprev := ih ht'.le
      have hstep := (hchoice t).2.2.2.1 (by
        rw [hprev]
        exact (hrun t ht').exists_hasImprovingMove)
      rw [hprev] at hstep
      exact hstep.eq_of_isForcedStep (hrun t ht') (hforced t ht')
  refine ⟨fun t ht => ?_, fun k hk => ?_, ?_⟩
  · rw [← heq t ht]
    exact ⟨(hchoice t).1, (hchoice t).2.1⟩
  · refine lt_of_le_of_ne (monotone_maxStrategyIterate hmono (Nat.le_succ k)) fun hk' => ?_
    rcases k with _ | t
    · -- The installing improvement raises every original vertex above `0`.
      obtain ⟨vertex⟩ := ‹Nonempty V›
      have h1 := congrFun hk' (Sum.inl vertex)
      rw [(hchoice 0).2.1 vertex] at h1
      change (0 : ℝ≥0∞) = _ at h1
      have hpos : 0 < (choice 0).discountedValue (fun edge => (reward edge : ℝ))
          ((slope : ℝ) ^ 2) vertex := by
        rw [← discountedMoveValue_self habs2]
        exact discountedMoveValue_pos hreward _ _
      exact (ENNReal.ofReal_pos.2 hpos).ne h1
    · have ht : t < n := hk
      have himp := (hrun t ht).exists_hasImprovingMove
      rw [← heq t ht.le] at himp
      obtain ⟨vertex, hvertex⟩ := himp
      exact ((hchoice t).2.2.2.2.2.1 hk'.symm) vertex hvertex
  · have hnone : ∀ vertex, ¬HasImprovingMove (fun edge => (reward edge : ℝ))
        ((slope : ℝ) ^ 2) (choice n) vertex := by
      rw [heq n le_rfl]
      exact hstop
    have hsame : choice (n + 1) = choice n := (hchoice n).2.2.2.2.1 hnone
    have hfix : subdivisionIterate slope reward start next (n + 1 + 1) =
        subdivisionIterate slope reward start next (n + 1) := by
      refine Prod.ext ?_ ((hchoice n).2.2.2.2.2.2 hnone)
      rw [(hchoice (n + 1)).1, (hchoice n).1, hsame]
    have hF : ∀ m, subdivisionIterate slope reward start next (m + 1) =
        (fun p : MaxStrategy G.subdivision.reverse × (V ⊕ E → ℝ≥0∞) =>
          (next p.1 p.2, (subdivisionNetwork slope reward start).maxStrategyValue 0
            (next p.1 p.2) p.2)) (subdivisionIterate slope reward start next m) := fun m =>
      maxStrategyIterate_succ hmono m
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hF, ih, ← hF, hfix]

end Simulation


end Transport

end Maths
