/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedPerturbation
public import Maths.Networks.StrategyIteration.DiscountedSubdivision
public import Maths.Networks.AffineMobiusConjugation

/-!
# The gated two-ring instance: an exponential run of strategy iteration

This file carries the run of the lexicographic rule on the gated two-ring instance
(`Maths.HowardGated.lexRunData`) to the library's strategy iteration
(`Maths.Transport.maxStrategyIterate`) on a network of affine edge maps, with explicit rational
coefficients.  Write `Q = d 2^(d+1)`, in whose units the weights are integers, and `N = 55d` for
the number of vertices.

* **One perturbation.**  For the perturbation `δ = 1 / R` with `R = 1000 Q N³`
  (`Maths.HowardGated.tiePerturbation`), which is `1 / (1000 N³)` in units of `1/Q`, at every
  vertex of every strategy of the run the move of the next strategy, and at the last strategy its
  own move, lexicographically dominates every other move
  (`Maths.HowardGated.lexDominates_perturbedWeight`).  The perturbed weights lie in
  `(1 / (Q R)) ℤ` and are at most `256 d + 1` in absolute value
  (`Maths.HowardGated.exists_int_mul_perturbedWeight`,
  `Maths.HowardGated.abs_perturbedWeight_le`).
* **One discount.**  So for every discount `0 < γ < 1` with `(1 - γ) T < 2`, for the discount
  scale `T = 50 Q R N³ (256 d + 1) = 50000 Q² N⁶ (256 d + 1)`
  (`Maths.HowardGated.discountScale`, `Maths.HowardGated.discountScale_eq`), the strategies of
  the run form a run of Howard's rule for the deterministic discounted problem, made of forced
  steps, that stops at its last strategy (`Maths.HowardGated.isRun_perturbedWeight_of_lt`, from
  `Maths.HowardIteration.isRun_of_lexDominates_of_int`).
* **One common shift.**  Adding a constant to every weight changes no step of Howard's rule
  (`Maths.DiscountedHoward.isRun_add_const_iff`), so the rewards can be taken as
  `w + δχ + 256 d + 4`, above `2` and above the installing shifts
  (`Maths.HowardGated.explicitReward`): fractions `k / (Q R)` with natural numbers
  `k ≤ Q R (512 d + 5)` (`Maths.HowardGated.exists_nat_explicitReward`).
* **The installation.**  On the subdivided network (`Maths.Transport.subdivisionNetwork`) of
  slope `a = 1 - 1 / T` (`Maths.HowardGated.explicitSlope`), whose square `γ = a²` satisfies
  `(1 - γ) T < 2`, strategy iteration from the all-floor start makes one installing improvement and
  then follows Howard's rule (`Maths.Transport.maxStrategyIterate_subdivision_of_isRun`).

Hence for every `d ≥ 2` and every improvement rule satisfying Howard's rule
(`Maths.Transport.IsHowardRule`), strategy iteration from the all-floor start strictly raises its
iterate exactly `6 · 2^d + 4` times and is stationary from then on
(`Maths.HowardGated.subdivisionIterate_explicit`).  The network has `209d` vertices and `308d`
edges (`Maths.HowardGated.card_subdivision_vertex`, `Maths.HowardGated.card_subdivision_edge`),
every shift is positive and every slope is `1 - 1/T`.  Every coefficient is a rational number
whose numerator and denominator are explicit products of powers of `2`, `d` and constants, of
`2d + O(log d)` bits for the slope and the rewards.

**Strictly concave Möbius maps.**  The affine maps keep a box `[0, S]` with `S (1 - a) > b_e` on
every edge, here `S = T (1024 d + 10) + 1` (`Maths.HowardGated.conjugateBox`,
`Maths.HowardGated.subdivisionShift_lt_conjugateBox`), and the Möbius chart `x ↦ x / (1 - λ x)`
with `λ = 1 / (2S)` conjugates them into nonnegative Möbius maps, strictly increasing and strictly
concave on `[0, ∞)` (`Maths.Transport.chartConjugate`), whose matrices have positive entries and
positive determinant (`Maths.HowardGated.affineConjMatrix_pos_of_box`) and so are positive
multiples of Riccati matrices `!![r g, r q; g, q + r]` (`Maths.Transport.exists_riccati_of_pos`),
with rational `g, q, r` here (`Maths.HowardGated.exists_rat_riccati_explicit`).  On the box the
chart preserves every comparison of options and commutes with evaluation
(`Maths.Transport.maxStrategyIterate_chartConjugate`), so every improvement rule satisfying
Howard's rule for the conjugate network (`Maths.HowardGated.conjugateNetwork`) yields, through the
chart, one for the affine network, with the same run (`Maths.HowardGated.conjugateIterate_of_box`):
strategy iteration on the conjugate network also strictly raises its iterate exactly `6 · 2^d + 4`
times and is stationary from then on (`Maths.HowardGated.conjugateIterate_explicit`).

## Main definitions

* `Maths.HowardGated.tiePerturbation`, `Maths.HowardGated.perturbationScale`: the perturbation
  `δ = 1 / R`.
* `Maths.HowardGated.discountScale`: the discount scale `T`.
* `Maths.HowardGated.explicitSlope`, `Maths.HowardGated.explicitReward`: the slope `1 - 1/T` and
  the rewards of the subdivided network.
* `Maths.HowardGated.conjugateBox`: the box `S` of the conjugation.
* `Maths.HowardGated.conjugateNetwork`, `Maths.HowardGated.conjugateIterate`: the conjugate network
  of the subdivided network, and strategy iteration on it from the all-floor start.

## Main results

* `Maths.HowardGated.card_subdivision_vertex`, `Maths.HowardGated.card_subdivision_edge`: the
  subdivided network has `209d` vertices and `308d` edges.
* `Maths.HowardGated.isRun_perturbedWeight_of_lt`: **one perturbation and every discount with
  `(1 - γ) T < 2`** give a forced run of Howard's rule on the discounted problem;
  `Maths.HowardGated.eventually_isRun_perturbedWeight` is its form for discounts close to `1`.
* `Maths.HowardGated.exists_nat_explicitReward`, `Maths.HowardGated.coe_explicitSlope`,
  `Maths.HowardGated.discountScale_eq`: the sizes of the coefficients.
* `Maths.HowardGated.subdivisionIterate_explicit`: **the strategy-iteration lower bound with
  explicit rational coefficients**; `Maths.HowardGated.exists_subdivisionIterate` is its existence
  form.
* `Maths.HowardGated.conjugateIterate_explicit` and
  `Maths.HowardGated.exists_rat_riccati_explicit`: **the same on strictly concave Möbius maps**,
  with rational Riccati parameters; `Maths.HowardGated.exists_conjugateIterate` is its existence
  form.

## Tags

strategy iteration, policy iteration, Howard's algorithm, lower bound, exponential run,
discounted problem, subdivision, Riccati map, Möbius map
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Filter Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration Transport
open scoped Topology NNReal ENNReal

variable {d : ℕ}

/-- **The subdivided network has `209d` vertices.** -/
theorem card_subdivision_vertex : Fintype.card (Vertex d ⊕ Move d) = 209 * d := by
  rw [Fintype.card_sum, card_vertex, card_move]
  ring

/-- **The subdivided network has `308d` edges.** -/
theorem card_subdivision_edge : Fintype.card (Move d ⊕ Move d) = 308 * d := by
  rw [Fintype.card_sum, card_move]
  ring

/-! ### An explicit perturbation and an explicit discount -/

variable (d) in
/-- The scale `R = 1000 Q (55d)³` of the perturbation, for `Q = d 2^(d+1)`. -/
def perturbationScale : ℕ :=
  1000 * gatedScale d * (55 * d) ^ 3

variable (d) in
/-- The perturbation `δ = 1 / (1000 Q (55d)³)`.  In units of `1/Q`, in which the weights are
integers, it is `1 / (1000 N³)` for the `N = 55d` vertices. -/
def tiePerturbation : ℝ :=
  (perturbationScale d : ℝ)⁻¹

variable (d) in
/-- The discount scale `T = 50 Q R (55d)³ (256d + 1)`: the discounts `γ` with `(1 - γ) T < 2`
serve the whole run. -/
def discountScale : ℕ :=
  50 * (gatedScale d * perturbationScale d) * (55 * d) ^ 3 * (256 * d + 1)

theorem gatedScale_pos' (hd : d ≠ 0) : 0 < gatedScale d := by
  unfold gatedScale
  have := Nat.pos_of_ne_zero hd
  positivity

theorem perturbationScale_pos (hd : d ≠ 0) : 0 < perturbationScale d := by
  unfold perturbationScale
  have := gatedScale_pos' hd
  have := Nat.pos_of_ne_zero hd
  positivity

/-- The discount scale in closed form: `T = 50000 Q² (55d)⁶ (256d + 1)`, of `2d + O(log d)`
bits. -/
theorem discountScale_eq :
    discountScale d = 50000 * gatedScale d ^ 2 * (55 * d) ^ 6 * (256 * d + 1) := by
  unfold discountScale perturbationScale
  ring

theorem tiePerturbation_pos (hd : d ≠ 0) : 0 < tiePerturbation d :=
  inv_pos.2 (by exact_mod_cast perturbationScale_pos hd)

/-- The perturbation meets the hypothesis of `Maths.HowardGated.lexDominates_perturbedWeight`. -/
theorem tiePerturbation_mul_lt (hd : d ≠ 0) :
    tiePerturbation d * (30 * gatedScale d * (55 * d) ^ 2) < 1 := by
  have hQ : (0 : ℝ) < gatedScale d := gatedScale_pos hd
  have hN : (1 : ℝ) ≤ 55 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
    linarith
  have hR : (0 : ℝ) < perturbationScale d := by exact_mod_cast perturbationScale_pos hd
  rw [tiePerturbation, inv_mul_lt_iff₀ hR, mul_one, perturbationScale]
  push_cast
  have h1 : (0 : ℝ) < gatedScale d * (55 * d) ^ 2 := by positivity
  nlinarith

/-- The perturbation is at most `1 / 1000`. -/
theorem tiePerturbation_le (hd : d ≠ 0) : tiePerturbation d ≤ 1 / 1000 := by
  have hQ : (1 : ℝ) ≤ gatedScale d := by exact_mod_cast gatedScale_pos' hd
  have hN : (1 : ℝ) ≤ 55 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
    linarith
  rw [tiePerturbation, perturbationScale, one_div]
  push_cast
  apply inv_anti₀ (by norm_num)
  have : (1 : ℝ) ≤ (55 * d) ^ 3 := one_le_pow₀ hN
  nlinarith

/-- The perturbed weights lie in `(1 / (Q R)) ℤ`. -/
theorem exists_int_mul_perturbedWeight (hd : d ≠ 0) (e : Move d) :
    ∃ z : ℤ, ((gatedScale d * perturbationScale d : ℕ) : ℝ) *
      perturbedWeight d (tiePerturbation d) e = z := by
  obtain ⟨z, hz⟩ := exists_int_gatedScale_mul_weight hd e
  obtain ⟨c, hc⟩ := exists_int_tieWeight (d := d) e
  have hR : (perturbationScale d : ℝ) ≠ 0 := by exact_mod_cast (perturbationScale_pos hd).ne'
  refine ⟨perturbationScale d * z + gatedScale d * c, ?_⟩
  rw [perturbedWeight, tiePerturbation, hc]
  push_cast
  rw [← hz]
  field_simp

/-- The perturbed weights are at most `256 d + 1` in absolute value. -/
theorem abs_perturbedWeight_le (hd : d ≠ 0) (e : Move d) :
    |perturbedWeight d (tiePerturbation d) e| ≤ 256 * d + 1 := by
  have h1 := abs_weight_le hd e
  have h2 := abs_tieWeight_le (d := d) e
  have h3 := tiePerturbation_le hd
  have h4 := tiePerturbation_pos hd
  rw [perturbedWeight]
  calc |weight d e + tiePerturbation d * tieWeight d e|
      ≤ |weight d e| + tiePerturbation d * |tieWeight d e| := by
        rw [← abs_of_pos h4, ← abs_mul, abs_of_pos h4]
        exact abs_add_le _ _
    _ ≤ 256 * d + 1 / 1000 * 5 := by gcongr
    _ ≤ 256 * d + 1 := by linarith

/-- **One perturbation and one explicit discount.**  Let `d ≥ 2`.  For the perturbation
`δ = 1 / (1000 Q (55d)³)` and every discount `0 < γ < 1` with `(1 - γ) T < 2`, for the discount
scale `T = 50 Q R (55d)³ (256d + 1)`, the strategies of the run of the lexicographic rule form a
run of Howard's rule of `6 · 2^d + 3` forced steps for the discounted problem with the perturbed
weights, and no vertex has an improving move at the last strategy. -/
theorem isRun_perturbedWeight_of_lt (hd : 2 ≤ d) {discount : ℝ} (hpos : 0 < discount)
    (hlt : discount < 1) (hclose : (1 - discount) * discountScale d < 2) :
    DiscountedHoward.IsRun (perturbedWeight d (tiePerturbation d)) discount
        (fun t => (lexRunData d t).1) (6 * 2 ^ d + 3) ∧
      (∀ t < 6 * 2 ^ d + 3, DiscountedHoward.IsForcedStep (perturbedWeight d (tiePerturbation d))
        discount (lexRunData d t).1 (lexRunData d (t + 1)).1) ∧
      ∀ vertex, ¬DiscountedHoward.HasImprovingMove (perturbedWeight d (tiePerturbation d))
        discount (lexRunData d (6 * 2 ^ d + 3)).1 vertex := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨mean, bias, hpair, hstep, hstop⟩ :=
    lexDominates_perturbedWeight hd (tiePerturbation_pos hd0) (tiePerturbation_mul_lt hd0)
  have hW1 : (1 : ℝ) ≤ 256 * d + 1 := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hclose' : (1 - discount) * (25 * ((gatedScale d * perturbationScale d : ℕ) : ℝ) *
      Fintype.card (Vertex d) ^ 3 * (256 * d + 1)) < 1 := by
    rw [card_vertex]
    have : (discountScale d : ℝ) = 2 * (25 * ((gatedScale d * perturbationScale d : ℕ) : ℝ) *
        ((55 * d : ℕ) : ℝ) ^ 3 * (256 * d + 1)) := by
      rw [discountScale]
      push_cast
      ring
    rw [this] at hclose
    linarith
  rw [← runLength_eq]
  exact isRun_of_lexDominates_of_int (choice := fun t => (lexRunData d t).1) hpair hstep hstop
    (fun t ht => (isLexStep_lexRun hd ht).1.ne (isMeanBias_lexRun hd0 ht.le))
    (Nat.mul_pos (gatedScale_pos' hd0) (perturbationScale_pos hd0))
    (exists_int_mul_perturbedWeight hd0) (abs_perturbedWeight_le hd0) hW1 hpos hlt hclose'

/-- **One perturbation and one discount.**  Let `d ≥ 2`.  For some perturbation `δ > 0` and
every discount close enough to `1`, the strategies of the run of the lexicographic rule form a run
of Howard's rule of `6 · 2^d + 3` forced steps for the discounted problem with the perturbed
weights, and no vertex has an improving move at the last strategy. -/
theorem eventually_isRun_perturbedWeight (hd : 2 ≤ d) :
    ∃ δ > 0, ∀ᶠ discount in 𝓝[<] 1,
      DiscountedHoward.IsRun (perturbedWeight d δ) discount (fun t => (lexRunData d t).1)
          (6 * 2 ^ d + 3) ∧
        (∀ t < 6 * 2 ^ d + 3, DiscountedHoward.IsForcedStep (perturbedWeight d δ) discount
          (lexRunData d t).1 (lexRunData d (t + 1)).1) ∧
        ∀ vertex, ¬DiscountedHoward.HasImprovingMove (perturbedWeight d δ) discount
          (lexRunData d (6 * 2 ^ d + 3)).1 vertex := by
  have hd0 : d ≠ 0 := by omega
  have hT : (0 : ℝ) < discountScale d := by
    rw [discountScale_eq]
    have := gatedScale_pos' hd0
    have := Nat.pos_of_ne_zero hd0
    positivity
  refine ⟨tiePerturbation d, tiePerturbation_pos hd0, ?_⟩
  have hmem : Set.Ioo (max (0 : ℝ) (1 - 2 / (discountScale d : ℝ))) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (by have := div_pos two_pos hT; linarith))
  filter_upwards [hmem] with discount hdiscount
  have h0 := (le_max_left _ _).trans_lt hdiscount.1
  have h1 := (le_max_right _ _).trans_lt hdiscount.1
  refine isRun_perturbedWeight_of_lt hd h0 hdiscount.2 ?_
  have : 1 - discount < 2 / (discountScale d : ℝ) := by linarith
  rwa [lt_div_iff₀ hT] at this

/-! ### The subdivided network with explicit coefficients -/

variable (d) in
/-- The slope `a = 1 - 1 / T` of the subdivided network, for the discount scale `T`. -/
def explicitSlope : ℝ≥0 :=
  1 - (discountScale d : ℝ≥0)⁻¹

variable (d) in
/-- The rewards `w + δχ + 256 d + 4` of the moves: the perturbed weights shifted above `2`. -/
def explicitReward (e : Move d) : ℝ≥0 :=
  Real.toNNReal (perturbedWeight d (tiePerturbation d) e + (256 * d + 4))

theorem two_le_discountScale (hd : d ≠ 0) : 2 ≤ discountScale d := by
  rw [discountScale_eq]
  have := gatedScale_pos' hd
  have := Nat.pos_of_ne_zero hd
  have : 1 ≤ gatedScale d ^ 2 * (55 * d) ^ 6 * (256 * d + 1) := Nat.one_le_iff_ne_zero.2
    (by positivity)
  nlinarith

/-- The slope is `1 - 1 / T`. -/
theorem coe_explicitSlope (hd : d ≠ 0) :
    (explicitSlope d : ℝ) = 1 - (discountScale d : ℝ)⁻¹ := by
  have hT : (1 : ℝ≥0) ≤ discountScale d := by
    exact_mod_cast (show 1 ≤ discountScale d by have := two_le_discountScale hd; omega)
  rw [explicitSlope, NNReal.coe_sub (inv_le_one_of_one_le₀ hT), NNReal.coe_one, NNReal.coe_inv,
    NNReal.coe_natCast]

theorem half_le_explicitSlope (hd : d ≠ 0) : (1 / 2 : ℝ) ≤ explicitSlope d := by
  rw [coe_explicitSlope hd]
  have hT : (2 : ℝ) ≤ discountScale d := by exact_mod_cast two_le_discountScale hd
  have : (discountScale d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hT
  linarith

theorem explicitSlope_pos (hd : d ≠ 0) : 0 < explicitSlope d := by
  have := half_le_explicitSlope hd
  have : (0 : ℝ) < explicitSlope d := by linarith
  exact_mod_cast this

theorem explicitSlope_lt_one (hd : d ≠ 0) : explicitSlope d < 1 := by
  have h : (explicitSlope d : ℝ) < 1 := by
    rw [coe_explicitSlope hd]
    have : (0 : ℝ) < (discountScale d : ℝ)⁻¹ := inv_pos.2 (by
      exact_mod_cast (show 0 < discountScale d by have := two_le_discountScale hd; omega))
    linarith
  exact_mod_cast h

/-- The discount `a²` meets the hypothesis of `Maths.HowardGated.isRun_perturbedWeight_of_lt`. -/
theorem one_sub_sq_explicitSlope_mul_lt (hd : d ≠ 0) :
    (1 - (explicitSlope d : ℝ) ^ 2) * discountScale d < 2 := by
  rw [coe_explicitSlope hd]
  have hT : (0 : ℝ) < discountScale d := by
    exact_mod_cast (show 0 < discountScale d by have := two_le_discountScale hd; omega)
  have : (1 - (1 - (discountScale d : ℝ)⁻¹) ^ 2) * discountScale d =
      2 - (discountScale d : ℝ)⁻¹ := by
    field_simp
    ring
  rw [this]
  linarith [inv_pos.2 hT]

/-- The rewards are the perturbed weights plus `256 d + 4`. -/
theorem coe_explicitReward (hd : d ≠ 0) (e : Move d) :
    (explicitReward d e : ℝ) = perturbedWeight d (tiePerturbation d) e + (256 * d + 4) :=
  Real.coe_toNNReal _ (by linarith [(abs_le.1 (abs_perturbedWeight_le hd e)).1])

theorem two_lt_explicitReward (hd : d ≠ 0) (e : Move d) : 2 < explicitReward d e := by
  have h : (2 : ℝ) < explicitReward d e := by
    rw [coe_explicitReward hd]
    linarith [(abs_le.1 (abs_perturbedWeight_le hd e)).1]
  exact_mod_cast h

/-- **The rewards are fractions of bounded size**: `Q R r = k` for a natural number
`k ≤ Q R (512 d + 5)`. -/
theorem exists_nat_explicitReward (hd : d ≠ 0) (e : Move d) :
    ∃ k : ℕ, ((gatedScale d * perturbationScale d : ℕ) : ℝ) * explicitReward d e = k ∧
      k ≤ gatedScale d * perturbationScale d * (512 * d + 5) := by
  obtain ⟨z, hz⟩ := exists_int_mul_perturbedWeight hd e
  set QR := gatedScale d * perturbationScale d
  have hQR : (0 : ℝ) < QR := by
    exact_mod_cast Nat.mul_pos (gatedScale_pos' hd) (perturbationScale_pos hd)
  have heq : (QR : ℝ) * explicitReward d e = ((z + QR * (256 * d + 4) : ℤ) : ℝ) := by
    rw [coe_explicitReward hd]
    push_cast
    rw [← hz]
    ring
  have hnonneg : 0 ≤ z + QR * (256 * d + 4) := by
    have : (0 : ℝ) ≤ ((z + QR * (256 * d + 4) : ℤ) : ℝ) := by
      rw [← heq]
      positivity
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnonneg
  refine ⟨k, by rw [heq, hk]; rfl, ?_⟩
  have hle : (QR : ℝ) * explicitReward d e ≤ QR * (512 * d + 5) := by
    rw [coe_explicitReward hd]
    have := (abs_le.1 (abs_perturbedWeight_le hd e)).2
    exact mul_le_mul_of_nonneg_left (by linarith) hQR.le
  rw [heq, hk] at hle
  push_cast at hle
  exact_mod_cast hle

/-- **The strategy-iteration lower bound with explicit coefficients.**  Let `d ≥ 2`.  On the
subdivided network of the gated two-ring instance with the slope `a = 1 - 1 / T` and the rewards
`w + δχ + 256 d + 4`, for `δ = 1 / (1000 Q (55d)³)` and the discount scale
`T = 50000 Q² (55d)⁶ (256d + 1)`, with `Q = d 2^(d+1)`, every shift is positive, and for every
improvement rule satisfying Howard's rule, strategy iteration from the all-floor start strictly
raises its iterate at each of its first `6 · 2^d + 4` improvements and is stationary from then on.
The slope is `1 - 1/T`, and the rewards are fractions `k / (Q R)` with natural numbers
`k ≤ Q R (512 d + 5)` (`Maths.HowardGated.exists_nat_explicitReward`). -/
theorem subdivisionIterate_explicit (hd : 2 ≤ d) :
    0 < explicitSlope d ∧ explicitSlope d < 1 ∧ (∀ e, 2 < explicitReward d e) ∧
      (∀ e, 0 < subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (subdivisionNetwork (explicitSlope d) (explicitReward d) (startStrategy d)).IsHowardRule 0
            next →
          (∀ k < 6 * 2 ^ d + 4, (subdivisionIterate (explicitSlope d) (explicitReward d)
              (startStrategy d) next k).2 <
            (subdivisionIterate (explicitSlope d) (explicitReward d) (startStrategy d) next
              (k + 1)).2) ∧
          ∀ k, subdivisionIterate (explicitSlope d) (explicitReward d) (startStrategy d) next
              (6 * 2 ^ d + 4 + k) =
            subdivisionIterate (explicitSlope d) (explicitReward d) (startStrategy d) next
              (6 * 2 ^ d + 4) := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Vertex d) := ⟨.headGate ⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  set slope := explicitSlope d
  set reward := explicitReward d
  have hslope := explicitSlope_pos hd0
  have hslope1 := explicitSlope_lt_one hd0
  have hreward2 := two_lt_explicitReward hd0
  have hfun : (fun e => (reward e : ℝ)) = fun e =>
      perturbedWeight d (tiePerturbation d) e + (256 * d + 4) :=
    funext (coe_explicitReward hd0)
  have hs : (0 : ℝ) < slope := by exact_mod_cast hslope
  have hs1 : (slope : ℝ) < 1 := by exact_mod_cast hslope1
  have hγ0 : 0 < (slope : ℝ) ^ 2 := by positivity
  have hγ1 : (slope : ℝ) ^ 2 < 1 := by nlinarith
  have habs : |(slope : ℝ) ^ 2| < 1 := by rwa [abs_of_pos hγ0]
  obtain ⟨h1, h2, h3⟩ := isRun_perturbedWeight_of_lt hd hγ0 hγ1
    (one_sub_sq_explicitSlope_mul_lt hd0)
  have hdisc : DiscountedHoward.IsRun (fun e => (reward e : ℝ)) ((slope : ℝ) ^ 2)
        (fun t => (lexRunData d t).1) (runLength d) ∧
      (∀ t < runLength d, DiscountedHoward.IsForcedStep (fun e => (reward e : ℝ))
        ((slope : ℝ) ^ 2) (lexRunData d t).1 (lexRunData d (t + 1)).1) ∧
      ∀ vertex, ¬DiscountedHoward.HasImprovingMove (fun e => (reward e : ℝ)) ((slope : ℝ) ^ 2)
        (lexRunData d (runLength d)).1 vertex := by
    rw [hfun, runLength_eq, DiscountedHoward.isRun_add_const_iff habs]
    refine ⟨h1, fun t ht => (DiscountedHoward.isForcedStep_add_const_iff habs _ _ _).2
      (h2 t ht), fun vertex => ?_⟩
    rw [DiscountedHoward.hasImprovingMove_add_const_iff habs]
    exact h3 vertex
  have hshift : ∀ e, installShift (startStrategy d) e < reward e :=
    installShift_lt_of_two_lt hreward2
  refine ⟨hslope, hslope1, hreward2, subdivisionShift_pos hslope hshift, fun next hnext => ?_⟩
  obtain ⟨-, hraise, hstat⟩ := maxStrategyIterate_subdivision_of_isRun hslope hslope1 hshift
    hnext (run := fun t => (lexRunData d t).1) lexRunData_zero hdisc.1 hdisc.2.1 hdisc.2.2
  rw [runLength_eq] at hraise hstat
  exact ⟨fun k hk => hraise k (by omega), hstat⟩

/-- **The strategy-iteration lower bound.**  Let `d ≥ 2`.  There are a slope `0 < a < 1` and
rewards above `2` on the moves of the gated two-ring instance such that every shift of the
subdivided network, installing the start strategy, is positive, and for every improvement rule
satisfying Howard's rule, strategy iteration on the subdivided network from the all-floor start
strictly raises its iterate at each of its first `6 · 2^d + 4` improvements and is stationary from
then on.  Explicit values are given in `Maths.HowardGated.subdivisionIterate_explicit`. -/
theorem exists_subdivisionIterate (hd : 2 ≤ d) :
    ∃ (slope : ℝ≥0) (reward : Move d → ℝ≥0), 0 < slope ∧ slope < 1 ∧ (∀ e, 2 < reward e) ∧
      (∀ e, 0 < subdivisionShift slope reward (startStrategy d) e) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (subdivisionNetwork slope reward (startStrategy d)).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (subdivisionIterate slope reward (startStrategy d) next k).2 <
            (subdivisionIterate slope reward (startStrategy d) next (k + 1)).2) ∧
          ∀ k, subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4 + k) =
            subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4) :=
  ⟨explicitSlope d, explicitReward d, subdivisionIterate_explicit hd⟩

/-! ### Strictly concave Möbius maps -/

variable (d) in
/-- The conjugate network of the subdivided network of the instance by the Möbius chart of rate
`λ` (`Maths.Transport.chartConjugate`): its edge maps are Möbius maps. -/
abbrev conjugateNetwork (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ) :
    Transport (graph d).subdivision.reverse fun _ => ℝ≥0∞ :=
  chartConjugate (graph d).subdivision rate (fun _ => slope)
    (subdivisionShift slope reward (startStrategy d))

variable (d) in
/-- Strategy iteration on the conjugate network with lower data `0`, from the all-floor start. -/
abbrev conjugateIterate (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ)
    (next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
      MaxStrategy (graph d).subdivision.reverse) :
    ℕ → MaxStrategy (graph d).subdivision.reverse × (Vertex d ⊕ Move d → ℝ≥0∞) :=
  (conjugateNetwork d slope reward rate).maxStrategyIterate (isMonotone_chartConjugate _ _ _ _) 0
    next (fun _ => none, 0)

/-- On a box `S` with `0 < b < (1 - a) S`, the conjugate matrix of rate `1 / (2S)` has positive
entries off the lower right corner and a positive determinant. -/
theorem affineConjMatrix_pos_of_box {slope shift S : ℝ} (hslope : 0 < slope) (hshift : 0 < shift)
    (hS : 0 < S) (hlt : shift < (1 - slope) * S) :
    0 < affineConjMatrix (2 * S)⁻¹ slope shift 0 0 ∧
      0 < affineConjMatrix (2 * S)⁻¹ slope shift 0 1 ∧
      0 < affineConjMatrix (2 * S)⁻¹ slope shift 1 0 ∧
      affineConjMatrix (2 * S)⁻¹ slope shift 0 1 * affineConjMatrix (2 * S)⁻¹ slope shift 1 0 <
        affineConjMatrix (2 * S)⁻¹ slope shift 0 0 *
          affineConjMatrix (2 * S)⁻¹ slope shift 1 1 := by
  set rate : ℝ := (2 * S)⁻¹ with hrate_def
  have hrate : 0 < rate := by positivity
  obtain ⟨e00, e01, e10, -⟩ := affineConjMatrix_apply (rate := rate) (slope := slope)
    (shift := shift)
  have hrb : rate * shift < 1 - slope := by
    have h1' : rate * shift < rate * ((1 - slope) * S) := mul_lt_mul_of_pos_left hlt hrate
    have h2' : rate * ((1 - slope) * S) = (1 - slope) / 2 := by
      rw [hrate_def]
      field_simp
    have : 0 < 1 - slope := by
      have := hshift.trans hlt
      exact (pos_of_mul_pos_left this hS.le)
    linarith
  have hdet := det_affineConjMatrix (rate := rate) (slope := slope) (shift := shift)
  rw [Matrix.det_fin_two] at hdet
  refine ⟨?_, ?_, ?_, by linarith⟩
  · rw [e00]
    positivity
  · rw [e01]
    exact hshift
  · rw [e10]
    exact mul_pos hrate (by linarith)

open ConcaveCrossing in
/-- **Conjugating the subdivided network on a box.**  Let a slope `0 < a < 1` and rewards give
positive shifts on the subdivided network, on which every improvement rule satisfying Howard's
rule strictly raises the iterate at each of the first `6 · 2^d + 4` improvements and is stationary
from then on, and let `S > 0` exceed every shift divided by `1 - a`.  With the rate
`λ = 1 / (2S)`, every edge map of the conjugate network is a nonnegative Möbius map, strictly
increasing and strictly concave on `[0, ∞)`, and the Riccati map of a matrix
`!![r g, r q; g, q + r]` with `g, q, r > 0`, and strategy iteration on the conjugate network makes
the same run. -/
theorem conjugateIterate_of_box {slope : ℝ≥0} {reward : Move d → ℝ≥0} (hslope : 0 < slope)
    (hslope1 : slope < 1) (hshift : ∀ e, 0 < subdivisionShift slope reward (startStrategy d) e)
    (hrun : ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (subdivisionNetwork slope reward (startStrategy d)).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (subdivisionIterate slope reward (startStrategy d) next k).2 <
            (subdivisionIterate slope reward (startStrategy d) next (k + 1)).2) ∧
          ∀ k, subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4 + k) =
            subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4))
    {S : ℝ} (hS0 : 0 < S)
    (hlt : ∀ e, (subdivisionShift slope reward (startStrategy d) e : ℝ) < (1 - slope) * S) :
    (∀ e, IsNonnegMobius (affineConjMatrix (2 * S)⁻¹ slope
          (subdivisionShift slope reward (startStrategy d) e)) ∧
        StrictMonoOn (mobius (affineConjMatrix (2 * S)⁻¹ slope
          (subdivisionShift slope reward (startStrategy d) e))) (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) (mobius (affineConjMatrix (2 * S)⁻¹ slope
          (subdivisionShift slope reward (startStrategy d) e))) ∧
        ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
          mobius (affineConjMatrix (2 * S)⁻¹ slope
            (subdivisionShift slope reward (startStrategy d) e)) =
            mobius !![r * g, r * q; g, q + r]) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (conjugateNetwork d slope reward (2 * S)⁻¹).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (conjugateIterate d slope reward (2 * S)⁻¹ next k).2 <
            (conjugateIterate d slope reward (2 * S)⁻¹ next (k + 1)).2) ∧
          ∀ k, conjugateIterate d slope reward (2 * S)⁻¹ next (6 * 2 ^ d + 4 + k) =
            conjugateIterate d slope reward (2 * S)⁻¹ next (6 * 2 ^ d + 4) := by
  classical
  set shift := subdivisionShift slope reward (startStrategy d) with hshift_def
  have h1 : (0 : ℝ) < 1 - slope := by
    have : (slope : ℝ) < 1 := by exact_mod_cast hslope1
    linarith
  have hbox : ∀ e, ((fun _ => slope) e : ℝ) * S + shift e ≤ S := fun e => by
    have := hlt e
    simp only
    nlinarith
  have hlower : ∀ v, ((0 : Vertex d ⊕ Move d → ℝ≥0) v : ℝ) ≤ S := fun _ => by
    simp only [Pi.zero_apply, NNReal.coe_zero]
    exact hS0.le
  set rate : ℝ := (2 * S)⁻¹ with hrate_def
  have hrate : 0 < rate := by positivity
  have hrateS : rate * S < 1 := by
    rw [hrate_def, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hslope' : (0 : ℝ) < slope := by exact_mod_cast hslope
  have hriccati : ∀ e, ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
      mobius (affineConjMatrix rate slope (shift e)) = mobius !![r * g, r * q; g, q + r] := by
    intro e
    obtain ⟨h00, h01, h10, hdet⟩ := affineConjMatrix_pos_of_box hslope'
      (by exact_mod_cast hshift e) hS0 (hlt e)
    exact exists_riccati_of_pos h00 h01 h10 hdet
  refine ⟨fun e => ?_, fun next' hnext' => ?_⟩
  · obtain ⟨hm, hc⟩ := strictMonoOn_and_strictConcaveOn_affineConjMatrix_inv_two_mul hS0 hslope'
      (shift e).coe_nonneg (hlt e)
    exact ⟨isNonnegMobius_affineConjMatrix_of_box hrate.le hS0 hrateS hbox e, hm, hc, hriccati e⟩
  -- the affine improvement rule seen through the chart
  obtain ⟨nextH, hH⟩ := exists_isHowardRule (subdivisionNetwork slope reward (startStrategy d)) 0
  set B : Vertex d ⊕ Move d → ℝ≥0∞ := fun _ => ENNReal.ofReal S with hB
  set next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
      MaxStrategy (graph d).subdivision.reverse := fun σ x =>
    if x ≤ B then next' σ (chartFamily rate x) else nextH σ x with hnext_def
  have htight := fun x (hx : x ≤ B) σ =>
    isTightMaxStrategy_chartConjugate_iff (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox hx σ
  have hle := fun x (hx : x ≤ B) v o o' =>
    minOptionValue_chartConjugate_le_iff (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox hx v o o'
  simp only [chartLower_zero] at htight hle
  have hnext : (subdivisionNetwork slope reward (startStrategy d)).IsHowardRule 0 next := by
    refine ⟨fun σ x => ?_, fun σ x v hv => ?_⟩
    · by_cases hx : x ≤ B
      · simp only [hnext_def, ite_eq_left hx]
        exact (htight x hx _).1 (hnext'.isTightMaxStrategy σ (chartFamily rate x))
      · simp only [hnext_def, ite_eq_right hx]
        exact hH.isTightMaxStrategy σ x
    · by_cases hx : x ≤ B
      · simp only [hnext_def, ite_eq_left hx]
        refine hnext'.eq_of_minOptionValue_eq σ (chartFamily rate x) v
          (minOptionValue_eq_bellman_iff.2 fun o => ?_)
        exact (hle x hx v o (σ v)).2 (minOptionValue_eq_bellman_iff.1 hv o)
      · simp only [hnext_def, ite_eq_right hx]
        exact hH.eq_of_minOptionValue_eq σ x v hv
  obtain ⟨hraise, hstat⟩ := hrun next hnext
  -- the affine iterates stay in the box
  have hmono := isMonotone_reverseAffine (graph d).subdivision (fun _ => slope) shift
  have hboxk : ∀ k, (subdivisionIterate slope reward (startStrategy d) next k).2 ≤ B := by
    intro k
    induction k with
    | zero => exact fun _ => zero_le
    | succ k ih =>
      rw [subdivisionIterate, maxStrategyIterate_succ hmono k]
      exact maxStrategyValue_le_of_maxStrategyBellman_le ih
        (maxStrategyBellman_le_ofReal (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hS0 hlower hbox
          le_rfl _)
  -- the conjugate iterates are the charts of the affine iterates
  have hconj : ∀ k, conjugateIterate d slope reward rate next' k =
      ((subdivisionIterate slope reward (startStrategy d) next k).1,
        chartFamily rate (subdivisionIterate slope reward (startStrategy d) next k).2) := by
    intro k
    have h := maxStrategyIterate_chartConjugate (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox
      hnext.isTightMaxStrategy (next' := next')
      (fun σ x hx => (ite_eq_left (show x ≤ B from hx)).symm)
      (start := (fun _ => none, 0)) (fun _ => zero_le) (fun _ => zero_le) k
    have hzero : chartFamily rate (0 : Vertex d ⊕ Move d → ℝ≥0∞) = 0 :=
      funext fun _ => chartValue_zero
    rw [chartLower_zero] at h
    simp only [hzero] at h
    exact h
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [hconj, hconj]
    have hlt' := hraise k hk
    have hle' := (chartFamily_le_chartFamily_iff hrate.le hS0 hrateS (hboxk k)
      (hboxk (k + 1))).2 hlt'.le
    refine lt_of_le_of_ne hle' fun heq => hlt'.ne (le_antisymm hlt'.le ?_)
    exact (chartFamily_le_chartFamily_iff hrate.le hS0 hrateS (hboxk (k + 1)) (hboxk k)).1
      heq.ge
  · rw [hconj, hconj, hstat]

variable (d) in
/-- The box `S = T (1024 d + 10) + 1` of the conjugation, for the discount scale `T`. -/
def conjugateBox : ℕ :=
  discountScale d * (1024 * d + 10) + 1

theorem conjugateBox_pos : 0 < conjugateBox d :=
  Nat.succ_pos _

/-- Every shift of the subdivided network with the explicit coefficients is below `(1 - a) S`. -/
theorem subdivisionShift_lt_conjugateBox (hd : d ≠ 0) (e : Move d ⊕ Move d) :
    (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e : ℝ) <
      (1 - explicitSlope d) * conjugateBox d := by
  have hT : (0 : ℝ) < discountScale d := by
    exact_mod_cast (show 0 < discountScale d by have := two_le_discountScale hd; omega)
  have hbox : (1 - (explicitSlope d : ℝ)) * conjugateBox d =
      1024 * d + 10 + (discountScale d : ℝ)⁻¹ := by
    rw [coe_explicitSlope hd, conjugateBox]
    push_cast
    field_simp
    ring
  rw [hbox]
  have hpos : (0 : ℝ) < (discountScale d : ℝ)⁻¹ := inv_pos.2 hT
  suffices h : (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e : ℝ) ≤
      1024 * d + 10 by linarith
  have hd1 : (0 : ℝ) ≤ d := by positivity
  rcases e with e | e
  · have : (installShift (startStrategy d) e : ℝ) ≤ 2 := by
      exact_mod_cast installShift_le_two e
    change (installShift (startStrategy d) e : ℝ) ≤ _
    linarith
  · rw [coe_subdivisionShift_inr (installShift_lt_of_two_lt (two_lt_explicitReward hd)) e,
      coe_explicitReward hd]
    have hs := half_le_explicitSlope hd
    have hs0 : (0 : ℝ) < explicitSlope d := by linarith
    have hw := (abs_le.1 (abs_perturbedWeight_le hd e)).2
    have hi : (0 : ℝ) ≤ installShift (startStrategy d) e := (installShift _ e).coe_nonneg
    rw [div_le_iff₀ hs0]
    nlinarith

open ConcaveCrossing in
/-- **The strategy-iteration lower bound on strictly concave Möbius maps, with explicit
coefficients.**  Let `d ≥ 2`.  For the slope and rewards of
`Maths.HowardGated.subdivisionIterate_explicit` and the rate `λ = 1 / (2S)` with
`S = T (1024 d + 10) + 1`, every edge map of the conjugate network of the subdivided network is a
nonnegative Möbius map, strictly increasing and strictly concave on `[0, ∞)`, and the Riccati map
of a matrix `!![r g, r q; g, q + r]` with `g, q, r > 0`, and for every improvement rule satisfying
Howard's rule for the conjugate network, strategy iteration from the all-floor start strictly
raises its iterate at each of its first `6 · 2^d + 4` improvements and is stationary from then
on. -/
theorem conjugateIterate_explicit (hd : 2 ≤ d) :
    (∀ e, IsNonnegMobius (affineConjMatrix (2 * conjugateBox d : ℝ)⁻¹ (explicitSlope d)
          (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e)) ∧
        StrictMonoOn (mobius (affineConjMatrix (2 * conjugateBox d : ℝ)⁻¹ (explicitSlope d)
          (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e)))
          (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) (mobius (affineConjMatrix (2 * conjugateBox d : ℝ)⁻¹
          (explicitSlope d)
          (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e))) ∧
        ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
          mobius (affineConjMatrix (2 * conjugateBox d : ℝ)⁻¹ (explicitSlope d)
            (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e)) =
            mobius !![r * g, r * q; g, q + r]) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (conjugateNetwork d (explicitSlope d) (explicitReward d)
            (2 * conjugateBox d : ℝ)⁻¹).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (conjugateIterate d (explicitSlope d) (explicitReward d)
              (2 * conjugateBox d : ℝ)⁻¹ next k).2 <
            (conjugateIterate d (explicitSlope d) (explicitReward d)
              (2 * conjugateBox d : ℝ)⁻¹ next (k + 1)).2) ∧
          ∀ k, conjugateIterate d (explicitSlope d) (explicitReward d)
              (2 * conjugateBox d : ℝ)⁻¹ next (6 * 2 ^ d + 4 + k) =
            conjugateIterate d (explicitSlope d) (explicitReward d)
              (2 * conjugateBox d : ℝ)⁻¹ next (6 * 2 ^ d + 4) := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hslope, hslope1, -, hshift, hrun⟩ := subdivisionIterate_explicit hd
  exact conjugateIterate_of_box hslope hslope1 hshift hrun
    (by exact_mod_cast (conjugateBox_pos (d := d))) (subdivisionShift_lt_conjugateBox hd0)

open ConcaveCrossing in
/-- **The strategy-iteration lower bound on strictly concave Möbius maps.**  Let `d ≥ 2`.  There
are a slope, rewards and a rate `λ > 0` such that every edge map of the conjugate network of the
subdivided network is a nonnegative Möbius map, strictly increasing and strictly concave on
`[0, ∞)`, and the Riccati map of a matrix `!![r g, r q; g, q + r]` with `g, q, r > 0`, and for
every improvement rule satisfying Howard's rule for the conjugate network, strategy iteration from
the all-floor start strictly raises its iterate at each of its first `6 · 2^d + 4` improvements
and is stationary from then on.  Explicit values are given in
`Maths.HowardGated.conjugateIterate_explicit`. -/
theorem exists_conjugateIterate (hd : 2 ≤ d) :
    ∃ (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ), 0 < slope ∧ slope < 1 ∧ 0 < rate ∧
      (∀ e, IsNonnegMobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e)) ∧
        StrictMonoOn (mobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e))) (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) (mobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e))) ∧
        ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
          mobius (affineConjMatrix rate slope (subdivisionShift slope reward (startStrategy d) e)) =
            mobius !![r * g, r * q; g, q + r]) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (conjugateNetwork d slope reward rate).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (conjugateIterate d slope reward rate next k).2 <
            (conjugateIterate d slope reward rate next (k + 1)).2) ∧
          ∀ k, conjugateIterate d slope reward rate next (6 * 2 ^ d + 4 + k) =
            conjugateIterate d slope reward rate next (6 * 2 ^ d + 4) := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hmaps, hrun⟩ := conjugateIterate_explicit hd
  have hS : (0 : ℝ) < conjugateBox d := by exact_mod_cast conjugateBox_pos (d := d)
  exact ⟨explicitSlope d, explicitReward d, _, explicitSlope_pos hd0, explicitSlope_lt_one hd0,
    by positivity, hmaps, hrun⟩

/-- The install shifts are rational. -/
theorem exists_rat_installShift (e : Move d) :
    ∃ x : ℚ, (installShift (startStrategy d) e : ℝ) = x := by
  unfold installShift
  split_ifs
  exacts [⟨2, by norm_num⟩, ⟨1, by norm_num⟩]

/-- The shifts of the subdivided network with the explicit coefficients are rational. -/
theorem exists_rat_subdivisionShift_explicit (hd : d ≠ 0) (e : Move d ⊕ Move d) :
    ∃ x : ℚ, (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e : ℝ) = x
    := by
  rcases e with e | e
  · exact exists_rat_installShift e
  · obtain ⟨k, hk, -⟩ := exists_nat_explicitReward hd e
    obtain ⟨i, hi⟩ := exists_rat_installShift e
    set QR := gatedScale d * perturbationScale d
    have hQR : (QR : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (gatedScale_pos' hd) (perturbationScale_pos hd)).ne'
    have hrew : (explicitReward d e : ℝ) = k / QR := by
      rw [← hk]
      field_simp
    refine ⟨((k : ℚ) / QR - i) / (1 - (discountScale d : ℚ)⁻¹), ?_⟩
    rw [coe_subdivisionShift_inr (installShift_lt_of_two_lt (two_lt_explicitReward hd)) e,
      coe_explicitSlope hd, hrew, hi]
    push_cast
    rfl

open ConcaveCrossing in
/-- **The Riccati parameters are rational.**  Let `d ≥ 2`.  Every edge map of the conjugate network
of `Maths.HowardGated.conjugateIterate_explicit` is the Riccati map of a matrix
`!![r g, r q; g, q + r]` with positive rationals `g, q, r`. -/
theorem exists_rat_riccati_explicit (hd : 2 ≤ d) (e : Move d ⊕ Move d) :
    ∃ g q r : ℚ, 0 < g ∧ 0 < q ∧ 0 < r ∧
      mobius (affineConjMatrix (2 * conjugateBox d : ℝ)⁻¹ (explicitSlope d)
        (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e)) =
        mobius !![(r : ℝ) * g, r * q; g, q + r] := by
  have hd0 : d ≠ 0 := by omega
  have hs : (0 : ℝ) < explicitSlope d := by exact_mod_cast explicitSlope_pos hd0
  have hb : (0 : ℝ) < subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e
      := by
    have := subdivisionShift_pos (start := startStrategy d) (explicitSlope_pos hd0)
      (installShift_lt_of_two_lt (two_lt_explicitReward hd0)) e
    exact_mod_cast this
  have hS : (0 : ℝ) < conjugateBox d := by exact_mod_cast conjugateBox_pos (d := d)
  obtain ⟨h00, h01, h10, hdet⟩ := affineConjMatrix_pos_of_box hs hb hS
    (subdivisionShift_lt_conjugateBox hd0 e)
  refine exists_rat_riccati_of_pos ?_ h00 h01 h10 hdet
  obtain ⟨x, hx⟩ := exists_rat_subdivisionShift_explicit hd0 e
  obtain ⟨a, ha⟩ : ∃ a : ℚ, (explicitSlope d : ℝ) = a :=
    ⟨1 - (discountScale d : ℚ)⁻¹, by rw [coe_explicitSlope hd0]; push_cast; ring⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, (2 * conjugateBox d : ℝ)⁻¹ = ρ :=
    ⟨(2 * conjugateBox d : ℚ)⁻¹, by push_cast; ring⟩
  obtain ⟨e00, e01, e10, e11⟩ := affineConjMatrix_apply (rate := (2 * conjugateBox d : ℝ)⁻¹)
    (slope := (explicitSlope d : ℝ))
    (shift := (subdivisionShift (explicitSlope d) (explicitReward d) (startStrategy d) e : ℝ))
  rw [ha, hρ, hx] at e00 e01 e10 e11
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨a + ρ * x, by rw [ha, hρ, hx]; simpa using e00⟩
  · exact ⟨x, by rw [ha, hρ, hx]; simpa using e01⟩
  · exact ⟨ρ * (1 - a - ρ * x), by rw [ha, hρ, hx]; simpa using e10⟩
  · exact ⟨1 - ρ * x, by rw [ha, hρ, hx]; simpa using e11⟩

end Maths.HowardGated
