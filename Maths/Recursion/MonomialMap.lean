/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.Subhomogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.FixedPoints

/-!
# Monomial maps of `[0, ∞]` and a doubly exponential least fixed point

A *monomial map* is `y ↦ c * y ^ p` on `[0, ∞]`.  For `0 ≤ p ≤ 1` it is nondecreasing and
subhomogeneous (`Maths.MonomialMap.isSubhomogeneous_monomialMap`), so the threshold theory of
subhomogeneous maps applies to it.  The family is closed under composition,
`c₁ * (c₂ * y ^ p₂) ^ p₁ = (c₁ * c₂ ^ p₁) * y ^ (p₂ * p₁)` (`Maths.MonomialMap.monomialMap_comp`),
and for finite positive `c` and positive `p` the upper adjoint of `y ↦ c * y ^ p` is
`z ↦ (z / c) ^ p⁻¹`, the upper adjoint of a Galois connection
(`Maths.MonomialMap.galoisConnection_monomialMap`).

**A doubly exponential least fixed point.**  Put `p = 1 - 2⁻ᴸ`.  A loop carrying the monomial map
`y ↦ 2 * y ^ p`, with lower data `1`, has the Bellman operator `x ↦ max 1 (2 * x ^ p)`, whose least
fixed point is `2 ^ 2 ^ L` (`Maths.MonomialMap.lfp_blowUpLoop`).  A pre-fixed point `x` has
`x ≥ 1` and `2 * x ^ p ≤ x`; for finite `x` this reads `2 ≤ x ^ (1 - p) = x ^ (2⁻ᴸ)`, that is
`2 ^ 2 ^ L ≤ x`, and `2 ^ 2 ^ L` is a fixed point.  The data `1`, `2` and `p` have `O(L)` binary
digits, while `2 ^ 2 ^ L` has `2 ^ L + 1`: exact least fixed points of networks of monomial maps
can be exponentially longer than their data.  In base-2 logarithms the Bellman operator is the
affine map `X ↦ max 0 (1 + p * X)`, with least fixed point `1 / (1 - p) = 2 ^ L`.

## Main definitions

* `Maths.MonomialMap.monomialMap`: the map `y ↦ c * y ^ p` of `[0, ∞]`.
* `Maths.MonomialMap.blowUpLoop`: the Bellman operator `x ↦ max 1 (2 * x ^ (1 - 2⁻ᴸ))` of a
  loop.

## Main results

* `Maths.MonomialMap.monotone_monomialMap` and `Maths.MonomialMap.isSubhomogeneous_monomialMap`:
  monotonicity and subhomogeneity for `0 ≤ p ≤ 1`.
* `Maths.MonomialMap.monomialMap_comp`: closure under composition.
* `Maths.MonomialMap.monomialMap_le_iff`, `Maths.MonomialMap.galoisConnection_monomialMap`, and
  `Maths.MonomialMap.upperAdjoint_monomialMap`: the upper adjoint `z ↦ (z / c) ^ p⁻¹`.
* `Maths.MonomialMap.lfp_blowUpLoop`: **its least fixed point is `2 ^ 2 ^ L`**.

## Tags

monomial map, power map, subhomogeneous map, residual, upper adjoint, least fixed point,
doubly exponential, bit size
-/

@[expose] public section

noncomputable section

namespace Maths.MonomialMap

open Set Subhomogeneous
open scoped ENNReal

/-- The monomial map `y ↦ c * y ^ p` of `[0, ∞]`. -/
def monomialMap (c : ℝ≥0∞) (p : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  c * y ^ p

variable {c : ℝ≥0∞} {p : ℝ}

/-- A monomial map with nonnegative exponent is nondecreasing. -/
theorem monotone_monomialMap (c : ℝ≥0∞) (hp : 0 ≤ p) : Monotone (monomialMap c p) :=
  fun _ _ hxy => by
    simp only [monomialMap]
    gcongr

/-- **Subhomogeneity.**  A monomial map with exponent in `[0, 1]` is subhomogeneous:
`c * (k * y) ^ p = k ^ p * (c * y ^ p) ≤ k * (c * y ^ p)` for `k ≥ 1`. -/
theorem isSubhomogeneous_monomialMap (c : ℝ≥0∞) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSubhomogeneous (monomialMap c p) := by
  intro k hk _ y
  simp only [monomialMap]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_left_comm]
  gcongr
  calc k ^ p ≤ k ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hk hp1
    _ = k := ENNReal.rpow_one k

/-- **Composition.**  `c₁ * (c₂ * y ^ p₂) ^ p₁ = (c₁ * c₂ ^ p₁) * y ^ (p₂ * p₁)` for `p₁ ≥ 0`. -/
theorem monomialMap_comp (c₁ c₂ : ℝ≥0∞) {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (p₂ : ℝ) (y : ℝ≥0∞) :
    monomialMap c₁ p₁ (monomialMap c₂ p₂ y) = monomialMap (c₁ * c₂ ^ p₁) (p₂ * p₁) y := by
  simp only [monomialMap]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₁, ENNReal.rpow_mul, mul_assoc]

/-- A monomial map with finite positive coefficient and positive exponent lies below a level
exactly when its input lies below `(z / c) ^ p⁻¹`. -/
theorem monomialMap_le_iff (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hp : 0 < p) {y z : ℝ≥0∞} :
    monomialMap c p y ≤ z ↔ y ≤ (z / c) ^ p⁻¹ := by
  rw [ENNReal.le_rpow_inv_iff hp, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop),
    monomialMap, mul_comm]

/-- **The upper adjoint.**  For finite positive `c` and positive `p`, the map `z ↦ (z / c) ^ p⁻¹`
is the upper adjoint of `y ↦ c * y ^ p`. -/
theorem galoisConnection_monomialMap (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hp : 0 < p) :
    GaloisConnection (monomialMap c p) fun z => (z / c) ^ p⁻¹ :=
  fun _ _ => monomialMap_le_iff hc0 hctop hp

/-- The upper adjoint `z ↦ sSup {y | c * y ^ p ≤ z}` of a monomial map with finite positive
coefficient and positive exponent is `z ↦ (z / c) ^ p⁻¹`. -/
theorem upperAdjoint_monomialMap (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hp : 0 < p) (z : ℝ≥0∞) :
    upperAdjoint (monomialMap c p) z = (z / c) ^ p⁻¹ :=
  congrFun (upperAdjoint_eq_of_galoisConnection (galoisConnection_monomialMap hc0 hctop hp)) z

/-! ### A doubly exponential least fixed point -/

/-- The exponent `1 - 2⁻ᴸ` is nonnegative. -/
theorem one_sub_inv_two_pow_nonneg (L : ℕ) : 0 ≤ 1 - ((2 : ℝ) ^ L)⁻¹ :=
  sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))

/-- The Bellman operator `x ↦ max 1 (2 * x ^ (1 - 2⁻ᴸ))` of a loop carrying the monomial map
`y ↦ 2 * y ^ (1 - 2⁻ᴸ)`, with lower data `1`. -/
def blowUpLoop (L : ℕ) : ℝ≥0∞ →o ℝ≥0∞ where
  toFun x := max 1 (monomialMap 2 (1 - ((2 : ℝ) ^ L)⁻¹) x)
  monotone' := fun _ _ hxy =>
    max_le_max le_rfl (monotone_monomialMap 2 (one_sub_inv_two_pow_nonneg L) hxy)

/-- **A doubly exponential least fixed point.**  The least fixed point of the Bellman operator
`x ↦ max 1 (2 * x ^ (1 - 2⁻ᴸ))` on `[0, ∞]` is `2 ^ 2 ^ L`. -/
theorem lfp_blowUpLoop (L : ℕ) : OrderHom.lfp (blowUpLoop L) = 2 ^ 2 ^ L := by
  set q : ℝ := ((2 : ℝ) ^ L)⁻¹ with hqdef
  have hcast : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; ring
  have hq : ((2 ^ L : ℕ) : ℝ) * q = 1 := by
    rw [hcast, hqdef, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
  have hq' : q * ((2 ^ L : ℕ) : ℝ) = 1 := by rw [mul_comm, hq]
  have hp0 : 0 ≤ 1 - q := one_sub_inv_two_pow_nonneg L
  have hsplit : ∀ x : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → x ^ q * x ^ (1 - q) = x := fun x h0 htop => by
    rw [← ENNReal.rpow_add _ _ h0 htop, add_sub_cancel, ENNReal.rpow_one]
  have hX0 : (2 : ℝ≥0∞) ^ 2 ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
  have hXtop : (2 : ℝ≥0∞) ^ 2 ^ L ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hXq : ((2 : ℝ≥0∞) ^ 2 ^ L) ^ q = 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hq, ENNReal.rpow_one]
  refine le_antisymm (OrderHom.lfp_le_fixed _ ?_) (OrderHom.le_lfp _ fun x hx => ?_)
  · change max 1 (2 * ((2 : ℝ≥0∞) ^ 2 ^ L) ^ (1 - q)) = 2 ^ 2 ^ L
    have hfix : 2 * ((2 : ℝ≥0∞) ^ 2 ^ L) ^ (1 - q) = 2 ^ 2 ^ L :=
      calc 2 * ((2 : ℝ≥0∞) ^ 2 ^ L) ^ (1 - q)
          = ((2 : ℝ≥0∞) ^ 2 ^ L) ^ q * ((2 : ℝ≥0∞) ^ 2 ^ L) ^ (1 - q) := by rw [hXq]
        _ = 2 ^ 2 ^ L := hsplit _ hX0 hXtop
    rw [hfix]
    exact max_eq_right (one_le_pow₀ one_le_two)
  · change max 1 (2 * x ^ (1 - q)) ≤ x at hx
    have h1 : 1 ≤ x := (le_max_left _ _).trans hx
    rcases eq_or_ne x ⊤ with rfl | htop
    · exact le_top
    have h0 : x ≠ 0 := (zero_lt_one.trans_le h1).ne'
    have h2 : 2 * x ^ (1 - q) ≤ x ^ q * x ^ (1 - q) := by
      rw [hsplit x h0 htop]
      exact (le_max_right _ _).trans hx
    have h3 : 2 ≤ x ^ q := (ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp0 htop)).1 h2
    calc (2 : ℝ≥0∞) ^ 2 ^ L ≤ (x ^ q) ^ 2 ^ L := by gcongr
      _ = x := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hq', ENNReal.rpow_one]

end Maths.MonomialMap

end
