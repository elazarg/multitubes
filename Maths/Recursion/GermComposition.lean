/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.OneSidedGerm
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-!
# Composition of one-sided germs

Right germs compose at every order.  Write `jetPoly c` for the polynomial `∑ j, c j * X ^ j` of a
jet `c` and `truncJet k p` for the first `k + 1` coefficients of a polynomial `p`.  A function
whose difference from `θ ↦ p.eval (θ - θ₀)` is `o((θ - θ₀) ^ k)` on the right has right `k`-germ
`truncJet k p` (`Maths.hasRightGerm_truncJet_iff`), so germs multiply by the truncated product
`Maths.jetMul` (`Maths.HasRightGerm.mul`), and a germ with nonzero constant coefficient has as
reciprocal the truncated geometric series `Maths.jetInv` (`Maths.HasRightGerm.inv`).

**Maps polynomial in the state.**  Let `F (x, θ) = ∑ i, a i θ * x ^ i`, where each coefficient
`a i` has right germ `α i`.  The *jet transport* `jetComp α c` (`Maths.jetComp`) is the
truncation of `∑ i, jetPoly (α i) * jetPoly c ^ i`, the composition of the expansion of `F`
with the jet `c` in the state and the identity in the parameter.  If `φ` has right germ `c`, then
`θ ↦ F (φ θ, θ)` has right germ `jetComp α c` (`Maths.HasRightGerm.comp_polynomial`).  With the
truncated reciprocal this covers rational maps whose denominator does not vanish at the base
point.  Only one-sided germs of the coefficients are used, not their smoothness.

**`C^k` maps.**  If `F` is `C^k` at `(c 0, θ₀)`, the jet transport `jetTransport F θ₀ c`
(`Maths.jetTransport`) is the vector of normalized derivatives at `θ₀` of `F` along the
polynomial curve `θ ↦ (∑ j, c j * (θ - θ₀) ^ j, θ)`, as computed by Taylor-mode
differentiation.  If `φ` has right germ `c`, then `θ ↦ F (φ θ, θ)` has right germ
`jetTransport F θ₀ c` (`Maths.HasRightGerm.comp_contDiffAt`): the germ of the composite depends
only on the germ of `φ`.  For maps polynomial in the state with `C^k` coefficients the two
transports agree (`Maths.jetTransport_eq_jetComp`).

**Monotonicity.**  If `F` is nondecreasing in the state, each jet transport is monotone for the
lexicographic order on the jets that it is applied to (`Maths.jetComp_le_jetComp`,
`Maths.jetTransport_le_jetTransport`), and monotone outright when `F` is nondecreasing in the
state on the whole line (`Maths.monotone_jetComp`, `Maths.monotone_jetTransport`).  This follows
from the eventual comparison of germs and their uniqueness, with no formula for the coefficients.

## Main definitions

* `Maths.jetPoly`: the polynomial of a jet.
* `Maths.truncJet`: the jet of the first coefficients of a polynomial.
* `Maths.jetMul`: the truncated product of jets.
* `Maths.jetInv`: the truncated reciprocal of a jet with nonzero constant coefficient.
* `Maths.jetComp`: the jet transport of a map polynomial in the state.
* `Maths.jetTransport`: the jet transport of a `C^k` map.

## Main results

* `Maths.hasRightGerm_truncJet_iff`: polynomial approximation to order `o((θ - θ₀) ^ k)` gives
  the truncated polynomial as right germ.
* `Maths.HasRightGerm.tendsto`: a function with a right germ tends on the right to its constant
  coefficient.
* `Maths.HasRightGerm.mul`, `Maths.HasRightGerm.pow`, `Maths.HasRightGerm.inv`: right germs of
  products, powers and reciprocals.
* `Maths.hasRightGerm_of_contDiffAt`: a `C^k` function has its Taylor coefficients as right germ.
* `Maths.HasRightGerm.comp_polynomial`: the chain rule for maps polynomial in the state.
* `Maths.HasRightGerm.comp_contDiffAt`: the order-`k` chain rule for `C^k` maps.
* `Maths.jetTransport_eq_jetComp`: the two jet transports agree.
* `Maths.jetComp_le_jetComp`, `Maths.monotone_jetComp`: monotonicity of the jet transport of a
  map polynomial in the state.
* `Maths.jetTransport_le_jetTransport`, `Maths.monotone_jetTransport`: monotonicity of the jet
  transport of a `C^k` map.

## Tags

Taylor jet, Taylor mode, chain rule, Faà di Bruno, germ, jet transport, lexicographic order,
parametric sensitivity
-/

@[expose] public section

open Filter Asymptotics Topology Set Polynomial

namespace Maths

variable {k : ℕ} {θ₀ : ℝ}

/-! ### Jets and polynomials -/

/-- The polynomial `∑ j, c j * X ^ j` of a jet `c`. -/
noncomputable def jetPoly (c : Fin (k + 1) → ℝ) : ℝ[X] := ∑ j, C (c j) * X ^ (j : ℕ)

/-- The jet of the coefficients of degree at most `k` of a polynomial. -/
def truncJet (k : ℕ) (p : ℝ[X]) : Fin (k + 1) → ℝ := fun j => p.coeff j

/-- The truncated product of two jets: the coefficients of degree at most `k` of the product of
their polynomials. -/
noncomputable def jetMul (a b : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  truncJet k (jetPoly a * jetPoly b)

/-- The truncated reciprocal of a jet `b` with `b 0 ≠ 0`: the coefficients of degree at most `k`
of `(b 0)⁻¹ * ∑ n ≤ k, y ^ n`, where `y = (b 0)⁻¹ * (b 0 - jetPoly b)` has no constant term. -/
noncomputable def jetInv (b : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  truncJet k (∑ n ∈ Finset.range (k + 1),
    C (b 0)⁻¹ * (C (b 0)⁻¹ * (C (b 0) - jetPoly b)) ^ n)

/-- The jet transport of the map `(x, θ) ↦ ∑ i, a i θ * x ^ i` whose coefficients have right
germs `α i`: the coefficients of degree at most `k` of `∑ i, jetPoly (α i) * jetPoly c ^ i`. -/
noncomputable def jetComp {d : ℕ} (α : Fin (d + 1) → Fin (k + 1) → ℝ) (c : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  truncJet k (∑ i, jetPoly (α i) * jetPoly c ^ (i : ℕ))

/-- The jet transport of a map `F`: the normalized derivatives `g⁽ʲ⁾ θ₀ / j!` of
`g θ = F (∑ j, c j * (θ - θ₀) ^ j, θ)`, the map along the polynomial curve of the jet. -/
noncomputable def jetTransport (F : ℝ × ℝ → ℝ) (θ₀ : ℝ) (c : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ := fun j =>
  iteratedDeriv j (fun θ => F (∑ i, c i * (θ - θ₀) ^ (i : ℕ), θ)) θ₀ / (j : ℕ).factorial

/-- The polynomial of a jet evaluates to the sum of its terms. -/
theorem eval_jetPoly (c : Fin (k + 1) → ℝ) (x : ℝ) :
    (jetPoly c).eval x = ∑ j, c j * x ^ (j : ℕ) := by
  simp [jetPoly, eval_finsetSum]

/-- Truncating the polynomial of a jet gives back the jet. -/
@[simp] theorem truncJet_jetPoly (c : Fin (k + 1) → ℝ) : truncJet k (jetPoly c) = c := by
  funext j
  simp [truncJet, jetPoly, Fin.val_inj]

/-- `θ - θ₀` tends to zero as `θ` decreases to `θ₀`. -/
private theorem tendsto_sub_right : Tendsto (fun θ => θ - θ₀) (𝓝[>] θ₀) (𝓝 0) := by
  simpa using (tendsto_id.sub_const θ₀).mono_left (nhdsWithin_le_nhds (a := θ₀))

/-- `(θ - θ₀) ^ k` is bounded on the right of `θ₀`. -/
private theorem isBigO_pow_one :
    (fun θ => (θ - θ₀) ^ k) =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
  (tendsto_sub_right.pow k).isBigO_one ℝ

/-- A polynomial evaluated at `θ - θ₀` is bounded on the right of `θ₀`. -/
private theorem isBigO_eval_one (p : ℝ[X]) :
    (fun θ => p.eval (θ - θ₀)) =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
  ((p.continuous.tendsto 0).comp tendsto_sub_right).isBigO_one ℝ

/-- A polynomial evaluated at `θ - θ₀` differs from its truncation to degree `k` by
`o((θ - θ₀) ^ k)`. -/
private theorem isLittleO_eval_sub_truncJet (p : ℝ[X]) :
    (fun θ => p.eval (θ - θ₀) - ∑ j : Fin (k + 1), truncJet k p j * (θ - θ₀) ^ (j : ℕ)) =o[𝓝[>] θ₀]
      fun θ => (θ - θ₀) ^ k := by
  have hN : p.natDegree < p.natDegree + (k + 1) := by omega
  have hsplit : ∀ θ, p.eval (θ - θ₀) - ∑ j : Fin (k + 1), truncJet k p j * (θ - θ₀) ^ (j : ℕ) =
      ∑ j ∈ Finset.Ico (k + 1) (p.natDegree + (k + 1)), p.coeff j * (θ - θ₀) ^ j := fun θ => by
    rw [eval_eq_sum_range' hN, ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ _)]
    simp only [truncJet]
    rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (θ - θ₀) ^ j) (k + 1)]
    ring
  simp only [hsplit]
  refine IsLittleO.fun_sum fun j hj => ?_
  have hkj : k < j := by
    have := (Finset.mem_Ico.1 hj).1
    omega
  exact ((isLittleO_pow_pow hkj).comp_tendsto tendsto_sub_right).const_mul_left _

/-- **Polynomial approximation.**  A function has right `k`-germ the truncation of a polynomial
exactly when it differs from the polynomial evaluated at `θ - θ₀` by `o((θ - θ₀) ^ k)` on the
right. -/
theorem hasRightGerm_truncJet_iff {f : ℝ → ℝ} (p : ℝ[X]) :
    HasRightGerm f θ₀ (truncJet k p) ↔
      (fun θ => f θ - p.eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
  have h := isLittleO_eval_sub_truncJet (θ₀ := θ₀) (k := k) p
  constructor
  · intro hf
    exact (hf.sub h).congr_left fun θ => by ring
  · intro hf
    exact (hf.add h).congr_left fun θ => by ring

/-- A right germ is a polynomial approximation by the polynomial of the jet. -/
theorem HasRightGerm.isLittleO_eval {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ}
    (hf : HasRightGerm f θ₀ c) :
    (fun θ => f θ - (jetPoly c).eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
  rw [← hasRightGerm_truncJet_iff, truncJet_jetPoly]
  exact hf

/-- The polynomial curve of a jet has the jet as right germ. -/
theorem hasRightGerm_sum (c : Fin (k + 1) → ℝ) :
    HasRightGerm (fun θ => ∑ j, c j * (θ - θ₀) ^ (j : ℕ)) θ₀ c := by
  unfold HasRightGerm
  simp only [sub_self]
  exact isLittleO_zero _ _

/-- A function with a right germ is bounded on the right of the base point. -/
theorem HasRightGerm.isBigO_one {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ c) :
    f =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
  ((hf.isLittleO_eval.isBigO.trans isBigO_pow_one).add (isBigO_eval_one _)).congr_left
    fun θ => by ring

/-- A function with a right germ tends on the right to the constant coefficient. -/
theorem HasRightGerm.tendsto {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ c) :
    Tendsto f (𝓝[>] θ₀) (𝓝 (c 0)) := by
  have h0 : Tendsto (fun θ => f θ - (jetPoly c).eval (θ - θ₀)) (𝓝[>] θ₀) (𝓝 0) :=
    (isLittleO_one_iff ℝ).1 (hf.isLittleO_eval.trans_isBigO isBigO_pow_one)
  have h1 : Tendsto (fun θ => (jetPoly c).eval (θ - θ₀)) (𝓝[>] θ₀) (𝓝 (c 0)) := by
    have := ((jetPoly c).continuous.tendsto 0).comp (tendsto_sub_right (θ₀ := θ₀))
    have h00 : (jetPoly c).eval 0 = c 0 := by
      rw [eval_jetPoly]
      simp [Fin.sum_univ_succ]
    rwa [h00] at this
  simpa using h0.add h1

/-! ### Products, powers and reciprocals -/

/-- Polynomial approximations multiply. -/
private theorem isLittleO_mul_eval {f g : ℝ → ℝ} {p q : ℝ[X]}
    (hf : (fun θ => f θ - p.eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k)
    (hg : (fun θ => g θ - q.eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k) :
    (fun θ => f θ * g θ - (p * q).eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
  have hgO : g =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
    ((hg.isBigO.trans isBigO_pow_one).add (isBigO_eval_one q)).congr_left fun θ => by ring
  have h1 := hf.mul_isBigO hgO
  have h2 := (isBigO_eval_one (θ₀ := θ₀) p).mul_isLittleO hg
  simp only [mul_one, one_mul] at h1 h2
  exact (h1.add h2).congr_left fun θ => by simp only [eval_mul]; ring

/-- **Right germ of a product.**  Germs multiply by the truncated product. -/
theorem HasRightGerm.mul {f g : ℝ → ℝ} {a b : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ a)
    (hg : HasRightGerm g θ₀ b) : HasRightGerm (fun θ => f θ * g θ) θ₀ (jetMul a b) :=
  (hasRightGerm_truncJet_iff _).2 (isLittleO_mul_eval hf.isLittleO_eval hg.isLittleO_eval)

/-- Polynomial approximations raise to powers. -/
private theorem isLittleO_pow_eval {f : ℝ → ℝ} {p : ℝ[X]}
    (hf : (fun θ => f θ - p.eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k) (n : ℕ) :
    (fun θ => f θ ^ n - (p ^ n).eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
      simpa only [pow_succ] using isLittleO_mul_eval ih hf

/-- **Right germ of a power.** -/
theorem HasRightGerm.pow {f : ℝ → ℝ} {a : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ a)
    (n : ℕ) : HasRightGerm (fun θ => f θ ^ n) θ₀ (truncJet k (jetPoly a ^ n)) :=
  (hasRightGerm_truncJet_iff _).2 (isLittleO_pow_eval hf.isLittleO_eval n)

/-- **Right germ of a reciprocal.**  If `g` has right germ `b` with `b 0 ≠ 0`, then `g⁻¹` has
right germ the truncated reciprocal `jetInv b`. -/
theorem HasRightGerm.inv {g : ℝ → ℝ} {b : Fin (k + 1) → ℝ} (hg : HasRightGerm g θ₀ b)
    (hb : b 0 ≠ 0) : HasRightGerm (fun θ => (g θ)⁻¹) θ₀ (jetInv b) := by
  set y : ℝ[X] := C (b 0)⁻¹ * (C (b 0) - jetPoly b) with hy
  have hy0 : y.coeff 0 = 0 := by
    have := congrFun (truncJet_jetPoly b) 0
    simp only [truncJet, Fin.val_zero] at this
    simp [hy, this]
  obtain ⟨z, hz⟩ := X_dvd_iff.2 hy0
  -- the evaluated identities
  have hP : ∀ x, (jetPoly b).eval x = b 0 * (1 - y.eval x) := fun x => by
    simp only [hy, eval_mul, eval_C, eval_sub]
    field_simp
    ring
  have hyz : ∀ x, y.eval x = x * z.eval x := fun x => by rw [hz, eval_mul, eval_X]
  set Q : ℝ[X] := ∑ n ∈ Finset.range (k + 1), C (b 0)⁻¹ * y ^ n with hQ
  have hQeval : ∀ x, Q.eval x = (b 0)⁻¹ * ∑ n ∈ Finset.range (k + 1), y.eval x ^ n := fun x => by
    simp [hQ, eval_finsetSum, Finset.mul_sum]
  -- `g` is eventually nonzero and `g⁻¹` is bounded
  have hlim := hg.tendsto
  have hne : ∀ᶠ θ in 𝓝[>] θ₀, g θ ≠ 0 := hlim.eventually_ne hb
  have hinvO : (fun θ => (g θ)⁻¹) =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
    (hlim.inv₀ hb).isBigO_one ℝ
  -- `1 - g * Q = o((θ - θ₀) ^ k)`
  have htail : (fun θ => ((θ - θ₀) * z.eval (θ - θ₀)) ^ (k + 1)) =o[𝓝[>] θ₀]
      fun θ => (θ - θ₀) ^ k := by
    have hz' : (fun θ => z.eval (θ - θ₀) ^ (k + 1)) =O[𝓝[>] θ₀] (fun _ => (1 : ℝ)) :=
      (((z.continuous.tendsto 0).comp tendsto_sub_right).pow (k + 1)).isBigO_one ℝ
    have := ((isLittleO_pow_pow (Nat.lt_succ_self k)).comp_tendsto
      (tendsto_sub_right (θ₀ := θ₀))).mul_isBigO hz'
    simpa only [mul_one, Function.comp_def, mul_pow] using this
  have hgQ : (fun θ => 1 - g θ * Q.eval (θ - θ₀)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
    have h1 := hg.isLittleO_eval.mul_isBigO (isBigO_eval_one (θ₀ := θ₀) Q)
    simp only [mul_one] at h1
    refine (htail.sub h1).congr_left fun θ => ?_
    rw [hQeval, hP, hyz]
    have hgeom := mul_neg_geom_sum ((θ - θ₀) * z.eval (θ - θ₀)) (k + 1)
    have hbb : b 0 * (b 0)⁻¹ = 1 := mul_inv_cancel₀ hb
    linear_combination hgeom + (1 - (θ - θ₀) * z.eval (θ - θ₀)) *
      (∑ n ∈ Finset.range (k + 1), ((θ - θ₀) * z.eval (θ - θ₀)) ^ n) * hbb
  refine (hasRightGerm_truncJet_iff _).2 ?_
  have := hinvO.mul_isLittleO hgQ
  simp only [one_mul] at this
  refine this.congr' (hne.mono fun θ hθ => ?_) EventuallyEq.rfl
  change (g θ)⁻¹ * (1 - g θ * Q.eval (θ - θ₀)) = (g θ)⁻¹ - Q.eval (θ - θ₀)
  field_simp

/-! ### Maps polynomial in the state -/

/-- **Chain rule for maps polynomial in the state.**  If `φ` has right germ `c` and each
coefficient `a i` has right germ `α i`, then `θ ↦ ∑ i, a i θ * φ θ ^ i` has right germ
`jetComp α c`. -/
theorem HasRightGerm.comp_polynomial {d : ℕ} {φ : ℝ → ℝ} {c : Fin (k + 1) → ℝ}
    (hφ : HasRightGerm φ θ₀ c) {a : Fin (d + 1) → ℝ → ℝ} {α : Fin (d + 1) → Fin (k + 1) → ℝ}
    (ha : ∀ i, HasRightGerm (a i) θ₀ (α i)) :
    HasRightGerm (fun θ => ∑ i, a i θ * φ θ ^ (i : ℕ)) θ₀ (jetComp α c) := by
  refine (hasRightGerm_truncJet_iff _).2 ?_
  have := IsLittleO.fun_sum (s := Finset.univ) fun i _ =>
    isLittleO_mul_eval (ha i).isLittleO_eval (isLittleO_pow_eval hφ.isLittleO_eval i)
  refine this.congr_left fun θ => ?_
  simp only [eval_finsetSum, Finset.sum_sub_distrib]

/-! ### `C^k` maps -/

/-- A function `C^k` at `θ₀` has as right `k`-germ its Taylor coefficients. -/
theorem hasRightGerm_of_contDiffAt {f : ℝ → ℝ} (hf : ContDiffAt ℝ k f θ₀) :
    HasRightGerm f θ₀ fun j : Fin (k + 1) => iteratedDeriv j f θ₀ / (j : ℕ).factorial := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hb : θ₀ < θ₀ + ε / 2 := by linarith
  have hsub : Icc θ₀ (θ₀ + ε / 2) ⊆ u := fun θ hθ => hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have h := hasRightGerm_of_contDiffOn hb (hfu.mono hsub)
  convert h using 2 with j
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
    (hf.of_le (by exact_mod_cast Nat.lt_succ_iff.1 j.2)) (left_mem_Icc.2 hb.le)]

/-- The polynomial curve of a jet passes through the constant coefficient at the base point. -/
private theorem sum_sub_self (c : Fin (k + 1) → ℝ) :
    ∑ j, c j * (θ₀ - θ₀) ^ (j : ℕ) = c 0 := by
  simp [Fin.sum_univ_succ]

/-- **Order-`k` chain rule.**  If `φ` has right germ `c` at `θ₀` and `F` is `C^k` at
`(c 0, θ₀)`, then `θ ↦ F (φ θ, θ)` has right germ `jetTransport F θ₀ c`.  In particular the germ
of the composite depends only on the germ of `φ`. -/
theorem HasRightGerm.comp_contDiffAt {φ : ℝ → ℝ} {c : Fin (k + 1) → ℝ}
    (hφ : HasRightGerm φ θ₀ c) {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ k F (c 0, θ₀)) :
    HasRightGerm (fun θ => F (φ θ, θ)) θ₀ (jetTransport F θ₀ c) := by
  set P : ℝ → ℝ := fun θ => ∑ j, c j * (θ - θ₀) ^ (j : ℕ) with hPdef
  have hP0 : P θ₀ = c 0 := sum_sub_self c
  have hPcont : Continuous P := by fun_prop
  have hγ : ContDiffAt ℝ k (fun θ => (P θ, θ)) θ₀ := by
    refine ContDiffAt.prodMk ?_ contDiffAt_id
    simp only [hPdef]
    fun_prop
  have hg : ContDiffAt ℝ k (fun θ => F (P θ, θ)) θ₀ := by
    have hF' : ContDiffAt ℝ k F (P θ₀, θ₀) := by rwa [hP0]
    exact hF'.comp (f := fun θ => (P θ, θ)) θ₀ hγ
  have hgerm := hasRightGerm_of_contDiffAt hg
  have hlimφ : Tendsto (fun θ => (φ θ, θ)) (𝓝[>] θ₀) (𝓝 (c 0, θ₀)) :=
    hφ.tendsto.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hlimP : Tendsto (fun θ => (P θ, θ)) (𝓝[>] θ₀) (𝓝 (c 0, θ₀)) := by
    have := ((hPcont.prodMk continuous_id).tendsto θ₀).mono_left
      (nhdsWithin_le_nhds (s := Ioi θ₀))
    simpa [hP0] using this
  have hdiff : (fun θ => F (φ θ, θ) - F (P θ, θ)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero]
      refine (isLittleO_one_iff ℝ).2 ?_
      have hcont : ContinuousAt F (c 0, θ₀) := hF.continuousAt
      simpa using (hcont.tendsto.comp hlimφ).sub (hcont.tendsto.comp hlimP)
    · obtain ⟨K, t, ht, hlip⟩ :=
        (hF.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk.ne')).exists_lipschitzOnWith
      have hbound : (fun θ => F (φ θ, θ) - F (P θ, θ)) =O[𝓝[>] θ₀]
          fun θ => φ θ - P θ := by
        refine IsBigO.of_bound K ?_
        filter_upwards [hlimφ.eventually (mem_of_superset ht subset_rfl),
          hlimP.eventually (mem_of_superset ht subset_rfl)] with θ hφt hPt
        have := hlip.dist_le_mul _ hφt _ hPt
        rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
          max_eq_left (norm_nonneg _)] at this
        exact this
      exact hbound.trans_isLittleO hφ
  exact (hgerm.add hdiff).congr_left fun θ => by
    simp only [jetTransport, hPdef]
    ring

/-- For maps polynomial in the state with `C^k` coefficients, the jet transport is the jet
transport of the polynomial with the Taylor coefficients of the coefficients. -/
theorem jetTransport_eq_jetComp {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ i, ContDiffAt ℝ k (a i) θ₀) (c : Fin (k + 1) → ℝ) :
    jetTransport (fun p => ∑ i, a i p.2 * p.1 ^ (i : ℕ)) θ₀ c =
      jetComp (fun i (j : Fin (k + 1)) => iteratedDeriv j (a i) θ₀ / (j : ℕ).factorial) c := by
  have hF : ContDiffAt ℝ k (fun p : ℝ × ℝ => ∑ i, a i p.2 * p.1 ^ (i : ℕ)) (c 0, θ₀) :=
    ContDiffAt.sum fun i _ => ((ha i).comp (c 0, θ₀) contDiffAt_snd).mul (contDiffAt_fst.pow _)
  exact ((hasRightGerm_sum c).comp_contDiffAt hF).unique
    ((hasRightGerm_sum c).comp_polynomial fun i => hasRightGerm_of_contDiffAt (ha i))

/-! ### Monotonicity of jet transport -/

/-- **Monotonicity of the jet transport of a map polynomial in the state.**  Let the coefficients
`a i` have right germs `α i`, let `φ` and `ψ` have right germs `b` and `b'` with `b`
lexicographically at most `b'`, and let `x ↦ ∑ i, a i θ * x ^ i` be nondecreasing on a set
containing `φ θ` and `ψ θ` for all `θ` on a right neighbourhood.  Then `jetComp α b` is
lexicographically at most `jetComp α b'`. -/
theorem jetComp_le_jetComp {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    {α : Fin (d + 1) → Fin (k + 1) → ℝ} (ha : ∀ i, HasRightGerm (a i) θ₀ (α i)) {φ ψ : ℝ → ℝ}
    {b b' : Fin (k + 1) → ℝ} (hφ : HasRightGerm φ θ₀ b) (hψ : HasRightGerm ψ θ₀ b')
    (hbb : toLex b ≤ toLex b') {domain : ℝ → Set ℝ}
    (hF : ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => ∑ i, a i θ * x ^ (i : ℕ)) (domain θ))
    (hφd : ∀ᶠ θ in 𝓝[>] θ₀, φ θ ∈ domain θ) (hψd : ∀ᶠ θ in 𝓝[>] θ₀, ψ θ ∈ domain θ) :
    toLex (jetComp α b) ≤ toLex (jetComp α b') := by
  rcases hbb.lt_or_eq with hlt | heq
  · exact hφ.toLex_le_comp hψ hlt (F := fun p => ∑ i, a i p.2 * p.1 ^ (i : ℕ)) hF hφd hψd
      (hφ.comp_polynomial ha) (hψ.comp_polynomial ha)
  · rw [toLex_inj.1 heq]

/-- If `x ↦ ∑ i, a i θ * x ^ i` is nondecreasing for all `θ` on a right neighbourhood of `θ₀`
and the coefficients have right germs `α i`, then `jetComp α` is monotone for the lexicographic
order. -/
theorem monotone_jetComp {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ} {α : Fin (d + 1) → Fin (k + 1) → ℝ}
    (ha : ∀ i, HasRightGerm (a i) θ₀ (α i))
    (hF : ∀ᶠ θ in 𝓝[>] θ₀, Monotone fun x => ∑ i, a i θ * x ^ (i : ℕ)) :
    Monotone fun b : Lex (Fin (k + 1) → ℝ) => toLex (jetComp α (ofLex b)) := fun b b' hbb =>
  jetComp_le_jetComp ha (hasRightGerm_sum (θ₀ := θ₀) (ofLex b)) (hasRightGerm_sum (ofLex b'))
    hbb (domain := fun _ => univ) (hF.mono fun _ h => h.monotoneOn _)
    (Eventually.of_forall fun _ => mem_univ _) (Eventually.of_forall fun _ => mem_univ _)

/-- **Monotonicity of the jet transport of a `C^k` map.**  Let `φ` and `ψ` have right germs `b`
and `b'` with `b` lexicographically at most `b'`, let `F` be `C^k` at `(b 0, θ₀)` and
`(b' 0, θ₀)`, and let `F` be nondecreasing in its first argument on a set containing `φ θ` and
`ψ θ` for all `θ` on a right neighbourhood.  Then `jetTransport F θ₀ b` is lexicographically at
most `jetTransport F θ₀ b'`. -/
theorem jetTransport_le_jetTransport {φ ψ : ℝ → ℝ} {b b' : Fin (k + 1) → ℝ}
    (hφ : HasRightGerm φ θ₀ b) (hψ : HasRightGerm ψ θ₀ b') (hbb : toLex b ≤ toLex b')
    {F : ℝ × ℝ → ℝ} (hFb : ContDiffAt ℝ k F (b 0, θ₀)) (hFb' : ContDiffAt ℝ k F (b' 0, θ₀))
    {domain : ℝ → Set ℝ} (hF : ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => F (x, θ)) (domain θ))
    (hφd : ∀ᶠ θ in 𝓝[>] θ₀, φ θ ∈ domain θ) (hψd : ∀ᶠ θ in 𝓝[>] θ₀, ψ θ ∈ domain θ) :
    toLex (jetTransport F θ₀ b) ≤ toLex (jetTransport F θ₀ b') := by
  rcases hbb.lt_or_eq with hlt | heq
  · exact hφ.toLex_le_comp hψ hlt hF hφd hψd (hφ.comp_contDiffAt hFb)
      (hψ.comp_contDiffAt hFb')
  · rw [toLex_inj.1 heq]

/-- If `F` is `C^k` at every point `(x, θ₀)` and nondecreasing in its first argument for all `θ`
on a right neighbourhood of `θ₀`, then `jetTransport F θ₀` is monotone for the lexicographic
order. -/
theorem monotone_jetTransport {F : ℝ × ℝ → ℝ} (hFk : ∀ x, ContDiffAt ℝ k F (x, θ₀))
    (hF : ∀ᶠ θ in 𝓝[>] θ₀, Monotone fun x => F (x, θ)) :
    Monotone fun b : Lex (Fin (k + 1) → ℝ) => toLex (jetTransport F θ₀ (ofLex b)) :=
  fun b b' hbb => jetTransport_le_jetTransport (hasRightGerm_sum (θ₀ := θ₀) (ofLex b))
    (hasRightGerm_sum (ofLex b')) hbb (hFk _) (hFk _) (domain := fun _ => univ)
    (hF.mono fun _ h => h.monotoneOn _) (Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun _ => mem_univ _)

end Maths
