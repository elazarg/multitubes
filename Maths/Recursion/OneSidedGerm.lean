/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Order.PiLex

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided germs and the lexicographic order on jets

A function `f : ℝ → ℝ` has *right `k`-germ* `c : Fin (k + 1) → ℝ` at `θ₀` when
`f θ = ∑ j, c j * (θ - θ₀) ^ j + o((θ - θ₀) ^ k)` as `θ` decreases to `θ₀`
(`Maths.HasRightGerm`), and *left `k`-germ* `c` when the same expansion holds as `θ` increases
to `θ₀` (`Maths.HasLeftGerm`).  The value at `θ₀` itself is not constrained.  A function that is
`C^k` on `[θ₀, b]` has as right germ its one-sided Taylor coefficients
(`Maths.hasRightGerm_of_contDiffOn`), and symmetrically on the left
(`Maths.hasLeftGerm_of_contDiffOn`).

Germs compare lexicographically.  If the right germ of `g` is lexicographically smaller than
that of `f`, then `g < f` on a right neighbourhood of `θ₀`
(`Maths.HasRightGerm.eventually_lt`); in particular right germs are unique
(`Maths.HasRightGerm.unique`), and `f ≤ g` on a right neighbourhood forces the germ of `f` to be
lexicographically at most that of `g` (`Maths.HasRightGerm.toLex_le_of_eventually_le`).  For a
`C^k` function the comparison is of the vectors of one-sided derivatives
(`Maths.eventually_lt_of_contDiffOn_right`).  On the left the substitution `θ ↦ 2 θ₀ - θ`
reverses the sign of the odd coefficients (`Maths.hasLeftGerm_iff_hasRightGerm_reflect`), so the
comparison uses the *alternating* jet `(c₀, -c₁, c₂, -c₃, …)` (`Maths.alternatingJet`,
`Maths.HasLeftGerm.eventually_lt`), which is not the reverse of the lexicographic order.

**Germs of finite maxima.**  If `z` agrees on a right neighbourhood of `θ₀` with the maximum of
finitely many functions with right germs, its right germ is the lexicographic maximum of their
germs (`Maths.hasRightGerm_of_eventually_eq_sup'`).  Ties need no special treatment: any index
whose germ is lexicographically largest serves, even when the functions with that germ cross
infinitely often near `θ₀`.  When the largest germ is attained at a single index, `z` agrees
with that function on a right neighbourhood
(`Maths.eventually_eq_of_eventually_eq_sup'`).  This is the finite-index, higher-order analogue
of Danskin's theorem.  On the left the maximum is taken in the alternating order
(`Maths.hasLeftGerm_of_eventually_eq_sup'`).

**Monotone composition.**  A map nondecreasing in its first argument preserves the
lexicographic order of right germs whenever the composites have germs
(`Maths.HasRightGerm.toLex_le_comp`), at every order.  At order one, a map differentiable at
the base point sends a right `1`-germ `(c₀, c₁)` to `(F (c₀, θ₀), F' (c₁, 1))`
(`Maths.HasRightGerm.comp_hasFDerivAt`), and this first-order jet transport is monotone
(`Maths.HasRightGerm.firstOrderJet_le`).

## Main definitions

* `Maths.HasRightGerm`: the right `k`-germ of a function at a point.
* `Maths.HasLeftGerm`: the left `k`-germ.
* `Maths.alternatingJet`: the jet with the signs of its odd coefficients reversed.

## Main results

* `Maths.hasRightGerm_of_contDiffOn`, `Maths.hasLeftGerm_of_contDiffOn`: one-sided Taylor
  expansions of `C^k` functions.
* `Maths.HasRightGerm.eventually_lt`: a lexicographically larger right germ is eventually
  larger on the right.
* `Maths.HasRightGerm.toLex_le_of_eventually_le`, `Maths.HasRightGerm.unique`: its
  contrapositive and uniqueness of right germs.
* `Maths.eventually_lt_of_contDiffOn_right`, `Maths.eventually_lt_of_contDiffOn_left`: the
  comparison by one-sided derivatives.
* `Maths.hasLeftGerm_iff_hasRightGerm_reflect`: left germs are alternating right germs of the
  reflected function.
* `Maths.HasLeftGerm.eventually_lt`, `Maths.HasLeftGerm.toLex_le_of_eventually_le`: the
  comparison on the left, in the alternating order.
* `Maths.hasRightGerm_of_eventually_eq_sup'`: the right germ of a finite maximum is the
  lexicographic maximum of the germs.
* `Maths.exists_hasRightGerm_of_eventually_eq_sup'`: the maximum is attained and dominates every
  germ.
* `Maths.eventually_eq_of_eventually_eq_sup'`: a strict lexicographic maximizer is eventually
  the maximum.
* `Maths.hasLeftGerm_of_eventually_eq_sup'`: the left germ of a finite maximum is the maximum of
  the germs in the alternating order.
* `Maths.HasRightGerm.toLex_le_comp`: monotone composition preserves the order of germs.
* `Maths.HasRightGerm.comp_hasFDerivAt`: the first-order chain rule for right germs.
* `Maths.HasRightGerm.firstOrderJet_le`: monotonicity of the first-order jet transport.

## TODO

* The explicit order-`k` jet transport of a `C^k` map of two variables, as the truncated
  composition of its bivariate Taylor polynomial (Faà di Bruno's formula).  The chain rule along
  the polynomial curve of a jet is `Maths.HasRightGerm.comp_contDiffAt`, the explicit formula
  for maps polynomial in the state is `Maths.jetComp`, and monotonicity
  (`Maths.HasRightGerm.toLex_le_comp`) needs no formula.

## References

* J. M. Danskin, *The theory of max-min, with applications*, SIAM J. Appl. Math. 14 (1966),
  641-664.

## Tags

Taylor jet, one-sided derivative, germ, lexicographic order, Danskin's theorem, parametric
sensitivity, Taylor mode
-/

@[expose] public section

open Filter Asymptotics Topology Set

namespace Maths

variable {k : ℕ} {θ₀ : ℝ}

/-- `f` has right `k`-germ `c` at `θ₀`: `f θ - ∑ j, c j * (θ - θ₀) ^ j` is `o((θ - θ₀) ^ k)` as
`θ` decreases to `θ₀`. -/
def HasRightGerm (f : ℝ → ℝ) (θ₀ : ℝ) (c : Fin (k + 1) → ℝ) : Prop :=
  (fun θ => f θ - ∑ j, c j * (θ - θ₀) ^ (j : ℕ)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ k

/-- `f` has left `k`-germ `c` at `θ₀`: `f θ - ∑ j, c j * (θ - θ₀) ^ j` is `o((θ - θ₀) ^ k)` as
`θ` increases to `θ₀`. -/
def HasLeftGerm (f : ℝ → ℝ) (θ₀ : ℝ) (c : Fin (k + 1) → ℝ) : Prop :=
  (fun θ => f θ - ∑ j, c j * (θ - θ₀) ^ (j : ℕ)) =o[𝓝[<] θ₀] fun θ => (θ - θ₀) ^ k

/-- The jet `(c₀, -c₁, c₂, -c₃, …)`: the signs of the odd coefficients reversed. -/
def alternatingJet (c : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun j => (-1) ^ (j : ℕ) * c j

/-- Reversing the signs of the odd coefficients twice gives back the jet. -/
@[simp] theorem alternatingJet_alternatingJet (c : Fin (k + 1) → ℝ) :
    alternatingJet (alternatingJet c) = c := by
  funext j
  simp only [alternatingJet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-! ### The eventual comparison -/

/-- If the first nonzero coefficient of `d` is positive and `u` tends to zero through positive
values, then `∑ j, d j * u ^ j` plus a remainder `o(u ^ k)` is eventually positive. -/
theorem eventually_pos_of_toLex_pos {l : Filter ℝ} {u : ℝ → ℝ} (hu : Tendsto u l (𝓝 0))
    (hpos : ∀ᶠ x in l, 0 < u x) {d : Fin (k + 1) → ℝ} (hd : toLex 0 < toLex d) {r : ℝ → ℝ}
    (hr : r =o[l] fun x => u x ^ k) :
    ∀ᶠ x in l, 0 < ∑ j, d j * u x ^ (j : ℕ) + r x := by
  obtain ⟨i, hi, hdi⟩ := hd
  have hzero : ∀ j < i, d j = 0 := fun j hj => (hi j hj).symm
  have hdi : 0 < d i := hdi
  have hk : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.2
  have hpow : ∀ {m n : ℕ}, m < n → (fun x => u x ^ n) =o[l] fun x => u x ^ m :=
    fun hmn => (isLittleO_pow_pow hmn).comp_tendsto hu
  have hrest : (fun x => ∑ j ∈ Finset.univ.erase i, d j * u x ^ (j : ℕ) + r x) =o[l]
      fun x => u x ^ (i : ℕ) := by
    refine IsLittleO.add (IsLittleO.fun_sum fun j hj => ?_) ?_
    · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hij
      · simp [hzero j hji]
      · exact (hpow (show (i : ℕ) < j from hij)).const_mul_left (d j)
    · rcases hk.lt_or_eq with hlt | heq
      · exact hr.trans (hpow hlt)
      · simpa [heq] using hr
  filter_upwards [hrest.def (half_pos hdi), hpos] with x hx hux
  have hui : 0 < u x ^ (i : ℕ) := pow_pos hux _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hui] at hx
  have := neg_abs_le (∑ j ∈ Finset.univ.erase i, d j * u x ^ (j : ℕ) + r x)
  have := mul_pos hdi hui
  linarith

/-- From `toLex b < toLex a`, the first nonzero coefficient of `a - b` is positive. -/
private theorem toLex_zero_lt_sub {a b : Fin (k + 1) → ℝ} (h : toLex b < toLex a) :
    toLex 0 < toLex (a - b) := by
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have hj' : b j = a j := hi j hj
    change (0 : ℝ) = a j - b j
    rw [hj', sub_self]
  · change (0 : ℝ) < a i - b i
    exact sub_pos.2 hlt

/-- `θ - θ₀` tends to zero as `θ` decreases to `θ₀`. -/
private theorem tendsto_sub_nhdsGT : Tendsto (fun θ => θ - θ₀) (𝓝[>] θ₀) (𝓝 0) := by
  simpa using (tendsto_id.sub_const θ₀).mono_left (nhdsWithin_le_nhds (a := θ₀))

/-- **Eventual comparison.**  If the right germ of `g` at `θ₀` is lexicographically smaller
than that of `f`, then `g < f` on a right neighbourhood of `θ₀`. -/
theorem HasRightGerm.eventually_lt {f g : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}
    (hf : HasRightGerm f θ₀ a) (hg : HasRightGerm g θ₀ b) (hlt : toLex b < toLex a) :
    ∀ᶠ θ in 𝓝[>] θ₀, g θ < f θ := by
  have key := eventually_pos_of_toLex_pos tendsto_sub_nhdsGT
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ₀ < θ) => sub_pos.2 hθ)
    (toLex_zero_lt_sub hlt) (hf.sub hg)
  filter_upwards [key] with θ hθ
  have hsum : ∑ j, (a - b) j * (θ - θ₀) ^ (j : ℕ) =
      ∑ j, a j * (θ - θ₀) ^ (j : ℕ) - ∑ j, b j * (θ - θ₀) ^ (j : ℕ) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [hsum] at hθ
  linarith

/-- If `f ≤ g` on a right neighbourhood of `θ₀`, the right germ of `f` is lexicographically at
most that of `g`. -/
theorem HasRightGerm.toLex_le_of_eventually_le {f g : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}
    (hf : HasRightGerm f θ₀ a) (hg : HasRightGerm g θ₀ b)
    (hle : ∀ᶠ θ in 𝓝[>] θ₀, f θ ≤ g θ) : toLex a ≤ toLex b := by
  by_contra hlt
  obtain ⟨θ, hθ, hθ'⟩ := ((hf.eventually_lt hg (not_le.1 hlt)).and hle).exists
  linarith

/-- Right germs are unique. -/
theorem HasRightGerm.unique {f : ℝ → ℝ} {a b : Fin (k + 1) → ℝ} (ha : HasRightGerm f θ₀ a)
    (hb : HasRightGerm f θ₀ b) : a = b :=
  toLex_inj.1 <| le_antisymm
    (ha.toLex_le_of_eventually_le hb (Eventually.of_forall fun _ => le_rfl))
    (hb.toLex_le_of_eventually_le ha (Eventually.of_forall fun _ => le_rfl))

/-- A right germ depends only on the values on a right neighbourhood. -/
theorem HasRightGerm.congr {f g : ℝ → ℝ} {c : Fin (k + 1) → ℝ} (hf : HasRightGerm f θ₀ c)
    (hfg : ∀ᶠ θ in 𝓝[>] θ₀, f θ = g θ) : HasRightGerm g θ₀ c :=
  hf.congr' (hfg.mono fun θ hθ => by simp only [hθ]) EventuallyEq.rfl

/-! ### Taylor coefficients -/

/-- Dividing the coordinates by the factorials of their indices preserves the lexicographic
order. -/
private theorem toLex_div_factorial_lt {a b : Fin (k + 1) → ℝ} (h : toLex b < toLex a) :
    toLex (fun j : Fin (k + 1) => b j / (j : ℕ).factorial) <
      toLex (fun j : Fin (k + 1) => a j / (j : ℕ).factorial) := by
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i, fun j hj => ?_, div_lt_div_of_pos_right hlt (by exact_mod_cast Nat.factorial_pos _)⟩
  have hj' : b j = a j := hi j hj
  change b j / _ = a j / _
  rw [hj']

/-- Taylor expansion as a germ along a filter below `𝓝[s] θ₀`. -/
theorem isLittleO_taylor_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hθ₀ : θ₀ ∈ s) (hf : ContDiffOn ℝ k f s) {l : Filter ℝ} (hl : l ≤ 𝓝[s] θ₀) :
    (fun θ => f θ - ∑ j : Fin (k + 1),
        iteratedDerivWithin j f s θ₀ / (j : ℕ).factorial * (θ - θ₀) ^ (j : ℕ)) =o[l]
      fun θ => (θ - θ₀) ^ k := by
  refine ((taylor_isLittleO hs hθ₀ hf).mono hl).congr_left fun θ => ?_
  rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range
    (fun j => (((j.factorial : ℝ))⁻¹ * (θ - θ₀) ^ j) • iteratedDerivWithin j f s θ₀)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  ring

/-- A function `C^k` on `[θ₀, b]` has as right `k`-germ at `θ₀` its one-sided Taylor
coefficients. -/
theorem hasRightGerm_of_contDiffOn {f : ℝ → ℝ} {b : ℝ} (hb : θ₀ < b)
    (hf : ContDiffOn ℝ k f (Icc θ₀ b)) :
    HasRightGerm f θ₀ fun j : Fin (k + 1) =>
      iteratedDerivWithin j f (Icc θ₀ b) θ₀ / (j : ℕ).factorial :=
  isLittleO_taylor_of_contDiffOn (convex_Icc _ _) (left_mem_Icc.2 hb.le) hf <| by
    rw [nhdsWithin_Icc_eq_nhdsGE hb]
    exact nhdsWithin_mono _ Ioi_subset_Ici_self

/-- A function `C^k` on `[a, θ₀]` has as left `k`-germ at `θ₀` its one-sided Taylor
coefficients. -/
theorem hasLeftGerm_of_contDiffOn {f : ℝ → ℝ} {a : ℝ} (ha : a < θ₀)
    (hf : ContDiffOn ℝ k f (Icc a θ₀)) :
    HasLeftGerm f θ₀ fun j : Fin (k + 1) =>
      iteratedDerivWithin j f (Icc a θ₀) θ₀ / (j : ℕ).factorial :=
  isLittleO_taylor_of_contDiffOn (convex_Icc _ _) (right_mem_Icc.2 ha.le) hf <| by
    rw [nhdsWithin_Icc_eq_nhdsLE ha]
    exact nhdsWithin_mono _ Iio_subset_Iic_self

/-- **Comparison by one-sided derivatives.**  If `f` and `g` are `C^k` on `[θ₀, b]` and the
vector of one-sided derivatives `(g θ₀, g' θ₀, …, g⁽ᵏ⁾ θ₀)` is lexicographically smaller than
that of `f`, then `g < f` on a right neighbourhood of `θ₀`. -/
theorem eventually_lt_of_contDiffOn_right {f g : ℝ → ℝ} {b : ℝ} (hb : θ₀ < b)
    (hf : ContDiffOn ℝ k f (Icc θ₀ b)) (hg : ContDiffOn ℝ k g (Icc θ₀ b))
    (hlt : toLex (fun j : Fin (k + 1) => iteratedDerivWithin j g (Icc θ₀ b) θ₀) <
      toLex (fun j : Fin (k + 1) => iteratedDerivWithin j f (Icc θ₀ b) θ₀)) :
    ∀ᶠ θ in 𝓝[>] θ₀, g θ < f θ :=
  (hasRightGerm_of_contDiffOn hb hf).eventually_lt (hasRightGerm_of_contDiffOn hb hg)
    (toLex_div_factorial_lt hlt)

/-! ### The left side -/

/-- The reflection `θ ↦ 2 θ₀ - θ` turns germs along one filter into alternating germs along
another. -/
private theorem isLittleO_reflect {l l' : Filter ℝ} (hρ : Tendsto (fun θ => 2 * θ₀ - θ) l l')
    {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ}
    (h : (fun θ => f θ - ∑ j, c j * (θ - θ₀) ^ (j : ℕ)) =o[l'] fun θ => (θ - θ₀) ^ k) :
    (fun θ => f (2 * θ₀ - θ) - ∑ j, alternatingJet c j * (θ - θ₀) ^ (j : ℕ)) =o[l]
      fun θ => (θ - θ₀) ^ k := by
  refine ((h.comp_tendsto hρ).trans_isBigO (isBigO_of_le l fun θ => le_of_eq ?_)).congr_left
    fun θ => ?_
  · simp only [Function.comp_apply, norm_pow, Real.norm_eq_abs]
    rw [show 2 * θ₀ - θ - θ₀ = -(θ - θ₀) by ring, abs_neg]
  · simp only [Function.comp_apply, alternatingJet]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * θ₀ - θ - θ₀ = -1 * (θ - θ₀) by ring, mul_pow]
    ring

/-- The reflection about `θ₀` maps the left neighbourhoods to the right ones. -/
private theorem tendsto_reflect_nhdsLT :
    Tendsto (fun θ => 2 * θ₀ - θ) (𝓝[<] θ₀) (𝓝[>] θ₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto' θ₀ θ₀ (by simp [two_mul])).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ < θ₀) => show θ₀ < 2 * θ₀ - θ by linarith)

/-- The reflection about `θ₀` maps the right neighbourhoods to the left ones. -/
private theorem tendsto_reflect_nhdsGT :
    Tendsto (fun θ => 2 * θ₀ - θ) (𝓝[>] θ₀) (𝓝[<] θ₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto' θ₀ θ₀ (by simp [two_mul])).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ₀ < θ) => show 2 * θ₀ - θ < θ₀ by linarith)

/-- **Reflection.**  A left germ is the alternating right germ of the function reflected about
`θ₀`. -/
theorem hasLeftGerm_iff_hasRightGerm_reflect {f : ℝ → ℝ} {c : Fin (k + 1) → ℝ} :
    HasLeftGerm f θ₀ c ↔ HasRightGerm (fun θ => f (2 * θ₀ - θ)) θ₀ (alternatingJet c) := by
  refine ⟨isLittleO_reflect tendsto_reflect_nhdsGT, fun h => ?_⟩
  unfold HasLeftGerm
  simpa using isLittleO_reflect tendsto_reflect_nhdsLT h

/-- **Eventual comparison on the left.**  If the alternating left germ of `g` at `θ₀` is
lexicographically smaller than that of `f`, then `g < f` on a left neighbourhood of `θ₀`. -/
theorem HasLeftGerm.eventually_lt {f g : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}
    (hf : HasLeftGerm f θ₀ a) (hg : HasLeftGerm g θ₀ b)
    (hlt : toLex (alternatingJet b) < toLex (alternatingJet a)) :
    ∀ᶠ θ in 𝓝[<] θ₀, g θ < f θ := by
  have := tendsto_reflect_nhdsLT.eventually
    ((hasLeftGerm_iff_hasRightGerm_reflect.1 hf).eventually_lt
      (hasLeftGerm_iff_hasRightGerm_reflect.1 hg) hlt)
  simpa using this

/-- If `f ≤ g` on a left neighbourhood of `θ₀`, the alternating left germ of `f` is
lexicographically at most that of `g`. -/
theorem HasLeftGerm.toLex_le_of_eventually_le {f g : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}
    (hf : HasLeftGerm f θ₀ a) (hg : HasLeftGerm g θ₀ b)
    (hle : ∀ᶠ θ in 𝓝[<] θ₀, f θ ≤ g θ) : toLex (alternatingJet a) ≤ toLex (alternatingJet b) := by
  by_contra hlt
  obtain ⟨θ, hθ, hθ'⟩ := ((hf.eventually_lt hg (not_le.1 hlt)).and hle).exists
  linarith

/-- **Comparison by one-sided derivatives on the left.**  If `f` and `g` are `C^k` on
`[a, θ₀]` and the alternating vector of one-sided derivatives
`(g θ₀, -g' θ₀, g'' θ₀, …)` is lexicographically smaller than that of `f`, then `g < f` on a
left neighbourhood of `θ₀`. -/
theorem eventually_lt_of_contDiffOn_left {f g : ℝ → ℝ} {a : ℝ} (ha : a < θ₀)
    (hf : ContDiffOn ℝ k f (Icc a θ₀)) (hg : ContDiffOn ℝ k g (Icc a θ₀))
    (hlt : toLex (alternatingJet fun j : Fin (k + 1) => iteratedDerivWithin j g (Icc a θ₀) θ₀) <
      toLex (alternatingJet fun j : Fin (k + 1) => iteratedDerivWithin j f (Icc a θ₀) θ₀)) :
    ∀ᶠ θ in 𝓝[<] θ₀, g θ < f θ := by
  refine (hasLeftGerm_of_contDiffOn ha hf).eventually_lt (hasLeftGerm_of_contDiffOn ha hg) ?_
  have hdiv : ∀ D : Fin (k + 1) → ℝ, alternatingJet (fun j : Fin (k + 1) =>
      D j / (j : ℕ).factorial) = fun j => alternatingJet D j / (j : ℕ).factorial := fun D => by
    funext j
    simp only [alternatingJet, mul_div_assoc]
  rw [hdiv, hdiv]
  exact toLex_div_factorial_lt hlt

/-! ### Germs of finite maxima -/

/-- **Germ of a finite maximum.**  Suppose `z` agrees on a right neighbourhood of `θ₀` with the
maximum over a nonempty finite set `s` of functions `f i` with right germs `c i`.  Then the right
germ of `z` is `c i₀` for any `i₀ ∈ s` whose germ is lexicographically largest. -/
theorem hasRightGerm_of_eventually_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i ∈ s, HasRightGerm (f i) θ₀ (c i))
    {z : ℝ → ℝ} (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = s.sup' hs fun i => f i θ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, toLex (c i) ≤ toLex (c i₀)) : HasRightGerm z θ₀ (c i₀) := by
  have hlt : ∀ᶠ θ in 𝓝[>] θ₀, ∀ i ∈ s, c i ≠ c i₀ → f i θ < f i₀ θ := by
    refine (eventually_all_finset s).2 fun i hi => ?_
    by_cases hc : c i = c i₀
    · exact Eventually.of_forall fun _ h => absurd hc h
    · exact ((hf i₀ hi₀).eventually_lt (hf i hi)
        (lt_of_le_of_ne (hmax i hi) (toLex_inj.not.2 hc))).mono fun _ h _ => h
  have hties : (fun θ => ∑ i ∈ s with c i = c i₀, |f i θ - f i₀ θ|) =o[𝓝[>] θ₀]
      fun θ => (θ - θ₀) ^ k := by
    refine IsLittleO.fun_sum fun i hi => isLittleO_abs_left.2 ?_
    obtain ⟨hi, hc⟩ := Finset.mem_filter.1 hi
    have := (hf i hi).sub (hf i₀ hi₀)
    rw [hc] at this
    exact this.congr_left fun θ => by ring
  have hbound : (fun θ => z θ - f i₀ θ) =O[𝓝[>] θ₀]
      fun θ => ∑ i ∈ s with c i = c i₀, |f i θ - f i₀ θ| := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hz, hlt] with θ hzθ hltθ
    obtain ⟨j, hj, hzj⟩ := s.exists_mem_eq_sup' hs fun i => f i θ
    have hle : f i₀ θ ≤ z θ := hzθ ▸ Finset.le_sup' (fun i => f i θ) hi₀
    have hcj : c j = c i₀ := by
      by_contra hne
      have := hltθ j hj hne
      rw [hzθ, hzj] at hle
      linarith
    have hmem : j ∈ {i ∈ s | c i = c i₀} := Finset.mem_filter.2 ⟨hj, hcj⟩
    have hsum := Finset.single_le_sum (fun i _ => abs_nonneg (f i θ - f i₀ θ)) hmem
    rw [hzθ, hzj] at hle ⊢
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact hsum.trans (le_abs_self _)
  exact ((hbound.trans_isLittleO hties).add (hf i₀ hi₀)).congr_left fun θ => by ring

/-- The lexicographically largest germ of a nonempty finite family is attained, it is the right
germ of any function agreeing with the maximum of the family on a right neighbourhood, and it
dominates every germ of the family. -/
theorem exists_hasRightGerm_of_eventually_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i ∈ s, HasRightGerm (f i) θ₀ (c i))
    {z : ℝ → ℝ} (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = s.sup' hs fun i => f i θ) :
    ∃ i₀ ∈ s, (∀ i ∈ s, toLex (c i) ≤ toLex (c i₀)) ∧ HasRightGerm z θ₀ (c i₀) := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => toLex (c i)) hs
  exact ⟨i₀, hi₀, hmax, hasRightGerm_of_eventually_eq_sup' hs hf hz hi₀ hmax⟩

/-- If a single index has a lexicographically strictly largest germ, the maximum agrees with
that function on a right neighbourhood. -/
theorem eventually_eq_of_eventually_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i ∈ s, HasRightGerm (f i) θ₀ (c i))
    {z : ℝ → ℝ} (hz : ∀ᶠ θ in 𝓝[>] θ₀, z θ = s.sup' hs fun i => f i θ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, i ≠ i₀ → toLex (c i) < toLex (c i₀)) :
    ∀ᶠ θ in 𝓝[>] θ₀, z θ = f i₀ θ := by
  have hlt : ∀ᶠ θ in 𝓝[>] θ₀, ∀ i ∈ s, i ≠ i₀ → f i θ < f i₀ θ :=
    (eventually_all_finset s).2 fun i hi => by
      by_cases h : i = i₀
      · exact Eventually.of_forall fun _ hne => absurd h hne
      · exact ((hf i₀ hi₀).eventually_lt (hf i hi) (hmax i hi h)).mono fun _ h _ => h
  filter_upwards [hz, hlt] with θ hzθ hltθ
  refine hzθ.trans (le_antisymm (Finset.sup'_le hs _ fun i hi => ?_)
    (Finset.le_sup' (fun i => f i θ) hi₀))
  by_cases h : i = i₀
  · exact h ▸ le_rfl
  · exact (hltθ i hi h).le

/-- **Left germ of a finite maximum.**  Suppose `z` agrees on a left neighbourhood of `θ₀` with
the maximum over a nonempty finite set `s` of functions `f i` with left germs `c i`.  Then the
left germ of `z` is `c i₀` for any `i₀ ∈ s` whose alternating germ is lexicographically
largest. -/
theorem hasLeftGerm_of_eventually_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {c : ι → Fin (k + 1) → ℝ} (hf : ∀ i ∈ s, HasLeftGerm (f i) θ₀ (c i))
    {z : ℝ → ℝ} (hz : ∀ᶠ θ in 𝓝[<] θ₀, z θ = s.sup' hs fun i => f i θ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, toLex (alternatingJet (c i)) ≤ toLex (alternatingJet (c i₀))) :
    HasLeftGerm z θ₀ (c i₀) :=
  hasLeftGerm_iff_hasRightGerm_reflect.2 <| hasRightGerm_of_eventually_eq_sup' hs
    (f := fun i θ => f i (2 * θ₀ - θ)) (c := fun i => alternatingJet (c i))
    (fun i hi => hasLeftGerm_iff_hasRightGerm_reflect.1 (hf i hi))
    (tendsto_reflect_nhdsGT.eventually hz) hi₀ hmax

/-! ### Monotone composition -/

/-- **Monotone composition.**  Let `φ` and `ψ` have right germs `a` and `b` with `a`
lexicographically smaller than `b`, and let `F` be nondecreasing in its first argument on a set
containing `φ θ` and `ψ θ` for all `θ` on a right neighbourhood.  If the composites
`θ ↦ F (φ θ, θ)` and `θ ↦ F (ψ θ, θ)` have right germs `A` and `B`, then `A` is
lexicographically at most `B`. -/
theorem HasRightGerm.toLex_le_comp {φ ψ : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}
    (hφ : HasRightGerm φ θ₀ a) (hψ : HasRightGerm ψ θ₀ b) (hab : toLex a < toLex b)
    {F : ℝ × ℝ → ℝ} {domain : ℝ → Set ℝ}
    (hF : ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => F (x, θ)) (domain θ))
    (hφd : ∀ᶠ θ in 𝓝[>] θ₀, φ θ ∈ domain θ) (hψd : ∀ᶠ θ in 𝓝[>] θ₀, ψ θ ∈ domain θ)
    {A B : Fin (k + 1) → ℝ} (hA : HasRightGerm (fun θ => F (φ θ, θ)) θ₀ A)
    (hB : HasRightGerm (fun θ => F (ψ θ, θ)) θ₀ B) : toLex A ≤ toLex B := by
  refine hA.toLex_le_of_eventually_le hB ?_
  filter_upwards [hψ.eventually_lt hφ hab, hF, hφd, hψd] with θ hlt hmono hφθ hψθ
  exact hmono hφθ hψθ hlt.le

/-- **First-order chain rule.**  If `φ` has right `1`-germ `c` at `θ₀` and `F` is
differentiable at `(c 0, θ₀)`, then `θ ↦ F (φ θ, θ)` has right `1`-germ
`(F (c 0, θ₀), F' (c 1, 1))`. -/
theorem HasRightGerm.comp_hasFDerivAt {φ : ℝ → ℝ} {c : Fin 2 → ℝ} (hφ : HasRightGerm φ θ₀ c)
    {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} (hF : HasFDerivAt F F' (c 0, θ₀)) :
    HasRightGerm (fun θ => F (φ θ, θ)) θ₀ ![F (c 0, θ₀), F' (c 1, 1)] := by
  have hpoly : ∀ (d : Fin (1 + 1) → ℝ) (θ : ℝ),
      ∑ j, d j * (θ - θ₀) ^ (j : ℕ) = d 0 + d 1 * (θ - θ₀) := fun d θ => by
    simp [Fin.sum_univ_succ]
  unfold HasRightGerm at hφ ⊢
  simp only [hpoly, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hφ ⊢
  set e : ℝ → ℝ := fun θ => φ θ - (c 0 + c 1 * (θ - θ₀)) with he
  have hsub : (fun θ => θ - θ₀) =O[𝓝[>] θ₀] fun θ => θ - θ₀ := isBigO_refl _ _
  have hφ0 : (fun θ => φ θ - c 0) =O[𝓝[>] θ₀] fun θ => θ - θ₀ :=
    (hφ.isBigO.add (hsub.const_mul_left (c 1))).congr_left fun θ => by ring
  have hlim : Tendsto (fun θ => (φ θ, θ)) (𝓝[>] θ₀) (𝓝 (c 0, θ₀)) := by
    refine Tendsto.prodMk_nhds ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have := (hφ0.trans_tendsto tendsto_sub_nhdsGT).add_const (c 0)
    simpa using this
  have hlin := (hasFDerivAt_iff_isLittleO.1 hF).comp_tendsto hlim
  have hpair : (fun θ => (φ θ, θ) - (c 0, θ₀)) =O[𝓝[>] θ₀] fun θ => θ - θ₀ :=
    (hφ0.prod_left hsub).congr_left fun θ => by simp
  have hrem : (fun θ => F' (e θ, 0)) =o[𝓝[>] θ₀] fun θ => θ - θ₀ :=
    (F'.isBigO_comp _ _).trans_isLittleO
      ((hφ.prod_left (isLittleO_zero _ _)).congr_left fun θ => rfl)
  refine ((hlin.trans_isBigO hpair).add hrem).congr_left fun θ => ?_
  have hsplit : (φ θ, θ) - (c 0, θ₀) = (e θ, 0) + (θ - θ₀) • (c 1, 1) := by
    ext
    · simp [he]
      ring
    · simp
  simp only [Function.comp_apply, hsplit, map_add, map_smul, smul_eq_mul]
  ring

/-- **Monotonicity of the first-order jet transport.**  Let `φ` and `ψ` have right `1`-germs `a`
and `b` with `a` lexicographically at most `b`, let `F` be differentiable at `(a 0, θ₀)` and
`(b 0, θ₀)` with derivatives `Fa'` and `Fb'`, and let `F` be nondecreasing in its first argument
on a set containing `φ θ` and `ψ θ` for all `θ` on a right neighbourhood.  Then
`(F (a 0, θ₀), Fa' (a 1, 1))` is lexicographically at most `(F (b 0, θ₀), Fb' (b 1, 1))`. -/
theorem HasRightGerm.firstOrderJet_le {φ ψ : ℝ → ℝ} {a b : Fin 2 → ℝ}
    (hφ : HasRightGerm φ θ₀ a) (hψ : HasRightGerm ψ θ₀ b) (hab : toLex a ≤ toLex b)
    {F : ℝ × ℝ → ℝ} {Fa' Fb' : ℝ × ℝ →L[ℝ] ℝ} (hFa : HasFDerivAt F Fa' (a 0, θ₀))
    (hFb : HasFDerivAt F Fb' (b 0, θ₀)) {domain : ℝ → Set ℝ}
    (hF : ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => F (x, θ)) (domain θ))
    (hφd : ∀ᶠ θ in 𝓝[>] θ₀, φ θ ∈ domain θ) (hψd : ∀ᶠ θ in 𝓝[>] θ₀, ψ θ ∈ domain θ) :
    toLex ![F (a 0, θ₀), Fa' (a 1, 1)] ≤ toLex ![F (b 0, θ₀), Fb' (b 1, 1)] := by
  rcases hab.lt_or_eq with hlt | heq
  · exact hφ.toLex_le_comp hψ hlt hF hφd hψd (hφ.comp_hasFDerivAt hFa)
      (hψ.comp_hasFDerivAt hFb)
  · obtain rfl : a = b := toLex_inj.1 heq
    rw [hFa.unique hFb]

end Maths
