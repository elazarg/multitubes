/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fixed points of exact algebraic degree `2 ^ k`

A *quadratic rational map* is `y ↦ a * y + b - c / (y + d)`
(`Maths.QuadraticFixedPointDegree.quadraticRationalMap`).  For `c ≥ 0` and `d > 0` it is concave on
`[0, ∞)`; for `a > 0` it is moreover strictly increasing there, and for `a ≥ 0` and `c / d ≤ b` it
maps `[0, ∞)` into itself.  It equals `(a y² + (a d + b) y + (b d - c)) / (y + d)`, so a composite
of `k` such maps is a ratio `A / B` of polynomials with `deg A ≤ 2 ^ k` and `deg B < 2 ^ k`, and its
fixed points are roots of `A - X B`, of degree at most `2 ^ k`.  This file shows that an explicit
family attains the bound for every `k`.

Take the *step map* `f y = y / 2 + 9 / 4 - (9 / 8) / (y + 1 / 2) = y (y + 5) / (2 y + 1)` and the
*closing map* `g y = y / 5 + 3 / 5 - (1 / 5) / (y + 1) = (y² + 4 y + 2) / (5 (y + 1))`, and let
`H_k = g ∘ f^[k - 1]`, the holonomy of a closed walk of `k` edges carrying `f` on the first `k - 1`
and `g` on the last.

* `H_k` is strictly increasing and concave on `[0, ∞)`, `H_k 0 = 2 / 5`, and `H_k y / y` tends to
  `1 / (5 * 2 ^ (k - 1)) < 1`; so `H_k` has exactly one positive fixed point `x_k`.
* On `[0, ∞)`, `f^[j] = A_j / B_j` with `A_0 = X`, `B_0 = 1`, `A_{j+1} = A_j (A_j + 5 B_j)` and
  `B_{j+1} = B_j (2 A_j + B_j)` in `ℤ[X]`.  The polynomial `A_j` is monic of degree `2 ^ j`, `B_j`
  has degree `2 ^ j - 1` and leading coefficient `2 ^ j`, and since
  `A_{j+1} + B_{j+1} = (A_j + B_j)² + 5 A_j B_j`, modulo `5` we have `A_j ≡ X ^ 2 ^ j` and
  `A_j + B_j ≡ (X + 1) ^ 2 ^ j`.
* The *fixed-point polynomial* `F_k = 2 (A + B)² - A² - 5 X B (A + B)`, with `A = A_{k-1}` and
  `B = B_{k-1}`, satisfies `F_k y = 5 B(y) (A(y) + B(y)) (H_k y - y)` for `y ≥ 0`, and reduces
  modulo `5` to `2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k`, of degree `2 ^ k` with leading coefficient `1`.
* Over `ZMod 5` the polynomials `X ^ 2 ^ k - 2` and `2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k` are irreducible.
  A root `β` of the second in a finite extension `L` gives `α = β / (β + 1)` with
  `α ^ 2 ^ k = 2`.  As `2` has order `4` in `(ZMod 5)ˣ`, the order of `α` is `2 ^ (k + 2)`, which
  divides `5 ^ [L : ZMod 5] - 1`; as `5` has order `2 ^ k` modulo `2 ^ (k + 2)`, `2 ^ k` divides
  `[L : ZMod 5]`.  So every irreducible factor has degree `2 ^ k`.
* A polynomial over a GCD domain whose image under a ring map into a field is irreducible of the
  same degree is irreducible over the fraction field (its primitive part is irreducible, then
  Gauss's lemma).  Hence `F_k` is irreducible over `ℚ`, and every nonnegative fixed point of `H_k`,
  in particular `x_k`, is algebraic over `ℚ` of degree exactly `2 ^ k`.

**The generic composite.**  The pair recurrence
`(A, B) ↦ (a A² + (a d + b) A B + (b d - c) B², B (A + d B))` computes a composite of quadratic
rational maps as `A / B` (`Maths.QuadraticFixedPointDegree.eval_compositePair`), and
`A - X B` is its fixed-point polynomial, of degree at most `2 ^ k`.  With indeterminate coefficients
over `R = MvPolynomial (Fin k × Fin 4) ℚ`, this polynomial specializes to a nonzero rational
multiple of `F_k`; so it has degree exactly `2 ^ k` and is irreducible over the fraction field
of `R`.

## Main definitions

* `Maths.QuadraticFixedPointDegree.quadraticRationalMap`: the map `y ↦ a * y + b - c / (y + d)`.
* `Maths.QuadraticFixedPointDegree.stepMap`, `Maths.QuadraticFixedPointDegree.closingMap`, and
  `Maths.QuadraticFixedPointDegree.holonomy`: the maps `f`, `g` and `H_k = g ∘ f^[k - 1]`.
* `Maths.QuadraticFixedPointDegree.stepNum`, `Maths.QuadraticFixedPointDegree.stepDen`: the
  numerator `A_j` and denominator `B_j` of `f^[j]`.
* `Maths.QuadraticFixedPointDegree.fixedPointPoly`: the fixed-point polynomial `F_k ∈ ℤ[X]`.
* `Maths.QuadraticFixedPointDegree.fixedPoint`: the positive fixed point `x_k` of `H_k`.
* `Maths.QuadraticFixedPointDegree.compositePair`,
  `Maths.QuadraticFixedPointDegree.compositeFixedPointPoly`, and
  `Maths.QuadraticFixedPointDegree.composite`: the pair recurrence, its fixed-point polynomial,
  and the real composite it computes.
* `Maths.QuadraticFixedPointDegree.genericFixedPointPoly`: the fixed-point polynomial of a
  composite of `k` maps with indeterminate coefficients.

## Main results

* `Maths.QuadraticFixedPointDegree.concaveOn_quadraticRationalMap`,
  `Maths.QuadraticFixedPointDegree.strictMonoOn_quadraticRationalMap`, and
  `Maths.QuadraticFixedPointDegree.mapsTo_quadraticRationalMap`: concavity, monotonicity, and
  invariance of `[0, ∞)`.
* `Maths.QuadraticFixedPointDegree.concaveOn_holonomy`,
  `Maths.QuadraticFixedPointDegree.strictMonoOn_holonomy`,
  `Maths.QuadraticFixedPointDegree.holonomy_zero`,
  `Maths.QuadraticFixedPointDegree.tendsto_holonomy_div`, and
  `Maths.QuadraticFixedPointDegree.existsUnique_fixedPoint`: the shape of `H_k` and its unique
  positive fixed point.
* `Maths.QuadraticFixedPointDegree.natDegree_stepNum`,
  `Maths.QuadraticFixedPointDegree.natDegree_stepDen`,
  `Maths.QuadraticFixedPointDegree.map_stepNum`, and
  `Maths.QuadraticFixedPointDegree.map_stepNum_add_stepDen`: degrees and reductions modulo `5`.
* `Maths.QuadraticFixedPointDegree.aeval_fixedPointPoly_eq_zero_iff`: the roots of `F_k` in
  `[0, ∞)` are the fixed points of `H_k`.
* `Maths.QuadraticFixedPointDegree.map_fixedPointPoly` and
  `Maths.QuadraticFixedPointDegree.natDegree_fixedPointPoly`: `F_k ≡ 2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k`
  modulo `5`, and `deg F_k = 2 ^ k`.
* `Maths.QuadraticFixedPointDegree.irreducible_X_pow_sub_two` and
  `Maths.QuadraticFixedPointDegree.irreducible_two_mul_X_add_one_pow_sub`: irreducibility over
  `ZMod 5`.
* `Maths.QuadraticFixedPointDegree.irreducible_map_fraction_of_irreducible_map`: irreducibility
  over a fraction field from a degree-preserving irreducible specialization.
* `Maths.QuadraticFixedPointDegree.irreducible_map_fixedPointPoly`: `F_k` is irreducible
  over `ℚ`.
* `Maths.QuadraticFixedPointDegree.natDegree_minpoly` and
  `Maths.QuadraticFixedPointDegree.natDegree_minpoly_fixedPoint`: **a nonnegative fixed point
  of `H_k`, in particular `x_k`, has algebraic degree exactly `2 ^ k` over `ℚ`**.
* `Maths.QuadraticFixedPointDegree.eval_compositeFixedPointPoly_eq_zero_iff`: the generic
  fixed-point polynomial vanishes exactly at the fixed points of the composite.
* `Maths.QuadraticFixedPointDegree.natDegree_genericFixedPointPoly` and
  `Maths.QuadraticFixedPointDegree.irreducible_genericFixedPointPoly`: with indeterminate
  coefficients, the fixed-point polynomial has degree `2 ^ k` and is irreducible over the fraction
  field.

## Implementation notes

`H_k` is `g ∘ f^[k - 1]` with truncated subtraction, so `H_0 = H_1`; the statements about degrees
assume `0 < k`.  Coefficient data for the generic composite are maps `ℕ → Fin 4 → R`, read as
`(a, b, c, d)` for each index; only the first `k` indices enter a composite of `k` maps.

## Tags

algebraic degree, minimal polynomial, irreducible polynomial, reduction modulo a prime,
Gauss's lemma, binomial `X ^ n - a` over a finite field, iterated rational map, holonomy,
fixed point, concave map
-/

@[expose] public section

noncomputable section

namespace Maths.QuadraticFixedPointDegree

open Polynomial

/-- `5` is prime, so `ZMod 5` is a field. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### The iterates of the step map as polynomial ratios -/

/-- The pair `(A_j, B_j)`: `A_0 = X`, `B_0 = 1`, `A_{j+1} = A_j (A_j + 5 B_j)`,
`B_{j+1} = B_j (2 A_j + B_j)`. -/
def stepPair : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X, 1)
  | j + 1 => ((stepPair j).1 * ((stepPair j).1 + 5 * (stepPair j).2),
      (stepPair j).2 * (2 * (stepPair j).1 + (stepPair j).2))

/-- The numerator `A_j` of the `j`-th iterate of the step map `f`. -/
def stepNum (j : ℕ) : ℤ[X] := (stepPair j).1

/-- The denominator `B_j` of the `j`-th iterate of the step map `f`. -/
def stepDen (j : ℕ) : ℤ[X] := (stepPair j).2

/-- `A_0 = X`. -/
@[simp] theorem stepNum_zero : stepNum 0 = X := rfl

/-- `B_0 = 1`. -/
@[simp] theorem stepDen_zero : stepDen 0 = 1 := rfl

/-- `A_{j+1} = A_j (A_j + 5 B_j)`. -/
theorem stepNum_succ (j : ℕ) : stepNum (j + 1) = stepNum j * (stepNum j + 5 * stepDen j) := rfl

/-- `B_{j+1} = B_j (2 A_j + B_j)`. -/
theorem stepDen_succ (j : ℕ) : stepDen (j + 1) = stepDen j * (2 * stepNum j + stepDen j) := rfl

/-- `5 = 0` in `(ZMod 5)[X]`. -/
private theorem five_eq_zero : (5 : (ZMod 5)[X]) = 0 := by
  simpa using (CharP.cast_eq_zero (ZMod 5)[X] 5)

/-- The reductions of `A_j` and `A_j + B_j` modulo `5`, jointly by induction. -/
private theorem map_stepNum_and (j : ℕ) :
    (stepNum j).map (Int.castRingHom (ZMod 5)) = X ^ 2 ^ j ∧
      (stepNum j).map (Int.castRingHom (ZMod 5)) + (stepDen j).map (Int.castRingHom (ZMod 5)) =
        (X + 1) ^ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    set a := (stepNum j).map (Int.castRingHom (ZMod 5))
    set b := (stepDen j).map (Int.castRingHom (ZMod 5))
    have e1 : (stepNum (j + 1)).map (Int.castRingHom (ZMod 5)) = a * (a + 5 * b) := by
      simp [stepNum_succ, a, b]
    have e2 : (stepDen (j + 1)).map (Int.castRingHom (ZMod 5)) = b * (2 * a + b) := by
      simp [stepDen_succ, a, b]
    rw [e1, e2, pow_succ, pow_mul, pow_mul, ← h1, ← h2]
    constructor
    · linear_combination a * b * five_eq_zero
    · linear_combination a * b * five_eq_zero

/-- Modulo `5`, `A_j ≡ X ^ 2 ^ j`. -/
theorem map_stepNum (j : ℕ) : (stepNum j).map (Int.castRingHom (ZMod 5)) = X ^ 2 ^ j :=
  (map_stepNum_and j).1

/-- Modulo `5`, `A_j + B_j ≡ (X + 1) ^ 2 ^ j`, since
`A_{j+1} + B_{j+1} = (A_j + B_j)² + 5 A_j B_j`. -/
theorem map_stepNum_add_stepDen (j : ℕ) :
    (stepNum j + stepDen j).map (Int.castRingHom (ZMod 5)) = (X + 1) ^ 2 ^ j := by
  rw [Polynomial.map_add]
  exact (map_stepNum_and j).2

/-- The degrees and leading coefficients of `A_j` and `B_j`, jointly by induction. -/
private theorem stepNum_stepDen_degree (j : ℕ) :
    (stepNum j).Monic ∧ (stepNum j).natDegree = 2 ^ j ∧
      (stepDen j).leadingCoeff = 2 ^ j ∧ (stepDen j).natDegree = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hAm, hAd, hBl, hBd⟩ := ih
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hB0 : stepDen j ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hBl; exact (pow_ne_zero j two_ne_zero) hBl.symm
    have hlt : (stepDen j).degree < (stepNum j).degree := by
      rw [degree_eq_natDegree hB0, degree_eq_natDegree hAm.ne_zero, hAd, hBd]
      exact_mod_cast Nat.sub_lt (by omega) one_pos
    have h5lt : (5 * stepDen j).degree < (stepNum j).degree :=
      (degree_mul_le _ _).trans_lt (by
        rw [show (5 : ℤ[X]) = C 5 from rfl, degree_C (by norm_num), zero_add]; exact hlt)
    have hA5m : (stepNum j + 5 * stepDen j).Monic := hAm.add_of_left h5lt
    have hA5d : (stepNum j + 5 * stepDen j).natDegree = 2 ^ j := by
      rw [natDegree_add_eq_left_of_degree_lt h5lt, hAd]
    have h2Ad : (2 * stepNum j).natDegree = 2 ^ j := by
      rw [show (2 : ℤ[X]) = C 2 from rfl, natDegree_C_mul (by norm_num), hAd]
    have h2Al : (2 * stepNum j).leadingCoeff = 2 := by
      rw [show (2 : ℤ[X]) = C 2 from rfl, leadingCoeff_mul, leadingCoeff_C, hAm.leadingCoeff,
        mul_one]
    have h2A0 : 2 * stepNum j ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at h2Al; exact two_ne_zero h2Al.symm
    have hlt' : (stepDen j).degree < (2 * stepNum j).degree := by
      rw [degree_eq_natDegree h2A0, h2Ad, ← hAd, ← degree_eq_natDegree hAm.ne_zero]; exact hlt
    have hS0 : 2 * stepNum j + stepDen j ≠ 0 := by
      intro h
      have := congrArg leadingCoeff h
      rw [leadingCoeff_add_of_degree_lt' hlt', h2Al, leadingCoeff_zero] at this
      exact two_ne_zero this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stepNum_succ]; exact hAm.mul hA5m
    · rw [stepNum_succ, hAm.natDegree_mul hA5m, hAd, hA5d, pow_succ, mul_two]
    · rw [stepDen_succ, leadingCoeff_mul, hBl, leadingCoeff_add_of_degree_lt' hlt', h2Al,
        pow_succ]
    · rw [stepDen_succ, natDegree_mul hB0 hS0, hBd, natDegree_add_eq_left_of_degree_lt hlt', h2Ad,
        pow_succ]
      omega

/-- `A_j` is monic. -/
theorem monic_stepNum (j : ℕ) : (stepNum j).Monic := (stepNum_stepDen_degree j).1

/-- `A_j` has degree `2 ^ j`. -/
theorem natDegree_stepNum (j : ℕ) : (stepNum j).natDegree = 2 ^ j :=
  (stepNum_stepDen_degree j).2.1

/-- `B_j` has leading coefficient `2 ^ j`. -/
theorem leadingCoeff_stepDen (j : ℕ) : (stepDen j).leadingCoeff = 2 ^ j :=
  (stepNum_stepDen_degree j).2.2.1

/-- `B_j` has degree `2 ^ j - 1`. -/
theorem natDegree_stepDen (j : ℕ) : (stepDen j).natDegree = 2 ^ j - 1 :=
  (stepNum_stepDen_degree j).2.2.2

/-! ### Irreducibility over `ZMod 5` -/

/-- In a finite field extension `L` of `ZMod 5`, an element `α` with `α ^ 2 ^ k = 2` forces
`2 ^ k ∣ [L : ZMod 5]`: the order of `α` is `2 ^ (k + 2)` and divides `5 ^ [L : ZMod 5] - 1`,
and `5` has order `2 ^ k` modulo `2 ^ (k + 2)`. -/
theorem two_pow_dvd_finrank {L : Type*} [Field L] [Finite L] [Algebra (ZMod 5) L] {k : ℕ}
    {α : L} (hα : α ^ 2 ^ k = 2) : 2 ^ k ∣ Module.finrank (ZMod 5) L := by
  classical
  cases nonempty_fintype L
  have h2 : (2 : L) = algebraMap (ZMod 5) L 2 := (map_ofNat _ 2).symm
  have hinj : Function.Injective (algebraMap (ZMod 5) L) := (algebraMap (ZMod 5) L).injective
  have hord : orderOf α = 2 ^ (k + 2) := by
    apply orderOf_eq_prime_pow
    · rw [pow_succ, pow_mul, hα, h2, ← map_pow]
      intro h
      exact absurd (hinj (h.trans (map_one _).symm)) (by decide)
    · rw [pow_succ, pow_succ, pow_mul, pow_mul, hα, h2, ← map_pow, ← map_pow,
        show ((2 : ZMod 5) ^ 2) ^ 2 = 1 by decide, map_one]
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity), h2] at hα
    exact absurd (hinj (hα.symm.trans (map_zero _).symm)) (by decide)
  have hcard : Fintype.card L = 5 ^ Module.finrank (ZMod 5) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod 5), ZMod.card]
  have hdvd : 2 ^ (k + 2) ∣ 5 ^ Module.finrank (ZMod 5) L - 1 := by
    rw [← hord, ← hcard]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one α hα0)
  have h5 : (5 : ZMod (2 ^ (k + 2))) ^ Module.finrank (ZMod 5) L = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), sub_eq_zero] at this
    simpa using this
  rw [← ZMod.orderOf_five k]
  exact orderOf_dvd_of_pow_eq_one h5

/-- A polynomial over `ZMod 5` of degree `2 ^ k` is irreducible when the field `AdjoinRoot g` of
each irreducible factor `g` contains an element `α` with `α ^ 2 ^ k = 2`. -/
theorem irreducible_of_forall_pow_eq_two {k : ℕ} {P : (ZMod 5)[X]} (hdeg : P.natDegree = 2 ^ k)
    (hroot : ∀ (g : (ZMod 5)[X]) [Fact (Irreducible g)], g ∣ P →
      ∃ α : AdjoinRoot g, α ^ 2 ^ k = 2) :
    Irreducible P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hdeg
    exact pow_ne_zero k two_ne_zero hdeg.symm
  have hPu : ¬IsUnit P := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at hdeg
    exact pow_ne_zero k two_ne_zero hdeg.symm
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
  have := Fact.mk hg
  obtain ⟨α, hα⟩ := hroot g hgP
  have : Module.Finite (ZMod 5) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 5)
  have h := two_pow_dvd_finrank hα
  rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h
  have hgpos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hg)
  exact (associated_of_dvd_of_natDegree_le hgP hP0
    (hdeg.trans_le (Nat.le_of_dvd hgpos h))).irreducible hg

/-- The root of `g` in `AdjoinRoot g` is a root of every multiple of `g`. -/
theorem aeval_root_eq_zero_of_dvd {K : Type*} [Field K] {g P : K[X]} (h : g ∣ P) :
    aeval (AdjoinRoot.root g) P = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  exact h

/-- **The binomial `X ^ 2 ^ k - 2` is irreducible over `ZMod 5`.** -/
theorem irreducible_X_pow_sub_two (k : ℕ) : Irreducible (X ^ 2 ^ k - C 2 : (ZMod 5)[X]) := by
  refine irreducible_of_forall_pow_eq_two (natDegree_X_pow_sub_C _) fun g _ hg =>
    ⟨AdjoinRoot.root g, ?_⟩
  have := aeval_root_eq_zero_of_dvd hg
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
  rw [this, map_ofNat]

/-- The coefficient of `X ^ 2 ^ k` in `2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k` over `ZMod 5` is `1`. -/
theorem coeff_two_mul_X_add_one_pow_sub (k : ℕ) :
    (2 * (X + 1) ^ 2 ^ k - X ^ 2 ^ k : (ZMod 5)[X]).coeff (2 ^ k) = 1 := by
  rw [coeff_sub, coeff_ofNat_mul, coeff_X_add_one_pow, Nat.choose_self, coeff_X_pow_self]
  norm_num

/-- `2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k` has degree `2 ^ k` over `ZMod 5`. -/
theorem natDegree_two_mul_X_add_one_pow_sub (k : ℕ) :
    (2 * (X + 1) ^ 2 ^ k - X ^ 2 ^ k : (ZMod 5)[X]).natDegree = 2 ^ k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · rw [coeff_two_mul_X_add_one_pow_sub]
    exact one_ne_zero

/-- **`2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k` is irreducible over `ZMod 5`.**  For a root `β`,
`α = β / (β + 1)` satisfies `α ^ 2 ^ k = 2`. -/
theorem irreducible_two_mul_X_add_one_pow_sub (k : ℕ) :
    Irreducible (2 * (X + 1) ^ 2 ^ k - X ^ 2 ^ k : (ZMod 5)[X]) := by
  refine irreducible_of_forall_pow_eq_two (natDegree_two_mul_X_add_one_pow_sub k)
    fun g _ hg => ?_
  set β := AdjoinRoot.root g
  have h := aeval_root_eq_zero_of_dvd hg
  simp only [map_sub, map_mul, map_pow, map_add, aeval_X, map_one, map_ofNat] at h
  change 2 * (β + 1) ^ 2 ^ k - β ^ 2 ^ k = 0 at h
  have hβ1 : β + 1 ≠ 0 := by
    intro h1
    rw [h1, zero_pow (by positivity), mul_zero, zero_sub, neg_eq_zero,
      pow_eq_zero_iff (by positivity)] at h
    rw [h, zero_add] at h1
    exact one_ne_zero h1
  refine ⟨β / (β + 1), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hβ1)]
  linear_combination -h

/-! ### Irreducibility by a degree-preserving specialization -/

/-- A primitive polynomial whose image under a ring map into a domain is irreducible of the same
degree is irreducible. -/
theorem irreducible_of_isPrimitive_of_irreducible_map {R S : Type*} [CommRing R]
    [IsDomain R] [CommRing S] [IsDomain S] (φ : R →+* S) {f : R[X]} (hf : f.IsPrimitive)
    (hdeg : (f.map φ).natDegree = f.natDegree) (hirr : Irreducible (f.map φ)) :
    Irreducible f := by
  have key : ∀ a b : R[X], f = a * b → IsUnit (a.map φ) → IsUnit a := by
    intro a b hab ha
    have hf0 : f.map φ ≠ 0 := hirr.ne_zero
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hf.ne_zero hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hf.ne_zero hab
    have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    have hb0' : b.map φ ≠ 0 := by rintro h; rw [h, mul_zero] at hmap; exact hf0 hmap
    have hdeg' := hdeg
    rw [hmap, natDegree_mul ha.ne_zero hb0', natDegree_eq_zero_of_isUnit ha, zero_add, hab,
      natDegree_mul ha0 hb0] at hdeg'
    have hb : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
    have ha_deg : a.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero ha_deg] at hab ⊢
    exact isUnit_C.2 (isPrimitive_iff_isUnit_of_C_dvd.1 hf _ ⟨b, hab⟩)
  refine ⟨fun h => hirr.not_isUnit (h.map (mapRingHom φ)), fun a b hab => ?_⟩
  rw [hab, Polynomial.map_mul] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact Or.inl (key a b hab h)
  · exact Or.inr (key b a (hab.trans (mul_comm a b)) h)

/-- **Irreducibility over a fraction field by specialization.**  A polynomial over a GCD domain
whose image under a ring map into a field is irreducible of the same degree is irreducible over the
fraction field. -/
theorem irreducible_map_fraction_of_irreducible_map {R S K : Type*} [CommRing R]
    [IsDomain R] [IsGCDMonoid R] [Field S] [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* S) {f : R[X]} (hdeg : (f.map φ).natDegree = f.natDegree)
    (hirr : Irreducible (f.map φ)) : Irreducible (f.map (algebraMap R K)) := by
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [Polynomial.map_zero] at hirr; exact not_irreducible_zero hirr
  have hfc := f.eq_C_content_mul_primPart
  have hc0 : f.content ≠ 0 := fun h => hf0 (content_eq_zero_iff.1 h)
  have hmap : f.map φ = C (φ f.content) * f.primPart.map φ := by
    conv_lhs => rw [hfc]
    rw [Polynomial.map_mul, map_C]
  have hφc : φ f.content ≠ 0 := by
    intro h; apply hirr.ne_zero; rw [hmap, h, C_0, zero_mul]
  have hirr' : Irreducible (f.primPart.map φ) := by
    rw [hmap] at hirr
    exact (irreducible_isUnit_mul (isUnit_C.2 hφc.isUnit)).1 hirr
  have hdeg' : (f.primPart.map φ).natDegree = f.primPart.natDegree := by
    rw [natDegree_primPart, ← hdeg, hmap, natDegree_C_mul hφc]
  have hprim := irreducible_of_isPrimitive_of_irreducible_map φ
    f.isPrimitive_primPart hdeg' hirr'
  have hK := (f.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hprim
  rw [hfc, Polynomial.map_mul, map_C]
  refine (irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2 ?_))).2 hK
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hc0

/-! ### The fixed-point polynomial -/

/-- The fixed-point polynomial `F_k = 2 (A + B)² - A² - 5 X B (A + B)` of `H_k`, with
`A = A_{k-1}` and `B = B_{k-1}`. -/
def fixedPointPoly (k : ℕ) : ℤ[X] :=
  2 * (stepNum (k - 1) + stepDen (k - 1)) ^ 2 - stepNum (k - 1) ^ 2 -
    5 * X * stepDen (k - 1) * (stepNum (k - 1) + stepDen (k - 1))

/-- **Reduction modulo `5`.**  `F_k ≡ 2 (X + 1) ^ 2 ^ k - X ^ 2 ^ k`. -/
theorem map_fixedPointPoly {k : ℕ} (hk : 0 < k) :
    (fixedPointPoly k).map (Int.castRingHom (ZMod 5)) = 2 * (X + 1) ^ 2 ^ k - X ^ 2 ^ k := by
  obtain ⟨h1, h2⟩ := map_stepNum_and (k - 1)
  have hk' : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  simp only [fixedPointPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_X]
  rw [h2, h1, five_eq_zero, hk', pow_mul, pow_mul]
  ring

/-- `F_k` has degree at most `2 ^ k`. -/
theorem natDegree_fixedPointPoly_le {k : ℕ} (hk : 0 < k) :
    (fixedPointPoly k).natDegree ≤ 2 ^ k := by
  have hAd := natDegree_stepNum (k - 1)
  have hBd := natDegree_stepDen (k - 1)
  have hm : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hk' : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hS : (stepNum (k - 1) + stepDen (k - 1)).natDegree ≤ 2 ^ (k - 1) :=
    natDegree_add_le_of_degree_le hAd.le (hBd.le.trans (Nat.sub_le _ _))
  have h1 := natDegree_mul_le_of_le (natDegree_ofNat 2).le (natDegree_pow_le_of_le 2 hS)
  have h2 := natDegree_pow_le_of_le 2 hAd.le
  have h3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_ofNat 5).le natDegree_X_le) hBd.le) hS
  refine (natDegree_sub_le_of_le (natDegree_sub_le_of_le h1 h2) h3).trans ?_
  simp only [max_le_iff]
  omega

/-- `F_k` has degree exactly `2 ^ k`. -/
theorem natDegree_fixedPointPoly {k : ℕ} (hk : 0 < k) : (fixedPointPoly k).natDegree = 2 ^ k := by
  refine le_antisymm (natDegree_fixedPointPoly_le hk) ?_
  calc 2 ^ k = ((fixedPointPoly k).map (Int.castRingHom (ZMod 5))).natDegree := by
        rw [map_fixedPointPoly hk, natDegree_two_mul_X_add_one_pow_sub]
    _ ≤ (fixedPointPoly k).natDegree := natDegree_map_le

/-- The leading coefficient of `F_k` is `1` modulo `5`. -/
theorem cast_leadingCoeff_fixedPointPoly {k : ℕ} (hk : 0 < k) :
    ((fixedPointPoly k).leadingCoeff : ZMod 5) = 1 := by
  have h := congrArg (fun p => p.coeff (2 ^ k)) (map_fixedPointPoly hk)
  simp only [coeff_map, eq_intCast] at h
  rw [leadingCoeff, natDegree_fixedPointPoly hk, h, coeff_two_mul_X_add_one_pow_sub]

/-- `F_k` is irreducible modulo `5`. -/
theorem irreducible_map_fixedPointPoly_zmod {k : ℕ} (hk : 0 < k) :
    Irreducible ((fixedPointPoly k).map (Int.castRingHom (ZMod 5))) := by
  rw [map_fixedPointPoly hk]
  exact irreducible_two_mul_X_add_one_pow_sub k

/-- **`F_k` is irreducible over `ℚ`.** -/
theorem irreducible_map_fixedPointPoly {k : ℕ} (hk : 0 < k) :
    Irreducible ((fixedPointPoly k).map (Int.castRingHom ℚ)) := by
  have h := irreducible_map_fraction_of_irreducible_map (K := ℚ)
    (Int.castRingHom (ZMod 5)) (by rw [map_fixedPointPoly hk,
      natDegree_two_mul_X_add_one_pow_sub, natDegree_fixedPointPoly hk])
    (irreducible_map_fixedPointPoly_zmod hk)
  rwa [algebraMap_int_eq] at h

/-! ### Quadratic rational maps -/

/-- The quadratic rational map `y ↦ a * y + b - c / (y + d)`. -/
def quadraticRationalMap (a b c d : ℝ) (y : ℝ) : ℝ := a * y + b - c / (y + d)

/-- The step map `f y = y / 2 + 9 / 4 - (9 / 8) / (y + 1 / 2)`, equal to `y (y + 5) / (2 y + 1)`
on `[0, ∞)`. -/
def stepMap : ℝ → ℝ := quadraticRationalMap (1 / 2) (9 / 4) (9 / 8) (1 / 2)

/-- The closing map `g y = y / 5 + 3 / 5 - (1 / 5) / (y + 1)`, equal to
`(y² + 4 y + 2) / (5 (y + 1))` on `[0, ∞)`. -/
def closingMap : ℝ → ℝ := quadraticRationalMap (1 / 5) (3 / 5) (1 / 5) 1

/-- The composite `H_k = g ∘ f^[k - 1]`: the holonomy of a closed walk of `k` edges carrying the
step map on the first `k - 1` and the closing map on the last. -/
def holonomy (k : ℕ) : ℝ → ℝ := closingMap ∘ stepMap^[k - 1]

/-- On `[0, ∞)`, a quadratic rational map with `c ≥ 0` and `d > 0` lies below its asymptote. -/
theorem quadraticRationalMap_le (a b : ℝ) {c d y : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hy : 0 ≤ y) :
    quadraticRationalMap a b c d y ≤ a * y + b := by
  have : 0 ≤ c / (y + d) := div_nonneg hc (by linarith)
  simp only [quadraticRationalMap]
  linarith

/-- On `[0, ∞)`, a quadratic rational map with `c ≥ 0` and `d > 0` lies above its asymptote
lowered by `c / d`. -/
theorem le_quadraticRationalMap (a b : ℝ) {c d y : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hy : 0 ≤ y) :
    a * y + b - c / d ≤ quadraticRationalMap a b c d y := by
  have : c / (y + d) ≤ c / d := div_le_div_of_nonneg_left hc hd (by linarith)
  simp only [quadraticRationalMap]
  linarith

/-- A quadratic rational map with `a, c ≥ 0`, `d > 0` and `c / d ≤ b` is nonnegative on
`[0, ∞)`. -/
theorem quadraticRationalMap_nonneg {a b c d y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hb : c / d ≤ b) (hy : 0 ≤ y) : 0 ≤ quadraticRationalMap a b c d y := by
  have := le_quadraticRationalMap a b hc hd hy
  nlinarith [mul_nonneg ha hy]

/-- A quadratic rational map with `a, c ≥ 0`, `d > 0` and `c / d ≤ b` maps `[0, ∞)` into
itself. -/
theorem mapsTo_quadraticRationalMap {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hb : c / d ≤ b) : Set.MapsTo (quadraticRationalMap a b c d) (Set.Ici 0) (Set.Ici 0) :=
  fun _ hy => quadraticRationalMap_nonneg ha hc hd hb hy

/-- A quadratic rational map with `a > 0`, `c ≥ 0` and `d > 0` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_quadraticRationalMap {a : ℝ} (b : ℝ) {c d : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hd : 0 < d) : StrictMonoOn (quadraticRationalMap a b c d) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have : c / (y + d) ≤ c / (x + d) := div_le_div_of_nonneg_left hc (by linarith) (by linarith)
  simp only [quadraticRationalMap]
  nlinarith [mul_lt_mul_of_pos_left hxy ha]

/-- A quadratic rational map with `c ≥ 0` and `d > 0` is concave on `[0, ∞)`: `y ↦ c / (y + d)`
is convex there. -/
theorem concaveOn_quadraticRationalMap (a b : ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    ConcaveOn ℝ (Set.Ici 0) (quadraticRationalMap a b c d) := by
  refine ⟨convex_Ici 0, fun x hx z hz s t hs ht hst => ?_⟩
  simp only [Set.mem_Ici] at hx hz
  simp only [quadraticRationalMap, smul_eq_mul]
  have hX : 0 < x + d := by linarith
  have hZ : 0 < z + d := by linarith
  have hW : 0 < s * x + t * z + d := by positivity
  have hpX : c / (x + d) * (x + d) = c := div_mul_cancel₀ c hX.ne'
  have hqZ : c / (z + d) * (z + d) = c := div_mul_cancel₀ c hZ.ne'
  have hpq : 0 ≤ (c / (x + d) - c / (z + d)) * ((z + d) - (x + d)) := by
    rw [show (c / (x + d) - c / (z + d)) * ((z + d) - (x + d)) =
        c * (z - x) ^ 2 / ((x + d) * (z + d)) by field_simp; ring]
    positivity
  have hprod : (s * (c / (x + d)) + t * (c / (z + d))) * (s * x + t * z + d) =
      c + s * t * ((c / (x + d) - c / (z + d)) * ((z + d) - (x + d))) := by
    linear_combination s * (s + t) * hpX + t * (s + t) * hqZ +
      (c * (s + t + 1) - (s * (c / (x + d)) + t * (c / (z + d))) * d) * hst
  have key : c / (s * x + t * z + d) ≤ s * (c / (x + d)) + t * (c / (z + d)) := by
    rw [div_le_iff₀ hW, hprod]
    nlinarith [mul_nonneg (mul_nonneg hs ht) hpq]
  have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
  linarith

/-- A concave map followed by a concave map that is monotone on a set containing its image is
concave. -/
theorem concaveOn_comp {s t : Set ℝ} {f g : ℝ → ℝ} (hg : ConcaveOn ℝ t g) (hg' : MonotoneOn g t)
    (hf : ConcaveOn ℝ s f) (hst : Set.MapsTo f s t) : ConcaveOn ℝ s (g ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab =>
    (hg.2 (hst hx) (hst hy) ha hb hab).trans
      (hg' (hg.1 (hst hx) (hst hy) ha hb hab) (hst (hf.1 hx hy ha hb hab))
        (hf.2 hx hy ha hb hab))⟩

/-- A map concave on `[0, ∞)` and positive at `0` has at most one positive fixed point. -/
theorem eq_of_isFixedPt_of_concaveOn {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    (h0 : 0 < h 0) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hhy : h y = y) (hhz : h z = z) :
    y = z := by
  have key : ∀ y z : ℝ, 0 < y → y < z → h y = y → h z = z → False := by
    intro y z hy hyz hhy hhz
    have hz : 0 < z := hy.trans hyz
    have ht0 : 0 < y / z := div_pos hy hz
    have ht1 : y / z < 1 := (div_lt_one hz).2 hyz
    have := hconc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz.le) (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 (y / z))
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [hhz, div_mul_cancel₀ y hz.ne', hhy] at this
    nlinarith [mul_pos (sub_pos.2 ht1) h0]
  rcases lt_trichotomy y z with hyz | hyz | hyz
  · exact (key y z hy hyz hhy hhz).elim
  · exact hyz
  · exact (key z y hz hyz hhz hhy).elim

/-! ### Fixed points of `H_k` as roots of `F_k` -/

/-- `f y = y (y + 5) / (2 y + 1)` for `y ≥ 0`. -/
theorem stepMap_eq {y : ℝ} (hy : 0 ≤ y) : stepMap y = y * (y + 5) / (2 * y + 1) := by
  have h1 : y + 1 / 2 ≠ 0 := by positivity
  have h2 : 2 * y + 1 ≠ 0 := by positivity
  simp only [stepMap, quadraticRationalMap]
  field_simp
  ring

/-- `g y = (y² + 4 y + 2) / (5 (y + 1))` for `y ≥ 0`. -/
theorem closingMap_eq {y : ℝ} (hy : 0 ≤ y) :
    closingMap y = (y ^ 2 + 4 * y + 2) / (5 * (y + 1)) := by
  have h1 : y + 1 ≠ 0 := by positivity
  simp only [closingMap, quadraticRationalMap]
  field_simp
  ring

/-- On `[0, ∞)`, `A_j ≥ 0` and `B_j > 0`, jointly by induction. -/
private theorem aeval_stepNum_nonneg_and_stepDen_pos (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ aeval y (stepNum j) ∧ 0 < aeval y (stepDen j) := by
  induction j with
  | zero => simp [hy]
  | succ j ih =>
    obtain ⟨hA, hB⟩ := ih
    simp only [stepNum_succ, stepDen_succ, map_mul, map_add, map_ofNat]
    constructor <;> positivity

/-- `A_j` is nonnegative on `[0, ∞)`. -/
theorem aeval_stepNum_nonneg (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ aeval y (stepNum j) :=
  (aeval_stepNum_nonneg_and_stepDen_pos j hy).1

/-- `B_j` is positive on `[0, ∞)`. -/
theorem aeval_stepDen_pos (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 < aeval y (stepDen j) :=
  (aeval_stepNum_nonneg_and_stepDen_pos j hy).2

/-- `A_j` is positive on `(0, ∞)`. -/
theorem aeval_stepNum_pos (j : ℕ) {y : ℝ} (hy : 0 < y) : 0 < aeval y (stepNum j) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    have hB := (aeval_stepNum_nonneg_and_stepDen_pos j hy.le).2
    simp only [stepNum_succ, map_mul, map_add, map_ofNat]
    positivity

/-- `f^[j] = A_j / B_j` on `[0, ∞)`. -/
theorem stepMap_iterate (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    stepMap^[j] y = aeval y (stepNum j) / aeval y (stepDen j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hA, hB⟩ := aeval_stepNum_nonneg_and_stepDen_pos j hy
    have h2 : 0 < 2 * aeval y (stepNum j) + aeval y (stepDen j) := by positivity
    rw [Function.iterate_succ_apply', ih, stepMap_eq (by positivity)]
    simp only [stepNum_succ, stepDen_succ, map_mul, map_add, map_ofNat]
    field_simp

/-- `F_k y = 5 B(y) (A(y) + B(y)) (H_k y - y)` for `y ≥ 0`, with `A = A_{k-1}`, `B = B_{k-1}`. -/
theorem aeval_fixedPointPoly (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    aeval y (fixedPointPoly k) = 5 * aeval y (stepDen (k - 1)) *
      (aeval y (stepNum (k - 1)) + aeval y (stepDen (k - 1))) * (holonomy k y - y) := by
  obtain ⟨hA, hB⟩ := aeval_stepNum_nonneg_and_stepDen_pos (k - 1) hy
  have h2 : 0 < aeval y (stepNum (k - 1)) + aeval y (stepDen (k - 1)) := by positivity
  rw [holonomy, Function.comp_apply, stepMap_iterate _ hy, closingMap_eq (by positivity)]
  simp only [fixedPointPoly, map_sub, map_mul, map_add, map_pow, map_ofNat, aeval_X]
  field_simp
  ring

/-- The roots of `F_k` in `[0, ∞)` are exactly the fixed points of `H_k` there. -/
theorem aeval_fixedPointPoly_eq_zero_iff (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    aeval y (fixedPointPoly k) = 0 ↔ holonomy k y = y := by
  obtain ⟨hA, hB⟩ := aeval_stepNum_nonneg_and_stepDen_pos (k - 1) hy
  have h : 0 < 5 * aeval y (stepDen (k - 1)) *
      (aeval y (stepNum (k - 1)) + aeval y (stepDen (k - 1))) := by positivity
  rw [aeval_fixedPointPoly k hy, mul_eq_zero, or_iff_right h.ne', sub_eq_zero]

/-- The minimal polynomial over `ℚ` of a nonnegative fixed point of `H_k` is `F_k` made monic. -/
theorem minpoly_eq {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) (hfix : holonomy k y = y) :
    (fixedPointPoly k).map (Int.castRingHom ℚ) *
      C ((fixedPointPoly k).map (Int.castRingHom ℚ)).leadingCoeff⁻¹ = minpoly ℚ y := by
  refine minpoly.eq_of_irreducible (irreducible_map_fixedPointPoly hk) ?_
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact (aeval_fixedPointPoly_eq_zero_iff k hy).2 hfix

/-- **Exact algebraic degree.**  A nonnegative fixed point of `H_k` has algebraic degree exactly
`2 ^ k` over `ℚ`. -/
theorem natDegree_minpoly {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) (hfix : holonomy k y = y) :
    (minpoly ℚ y).natDegree = 2 ^ k := by
  rw [← minpoly_eq hk hy hfix, natDegree_mul_C, natDegree_map_eq_of_injective
    (RingHom.injective_int _), natDegree_fixedPointPoly hk]
  exact inv_ne_zero (leadingCoeff_ne_zero.2 (irreducible_map_fixedPointPoly hk).ne_zero)

/-! ### The shape of `H_k` and its positive fixed point -/

/-- The step map maps `[0, ∞)` into itself. -/
theorem mapsTo_stepMap : Set.MapsTo stepMap (Set.Ici 0) (Set.Ici 0) :=
  mapsTo_quadraticRationalMap (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The closing map maps `[0, ∞)` into itself. -/
theorem mapsTo_closingMap : Set.MapsTo closingMap (Set.Ici 0) (Set.Ici 0) :=
  mapsTo_quadraticRationalMap (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The iterates of the step map are strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_stepMap_iterate (j : ℕ) : StrictMonoOn stepMap^[j] (Set.Ici 0) := by
  induction j with
  | zero => exact strictMono_id.strictMonoOn _
  | succ j ih =>
    rw [Function.iterate_succ']
    exact (strictMonoOn_quadraticRationalMap _ (by norm_num) (by norm_num) (by norm_num)).comp ih
      (mapsTo_stepMap.iterate j)

/-- The iterates of the step map are concave on `[0, ∞)`. -/
theorem concaveOn_stepMap_iterate (j : ℕ) : ConcaveOn ℝ (Set.Ici 0) stepMap^[j] := by
  induction j with
  | zero => exact concaveOn_id (convex_Ici 0)
  | succ j ih =>
    rw [Function.iterate_succ']
    exact concaveOn_comp (concaveOn_quadraticRationalMap _ _ (by norm_num) (by norm_num))
      (strictMonoOn_quadraticRationalMap _ (by norm_num) (by norm_num) (by norm_num)).monotoneOn
      ih (mapsTo_stepMap.iterate j)

/-- `H_k` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_holonomy (k : ℕ) : StrictMonoOn (holonomy k) (Set.Ici 0) :=
  (strictMonoOn_quadraticRationalMap _ (by norm_num) (by norm_num) (by norm_num)).comp
    (strictMonoOn_stepMap_iterate _) (mapsTo_stepMap.iterate _)

/-- `H_k` is concave on `[0, ∞)`. -/
theorem concaveOn_holonomy (k : ℕ) : ConcaveOn ℝ (Set.Ici 0) (holonomy k) :=
  concaveOn_comp (concaveOn_quadraticRationalMap _ _ (by norm_num) (by norm_num))
    (strictMonoOn_quadraticRationalMap _ (by norm_num) (by norm_num) (by norm_num)).monotoneOn
    (concaveOn_stepMap_iterate _) (mapsTo_stepMap.iterate _)

/-- `H_k` maps `[0, ∞)` into itself. -/
theorem mapsTo_holonomy (k : ℕ) : Set.MapsTo (holonomy k) (Set.Ici 0) (Set.Ici 0) :=
  mapsTo_closingMap.comp (mapsTo_stepMap.iterate _)

/-- `H_k 0 = 2 / 5`, since `f 0 = 0`. -/
theorem holonomy_zero (k : ℕ) : holonomy k 0 = 2 / 5 := by
  have h : stepMap 0 = 0 := by norm_num [stepMap, quadraticRationalMap]
  rw [holonomy, Function.comp_apply, Function.iterate_fixed h]
  norm_num [closingMap, quadraticRationalMap]

/-- `y / 2 ^ j ≤ f^[j] y ≤ y / 2 ^ j + 9 / 2` for `y ≥ 0`. -/
theorem stepMap_iterate_bounds (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y / 2 ^ j ≤ stepMap^[j] y ∧ stepMap^[j] y ≤ y / 2 ^ j + 9 / 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hj : 0 ≤ stepMap^[j] y := mapsTo_stepMap.iterate j hy
    have h1 : 1 / 2 * stepMap^[j] y + 9 / 4 - 9 / 8 / (1 / 2) ≤ stepMap (stepMap^[j] y) :=
      le_quadraticRationalMap _ _ (by norm_num) (by norm_num) hj
    have h2 : stepMap (stepMap^[j] y) ≤ 1 / 2 * stepMap^[j] y + 9 / 4 :=
      quadraticRationalMap_le _ _ (by norm_num) (by norm_num) hj
    rw [Function.iterate_succ_apply', pow_succ]
    have e : y / (2 ^ j * 2) = y / 2 ^ j / 2 := by rw [div_div]
    rw [e]
    constructor <;> linarith [ih.1, ih.2]

/-- `H_k` lies between `y / (5 * 2 ^ (k - 1)) + 2 / 5` and `y / (5 * 2 ^ (k - 1)) + 3 / 2` on
`[0, ∞)`. -/
theorem holonomy_bounds (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y / (5 * 2 ^ (k - 1)) + 2 / 5 ≤ holonomy k y ∧
      holonomy k y ≤ y / (5 * 2 ^ (k - 1)) + 3 / 2 := by
  obtain ⟨h1, h2⟩ := stepMap_iterate_bounds (k - 1) hy
  have hj : 0 ≤ stepMap^[k - 1] y := mapsTo_stepMap.iterate _ hy
  have g1 := le_quadraticRationalMap (1 / 5) (3 / 5) (c := 1 / 5) (by norm_num) one_pos hj
  have g2 := quadraticRationalMap_le (1 / 5) (3 / 5) (c := 1 / 5) (by norm_num) one_pos hj
  rw [holonomy, Function.comp_apply, closingMap]
  have e : y / (5 * 2 ^ (k - 1)) = y / 2 ^ (k - 1) / 5 := by rw [div_div, mul_comm]
  rw [e]
  constructor <;> linarith

/-- **Asymptotic slope.**  `H_k y / y` tends to `1 / (5 * 2 ^ (k - 1))` as `y → ∞`. -/
theorem tendsto_holonomy_div (k : ℕ) :
    Filter.Tendsto (fun y => holonomy k y / y) Filter.atTop (nhds (1 / (5 * 2 ^ (k - 1)))) := by
  set m : ℝ := 1 / (5 * 2 ^ (k - 1))
  have lim : ∀ c : ℝ, Filter.Tendsto (fun y : ℝ => m + c / y) Filter.atTop (nhds m) := by
    intro c
    have h := (tendsto_const_nhds (x := m)).add
      ((tendsto_const_nhds (x := c)).div_atTop (Filter.tendsto_id (α := ℝ)))
    rwa [add_zero] at h
  have hm : ∀ y : ℝ, y / (5 * 2 ^ (k - 1)) = m * y := fun y => by simp only [m]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (2 / 5)) (lim (3 / 2)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    have := (holonomy_bounds k hy.le).1
    rw [le_div_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
    linarith [hm y]
  · filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    have := (holonomy_bounds k hy.le).2
    rw [div_le_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
    linarith [hm y]

/-- **`H_k` has exactly one positive fixed point.**  It exists since `F_k 0 > 0 > F_k 2`, and it
is unique since `H_k` is concave with `H_k 0 > 0`. -/
theorem existsUnique_fixedPoint (k : ℕ) : ∃! y : ℝ, 0 < y ∧ holonomy k y = y := by
  have hF0 : 0 < aeval (0 : ℝ) (fixedPointPoly k) := by
    obtain ⟨hA, hB⟩ := aeval_stepNum_nonneg_and_stepDen_pos (k - 1) le_rfl
    rw [aeval_fixedPointPoly k le_rfl, holonomy_zero]
    positivity
  have hF2 : aeval (2 : ℝ) (fixedPointPoly k) < 0 := by
    obtain ⟨hA, hB⟩ := aeval_stepNum_nonneg_and_stepDen_pos (k - 1) zero_le_two
    have h2 := (holonomy_bounds k zero_le_two).2
    have hle : (2 : ℝ) / (5 * 2 ^ (k - 1)) ≤ 2 / 5 :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two))
    rw [aeval_fixedPointPoly k zero_le_two]
    have : holonomy k 2 - 2 < 0 := by linarith
    have hpos : 0 < 5 * aeval (2 : ℝ) (stepDen (k - 1)) *
        (aeval (2 : ℝ) (stepNum (k - 1)) + aeval (2 : ℝ) (stepDen (k - 1))) := by positivity
    exact mul_neg_of_pos_of_neg hpos this
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc' zero_le_two
    (fixedPointPoly k).continuous_aeval.continuousOn ⟨hF2.le, hF0.le⟩
  have hy0 : 0 < y := by
    rcases hy.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hFy; exact absurd hFy hF0.ne'
  refine ⟨y, ⟨hy0, (aeval_fixedPointPoly_eq_zero_iff k hy0.le).1 hFy⟩, ?_⟩
  rintro z ⟨hz, hHz⟩
  refine eq_of_isFixedPt_of_concaveOn (concaveOn_holonomy k) ?_ hz hy0 hHz
    ((aeval_fixedPointPoly_eq_zero_iff k hy0.le).1 hFy)
  rw [holonomy_zero]
  norm_num

/-- The unique positive fixed point `x_k` of `H_k`. -/
def fixedPoint (k : ℕ) : ℝ := (existsUnique_fixedPoint k).exists.choose

/-- `x_k` is positive. -/
theorem fixedPoint_pos (k : ℕ) : 0 < fixedPoint k :=
  (existsUnique_fixedPoint k).exists.choose_spec.1

/-- `x_k` is a fixed point of `H_k`. -/
theorem holonomy_fixedPoint (k : ℕ) : holonomy k (fixedPoint k) = fixedPoint k :=
  (existsUnique_fixedPoint k).exists.choose_spec.2

/-- `x_k` is the only positive fixed point of `H_k`. -/
theorem eq_fixedPoint {k : ℕ} {y : ℝ} (hy : 0 < y) (hfix : holonomy k y = y) :
    y = fixedPoint k :=
  (existsUnique_fixedPoint k).unique ⟨hy, hfix⟩ ⟨fixedPoint_pos k, holonomy_fixedPoint k⟩

/-- `x_k` is algebraic over `ℚ`. -/
theorem isAlgebraic_fixedPoint {k : ℕ} (hk : 0 < k) : IsAlgebraic ℚ (fixedPoint k) := by
  refine ⟨_, (irreducible_map_fixedPointPoly hk).ne_zero, ?_⟩
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact (aeval_fixedPointPoly_eq_zero_iff k (fixedPoint_pos k).le).2 (holonomy_fixedPoint k)

/-- **The positive fixed point `x_k` of `H_k` has algebraic degree exactly `2 ^ k` over `ℚ`.** -/
theorem natDegree_minpoly_fixedPoint {k : ℕ} (hk : 0 < k) :
    (minpoly ℚ (fixedPoint k)).natDegree = 2 ^ k :=
  natDegree_minpoly hk (fixedPoint_pos k).le (holonomy_fixedPoint k)

/-! ### The generic composite -/

/-- One step of the pair recurrence for `y ↦ a * y + b - c / (y + d)`:
`(A, B) ↦ (a A² + (a d + b) A B + (b d - c) B², B (A + d B))`. -/
def pairStep {R : Type*} [CommRing R] (a b c d : R) (p : R[X] × R[X]) : R[X] × R[X] :=
  (C a * p.1 ^ 2 + C (a * d + b) * (p.1 * p.2) + C (b * d - c) * p.2 ^ 2,
    p.2 * (p.1 + C d * p.2))

/-- The numerator and denominator of `q_{i-1} ∘ ⋯ ∘ q_0`, where `q_j` has coefficients
`(a, b, c, d) = (v j 0, v j 1, v j 2, v j 3)`, starting from `(X, 1)`. -/
def compositePair {R : Type*} [CommRing R] (v : ℕ → Fin 4 → R) : ℕ → R[X] × R[X]
  | 0 => (X, 1)
  | i + 1 => pairStep (v i 0) (v i 1) (v i 2) (v i 3) (compositePair v i)

/-- The fixed-point polynomial `A_k - X B_k` of the composite of the first `k` maps. -/
def compositeFixedPointPoly {R : Type*} [CommRing R] (v : ℕ → Fin 4 → R) (k : ℕ) : R[X] :=
  (compositePair v k).1 - X * (compositePair v k).2

/-- The pair after `n` steps depends only on the first `n` coefficient tuples. -/
theorem compositePair_congr {R : Type*} [CommRing R] {v w : ℕ → Fin 4 → R} {n : ℕ}
    (h : ∀ i < n, v i = w i) : compositePair v n = compositePair w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compositePair, compositePair, ih fun i hi => h i (by omega), h n (by omega)]

/-- The pair recurrence commutes with ring maps applied to the coefficients. -/
theorem map_compositePair {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : ℕ → Fin 4 → R) (i : ℕ) :
    ((compositePair v i).1.map φ, (compositePair v i).2.map φ) =
      compositePair (fun j l => φ (v j l)) i := by
  induction i with
  | zero => simp [compositePair]
  | succ i ih =>
    rw [compositePair, compositePair, ← ih]
    simp [pairStep, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- The fixed-point polynomial commutes with ring maps applied to the coefficients. -/
theorem map_compositeFixedPointPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : ℕ → Fin 4 → R) (k : ℕ) :
    (compositeFixedPointPoly v k).map φ = compositeFixedPointPoly (fun j l => φ (v j l)) k := by
  rw [compositeFixedPointPoly, compositeFixedPointPoly, ← map_compositePair φ v k]
  simp

/-- After `i` steps, `deg A_i ≤ 2 ^ i` and `deg B_i < 2 ^ i`. -/
theorem natDegree_compositePair_le {R : Type*} [CommRing R] (v : ℕ → Fin 4 → R) (i : ℕ) :
    (compositePair v i).1.natDegree ≤ 2 ^ i ∧ (compositePair v i).2.natDegree + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp [compositePair, natDegree_X_le]
  | succ i ih =>
    obtain ⟨hA, hB⟩ := ih
    have hB' : (compositePair v i).2.natDegree ≤ 2 ^ i - 1 := by omega
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, mul_two]
    simp only [compositePair, pairStep]
    rw [h2]
    constructor
    · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 2 hA).trans (by omega))
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le hA hB').trans (by omega))
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 2 hB').trans (by omega))
    · have h := natDegree_mul_le_of_le hB' (natDegree_add_le_of_degree_le hA
        ((natDegree_C_mul_le (v i 3) _).trans (hB'.trans (Nat.sub_le _ _))))
      omega

/-- The fixed-point polynomial of a composite of `k` maps has degree at most `2 ^ k`. -/
theorem natDegree_compositeFixedPointPoly_le {R : Type*} [CommRing R] (v : ℕ → Fin 4 → R) (k : ℕ) :
    (compositeFixedPointPoly v k).natDegree ≤ 2 ^ k := by
  obtain ⟨hA, hB⟩ := natDegree_compositePair_le v k
  refine (natDegree_sub_le_of_le hA (natDegree_mul_le_of_le natDegree_X_le le_rfl)).trans ?_
  omega

/-- The composite `q_{n-1} ∘ ⋯ ∘ q_0` of the quadratic rational maps with real coefficient data
`v`, where `q_i y = v i 0 * y + v i 1 - v i 2 / (y + v i 3)`. -/
def composite (v : ℕ → Fin 4 → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | i + 1 => quadraticRationalMap (v i 0) (v i 1) (v i 2) (v i 3) ∘ composite v i

/-- For real coefficient data with `a, c ≥ 0`, `d > 0` and `c / d ≤ b`, on `[0, ∞)` the pair
recurrence computes the composite: `B_n > 0` and `A_n = B_n * (q_{n-1} ∘ ⋯ ∘ q_0)`. -/
theorem eval_compositePair (v : ℕ → Fin 4 → ℝ) {n : ℕ}
    (hv : ∀ i < n, 0 ≤ v i 0 ∧ 0 ≤ v i 2 ∧ 0 < v i 3 ∧ v i 2 / v i 3 ≤ v i 1) {y : ℝ}
    (hy : 0 ≤ y) :
    0 ≤ composite v n y ∧ 0 < eval y (compositePair v n).2 ∧
      eval y (compositePair v n).1 = eval y (compositePair v n).2 * composite v n y := by
  induction n with
  | zero => simp [composite, compositePair, hy]
  | succ n ih =>
    obtain ⟨h0, hB, hA⟩ := ih fun i hi => hv i (by omega)
    obtain ⟨ha, hc, hd, hb⟩ := hv n (by omega)
    have ht : 0 < composite v n y + v n 3 := by positivity
    refine ⟨quadraticRationalMap_nonneg ha hc hd hb h0, ?_, ?_⟩
    · simp only [compositePair, pairStep, eval_mul, eval_add, eval_C]
      rw [hA]
      positivity
    · simp only [compositePair, pairStep, composite, Function.comp_apply, eval_mul, eval_add,
        eval_pow, eval_C]
      rw [hA]
      simp only [quadraticRationalMap]
      field_simp
      ring

/-- `(A_n - X B_n)(y) = B_n(y) ((q_{n-1} ∘ ⋯ ∘ q_0) y - y)` on `[0, ∞)`. -/
theorem eval_compositeFixedPointPoly (v : ℕ → Fin 4 → ℝ) {n : ℕ}
    (hv : ∀ i < n, 0 ≤ v i 0 ∧ 0 ≤ v i 2 ∧ 0 < v i 3 ∧ v i 2 / v i 3 ≤ v i 1) {y : ℝ}
    (hy : 0 ≤ y) :
    eval y (compositeFixedPointPoly v n) =
      eval y (compositePair v n).2 * (composite v n y - y) := by
  rw [compositeFixedPointPoly, eval_sub, eval_mul, eval_X, (eval_compositePair v hv hy).2.2]
  ring

/-- The roots in `[0, ∞)` of the fixed-point polynomial are exactly the fixed points of the
composite there. -/
theorem eval_compositeFixedPointPoly_eq_zero_iff (v : ℕ → Fin 4 → ℝ) {n : ℕ}
    (hv : ∀ i < n, 0 ≤ v i 0 ∧ 0 ≤ v i 2 ∧ 0 < v i 3 ∧ v i 2 / v i 3 ≤ v i 1) {y : ℝ}
    (hy : 0 ≤ y) : eval y (compositeFixedPointPoly v n) = 0 ↔ composite v n y = y := by
  rw [eval_compositeFixedPointPoly v hv hy, mul_eq_zero,
    or_iff_right (eval_compositePair v hv hy).2.1.ne', sub_eq_zero]

/-- The coefficients `(a, b, c, d)` of the step map. -/
def stepCoeffs : Fin 4 → ℚ := ![1 / 2, 9 / 4, 9 / 8, 1 / 2]

/-- The coefficients `(a, b, c, d)` of the closing map. -/
def closingCoeffs : Fin 4 → ℚ := ![1 / 5, 3 / 5, 1 / 5, 1]

/-- The coefficient data of `H_k`: the step map for the first `k - 1` maps, then the closing
map. -/
def specialData (k : ℕ) : ℕ → Fin 4 → ℚ :=
  fun i => if i + 1 < k then stepCoeffs else closingCoeffs

/-- With the coefficients of `H_k`, the first `k - 1` steps give `(μ A_i, μ B_i)` for some
`μ ≠ 0`: the step map gives `(A (A + 5 B) / 2, B (2 A + B) / 2)`. -/
theorem compositePair_specialData {k i : ℕ} (hi : i + 1 ≤ k) : ∃ μ : ℚ, μ ≠ 0 ∧
    compositePair (specialData k) i = (C μ * (stepNum i).map (Int.castRingHom ℚ),
      C μ * (stepDen i).map (Int.castRingHom ℚ)) := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp [compositePair]⟩
  | succ i ih =>
    obtain ⟨μ, hμ, h⟩ := ih (by omega)
    have hd : specialData k i = stepCoeffs := by simp [specialData, show i + 1 < k by omega]
    refine ⟨μ ^ 2 / 2, by positivity, ?_⟩
    have ha : stepCoeffs 0 = 1 / 2 := rfl
    have hδ : stepCoeffs 3 = 1 / 2 := rfl
    have hβ : stepCoeffs 0 * stepCoeffs 3 + stepCoeffs 1 = 5 / 2 := by
      norm_num [stepCoeffs]
    have hγ : stepCoeffs 1 * stepCoeffs 3 - stepCoeffs 2 = 0 := by norm_num [stepCoeffs]
    rw [compositePair, h, hd]
    simp only [pairStep, stepNum_succ, stepDen_succ, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_ofNat]
    rw [hβ, hγ, ha, hδ, map_zero]
    set A := (stepNum i).map (Int.castRingHom ℚ)
    set B := (stepDen i).map (Int.castRingHom ℚ)
    have e1 : C (μ ^ 2 / 2) = C μ ^ 2 * C (1 / 2) := by rw [← C_pow, ← C_mul]; ring_nf
    have e2 : C (5 / 2 : ℚ) = 5 * C (1 / 2) := by
      rw [show (5 : ℚ[X]) = C 5 from rfl, ← C_mul]; norm_num
    have e4 : C (1 / 2 : ℚ) * 2 = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
    ext1
    · linear_combination (C μ ^ 2 * A * B) * e2 - (A * (A + 5 * B)) * e1
    · linear_combination (-(B * (2 * A + B))) * e1 - (C μ ^ 2 * A * B) * e4

/-- With the coefficients of `H_k`, the fixed-point polynomial is a nonzero multiple of `F_k`: the
closing map gives `((A² + 4 A B + 2 B²) / 5, B (A + B))`. -/
theorem compositeFixedPointPoly_specialData {k : ℕ} (hk : 0 < k) : ∃ μ : ℚ, μ ≠ 0 ∧
    compositeFixedPointPoly (specialData k) k =
      C μ * (fixedPointPoly k).map (Int.castRingHom ℚ) := by
  obtain ⟨μ, hμ, h⟩ := compositePair_specialData (k := k) (i := k - 1) (by omega)
  refine ⟨μ ^ 2 / 5, by positivity, ?_⟩
  have ha : closingCoeffs 0 = 1 / 5 := rfl
  have hδ : closingCoeffs 3 = 1 := rfl
  have hβ : closingCoeffs 0 * closingCoeffs 3 + closingCoeffs 1 = 4 / 5 := by
    norm_num [closingCoeffs]
  have hγ : closingCoeffs 1 * closingCoeffs 3 - closingCoeffs 2 = 2 / 5 := by
    norm_num [closingCoeffs]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hd : specialData (j + 1) j = closingCoeffs := by simp [specialData]
  simp only [Nat.add_sub_cancel] at h
  rw [compositeFixedPointPoly, compositePair, h, hd]
  simp only [pairStep, fixedPointPoly, Nat.add_sub_cancel, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X]
  rw [hβ, hγ, ha, hδ, map_one]
  set A := (stepNum j).map (Int.castRingHom ℚ)
  set B := (stepDen j).map (Int.castRingHom ℚ)
  have e1 : C (μ ^ 2 / 5) = C μ ^ 2 * C (1 / 5) := by rw [← C_pow, ← C_mul]; ring_nf
  have e2 : C (4 / 5 : ℚ) = 4 * C (1 / 5) := by
    rw [show (4 : ℚ[X]) = C 4 from rfl, ← C_mul]; norm_num
  have e3 : C (2 / 5 : ℚ) = 2 * C (1 / 5) := by
    rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
  have e5 : C (1 / 5 : ℚ) * 5 = 1 := by
    rw [show (5 : ℚ[X]) = C 5 from rfl, ← C_mul]; norm_num
  linear_combination (C μ ^ 2 * A * B) * e2 + (C μ ^ 2 * B ^ 2) * e3 -
    (2 * (A + B) ^ 2 - A ^ 2 - 5 * X * B * (A + B)) * e1 + (C μ ^ 2 * X * B * (A + B)) * e5

/-- The generic coefficient data: for `i < k` the coefficients `(a, b, c, d)` of the `i`-th map are
the indeterminates `(i, 0), …, (i, 3)`. -/
def genericData (k : ℕ) : ℕ → Fin 4 → MvPolynomial (Fin k × Fin 4) ℚ :=
  fun i j => if h : i < k then MvPolynomial.X (⟨i, h⟩, j) else 0

/-- The generic fixed-point polynomial of a composite of `k` quadratic rational maps with
indeterminate coefficients. -/
def genericFixedPointPoly (k : ℕ) : (MvPolynomial (Fin k × Fin 4) ℚ)[X] :=
  compositeFixedPointPoly (genericData k) k

/-- The specialization of the indeterminates to the coefficients of `H_k`. -/
def specialization (k : ℕ) : MvPolynomial (Fin k × Fin 4) ℚ →+* ℚ :=
  MvPolynomial.eval fun p => specialData k p.1 p.2

/-- The generic fixed-point polynomial specializes to a nonzero multiple of `F_k`. -/
theorem map_specialization_genericFixedPointPoly {k : ℕ} (hk : 0 < k) : ∃ μ : ℚ, μ ≠ 0 ∧
    (genericFixedPointPoly k).map (specialization k) =
      C μ * (fixedPointPoly k).map (Int.castRingHom ℚ) := by
  rw [genericFixedPointPoly, map_compositeFixedPointPoly]
  have : compositeFixedPointPoly (fun j l => specialization k (genericData k j l)) k =
      compositeFixedPointPoly (specialData k) k := by
    rw [compositeFixedPointPoly, compositeFixedPointPoly,
      compositePair_congr (w := specialData k)]
    intro i hi
    funext l
    simp [genericData, hi, specialization]
  rw [this]
  exact compositeFixedPointPoly_specialData hk

/-- **The generic fixed-point polynomial has degree exactly `2 ^ k`.** -/
theorem natDegree_genericFixedPointPoly {k : ℕ} (hk : 0 < k) :
    (genericFixedPointPoly k).natDegree = 2 ^ k := by
  obtain ⟨μ, hμ, h⟩ := map_specialization_genericFixedPointPoly hk
  refine le_antisymm (natDegree_compositeFixedPointPoly_le _ _) ?_
  calc 2 ^ k = ((genericFixedPointPoly k).map (specialization k)).natDegree := by
        rw [h, natDegree_C_mul hμ, natDegree_map_eq_of_injective (RingHom.injective_int _),
          natDegree_fixedPointPoly hk]
    _ ≤ (genericFixedPointPoly k).natDegree := natDegree_map_le

/-- **The generic fixed-point polynomial is irreducible over the fraction field of
`MvPolynomial (Fin k × Fin 4) ℚ`.** -/
theorem irreducible_genericFixedPointPoly {k : ℕ} (hk : 0 < k) :
    Irreducible ((genericFixedPointPoly k).map (algebraMap (MvPolynomial (Fin k × Fin 4) ℚ)
      (FractionRing (MvPolynomial (Fin k × Fin 4) ℚ)))) := by
  obtain ⟨μ, hμ, h⟩ := map_specialization_genericFixedPointPoly hk
  refine irreducible_map_fraction_of_irreducible_map (specialization k) ?_ ?_
  · rw [natDegree_genericFixedPointPoly hk, h, natDegree_C_mul hμ,
      natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_fixedPointPoly hk]
  · rw [h]
    exact (irreducible_isUnit_mul (isUnit_C.2 hμ.isUnit)).2 (irreducible_map_fixedPointPoly hk)

/-- Specializing the indeterminates to real coefficients `w` with `a, c ≥ 0`, `d > 0` and
`c / d ≤ b`, the roots in `[0, ∞)` of the generic fixed-point polynomial are the fixed points of the
composite. -/
theorem eval_map_genericFixedPointPoly_eq_zero_iff {k : ℕ} (w : Fin k × Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w (i, 0) ∧ 0 ≤ w (i, 2) ∧ 0 < w (i, 3) ∧ w (i, 2) / w (i, 3) ≤ w (i, 1))
    {y : ℝ} (hy : 0 ≤ y) :
    eval y ((genericFixedPointPoly k).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w)) = 0 ↔
      composite (fun i j => if h : i < k then w (⟨i, h⟩, j) else 0) k y = y := by
  have hdata : (fun i l => MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w (genericData k i l)) =
      fun i j => if h : i < k then w (⟨i, h⟩, j) else 0 := by
    funext i l
    by_cases h : i < k <;> simp [genericData, h]
  rw [genericFixedPointPoly, map_compositeFixedPointPoly, hdata]
  refine eval_compositeFixedPointPoly_eq_zero_iff _ (fun i hi => ?_) hy
  simpa [hi] using hw ⟨i, hi⟩

end Maths.QuadraticFixedPointDegree

end
