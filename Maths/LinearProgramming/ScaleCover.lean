/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scale covers of magnitudes of linear forms

Fix reals `z₁, …, z_d` and consider the values `∑ k, c k * z k` of the linear forms with rational
coefficient vectors `c` from a set `R`.  However the `z k` are chosen, the nonzero magnitudes of
these values fall into at most `d` multiplicative windows `[t / M, M * t]`, where `M` bounds the
integer dependences among the coefficient vectors.  In logarithms they lie in at most `d`
intervals of length `2 * log M`.  This file proves this for an arbitrary additive map `φ` from a
finite-dimensional vector space `V` over `ℚ` to `ℝ`, with `finrank ℚ V` windows; the linear forms
are `φ = Maths.LinearProgramming.linearFormValue z` on `V = ι → ℚ`.

**No dominating term.**  In a vanishing integer combination `∑ k, c k * x k = 0` of reals whose
coefficients have total magnitude at most `M`, a term with nonzero coefficient and nonzero value
cannot exceed every other term with nonzero coefficient by a factor `M`
(`Maths.LinearProgramming.exists_abs_lt_mul_abs_of_sum_eq_zero`).  Indeed `|c k₀| * |x k₀|` is
at most the sum of the other terms, which is at most `(M - |c k₀|) * |x k₀| / M` if they are all
dominated.  So nonzero reals that are pairwise separated by the factor `M`
(`Maths.LinearProgramming.IsScaleSeparated`) have no nontrivial integer combination of total
magnitude at most `M` that vanishes: the largest participating term dominates all the others
(`Maths.LinearProgramming.eq_zero_of_sum_eq_zero_of_isScaleSeparated`).

**Dependence bounds.**  A set `R` of vectors has *dependence bound* `M` when every linearly
dependent finite subset of `R` has a nontrivial integer dependence of total magnitude at most
`M` (`Maths.LinearProgramming.HasDependenceBound`).  For rational vectors in `d` coordinates
whose entries are integers of absolute value at most `A ≥ 1`, Siegel's lemma, applied to a
maximal linearly independent set of coordinate rows of a dependent set of at most `d + 1`
vectors, gives the dependence bound `(d + 1) * ((d + 1) * A) ^ d`
(`Maths.LinearProgramming.exists_int_dependence_abs_le`,
`Maths.LinearProgramming.hasDependenceBound_of_abs_le`).  For entries of bit length `B`, that is
`A = 2 ^ B`, the bound is `2 ^ P` with `P = (d + 1) * log₂ (d + 1) + d * B`.  Vectors of `R` with
nonzero values under `φ` that are pairwise separated by `M` are linearly independent, so there
are at most `finrank ℚ V` of them
(`Maths.LinearProgramming.linearIndependent_of_isScaleSeparated`,
`Maths.LinearProgramming.card_le_finrank_of_isScaleSeparated`).

**Scale cover.**  For `1 ≤ M`, a separated subset of largest size exists, and every other nonzero
magnitude `|φ c|` is within the factor `M` of a member, by maximality.  This gives at most
`finrank ℚ V` centers `t > 0` with every nonzero `|φ c|`, `c ∈ R`, in a window
`[t / M, M * t]` (`Maths.LinearProgramming.exists_scale_cover`), and in logarithms at most
`finrank ℚ V` intervals of radius `log M` (`Maths.LinearProgramming.exists_log_scale_cover`).
With `M = 2 ^ P` the intervals of base-two logarithms have length `2 * P`.  For linear forms in
`d` reals there are at most `d` intervals
(`Maths.LinearProgramming.exists_log_scale_cover_linearFormValue`), and for integer coefficient
vectors with entries at most `A` in absolute value their radius is
`log ((d + 1) * ((d + 1) * A) ^ d)` (`Maths.LinearProgramming.exists_log_scale_cover_of_abs_le`).

## Main definitions

* `Maths.LinearProgramming.IsScaleSeparated`: values pairwise separated in absolute value by a
  factor.
* `Maths.LinearProgramming.HasDependenceBound`: every linearly dependent finite subset has a
  nontrivial integer dependence of bounded total magnitude.
* `Maths.LinearProgramming.linearFormValue`: the value at fixed reals of the linear form with a
  given rational coefficient vector.

## Main results

* `Maths.LinearProgramming.exists_abs_lt_mul_abs_of_sum_eq_zero`: no term of a vanishing integer
  combination dominates all the others by the total magnitude of the coefficients.
* `Maths.LinearProgramming.eq_zero_of_sum_eq_zero_of_isScaleSeparated`: separated nonzero values
  have no small nontrivial vanishing integer combination.
* `Maths.LinearProgramming.exists_int_dependence_abs_le` and
  `Maths.LinearProgramming.hasDependenceBound_of_abs_le`: bounded integer vectors have a dependence
  bound polynomial in the dimension and the entry bound, by Siegel's lemma.
* `Maths.LinearProgramming.linearIndependent_of_isScaleSeparated` and
  `Maths.LinearProgramming.card_le_finrank_of_isScaleSeparated`: vectors with separated nonzero
  values are linearly independent, hence at most `finrank ℚ V` in number.
* `Maths.LinearProgramming.exists_scale_cover`,
  `Maths.LinearProgramming.exists_log_scale_cover`,
  `Maths.LinearProgramming.exists_log_scale_cover_linearFormValue`, and
  `Maths.LinearProgramming.exists_log_scale_cover_of_abs_le`: **the scale cover**.

## Tags

scale cover, separated magnitudes, integer dependence, linear form, strongly polynomial
algorithm, bit length
-/

@[expose] public section

noncomputable section

open Finset

namespace Maths
namespace LinearProgramming

/-! ### Integer dependences among reals -/

section Reals

variable {κ : Type*}

/-- The values `x k`, `k ∈ s`, are *scale separated* by `M` when any two of them at distinct
indices differ in absolute value by at least the factor `M`. -/
def IsScaleSeparated (M : ℝ) (x : κ → ℝ) (s : Finset κ) : Prop :=
  ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → M * |x k'| ≤ |x k| ∨ M * |x k| ≤ |x k'|

/-- **No dominating term.**  In a vanishing integer combination `∑ k ∈ s, c k * x k = 0` with
coefficients of total magnitude at most `M`, a term with nonzero coefficient and nonzero value
does not exceed every other term with nonzero coefficient by the factor `M`: some other term
with nonzero coefficient has `|x k₀| < M * |x k|`. -/
theorem exists_abs_lt_mul_abs_of_sum_eq_zero [DecidableEq κ] {s : Finset κ} {x : κ → ℝ}
    {c : κ → ℤ} {M : ℝ} (hsum : ∑ k ∈ s, (c k : ℝ) * x k = 0)
    (hM : ∑ k ∈ s, |(c k : ℝ)| ≤ M) {k₀ : κ} (hk₀ : k₀ ∈ s) (hc : c k₀ ≠ 0)
    (hx : x k₀ ≠ 0) : ∃ k ∈ s, k ≠ k₀ ∧ c k ≠ 0 ∧ |x k₀| < M * |x k| := by
  by_contra! h
  have hc1 : (1 : ℝ) ≤ |(c k₀ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  have hX : 0 < |x k₀| := abs_pos.2 hx
  have hsplit := Finset.add_sum_erase s (fun k => (c k : ℝ) * x k) hk₀
  have hsplit' := Finset.add_sum_erase s (fun k => |(c k : ℝ)|) hk₀
  have h1 : |(c k₀ : ℝ)| * |x k₀| ≤ ∑ k ∈ s.erase k₀, |(c k : ℝ)| * |x k| := by
    have hk : (c k₀ : ℝ) * x k₀ = -∑ k ∈ s.erase k₀, (c k : ℝ) * x k := by linarith
    rw [← abs_mul, hk, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul]
  have h2 : M * ∑ k ∈ s.erase k₀, |(c k : ℝ)| * |x k| ≤
      (∑ k ∈ s.erase k₀, |(c k : ℝ)|) * |x k₀| := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hne, hks⟩ := Finset.mem_erase.1 hk
    by_cases hck : c k = 0
    · simp [hck]
    · calc M * (|(c k : ℝ)| * |x k|) = |(c k : ℝ)| * (M * |x k|) := by ring
        _ ≤ |(c k : ℝ)| * |x k₀| :=
          mul_le_mul_of_nonneg_left (h k hks hne hck) (abs_nonneg _)
  have h3 : ∑ k ∈ s.erase k₀, |(c k : ℝ)| ≤ M - |(c k₀ : ℝ)| := by
    linarith
  have hnn : 0 ≤ ∑ k ∈ s.erase k₀, |(c k : ℝ)| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hM0 : 0 ≤ M := by linarith
  have e1 : M * (|(c k₀ : ℝ)| * |x k₀|) ≤ (M - |(c k₀ : ℝ)|) * |x k₀| :=
    calc M * (|(c k₀ : ℝ)| * |x k₀|) ≤ M * ∑ k ∈ s.erase k₀, |(c k : ℝ)| * |x k| :=
          mul_le_mul_of_nonneg_left h1 hM0
      _ ≤ (∑ k ∈ s.erase k₀, |(c k : ℝ)|) * |x k₀| := h2
      _ ≤ (M - |(c k₀ : ℝ)|) * |x k₀| := mul_le_mul_of_nonneg_right h3 hX.le
  have ha := mul_nonneg (mul_nonneg hM0 (sub_nonneg.2 hc1)) hX.le
  have hb := mul_le_mul_of_nonneg_right hc1 hX.le
  linarith

/-- **Separated values have no small dependence.**  If the values `x k`, `k ∈ s`, are nonzero
and pairwise separated by the factor `M`, then every vanishing integer combination of them with
coefficients of total magnitude at most `M` is trivial. -/
theorem eq_zero_of_sum_eq_zero_of_isScaleSeparated [DecidableEq κ] {s : Finset κ} {x : κ → ℝ}
    {M : ℝ} (hsep : IsScaleSeparated M x s) (hx : ∀ k ∈ s, x k ≠ 0) {c : κ → ℤ}
    (hsum : ∑ k ∈ s, (c k : ℝ) * x k = 0) (hM : ∑ k ∈ s, |(c k : ℝ)| ≤ M) :
    ∀ k ∈ s, c k = 0 := by
  by_contra! h
  obtain ⟨k₁, hk₁, hc₁⟩ := h
  obtain ⟨k₀, hk₀, hmax⟩ := (s.filter fun k => c k ≠ 0).exists_max_image (fun k => |x k|)
    ⟨k₁, Finset.mem_filter.2 ⟨hk₁, hc₁⟩⟩
  obtain ⟨hk₀s, hc₀⟩ := Finset.mem_filter.1 hk₀
  obtain ⟨k, hks, hne, hck, hlt⟩ :=
    exists_abs_lt_mul_abs_of_sum_eq_zero hsum hM hk₀s hc₀ (hx k₀ hk₀s)
  have hle : |x k| ≤ |x k₀| := hmax k (Finset.mem_filter.2 ⟨hks, hck⟩)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun k _ => abs_nonneg (c k : ℝ)).trans hM
  rcases hsep k₀ hk₀s k hks hne.symm with h | h
  · linarith
  · have := mul_le_mul_of_nonneg_left hle hM0
    linarith

end Reals

/-! ### Dependence bounds and separated vectors -/

section Vectors

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A set `R` of vectors has *dependence bound* `M` when every linearly dependent finite subset
`s` of `R` has a nontrivial integer dependence `∑ v ∈ s, c v • v = 0` whose coefficients have
total magnitude at most `M`. -/
def HasDependenceBound (R : Set V) (M : ℝ) : Prop :=
  ∀ s : Finset V, (s : Set V) ⊆ R → ¬LinearIndependent ℚ (fun v => v : s → V) →
    ∃ c : V → ℤ, (∃ v ∈ s, c v ≠ 0) ∧ ∑ v ∈ s, c v • v = 0 ∧ ∑ v ∈ s, |(c v : ℝ)| ≤ M

/-- **Separated values force independence.**  Let `R` have dependence bound `M`, and `φ` be an
additive map to `ℝ`.  Vectors of `R` whose values under `φ` are nonzero and pairwise separated
by the factor `M` are linearly independent. -/
theorem linearIndependent_of_isScaleSeparated (φ : V →+ ℝ) {R : Set V} {M : ℝ}
    (hR : HasDependenceBound R M) {s : Finset V} (hs : (s : Set V) ⊆ R)
    (hφ : ∀ v ∈ s, φ v ≠ 0) (hsep : IsScaleSeparated M φ s) :
    LinearIndependent ℚ (fun v => v : s → V) := by
  classical
  by_contra h
  obtain ⟨c, ⟨v, hv, hcv⟩, hsum, hM⟩ := hR s hs h
  have hsum' : ∑ w ∈ s, (c w : ℝ) * φ w = 0 := by
    have := congrArg φ hsum
    simpa [map_sum, map_zsmul, zsmul_eq_mul] using this
  exact hcv (eq_zero_of_sum_eq_zero_of_isScaleSeparated hsep hφ hsum' hM v hv)

/-- **At most `finrank ℚ V` separated values.**  Under a dependence bound `M`, a finite set of
vectors of `R` with nonzero values under `φ` pairwise separated by the factor `M` has at most
`finrank ℚ V` elements. -/
theorem card_le_finrank_of_isScaleSeparated [Module.Finite ℚ V] (φ : V →+ ℝ) {R : Set V} {M : ℝ}
    (hR : HasDependenceBound R M) {s : Finset V} (hs : (s : Set V) ⊆ R)
    (hφ : ∀ v ∈ s, φ v ≠ 0) (hsep : IsScaleSeparated M φ s) :
    s.card ≤ Module.finrank ℚ V :=
  LinearIndependent.finset_card_le_finrank (linearIndependent_of_isScaleSeparated φ hR hs hφ hsep)

/-- **Scale cover.**  Under a dependence bound `M ≥ 1`, there are at most `finrank ℚ V` positive
centers `t` such that the magnitude `|φ v|` of every vector `v ∈ R` with `φ v ≠ 0` lies in the
window `[t / M, M * t]` of one of them. -/
theorem exists_scale_cover [Module.Finite ℚ V] (φ : V →+ ℝ) {R : Set V} {M : ℝ}
    (hR : HasDependenceBound R M) (hM : 1 ≤ M) :
    ∃ T : Finset ℝ, T.card ≤ Module.finrank ℚ V ∧ (∀ t ∈ T, 0 < t) ∧
      ∀ v ∈ R, φ v ≠ 0 → ∃ t ∈ T, t ≤ M * |φ v| ∧ |φ v| ≤ M * t := by
  classical
  set d := Module.finrank ℚ V
  let Good : Finset V → Prop := fun s =>
    (s : Set V) ⊆ R ∧ (∀ v ∈ s, φ v ≠ 0) ∧ IsScaleSeparated M φ s
  have hbound : ∀ s, Good s → s.card ≤ d := fun s hs =>
    card_le_finrank_of_isScaleSeparated φ hR hs.1 hs.2.1 hs.2.2
  let P : ℕ → Prop := fun n => ∃ s, Good s ∧ s.card = n
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp, by simp [IsScaleSeparated]⟩, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le d) hP0
  have hmax : ∀ s', Good s' → s'.card ≤ s.card := fun s' hs' =>
    hcard ▸ Nat.le_findGreatest (hbound s' hs') ⟨s', hs', rfl⟩
  refine ⟨s.image fun v => |φ v|, Finset.card_image_le.trans (hbound s hs), ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    exact abs_pos.2 (hs.2.1 v hv)
  · intro v hvR hv
    by_cases hvs : v ∈ s
    · have h0 := abs_nonneg (φ v)
      exact ⟨|φ v|, Finset.mem_image_of_mem _ hvs, by nlinarith, by nlinarith⟩
    · by_contra hno
      push Not at hno
      have hsepv : ∀ w ∈ s, M * |φ w| ≤ |φ v| ∨ M * |φ v| ≤ |φ w| := fun w hw => by
        by_cases h1 : |φ w| ≤ M * |φ v|
        · exact Or.inl (hno _ (Finset.mem_image_of_mem _ hw) h1).le
        · exact Or.inr (not_le.1 h1).le
      have hgood : Good (insert v s) := by
        refine ⟨?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.1 hw with hw | hw
          · exact hw ▸ hvR
          · exact hs.1 hw
        · intro w hw
          rcases Finset.mem_insert.1 hw with hw | hw
          · exact hw ▸ hv
          · exact hs.2.1 w hw
        · intro a ha b hb hab
          rcases Finset.mem_insert.1 ha with rfl | ha' <;>
            rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd rfl hab
          · exact hsepv b hb'
          · exact (hsepv a ha').symm
          · exact hs.2.2 a ha' b hb' hab
      have := hmax _ hgood
      rw [Finset.card_insert_of_notMem hvs] at this
      omega

/-- **Scale cover in logarithms.**  Under a dependence bound `M ≥ 1`, there are at most
`finrank ℚ V` centers `t` such that `log |φ v|` lies within `log M` of one of them for every
vector `v ∈ R` with `φ v ≠ 0`. -/
theorem exists_log_scale_cover [Module.Finite ℚ V] (φ : V →+ ℝ) {R : Set V} {M : ℝ}
    (hR : HasDependenceBound R M) (hM : 1 ≤ M) :
    ∃ T : Finset ℝ, T.card ≤ Module.finrank ℚ V ∧
      ∀ v ∈ R, φ v ≠ 0 → ∃ t ∈ T, |Real.log |φ v| - t| ≤ Real.log M := by
  classical
  obtain ⟨T, hcard, hpos, hcover⟩ := exists_scale_cover φ hR hM
  refine ⟨T.image Real.log, Finset.card_image_le.trans hcard, fun v hvR hv => ?_⟩
  obtain ⟨t, ht, hlo, hhi⟩ := hcover v hvR hv
  have hM0 : 0 < M := by linarith
  have hφ : 0 < |φ v| := abs_pos.2 hv
  have ht0 := hpos t ht
  refine ⟨Real.log t, Finset.mem_image_of_mem _ ht, abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · have := Real.log_le_log hφ hhi
    rw [Real.log_mul hM0.ne' ht0.ne'] at this
    linarith
  · have := Real.log_le_log ht0 hlo
    rw [Real.log_mul hM0.ne' hφ.ne'] at this
    linarith

end Vectors

/-! ### Dependence bounds for integer vectors -/

section IntegerVectors

variable {ι : Type*} [Fintype ι]

attribute [local instance] Matrix.seminormedAddCommGroup

/-- **Small integer dependences.**  A linearly dependent finite set `t` of rational vectors whose
entries are integers of absolute value at most `A ≥ 1` has a nontrivial integer dependence
supported on `t` with every coefficient at most `(card t * A) ^ card ι` in absolute value.  The
proof applies Siegel's lemma to a maximal linearly independent set of coordinate rows, which has
fewer elements than `t`. -/
theorem exists_int_dependence_abs_le {A : ℝ} (hA : 1 ≤ A) {t : Finset (ι → ℚ)}
    (ht : ∀ c ∈ t, ∀ k, ∃ n : ℤ, c k = n ∧ |(n : ℝ)| ≤ A)
    (hdep : ¬LinearIndependent ℚ (fun v => v : t → ι → ℚ)) :
    ∃ c : (ι → ℚ) → ℤ, (∃ v ∈ t, c v ≠ 0) ∧ ∑ v ∈ t, c v • v = 0 ∧
      ∀ v, |(c v : ℝ)| ≤ (t.card * A) ^ Fintype.card ι := by
  classical
  -- the coordinate rows, as rational vectors indexed by `t`
  let row : ι → (t → ℚ) := fun k v => (v : ι → ℚ) k
  -- pairing with a coefficient vector
  let pair : (t → ℚ) → (t → ℚ) →ₗ[ℚ] ℚ := fun μ =>
    { toFun := fun w => ∑ v, w v * μ v
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a w => by simp [Finset.mul_sum, mul_assoc] }
  have hpair : ∀ μ w, pair μ w = ∑ v, w v * μ v := fun _ _ => rfl
  -- a rational dependence
  obtain ⟨μ, hμsum, v₀, hμv₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hrowμ : ∀ k, pair μ (row k) = 0 := fun k => by
    have := congrFun hμsum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [hpair, ← this]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hnpos : 0 < t.card := Finset.card_pos.2 ⟨v₀, v₀.2⟩
  -- a maximal linearly independent set of rows
  obtain ⟨J, hJ, hJmax⟩ : ∃ J : Finset ι, LinearIndepOn ℚ row (J : Set ι) ∧
      ∀ k, row k ∈ Submodule.span ℚ (row '' J) := by
    obtain ⟨J, hJmem, hJbig⟩ := (Finset.univ.powerset.filter fun J : Finset ι =>
      LinearIndepOn ℚ row (J : Set ι)).exists_max_image Finset.card
        ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [linearIndepOn_empty]⟩⟩
    have hJ := (Finset.mem_filter.1 hJmem).2
    refine ⟨J, hJ, fun k => ?_⟩
    by_contra hk
    have hkJ : k ∉ J := fun h => hk (Submodule.subset_span ⟨k, h, rfl⟩)
    have := hJbig (insert k J) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.subset_univ _), by rw [Finset.coe_insert]; exact hJ.insert hk⟩)
    rw [Finset.card_insert_of_notMem hkJ] at this
    omega
  -- a coefficient vector vanishing against the rows of `J` vanishes against every row
  have hext : ∀ ν : t → ℚ, (∀ j ∈ J, pair ν (row j) = 0) → ∀ k, pair ν (row k) = 0 := by
    intro ν hν k
    have : row k ∈ LinearMap.ker (pair ν) := by
      refine Submodule.span_le.2 ?_ (hJmax k)
      rintro _ ⟨j, hj, rfl⟩
      exact hν j hj
    exact this
  -- fewer rows than vectors
  have hJt : J.card < t.card := by
    have hle : J.card ≤ t.card := by
      have := LinearIndependent.fintype_card_le_finrank hJ
      simpa [Module.finrank_fintype_fun_eq_card] using this
    refine lt_of_le_of_ne hle fun heq => hμv₀ ?_
    have hspan : Submodule.span ℚ (Set.range fun j : (J : Set ι) => row j) = ⊤ :=
      LinearIndependent.span_eq_top_of_card_eq_finrank' hJ
        (by simpa [Module.finrank_fintype_fun_eq_card] using heq)
    have hker : Pi.single v₀ 1 ∈ LinearMap.ker (pair μ) := by
      refine Submodule.span_le.2 ?_ (hspan ▸ Submodule.mem_top)
      rintro _ ⟨j, rfl⟩
      exact hrowμ j
    have := hker
    rw [LinearMap.mem_ker, hpair] at this
    simpa [Pi.single_apply] using this
  have hpow : (1 : ℝ) ≤ (t.card * A) ^ Fintype.card ι :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hnpos) hA)
  rcases Nat.eq_zero_or_pos J.card with hJ0 | hJ0
  · -- every row vanishes, so every vector of `t` is zero
    have hJe : J = ∅ := Finset.card_eq_zero.1 hJ0
    have hv₀ : (v₀ : ι → ℚ) = 0 := funext fun k => by
      have := hJmax k
      rw [hJe, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] at this
      exact congrFun this v₀
    refine ⟨fun w => if w = v₀ then 1 else 0, ⟨v₀, v₀.2, by simp⟩, ?_, fun w => ?_⟩
    · simp [ite_smul, hv₀]
    · dsimp only
      split_ifs <;> simp [hpow, (zero_le_one.trans hpow)]
  · -- Siegel's lemma on the rows of `J`
    let N : Matrix J t ℤ := fun j v => ⌊(v : ι → ℚ) j⌋
    have hN : ∀ (j : J) (v : t), ((N j v : ℤ) : ℚ) = (v : ι → ℚ) j := fun j v => by
      obtain ⟨m, hm, -⟩ := ht v v.2 j
      simp [N, hm]
    have hNA : max 1 ‖N‖ ≤ A := by
      refine max_le hA ((Matrix.norm_le_iff (zero_le_one.trans hA)).2 fun j v => ?_)
      obtain ⟨m, hm, hmA⟩ := ht v v.2 j
      simpa [N, hm, Int.norm_eq_abs] using hmA
    obtain ⟨lam, hlamne, hlam0, hlamle⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le N
      (by simpa using hJt) (by simpa using hJ0)
    have hlamrow : ∀ k, pair (fun v => (lam v : ℚ)) (row k) = 0 := by
      refine hext _ fun j hj => ?_
      have := congrFun hlam0 ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [hpair]
      have hcast := congrArg (fun n : ℤ => (n : ℚ)) this
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hN] at hcast
      exact hcast
    refine ⟨fun w => if h : w ∈ t then lam ⟨w, h⟩ else 0, ?_, ?_, fun w => ?_⟩
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hlamne
      exact ⟨v, v.2, by simpa using hv⟩
    · rw [← Finset.sum_coe_sort]
      funext k
      have := hlamrow k
      rw [hpair] at this
      simp only [Finset.sum_apply, Finset.coe_mem, dite_true, zsmul_eq_mul, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    · have hbase : (t.card : ℝ) * max 1 ‖N‖ ≤ t.card * A :=
        mul_le_mul_of_nonneg_left hNA (Nat.cast_nonneg _)
      have h1 : (1 : ℝ) ≤ (Fintype.card t : ℝ) - Fintype.card J := by
        have : Fintype.card J + 1 ≤ Fintype.card t := by simpa using hJt
        have : ((Fintype.card J : ℕ) : ℝ) + 1 ≤ (Fintype.card t : ℝ) := by exact_mod_cast this
        linarith
      have hexp : (Fintype.card J : ℝ) / (Fintype.card t - Fintype.card J) ≤
          Fintype.card ι := by
        calc (Fintype.card J : ℝ) / (Fintype.card t - Fintype.card J) ≤ Fintype.card J :=
              div_le_self (Nat.cast_nonneg _) h1
          _ ≤ Fintype.card ι := by exact_mod_cast Fintype.card_subtype_le _
      have hbound : ‖lam‖ ≤ (t.card * A) ^ Fintype.card ι := by
        refine hlamle.trans ?_
        rw [← Real.rpow_natCast]
        refine (Real.rpow_le_rpow (by positivity) (by simpa using hbase)
          (div_nonneg (Nat.cast_nonneg _) (by linarith))).trans ?_
        exact Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hnpos) hA) hexp
      by_cases hw : w ∈ t
      · simp only [hw, dite_true]
        have := norm_le_pi_norm lam ⟨w, hw⟩
        rw [Int.norm_eq_abs] at this
        exact this.trans hbound
      · simp [hw, zero_le_one.trans hpow]

/-- **A dependence bound for bounded integer vectors.**  A set of rational vectors in `d`
coordinates whose entries are integers of absolute value at most `A ≥ 1` has dependence bound
`(d + 1) * ((d + 1) * A) ^ d`. -/
theorem hasDependenceBound_of_abs_le {A : ℝ} (hA : 1 ≤ A) {R : Set (ι → ℚ)}
    (hR : ∀ c ∈ R, ∀ k, ∃ n : ℤ, c k = n ∧ |(n : ℝ)| ≤ A) :
    HasDependenceBound R
      ((Fintype.card ι + 1) * ((Fintype.card ι + 1) * A) ^ Fintype.card ι) := by
  classical
  intro s hs hdep
  set d := Fintype.card ι
  -- a dependent subset of at most `d + 1` vectors
  obtain ⟨t, hts, htcard, htdep⟩ : ∃ t ⊆ s, t.card ≤ d + 1 ∧
      ¬LinearIndependent ℚ (fun v => v : t → ι → ℚ) := by
    by_cases hcard : s.card ≤ d + 1
    · exact ⟨s, subset_rfl, hcard, hdep⟩
    · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ s.card by omega)
      refine ⟨t, hts, htc.le, fun hli => ?_⟩
      have := LinearIndependent.finset_card_le_finrank hli
      rw [Module.finrank_fintype_fun_eq_card] at this
      omega
  obtain ⟨c, ⟨v, hv, hcv⟩, hsum, hbound⟩ :=
    exists_int_dependence_abs_le hA (fun c hc => hR c (hs (hts hc))) htdep
  -- restrict the coefficients to `t`
  refine ⟨fun w => if w ∈ t then c w else 0, ⟨v, hts hv, by simpa [hv] using hcv⟩, ?_, ?_⟩
  · rw [← Finset.sum_subset hts fun w _ hw => by simp [hw]]
    rw [← hsum]
    exact Finset.sum_congr rfl fun w hw => by simp [hw]
  · rw [← Finset.sum_subset hts fun w _ hw => by simp [hw]]
    have hpow : ((t.card : ℝ) * A) ^ d ≤ ((d + 1) * A) ^ d := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by linarith)) d
      exact_mod_cast htcard
    calc ∑ w ∈ t, |((if w ∈ t then c w else 0 : ℤ) : ℝ)| ≤ ∑ _w ∈ t, ((d + 1) * A) ^ d :=
          Finset.sum_le_sum fun w hw => by simpa [hw] using (hbound w).trans hpow
      _ = t.card * ((d + 1) * A) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d + 1) * ((d + 1) * A) ^ d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast htcard) (by positivity)

end IntegerVectors

/-! ### Linear forms in fixed reals -/

section LinearForms

variable {ι : Type*} [Fintype ι]

/-- The value `∑ k, c k * z k` at the reals `z` of the linear form with rational coefficient
vector `c`, as an additive map of `c`. -/
def linearFormValue (z : ι → ℝ) : (ι → ℚ) →+ ℝ where
  toFun c := ∑ k, (c k : ℝ) * z k
  map_zero' := by simp
  map_add' c c' := by simp [add_mul, Finset.sum_add_distrib]

/-- The value of a linear form is the sum of coefficients times the reals. -/
@[simp] theorem linearFormValue_apply (z : ι → ℝ) (c : ι → ℚ) :
    linearFormValue z c = ∑ k, (c k : ℝ) * z k := rfl

/-- **Scale cover for linear forms.**  Fix reals `z k`, `k : ι`, and a set `R` of rational
coefficient vectors with dependence bound `M ≥ 1`.  The logarithms of the nonzero magnitudes
`|∑ k, c k * z k|`, `c ∈ R`, lie in at most `card ι` intervals of radius `log M`, whatever the
reals `z k`. -/
theorem exists_log_scale_cover_linearFormValue (z : ι → ℝ) {R : Set (ι → ℚ)} {M : ℝ}
    (hR : HasDependenceBound R M) (hM : 1 ≤ M) :
    ∃ T : Finset ℝ, T.card ≤ Fintype.card ι ∧
      ∀ c ∈ R, linearFormValue z c ≠ 0 →
        ∃ t ∈ T, |Real.log |linearFormValue z c| - t| ≤ Real.log M := by
  simpa [Module.finrank_fintype_fun_eq_card] using exists_log_scale_cover (linearFormValue z) hR hM

/-- **Scale cover for bounded integer linear forms.**  Fix reals `z k`, `k : ι`, with
`d = card ι`, and `A ≥ 1`.  The logarithms of the nonzero magnitudes `|∑ k, c k * z k|` over all
integer coefficient vectors `c` with entries at most `A` in absolute value lie in at most `d`
intervals of radius `log ((d + 1) * ((d + 1) * A) ^ d)`, whatever the reals `z k`. -/
theorem exists_log_scale_cover_of_abs_le (z : ι → ℝ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ T : Finset ℝ, T.card ≤ Fintype.card ι ∧
      ∀ c : ι → ℤ, (∀ k, |(c k : ℝ)| ≤ A) → ∑ k, (c k : ℝ) * z k ≠ 0 →
        ∃ t ∈ T, |Real.log |∑ k, (c k : ℝ) * z k| - t| ≤
          Real.log ((Fintype.card ι + 1) * ((Fintype.card ι + 1) * A) ^ Fintype.card ι) := by
  set R : Set (ι → ℚ) := {c | ∀ k, ∃ n : ℤ, c k = n ∧ |(n : ℝ)| ≤ A}
  have hM : (1 : ℝ) ≤ (Fintype.card ι + 1) * ((Fintype.card ι + 1) * A) ^ Fintype.card ι := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Fintype.card ι + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 hA))
  obtain ⟨T, hT, hcover⟩ := exists_log_scale_cover_linearFormValue z
    (hasDependenceBound_of_abs_le hA (R := R) fun c hc => hc) hM
  refine ⟨T, hT, fun c hc hne => ?_⟩
  have hval : linearFormValue z (fun k => (c k : ℚ)) = ∑ k, (c k : ℝ) * z k := by simp
  rw [← hval] at hne ⊢
  exact hcover _ (fun k => ⟨c k, rfl, hc k⟩) hne

end LinearForms

end LinearProgramming
end Maths
