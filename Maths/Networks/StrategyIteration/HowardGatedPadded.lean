/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedMatrix
public import Maths.Networks.StrategyIteration.HowardPendant

/-!
# Padding the gated matrix

Give the matrix graph of the gated instance (`Maths.HowardGated.matrixGraph`) the positive integer
weights `Q (w + 256d) + 2 ≥ 2` (`Maths.HowardGated.matrixIntWeight₂`), and attach at any vertex
`v₀` a pendant cycle of `q` new vertices with moves of weight `1`
(`Maths.HowardIteration.pendantGraph`).  Every weight of the matrix exceeds `1`, so the pendant
cycle is never chosen (`Maths.HowardIteration.IsRun.exists_of_pendant`), and the runs of the
padded graph from the extended start strategy are the extensions of the runs of the matrix.  So for
`d ≥ 2` every such run that stops has exactly `6 · 2^d + 3` steps
(`Maths.HowardGated.length_eq_of_isRun_padded`), and one does stop
(`Maths.HowardGated.exists_isRun_stops_padded`), on `55d + q` vertices
(`Maths.HowardGated.card_padded_vertex`).

With `d = k²` and `q` chosen so that `N = 55d · 2^k`, the weights have `O(d) = O(log² N)` bits and
the runs have `6 · 2^(k²) + 3 = N^Θ(log N)` steps.

## Main definitions

* `Maths.HowardGated.matrixIntWeight₂`: the integer weights `Q (w + 256d) + 2` of the matrix.

## Main results

* `Maths.HowardGated.length_eq_of_isRun_padded`: **every run of the padded matrix from its start
  that stops has exactly `6 · 2^d + 3` steps**.
* `Maths.HowardGated.exists_isRun_stops_padded`: such a run exists.
* `Maths.HowardGated.card_padded_vertex`: the padded graph has `55d + q` vertices.

## Tags

Howard's algorithm, policy iteration, max-plus matrix, lower bound, padding, weight bits
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open HowardIteration

variable {d : ℕ}

variable (d) in
/-- The positive integer weights `Q (w + 256d) + 2` on the matrix graph. -/
def matrixIntWeight₂ (m : MatrixMove d) : ℝ :=
  intWeight d m.1 + 1

/-- Every weight `Q (w + 256d) + 2` is at least `2`. -/
theorem one_lt_matrixIntWeight₂ (hd : d ≠ 0) (m : MatrixMove d) : 1 < matrixIntWeight₂ d m := by
  obtain ⟨k, hk, he⟩ := exists_nat_intWeight hd m.1
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [matrixIntWeight₂, he]
  linarith

/-- The weights `Q (w + 256d) + 2` are a positive affine change of the weights. -/
theorem matrixIntWeight₂_eq :
    matrixIntWeight₂ d = fun m =>
      (gatedScale d : ℝ) * matrixWeight d m + ((gatedScale d : ℝ) * (256 * d) + 2) := by
  funext m
  simp only [matrixIntWeight₂, intWeight_eq]
  ring

/-- **Padding keeps the forced run.**  For `d ≥ 2`, any vertex `v₀` and any `q`, every run of the
matrix graph with the weights `Q (w + 256d) + 2` and a pendant cycle of `q` vertices of weight `1`
at `v₀`, from the extension of the start strategy, whose last strategy admits no step, has exactly
`6 · 2^d + 3` steps. -/
theorem length_eq_of_isRun_padded (hd : 2 ≤ d) (v₀ : Vertex d) (q : ℕ)
    {choice : ℕ → (pendantGraph (matrixGraph d) v₀ q).PositionalStrategy}
    {mean bias : ℕ → Vertex d ⊕ Fin q → ℝ} {n : ℕ}
    (hrun : IsRun (pendantWeight (matrixIntWeight₂ d) 1) choice mean bias n)
    (hstart : choice 0 = extendStrategy (matrixRun d 0))
    (hlast : ∀ σ, ¬IsStep (pendantWeight (matrixIntWeight₂ d) 1) (choice n) (mean n) (bias n) σ) :
    n = 6 * 2 ^ d + 3 := by
  have hw := one_lt_matrixIntWeight₂ (d := d) (by omega)
  have hQ := gatedScale_pos (d := d) (by omega)
  obtain ⟨ρ, hρ, hrunG⟩ := hrun.exists_of_pendant hw hstart
  rw [matrixIntWeight₂_eq] at hrunG
  have hstartM : ρ 0 = matrixRun d 0 :=
    extendStrategy_injective ((hρ 0 (Nat.zero_le _)).symm.trans hstart)
  refine length_eq_of_isRun_matrix hd (isRun_of_affine hQ hrunG) hstartM fun ρ' hstep => ?_
  have hstep₂ := (isStep_of_affine hQ).2 hstep
  rw [← matrixIntWeight₂_eq] at hstep₂
  have hpair := hrun.isMeanBias n le_rfl
  rw [hρ n le_rfl] at hpair
  have hpad := (isStep_extendStrategy_iff hw hpair ρ').2 hstep₂
  rw [← hρ n le_rfl] at hpad
  exact hlast _ hpad

/-- **A padded run that stops after `6 · 2^d + 3` steps.** -/
theorem exists_isRun_stops_padded (hd : 2 ≤ d) (v₀ : Vertex d) (q : ℕ) :
    ∃ (choice : ℕ → (pendantGraph (matrixGraph d) v₀ q).PositionalStrategy)
      (mean bias : ℕ → Vertex d ⊕ Fin q → ℝ),
      IsRun (pendantWeight (matrixIntWeight₂ d) 1) choice mean bias (6 * 2 ^ d + 3) ∧
        choice 0 = extendStrategy (matrixRun d 0) ∧
        ∀ σ, ¬IsStep (pendantWeight (matrixIntWeight₂ d) 1) (choice (6 * 2 ^ d + 3))
          (mean (6 * 2 ^ d + 3)) (bias (6 * 2 ^ d + 3)) σ := by
  have hw := one_lt_matrixIntWeight₂ (d := d) (by omega)
  have hQ := gatedScale_pos (d := d) (by omega)
  obtain ⟨ρ, η, x, hrunM, hstart, hstop⟩ := exists_isRun_stops_matrix hd
  have hrun₂ := (isRun_affine_iff (weight := matrixWeight d)
    (c := (gatedScale d : ℝ) * (256 * d) + 2) hQ).2 hrunM
  rw [← matrixIntWeight₂_eq] at hrun₂
  refine ⟨_, _, _, hrun₂.pendant (v₀ := v₀) (q := q) hw, by rw [hstart], fun σ hσ => ?_⟩
  have hpair := (hrun₂.isMeanBias _ le_rfl).extendPendant (v₀ := v₀) (q := q) (c := 1)
  obtain ⟨ρ', rfl⟩ := eq_extendStrategy_of_isStep hw hpair hσ
  have hstep := (isStep_extendStrategy_iff hw hpair ρ').1 hσ
  rw [matrixIntWeight₂_eq] at hstep
  exact hstop ρ' ((isStep_affine_iff hQ).1 hstep)

/-- The padded graph has `55d + q` vertices. -/
theorem card_padded_vertex (q : ℕ) : Fintype.card (Vertex d ⊕ Fin q) = 55 * d + q := by
  rw [Fintype.card_sum, card_vertex, Fintype.card_fin]

end Maths.HowardGated
