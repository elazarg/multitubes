/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.Kraus

/-!
# Gram factors for detector states and effects

A finite family of vectors represents a positive matrix by the sum of their outer products.
A Kraus operator acts directly on the vectors. Pairing the resulting matrix against an
effect in the same form gives a sum of squared transition amplitudes.

## Main definitions

* `QuantumTransport.factorDensity` is the sum of the outer products of a family of vectors.

## Main results

* `QuantumTransport.mul_factorDensity_conjTranspose` propagates the Gram factors.
* `QuantumTransport.trace_factorDensity_mul_factorDensity` evaluates the terminal trace pairing.
-/

@[expose] public section

namespace QuantumTransport

open Matrix

variable {I O α β : Type*} [Fintype α] [Fintype β]

/-- The positive matrix represented by a finite family of column vectors. -/
def factorDensity (u : α → I → ℂ) : Matrix I I ℂ :=
  ∑ a, vecMulVec (u a) (star (u a))

/-- Conjugating a factored matrix by a rectangular operator acts on each column vector. -/
theorem mul_factorDensity_conjTranspose [Fintype I] (K : Matrix O I ℂ) (u : α → I → ℂ) :
    K * factorDensity u * Kᴴ = factorDensity (fun a => K *ᵥ u a) := by
  simp [factorDensity, Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The expectation of a factored terminal effect in a single vector is a sum of norm squares. -/
theorem trace_outer_mul_factorDensity [Fintype I] (x : I → ℂ) (v : β → I → ℂ) :
    ((vecMulVec x (star x) * factorDensity v).trace).re =
      ∑ b, Complex.normSq (star (v b) ⬝ᵥ x) := by
  simp only [factorDensity, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x, star_dotProduct x (v b)]
  simp [Complex.normSq_apply, Complex.mul_re]

/-- The trace pairing of two factored matrices is a sum of squared transition amplitudes. -/
theorem trace_factorDensity_mul_factorDensity [Fintype I] (u : α → I → ℂ) (v : β → I → ℂ) :
    ((factorDensity u * factorDensity v).trace).re =
      ∑ a, ∑ b, Complex.normSq (star (v b) ⬝ᵥ u a) := by
  conv_lhs => rw [factorDensity, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => trace_outer_mul_factorDensity (u a) v

end QuantumTransport
