/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.FaithfulSections

/-!
# Faithful states from finite density matrices

A positive definite density matrix of trace one defines a faithful state by trace
pairing. For rectangular Kraus operators, pulling back an observable is dual
under this pairing to pushing the density matrix forward.

## Main definitions

* `QuantumTransport.densityState` is the faithful state of a positive definite density matrix.
* `QuantumTransport.normalizedTraceState` is the faithful normalized trace.

## Main results

* `QuantumTransport.trace_mul_krausPullback` is the trace identity for a rectangular Kraus family.
* `QuantumTransport.preservesVertexStates_of_kraus_density` gives compatible vertex states
  from edgewise density propagation.
-/

@[expose] public section

namespace QuantumTransport

open Maths Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I O κ : Type*} [Fintype I] [Fintype O] [Fintype κ]

/-- A positive definite trace-one density matrix defines a faithful state by trace pairing. -/
noncomputable def densityState [DecidableEq I] (ρ : Matrix I I ℂ) (hρ : ρ.PosDef)
    (htrace : ρ.trace = 1) : FaithfulState (Matrix I I ℂ) where
  toLinearMap :=
    { toFun X := (ρ * X).trace
      map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' c X := by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  normalized := by simpa using htrace
  positive X hX := by
    change 0 ≤ (ρ * X).trace
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.posSemidef.nonneg
    rw [hR, ← Matrix.trace_mul_cycle R X (star R)]
    exact (hX.posSemidef.mul_mul_conjTranspose_same R).trace_nonneg
  faithful X hX hzero := by
    let R := CFC.sqrt ρ
    have hs : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).star_eq
    have hsq : R ^ 2 = ρ := CFC.sq_sqrt ρ
    have hu : IsUnit R := (isUnit_pow_succ_iff (n := 1)).mp (hsq ▸ hρ.isUnit)
    have hpair : (ρ * X).trace = (R * X * star R).trace := by
      rw [hs, ← hsq, pow_two, Matrix.trace_mul_cycle R X R]
    have hpos : (R * X * star R).PosSemidef := hX.posSemidef.mul_mul_conjTranspose_same R
    have hz : (R * X * star R).trace = 0 := by
      apply Complex.ext
      · exact (congrArg Complex.re hpair).symm.trans hzero
      · exact (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm
    have hvanish := hpos.trace_eq_zero_iff.mp hz
    apply hu.mul_left_cancel
    apply hu.star.mul_right_cancel
    simpa using hvanish

/-- The density state evaluates an observable by trace pairing. -/
@[simp] theorem densityState_toLinearMap_apply [DecidableEq I] (ρ : Matrix I I ℂ)
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (X : Matrix I I ℂ) :
    (densityState ρ hρ htrace).toLinearMap X = (ρ * X).trace := rfl

/-- The normalized trace is a faithful state on a nonzero finite matrix algebra. -/
noncomputable def normalizedTraceState [DecidableEq I] [Nonempty I] :
    FaithfulState (Matrix I I ℂ) :=
  densityState ((↑((Fintype.card I : ℝ)⁻¹) : ℂ) • (1 : Matrix I I ℂ))
    (by
      rw [Matrix.smul_one_eq_diagonal, Matrix.posDef_diagonal_iff]
      intro i
      exact Complex.pos_iff.mpr ⟨inv_pos.mpr (by exact_mod_cast Fintype.card_pos), rfl⟩)
    (by simp [Matrix.trace_smul, Matrix.trace_one, Complex.ofReal_inv, smul_eq_mul])

/-- Evaluating the normalized trace state divides the trace by the matrix dimension. -/
@[simp] theorem normalizedTraceState_toLinearMap_apply [DecidableEq I] [Nonempty I]
    (X : Matrix I I ℂ) :
    (normalizedTraceState (I := I)).toLinearMap X = (Fintype.card I : ℂ)⁻¹ * X.trace := by
  simp [normalizedTraceState, Matrix.trace_smul, Complex.ofReal_inv, smul_eq_mul]

/-- Pullback by the adjoints of rectangular Kraus operators is dual to density pushforward
by the original operators. -/
theorem trace_mul_krausPullback (K : κ → Matrix O I ℂ) (ρ : Matrix I I ℂ) (X : Matrix O O ℂ) :
    (ρ * krausMap (fun a => (K a)ᴴ) X).trace = (krausMap K ρ * X).trace := by
  simp only [krausMap, Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [Matrix.mul_assoc (K a), Matrix.mul_assoc (K a)]

/-- Edgewise density pushforward along a Kraus family makes the associated faithful states
compatible with the Heisenberg channel. -/
theorem preservesVertexStates_of_kraus_density
    {V E : Type*} (G : EdgeGraph V E) (W : V → Type*)
    [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
    (κe : E → Type*) [∀ e, Fintype (κe e)]
    (K : ∀ e, κe e → Matrix (W (G.target e)) (W (G.source e)) ℂ)
    (branch : ∀ e, Matrix (W (G.target e)) (W (G.target e)) ℂ →CP
      Matrix (W (G.source e)) (W (G.source e)) ℂ)
    (hbranch : ∀ e X, branch e X = krausMap (fun a => (K e a)ᴴ) X)
    (ρ : ∀ v, Matrix (W v) (W v) ℂ) (hρ : ∀ v, (ρ v).PosDef)
    (htrace : ∀ v, (ρ v).trace = 1)
    (hpush : ∀ e, krausMap (K e) (ρ (G.source e)) = ρ (G.target e)) :
    PreservesVertexStates G (fun v => Matrix (W v) (W v) ℂ) branch
      (fun v => densityState (ρ v) (hρ v) (htrace v)) := by
  intro e X
  simp only [densityState_toLinearMap_apply]
  rw [hbranch, trace_mul_krausPullback, hpush]

end QuantumTransport
