/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Exact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systematic absences from crystallographic phases

A symmetry generator relates complex structure factors by a phase. On an orbit, a closed
walk with nonidentity phase forces the structure factor at its base to vanish. When all
returns have phase one, any prescribed amplitude extends uniquely to a compatible family.

For the monoclinic screw operation in the unique-axis-b setting, the half-translation
multiplies a Fourier term by the parity sign of the second Miller index. An odd axial
reflection is therefore systematically absent.

## Main definitions

* `Crystallography.phaseTransport` multiplies amplitudes by edge phases given in turns.
* `Crystallography.screwGraph` connects reciprocal indices related by the twofold rotation.
* `Crystallography.screwPosition` is the direct-space operation of the screw generator.

## Main results

* `Crystallography.zero_of_nontrivial_return` gives a closed-walk certificate of absence.
* `Crystallography.exists_nonzero_section_iff` characterizes symmetry-allowed reflections.
* `Crystallography.fourierTerm_screwPosition` computes the generator action on a Fourier term.
* `Crystallography.pairedFactor_isSection` proves compatibility for finite paired site sums.
* `Crystallography.pairedFactor_axial_zero` proves extinction for odd axial indices.
* `Crystallography.pairedFactor_origin_of_even` exhibits a nonzero even axial reflection.
-/

@[expose] public section

noncomputable section

namespace Crystallography

open Maths

/-- The unit complex multiplier for a phase shift measured in turns. -/
def phase (turns : ℝ) : ℂ := Complex.exp (2 * Real.pi * (turns : ℂ) * Complex.I)

variable {V E : Type*} {G : EdgeGraph V E}

/-- Exact transport of structure-factor amplitudes across symmetry generators. -/
def phaseTransport (G : EdgeGraph V E) (turns : E → ℝ) : Transport G (fun _ => ℂ) :=
  ofSMul G ℂ (phase ∘ turns)

/-- A closed walk whose multiplier differs from one forces the base amplitude to vanish. -/
theorem zero_of_nontrivial_return {turns : E → ℝ} {amplitude : V → ℂ}
    (hsection : (phaseTransport G turns).IsSection amplitude) {base : V}
    (cycle : G.Walk base base) (hphase : walkLabel (phase ∘ turns) cycle ≠ 1) :
    amplitude base = 0 := by
  have h := hsection.walkMap_eq cycle
  rw [phaseTransport, walkMap_ofSMul_eq_walkLabel_smul, smul_eq_mul] at h
  by_contra hn
  exact hphase ((mul_eq_right₀ hn).mp h)

private theorem walkPhase_ne_zero (turns : E → ℝ) {u v : V} (walk : G.Walk u v) :
    walkLabel (phase ∘ turns) walk ≠ 0 := by
  induction walk with
  | nil => simp
  | concat edge walk ih => simpa [walkLabel_concat, phase] using ih

/-- On a strongly connected orbit, any base amplitude extends uniquely to a compatible family
when every return multiplier equals one. -/
theorem existsUnique_amplitude_of_trivial_returns (turns : E → ℝ) {base : V}
    (hconnected : G.IsStronglyConnected)
    (hphase : ∀ cycle : G.Walk base base, walkLabel (phase ∘ turns) cycle = 1) (z : ℂ) :
    ∃! amplitude, (phaseTransport G turns).IsRootedSection base z amplitude := by
  apply Transport.existsUnique_section_of_base_fixed_of_injective_returns
    (hreach := hconnected base) (returns := fun v => (hconnected v base).some)
  · intro cycle
    rw [phaseTransport, holonomy_ofSMul_eq_walkLabel_smul, hphase, one_smul]
  · intro v a b hab
    simp only [phaseTransport, walkMap_ofSMul_eq_walkLabel_smul, smul_eq_mul] at hab
    exact mul_left_cancel₀ (walkPhase_ne_zero turns _) hab

/-- An orbit admits a compatible amplitude nonzero at its base exactly when every return
multiplier there is one. -/
theorem exists_nonzero_section_iff (turns : E → ℝ) (base : V)
    (hconnected : G.IsStronglyConnected) :
    (∃ amplitude, (phaseTransport G turns).IsSection amplitude ∧ amplitude base ≠ 0) ↔
      ∀ cycle : G.Walk base base, walkLabel (phase ∘ turns) cycle = 1 := by
  constructor
  · rintro ⟨amplitude, hsection, hn⟩ cycle
    by_contra h
    exact hn (zero_of_nontrivial_return hsection cycle h)
  · intro h
    obtain ⟨amplitude, hsection, _⟩ :=
      existsUnique_amplitude_of_trivial_returns turns hconnected h 1
    exact ⟨amplitude, hsection.1, hsection.2.trans_ne one_ne_zero⟩

/-- Miller indices in fractional reciprocal coordinates. -/
abbrev MillerIndex := ℤ × ℤ × ℤ

/-- The transpose rotation of the twofold screw about the b axis acts on Miller indices. -/
def screwIndex (m : MillerIndex) : MillerIndex := (-m.1, m.2.1, -m.2.2)

/-- For each Miller index, the symmetry edge joins its rotated index to itself. -/
def screwGraph : EdgeGraph MillerIndex MillerIndex where
  source := screwIndex
  target := id

/-- Translation by half a b period contributes half the second index in turns. -/
def screwTurns (m : MillerIndex) : ℝ := (m.2.1 : ℝ) / 2

/-- Direct-space screw in fractional coordinates, with the unique axis along b. -/
def screwPosition (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.1, p.2.1 + 1 / 2, -p.2.2)

/-- Fourier term at a site using the positive exponential convention. -/
def fourierTerm (m : MillerIndex) (p : ℝ × ℝ × ℝ) : ℂ :=
  phase (m.1 * p.1 + m.2.1 * p.2.1 + m.2.2 * p.2.2)

/-- Applying the direct-space screw rotates the index and multiplies the Fourier term
by the phase of the half-translation. -/
theorem fourierTerm_screwPosition (m : MillerIndex) (p : ℝ × ℝ × ℝ) :
    fourierTerm m (screwPosition p) = phase (screwTurns m) * fourierTerm (screwIndex m) p := by
  unfold fourierTerm phase screwPosition screwIndex screwTurns
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase of the half-translation is the parity sign of the second Miller index. -/
theorem phase_screwTurns (m : MillerIndex) : phase (screwTurns m) = (-1 : ℂ) ^ m.2.1 := by
  unfold phase screwTurns
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- The screw fixes each axial index. For odd index its phase forces zero amplitude. -/
theorem screw_axial_zero_of_odd {amplitude : MillerIndex → ℂ}
    (hs : (phaseTransport screwGraph screwTurns).IsSection amplitude) (k : ℤ) (hk : Odd k) :
    amplitude (0, k, 0) = 0 := by
  have h := hs (0, k, 0)
  change phase (screwTurns (0, k, 0)) * amplitude (screwIndex (0, k, 0)) =
    amplitude (0, k, 0) at h
  by_contra hn
  have heq : phase (screwTurns (0, k, 0)) = 1 := (mul_eq_right₀ hn).mp (by
    simpa [screwIndex] using h)
  norm_num [phase_screwTurns, hk.neg_one_zpow] at heq

/-- The structure factor of finitely many site pairs. Each site and its screw mate have
the same scattering weight. -/
def pairedFactor {ι : Type*} (sites : Finset ι) (position : ι → ℝ × ℝ × ℝ)
    (weight : ι → ℂ) (m : MillerIndex) : ℂ :=
  ∑ i ∈ sites, weight i * (fourierTerm m (position i) + fourierTerm m (screwPosition (position i)))

/-- The structure factor of screw-related site pairs is an exact section of phase transport. -/
theorem pairedFactor_isSection {ι : Type*} (sites : Finset ι) (position : ι → ℝ × ℝ × ℝ)
    (weight : ι → ℂ) :
    (phaseTransport screwGraph screwTurns).IsSection (pairedFactor sites position weight) := by
  intro m
  change phase (screwTurns m) * pairedFactor sites position weight (screwIndex m) =
    pairedFactor sites position weight m
  unfold pairedFactor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fourierTerm_screwPosition, fourierTerm_screwPosition, phase_screwTurns, phase_screwTurns]
  have hinv : screwIndex (screwIndex m) = m := by simp [screwIndex]
  have hsq : (-1 : ℂ) ^ m.2.1 * (-1 : ℂ) ^ m.2.1 = 1 := by
    rw [← mul_zpow]
    simp
  rw [hinv]
  change (-1 : ℂ) ^ m.2.1 * (weight i * (_ + (-1 : ℂ) ^ m.2.1 * _)) = _
  linear_combination weight i * fourierTerm m (position i) * hsq

/-- In any finite sum of equally weighted screw mates, an odd axial reflection is extinct. -/
theorem pairedFactor_axial_zero {ι : Type*} (sites : Finset ι) (position : ι → ℝ × ℝ × ℝ)
    (weight : ι → ℂ) (k : ℤ) (hk : Odd k) : pairedFactor sites position weight (0, k, 0) = 0 :=
  screw_axial_zero_of_odd (pairedFactor_isSection sites position weight) k hk

/-- A unit-weight site at the origin and its screw mate give amplitude two at every even
axial index, so the screw symmetry permits a nonzero peak there. -/
theorem pairedFactor_origin_of_even (k : ℤ) (hk : Even k) :
    pairedFactor {()} (fun _ => (0, 0, 0)) (fun _ => 1) (0, k, 0) = 2 := by
  simp only [pairedFactor, Finset.sum_singleton, one_mul, fourierTerm_screwPosition,
    phase_screwTurns, hk.neg_one_zpow]
  norm_num [fourierTerm, phase, screwIndex]

end Crystallography
