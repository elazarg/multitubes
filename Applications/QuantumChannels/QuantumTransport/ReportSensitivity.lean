/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.ReportGram
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Sensitivity of detector reports

Suppressing a detector report keeps its hit Kraus maps in the evolution without
a logged hit. With Gram factors for the initial state and terminal effect, the
resulting change in joint detection probability is a sum of squared amplitudes.
The expansion itself holds for arbitrary Kraus families and Gram factors. The trace
pairings give probabilities when the instruments and initial state are normalized and
the terminal matrix is an effect.

## Main definitions

* `QuantumTransport.DetectorTrajectory` - a selection of one Kraus index per stage.
* `QuantumTransport.trajectoryAmplitude` - the terminal amplitude of a selection.
* `QuantumTransport.reportDensity` - the subnormalized state with no logged hit.
* `QuantumTransport.reportSensitivity` - the detection loss from suppressing one report.

## Main results

* `QuantumTransport.reportDetectionProbability_eq_one_sub_survival` - ordinary deadline
  detection with full readout.
* `QuantumTransport.reportSensitivity_eq_sum` - the expansion of the detection loss.
* `QuantumTransport.reportSensitivity_pos_iff` - strict detection loss is equivalent to
  a nonzero amplitude along a trajectory admitted by the other suppressed reports.
-/

@[expose] public section

namespace QuantumTransport

open Matrix

variable {ι κ : ℕ → Type*} {α β : Type*}
variable [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)] [Fintype α] [Fintype β]

/-- A Kraus index at every stage before the deadline. -/
abbrev DetectorTrajectory (κ : ℕ → Type*) (n : ℕ) := ∀ t : Fin n, κ t

variable (K : ∀ t, κ t → Matrix (ι (t + 1)) (ι t) ℂ)
variable (hit : ∀ t, κ t → Bool)

/-- Apply the Kraus matrices in chronological order to the initial vector. -/
def trajectoryVector : {n : ℕ} → DetectorTrajectory κ n → (ι 0 → ℂ) → (ι n → ℂ)
  | 0, _, u => u
  | n + 1, path, u => K n (path (Fin.last n)) *ᵥ trajectoryVector (Fin.init path) u

/-- Pair the propagated initial vector with a terminal effect vector. -/
def trajectoryAmplitude {n : ℕ} (path : DetectorTrajectory κ n)
    (u : ι 0 → ℂ) (v : ι n → ℂ) : ℂ :=
  star v ⬝ᵥ trajectoryVector K path u

/-- A trajectory has no logged hit when every hit position is suppressed. -/
def TrajectoryAllowed {n : ℕ} (F : Finset ℕ) (path : DetectorTrajectory κ n) : Prop :=
  ∀ t : Fin n, hit t (path t) = true → (t : ℕ) ∈ F

/-- The designated report is hit and all other hits are suppressed. -/
def TrajectoryPivotal {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (path : DetectorTrajectory κ n) : Prop :=
  hit i (path i) = true ∧
    ∀ t : Fin n, hit t (path t) = true → t ≠ i → (t : ℕ) ∈ F

/-- Whether a trajectory has a logged hit is decidable by checking each stage. -/
instance {n : ℕ} (F : Finset ℕ) (path : DetectorTrajectory κ n) :
    Decidable (TrajectoryAllowed hit F path) := by
  unfold TrajectoryAllowed
  infer_instance

/-- The designated hit and suppression of other hits are decidable. -/
instance {n : ℕ} (F : Finset ℕ) (i : Fin n) (path : DetectorTrajectory κ n) :
    Decidable (TrajectoryPivotal hit F i path) := by
  unfold TrajectoryPivotal
  infer_instance

/-- Evolve the initial density by the Kraus maps of the branches that do not log a hit.
A suppressed stage uses the full Kraus family, including its hit branches. -/
noncomputable def reportDensity (F : Finset ℕ) (X : Matrix (ι 0) (ι 0) ℂ) :
    (n : ℕ) → Matrix (ι n) (ι n) ℂ
  | 0 => X
  | t + 1 =>
    ∑ k : κ t, if hit t k = true → t ∈ F then
      K t k * reportDensity F X t * (K t k)ᴴ else 0

/-- At each stage, the no-logged-hit state evolves by the Kraus map obtained by
zeroing the matrices whose hits would be logged. -/
theorem reportDensity_succ (F : Finset ℕ) (X : Matrix (ι 0) (ι 0) ℂ) (n : ℕ) :
    reportDensity K hit F X (n + 1) =
      krausMap (fun k : κ n => if hit n k = true → n ∈ F then K n k else 0)
        (reportDensity K hit F X n) := by
  rw [reportDensity, krausMap]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The trace pairing of the no-logged-hit state and the terminal effect. -/
noncomputable def reportSurvival {n : ℕ} (F : Finset ℕ) (u : α → ι 0 → ℂ)
    (v : β → ι n → ℂ) : ℝ :=
  ((reportDensity K hit F (factorDensity u) n * factorDensity v).trace).re

/-- Joint detection and terminal success, as unconditional terminal success
minus terminal success with no logged hit. -/
noncomputable def reportDetectionProbability {n : ℕ} (F : Finset ℕ) (u : α → ι 0 → ℂ)
    (v : β → ι n → ℂ) : ℝ :=
  reportSurvival K hit (Finset.range n) u v - reportSurvival K hit F u v

/-- The joint detection probability lost upon additionally suppressing report `i`. -/
noncomputable def reportSensitivity {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (u : α → ι 0 → ℂ) (v : β → ι n → ℂ) : ℝ :=
  reportDetectionProbability K hit F u v - reportDetectionProbability K hit (insert (i : ℕ) F) u v

/-- Unrestricted evolution under normalized Kraus families preserves the trace. -/
theorem reportDensity_trace_of_all_suppressed [∀ t, DecidableEq (ι t)]
    (F : Finset ℕ) (X : Matrix (ι 0) (ι 0) ℂ) (n : ℕ)
    (hF : ∀ t < n, t ∈ F) (hK : ∀ t < n, ∑ k, (K t k)ᴴ * K t k = 1) :
    (reportDensity K hit F X n).trace = X.trace := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    rw [reportDensity, Matrix.trace_sum]
    calc
      _ = ∑ k : κ n, (((K n k)ᴴ * K n k) * reportDensity K hit F X n).trace := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_left (fun _ => hF n hn), Matrix.trace_mul_cycle]
      _ = X.trace := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK n hn, Matrix.one_mul]
        exact ih (fun t ht => hF t (ht.trans hn)) (fun t ht => hK t (ht.trans hn))

/-- For a normalized detector and initial density, full readout makes deadline
detection the complement of no logged hit. -/
theorem reportDetectionProbability_eq_one_sub_survival [∀ t, DecidableEq (ι t)]
    {n : ℕ} (F : Finset ℕ) (u : α → ι 0 → ℂ) (v : β → ι n → ℂ)
    (hK : ∀ t < n, ∑ k, (K t k)ᴴ * K t k = 1)
    (hu : (factorDensity u).trace.re = 1) (hv : factorDensity v = 1) :
    reportDetectionProbability K hit F u v = 1 - reportSurvival K hit F u v := by
  have h := reportDensity_trace_of_all_suppressed K hit (Finset.range n)
    (factorDensity u) n (fun _ ht => Finset.mem_range.mpr ht) hK
  have hfull : reportSurvival K hit (Finset.range n) u v = 1 := by
    rw [reportSurvival, hv, Matrix.mul_one, h, hu]
  rw [reportDetectionProbability, hfull]

/-- The unconditional terminal probability cancels from the detection loss. -/
theorem reportSensitivity_eq_survival_sub {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (u : α → ι 0 → ℂ) (v : β → ι n → ℂ) :
    reportSensitivity K hit F i u v =
      reportSurvival K hit (insert (i : ℕ) F) u v - reportSurvival K hit F u v := by
  rw [reportSensitivity, reportDetectionProbability, reportDetectionProbability,
    sub_sub_sub_cancel_left]

omit [∀ t, Fintype (κ t)] in
private theorem allowed_snoc {n : ℕ} (F : Finset ℕ) (k : κ n)
    (path : DetectorTrajectory κ n) :
    TrajectoryAllowed hit F (Fin.snoc path k) ↔
      TrajectoryAllowed hit F path ∧ (hit n k = true → n ∈ F) := by
  rw [TrajectoryAllowed, Fin.forall_fin_succ']
  simp [TrajectoryAllowed]

/-- The no-logged-hit density is the sum of the propagated Gram matrices
of the admitted trajectories. -/
theorem reportDensity_eq_sum (F : Finset ℕ) (u : α → ι 0 → ℂ) (n : ℕ) :
    reportDensity K hit F (factorDensity u) n =
      ∑ path : DetectorTrajectory κ n, if TrajectoryAllowed hit F path then
        factorDensity (fun a => trajectoryVector K path (u a)) else 0 := by
  classical
  induction n with
  | zero =>
    let : Unique (DetectorTrajectory κ 0) := ⟨⟨fun t => t.elim0⟩,
      fun f => funext fun t => t.elim0⟩
    simp [reportDensity, trajectoryVector, TrajectoryAllowed]
  | succ n ih =>
    rw [reportDensity, ← (Fin.snocEquiv (fun t : Fin (n + 1) => κ t)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.snocEquiv_apply, allowed_snoc]
    by_cases h : hit n k = true → n ∈ F
    · simp only [ite_eq_left h, ih, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun path _ => ?_
      by_cases hp : TrajectoryAllowed hit F path
      · have hboth : TrajectoryAllowed hit F path ∧ (hit n k = true → n ∈ F) := ⟨hp, h⟩
        simp only [ite_eq_left hp, ite_eq_left hboth, trajectoryVector, Fin.snoc_last,
          Fin.init_snoc, mul_factorDensity_conjTranspose]
      · simp [hp]
    · simp [h]

/-- The no-logged-hit trace pairing is the sum of squared amplitudes for all
admitted Kraus trajectories and all pairs of Gram factors. -/
theorem reportSurvival_eq_sum {n : ℕ} (F : Finset ℕ) (u : α → ι 0 → ℂ)
    (v : β → ι n → ℂ) :
    reportSurvival K hit F u v =
      ∑ path : DetectorTrajectory κ n, if TrajectoryAllowed hit F path then
        ∑ a, ∑ b, Complex.normSq (trajectoryAmplitude K path (u a) (v b)) else 0 := by
  classical
  rw [reportSurvival, reportDensity_eq_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun path _ => ?_
  by_cases h : TrajectoryAllowed hit F path
  · simpa [h, trajectoryAmplitude] using
      trace_factorDensity_mul_factorDensity (fun a => trajectoryVector K path (u a)) v
  · simp [h]

omit [∀ t, Fintype (κ t)] in
private theorem allowed_insert_iff {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (path : DetectorTrajectory κ n) :
    TrajectoryAllowed hit (insert (i : ℕ) F) path ↔
      TrajectoryAllowed hit F path ∨ TrajectoryPivotal hit F i path := by
  constructor
  · intro h
    by_cases hi : hit i (path i) = true
    · refine Or.inr ⟨hi, fun t ht hti => ?_⟩
      exact (Finset.mem_insert.mp (h t ht)).resolve_left (fun h' => hti (Fin.ext h'))
    · refine Or.inl (fun t ht => ?_)
      exact (Finset.mem_insert.mp (h t ht)).resolve_left (fun h' => hi (Fin.ext h' ▸ ht))
  · rintro (h | ⟨_, h⟩) t ht
    · exact Finset.mem_insert_of_mem (h t ht)
    · by_cases hti : t = i
      · simp [hti]
      · exact Finset.mem_insert_of_mem (h t ht hti)

/-- The detection loss is the sum of squared amplitudes over trajectories hitting
the designated report and with all other hits suppressed. -/
theorem reportSensitivity_eq_sum {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (u : α → ι 0 → ℂ) (v : β → ι n → ℂ) (hi : (i : ℕ) ∉ F) :
    reportSensitivity K hit F i u v =
      ∑ path : DetectorTrajectory κ n, if TrajectoryPivotal hit F i path then
        ∑ a, ∑ b, Complex.normSq (trajectoryAmplitude K path (u a) (v b)) else 0 := by
  classical
  rw [reportSensitivity_eq_survival_sub, reportSurvival_eq_sum, reportSurvival_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun path _ => ?_
  simp only [allowed_insert_iff]
  by_cases h : TrajectoryPivotal hit F i path
  · have h' : ¬TrajectoryAllowed hit F path := fun h' => hi (h' i h.1)
    simp [h, h']
  · by_cases h' : TrajectoryAllowed hit F path <;> simp [h, h']

/-- Suppressing a report strictly reduces joint detection probability exactly
when an admitted trajectory hits that report and has a nonzero terminal amplitude
for some pair of Gram factors. -/
theorem reportSensitivity_pos_iff {n : ℕ} (F : Finset ℕ) (i : Fin n)
    (u : α → ι 0 → ℂ) (v : β → ι n → ℂ) (hi : (i : ℕ) ∉ F) :
    0 < reportSensitivity K hit F i u v ↔
      ∃ path : DetectorTrajectory κ n, TrajectoryPivotal hit F i path ∧
        ∃ a b, trajectoryAmplitude K path (u a) (v b) ≠ 0 := by
  classical
  rw [reportSensitivity_eq_sum K hit F i u v hi]
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    refine exists_congr fun path => ?_
    by_cases h : TrajectoryPivotal hit F i path
    · simp only [h, ite_true, true_and]
      rw [Finset.sum_pos_iff_of_nonneg]
      · simp only [Finset.mem_univ, true_and]
        refine exists_congr fun a => ?_
        rw [Finset.sum_pos_iff_of_nonneg]
        · simp only [Finset.mem_univ, true_and, Complex.normSq_pos]
        · exact fun _ _ => Complex.normSq_nonneg _
      · exact fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · simp [h]
  · intro path _
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · exact le_rfl

end QuantumTransport
