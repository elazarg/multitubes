/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Additive.MixedQuantitative
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimax interval tuning

Each interval request specifies a difference of pitches in cents. Giving the forward
orientation its target weight and the reverse orientation the opposite weight turns tuning
within a tolerance into a cycle-mean condition. A tuning attaining a feasible tolerance
and a nonempty closed walk attaining that mean certify optimality together.

## Main definitions

* `MusicalTuning.cents` converts a positive frequency ratio to cents.
* `MusicalTuning.MeetsTolerance` bounds the absolute error of every interval request.
* `MusicalTuning.feasibleLevels` collects the attainable nonnegative tolerances.

## Main results

* `MusicalTuning.exists_frequency_iff` relates interval errors of positive frequencies, with
  octave displacements, to additive errors of pitches in cents.
* `MusicalTuning.mem_feasibleLevels_iff_simpleCycle` characterizes feasible tolerance by
  the means of simple signed cycles.
* `MusicalTuning.isLeast_of_tight_cycle` verifies a tuning and a closed-walk certificate.
-/

@[expose] public section

noncomputable section

namespace MusicalTuning

open Maths

variable {V E : Type*}

/-- The size of a positive frequency ratio in cents, with 1200 cents per octave. -/
def cents (ratio : ℝ) : ℝ := 1200 * Real.logb 2 ratio

/-- Every requested interval differs from its target by at most the given tolerance. -/
def MeetsTolerance (G : EdgeGraph V E) (target : E → ℝ) (pitch : V → ℝ) (level : ℝ) : Prop :=
  ∀ e, |pitch (G.target e) - pitch (G.source e) - target e| ≤ level

/-- The nonnegative tolerances achievable by a single pitch for each note. -/
def feasibleLevels (G : EdgeGraph V E) (target : E → ℝ) : Set ℝ :=
  {level | 0 ≤ level ∧ ∃ pitch, MeetsTolerance G target pitch level}

/-- Heard interval error in cents is the pitch difference minus the octave-adjusted target. -/
theorem cents_error_eq {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (o : ℤ) :
    cents ((2 : ℝ) ^ o * v / u / r) = cents v - cents u - cents (r / (2 : ℝ) ^ o) := by
  have ht : (0 : ℝ) < 2 ^ o := zpow_pos (by norm_num) _
  simp only [cents, Real.logb_div (div_ne_zero (mul_ne_zero ht.ne' hv.ne') hu.ne') hr.ne',
    Real.logb_div (mul_ne_zero ht.ne' hv.ne') hu.ne', Real.logb_mul ht.ne' hv.ne',
    Real.logb_div hr.ne' ht.ne']
  ring

/-- Positive frequencies can meet the heard ratio tolerances exactly when real cent pitches
can meet the corresponding additive tolerances. -/
theorem exists_frequency_iff (G : EdgeGraph V E) (ratio : E → ℝ) (octave : E → ℤ)
    (hpos : ∀ e, 0 < ratio e) (level : ℝ) :
    (∃ f : V → ℝ, (∀ v, 0 < f v) ∧ ∀ e,
      |cents ((2 : ℝ) ^ octave e * f (G.target e) / f (G.source e) / ratio e)| ≤ level) ↔
      ∃ pitch, MeetsTolerance G (fun e => cents (ratio e / (2 : ℝ) ^ octave e)) pitch level := by
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fun v => cents (f v), fun e => ?_⟩
    exact (cents_error_eq (hf _) (hf _) (hpos e) _).symm ▸ he e
  · rintro ⟨pitch, hp⟩
    let f := fun v => (2 : ℝ) ^ (pitch v / 1200)
    have hf : ∀ v, 0 < f v := fun _ => Real.rpow_pos_of_pos (by norm_num) _
    have hc (v : V) : cents (f v) = pitch v := by
      change 1200 * Real.logb 2 ((2 : ℝ) ^ (pitch v / 1200)) = pitch v
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    refine ⟨f, hf, fun e => ?_⟩
    rw [cents_error_eq (hf _) (hf _) (hpos e), hc, hc]
    exact hp e

/-- Both orientations of an interval carry constraints. -/
abbrev signedGraph (G : EdgeGraph V E) :=
  Transport.laxificationGraph G (fun _ : E => EdgeMode.exact)

/-- The forward orientation carries the requested cent value and the reverse its negative. -/
abbrev signedTarget (target : E → ℝ) :=
  AdditiveTransport.laxificationWeight (fun _ : E => EdgeMode.exact) target

private theorem exists_meetsTolerance_iff_mixed (G : EdgeGraph V E) (target : E → ℝ)
    (level : ℝ) :
    (∃ pitch, MeetsTolerance G target pitch level) ↔
      AdditiveTransport.MixedResidualAtMost G (fun _ => .exact) target level := by
  apply exists_congr
  intro pitch
  apply forall_congr'
  intro e
  change |pitch (G.target e) - pitch (G.source e) - target e| ≤ level ↔
    |pitch (G.source e) + target e - pitch (G.target e)| ≤ level
  rw [sub_sub, abs_sub_comm]

/-- With finitely many interval requests, a nonnegative tolerance is attainable exactly
when every simple signed cycle has mean weight at most that tolerance. -/
theorem mem_feasibleLevels_iff_simpleCycle [Finite E] (G : EdgeGraph V E) (target : E → ℝ)
    (level : ℝ) :
    level ∈ feasibleLevels G target ↔
      0 ≤ level ∧ ∀ (v : V) (cycle : (signedGraph G).Walk v v), cycle.IsSimpleCycle →
        walkSum (signedTarget target) cycle ≤ cycle.length * level := by
  change (0 ≤ level ∧ _) ↔ _
  rw [exists_meetsTolerance_iff_mixed,
    AdditiveTransport.mixedResidualAtMost_iff_laxification_simpleCycle_le]

/-- A feasible tuning and a nonempty signed closed walk whose weight equals its length times
the tolerance certify the least possible nonnegative tolerance. -/
theorem isLeast_of_tight_cycle {G : EdgeGraph V E} {target : E → ℝ} {pitch : V → ℝ}
    {level : ℝ} (hlevel : 0 ≤ level) (hfit : MeetsTolerance G target pitch level)
    {v : V} (cycle : (signedGraph G).Walk v v) (hlength : 0 < cycle.length)
    (htight : walkSum (signedTarget target) cycle = cycle.length * level) :
    IsLeast (feasibleLevels G target) level := by
  refine ⟨⟨hlevel, pitch, hfit⟩, ?_⟩
  rintro d ⟨_, tuned⟩
  have hm := (exists_meetsTolerance_iff_mixed G target d).mp tuned
  obtain ⟨x, hx⟩ :=
    (AdditiveTransport.mixedResidualAtMost_iff_worstDirectedResidualAtMost ..).mp hm
  have hpot : AdditiveTransport.IsPotential (signedGraph G)
      (fun e => signedTarget target e - d) x := by
    intro e
    have he := hx e
    change x ((signedGraph G).source e) + signedTarget target e - x ((signedGraph G).target e) ≤ d
      at he
    change x ((signedGraph G).source e) + (signedTarget target e - d) ≤ x ((signedGraph G).target e)
    linarith
  have hc := hpot.closedWalk_nonpos cycle
  rw [walkSum_sub_const, nsmul_eq_mul, htight] at hc
  exact le_of_mul_le_mul_left (sub_nonpos.mp hc) (by exact_mod_cast hlength)

/-- Exact interval agreement certifies zero optimal tolerance, including for an empty graph. -/
theorem isLeast_zero_of_exact {G : EdgeGraph V E} {target : E → ℝ} {pitch : V → ℝ}
    (hfit : MeetsTolerance G target pitch 0) : IsLeast (feasibleLevels G target) 0 :=
  ⟨⟨le_rfl, pitch, hfit⟩, fun _ h => h.1⟩

end MusicalTuning
