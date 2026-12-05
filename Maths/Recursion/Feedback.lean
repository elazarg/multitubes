/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Fixed points determined on a feedback vertex set

Prescribe coordinates on a feedback vertex set. Outside it, evaluate the local equations in
order of increasing rank. A fixed point extends the prescribed values exactly when the
equations at the feedback vertices hold after evaluation.

## Main definitions

* `Maths.feedbackExtension` evaluates a family of coordinate maps away from a feedback vertex set.

## Main results

* `Maths.exists_fixedPoint_iff_feedbackExtension` reduces the fixed point equations to the
  prescribed coordinates.
* `Maths.eq_feedbackExtension` gives uniqueness of the extension away from those coordinates.
-/

@[expose] public section

namespace Maths

variable {V : Type*} {F : V → Type*}
variable (step : (∀ v, F v) → ∀ v, F v) (cut : Set V) [DecidablePred (· ∈ cut)]
variable (rank : V → ℕ) (p : ∀ v, F v)

/-- Keep the prescribed values on the feedback vertex set and compute the other coordinates
from lower ranks. The auxiliary values of `p` off the feedback set may be chosen arbitrarily
when each update depends only on the feedback set and on lower ranks. -/
def feedbackExtension (v : V) : F v :=
  if v ∈ cut then p v else
    step (fun u => if rank u < rank v then feedbackExtension u else p u) v
termination_by rank v

variable {step cut rank p}

/-- Every assignment satisfying the local equations outside the feedback vertex set and the
prescribed values inside it agrees with the recursively evaluated extension. -/
theorem eq_feedbackExtension
    (hdep : ∀ v ∉ cut, ∀ x y, (∀ u, u ∈ cut ∨ rank u < rank v → x u = y u) →
      step x v = step y v)
    {x : ∀ v, F v} (hon : ∀ v ∈ cut, x v = p v)
    (hoff : ∀ v ∉ cut, x v = step x v) : x = feedbackExtension step cut rank p := by
  funext v
  induction hn : rank v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rw [feedbackExtension]
    split_ifs with hv
    · exact hon v hv
    rw [hoff v hv]
    apply hdep v hv
    intro u hu
    split_ifs with hlt
    · exact ih _ (hlt.trans_le hn.le) u rfl
    · exact hon u (hu.resolve_right hlt)

/-- A fixed point with the prescribed feedback values exists exactly when the evaluated
extension satisfies the remaining equations at the feedback vertices. -/
theorem exists_fixedPoint_iff_feedbackExtension
    (hdep : ∀ v ∉ cut, ∀ x y, (∀ u, u ∈ cut ∨ rank u < rank v → x u = y u) →
      step x v = step y v) :
    (∃ x, step x = x ∧ ∀ v ∈ cut, x v = p v) ↔
      ∀ v ∈ cut, step (feedbackExtension step cut rank p) v = p v := by
  let z := feedbackExtension step cut rank p
  have hz (v) (hv : v ∈ cut) : z v = p v := by
    change feedbackExtension step cut rank p v = p v
    rw [feedbackExtension, ite_eq_left hv]
  constructor
  · rintro ⟨x, hx, hp⟩
    have heq := eq_feedbackExtension hdep hp fun v _ => congrFun hx.symm v
    exact fun v hv => heq ▸ (congrFun hx v).trans (hp v hv)
  intro h
  refine ⟨z, funext fun v => ?_, hz⟩
  by_cases hv : v ∈ cut
  · exact (h v hv).trans (hz v hv).symm
  change step z v = feedbackExtension step cut rank p v
  rw [feedbackExtension, ite_eq_right hv]
  apply hdep v hv
  intro u hu
  split_ifs with hlt
  · rfl
  · exact hz u (hu.resolve_right hlt)

end Maths
