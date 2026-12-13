/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# One-chain interval counts for comparable Boolean ports

A wire from the first port to the second excludes display `10`. A hidden chain then
gives intervals of levels at displays `00`, `01`, and `11`. The latter two intervals split
into deficient and supplied states at their respective supply thresholds.

## Main definitions

* `Maths.ComparableCounts.IntervalCounts` records the intervals and both deficit splits.

## Main results

* `Maths.ComparableCounts.interval_counts` gives explicit thresholds for the intervals.
* `Maths.ComparableCounts.exists_interval_counts_iff` characterizes the possible counts.
-/

@[expose] public section

namespace Maths.ComparableCounts

/-- The hidden chain has size `m`. The two lower bounds `lq` and `lp` on the chain
come from activating the second and first ports respectively. The chain supplies those ports at
levels `sq` and `sp` respectively. The pinned counts at `00`, `01`, and `11` are `a`, `b`,
and `d`. Of the latter two, `x` states supply the second port at `01` and `z` states supply
both ports at `11`. -/
def IntervalCounts (m lq lp sq sp a x b z d : ℕ) : Prop :=
  lq ≤ sq ∧ sq ≤ sp ∧ lq ≤ lp ∧ lp ≤ sp ∧ sp ≤ m ∧ lp < m ∧
    (Finset.Ico 0 sq).card = a ∧
    (Finset.Ico lq sp).card = b ∧
    (Finset.Ico lq sq).card = b - x ∧
    (Finset.Ico sq sp).card = x ∧
    (Finset.Ico lp m).card = d ∧
    (Finset.Ico lp sp).card = d - z ∧
    (Finset.Ico sp m).card = z

/-- The desired counts determine valid chain bounds and supply thresholds. -/
theorem interval_counts {a x b z d : ℕ} (hd : 0 < d) (hxb : x ≤ b) (hba : b - x ≤ a)
    (hzd : z ≤ d) (hdb : d - z ≤ b) :
    IntervalCounts (a + x + z) (a + x - b) (a + x + z - d) a (a + x) a x b z d := by
  unfold IntervalCounts
  simp only [Nat.card_Ico]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- The ordered chain thresholds exist exactly when the supplied counts fit inside their
pinned counts, each deficient count fits inside the previous pinned count, and the final
pinned count is positive. -/
theorem exists_interval_counts_iff {a x b z d : ℕ} :
    (∃ m lq lp sq sp, IntervalCounts m lq lp sq sp a x b z d) ↔
      0 < d ∧ x ≤ b ∧ b - x ≤ a ∧ z ≤ d ∧ d - z ≤ b := by
  constructor
  · rintro ⟨m, lq, lp, sq, sp, h⟩
    unfold IntervalCounts at h
    simp only [Nat.card_Ico] at h
    obtain ⟨hlq, hsq, hlp, hsp, hm, hlt, ha, hb, _, hx, hd, _, hz⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hd, hxb, hba, hzd, hdb⟩
    exact ⟨_, _, _, _, _, interval_counts hd hxb hba hzd hdb⟩

end Maths.ComparableCounts
