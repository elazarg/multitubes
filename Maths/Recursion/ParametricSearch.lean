/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Order.Interval.Set.Basic

/-!
# Parametric search for a threshold

A decision procedure accepts the parameters at or above an unknown threshold. Each
comparison has a finite list of critical values, depending on the current symbolic state.
Away from those values the next state is constant on each open interval. Numeric queries
at the critical values let the symbolic procedure choose one branch. It follows that
branch on the open interval, keeping its upper endpoint as a possible answer even when
the comparison at the endpoint itself has a different outcome.

## Main definitions

* `Maths.ParametricSearch.resolve` tests critical values strictly inside the current interval.
* `Maths.ParametricSearch.simulate` runs the symbolic comparisons and counts numeric queries.

## Main results

* `Maths.ParametricSearch.resolve_spec` keeps the threshold and removes every interior cut.
* `Maths.ParametricSearch.simulate_spec` recovers the exact threshold with at most
  the comparison count times the maximum number of critical values per comparison.
-/

@[expose] public section

namespace Maths.ParametricSearch

variable {α σ : Type*} [LinearOrder α]

/-- An open interval of unresolved comparisons, together with a numeric query count.
The threshold itself may equal the upper endpoint. -/
structure Window (α : Type*) where
  /-- A rejected parameter. -/
  lo : α
  /-- An accepted parameter. -/
  hi : α
  /-- Number of calls to the decision procedure. -/
  calls : ℕ

/-- Test one critical value if it is still strictly between the endpoints. -/
def test (ask : α → Bool) (w : Window α) (c : α) : Window α :=
  if w.lo < c ∧ c < w.hi then
    if ask c then ⟨w.lo, c, w.calls + 1⟩ else ⟨c, w.hi, w.calls + 1⟩
  else w

/-- Resolve a list of critical values, in any order and allowing repetitions. -/
def resolve (ask : α → Bool) (w : Window α) (cuts : List α) : Window α :=
  cuts.foldl (test ask) w

variable {ask : α → Bool} {t : α}

private theorem test_spec (ha : ∀ x, ask x = true ↔ t ≤ x)
    (w : Window α) (hw : w.lo < t ∧ t ≤ w.hi) (c : α) :
    let r := test ask w c
    (r.lo < t ∧ t ≤ r.hi) ∧ w.lo ≤ r.lo ∧ r.hi ≤ w.hi ∧
      ¬ (r.lo < c ∧ c < r.hi) ∧ r.calls ≤ w.calls + 1 := by
  unfold test
  split
  · next hc =>
      split
      · next hy => exact ⟨⟨hw.1, (ha c).mp hy⟩, le_rfl, hc.2.le, fun h => lt_irrefl _ h.2, le_rfl⟩
      · next hn =>
          exact ⟨⟨lt_of_not_ge (mt (ha c).mpr hn), hw.2⟩, hc.1.le, le_rfl,
            fun h => lt_irrefl _ h.1, le_rfl⟩
  · next hc => exact ⟨hw, le_rfl, le_rfl, hc, Nat.le_succ _⟩

/-- Resolution preserves the half-open bracket, shrinks the interval, excludes all
the critical values from its interior and calls the oracle at most once per entry. -/
theorem resolve_spec (ha : ∀ x, ask x = true ↔ t ≤ x)
    (w : Window α) (hw : w.lo < t ∧ t ≤ w.hi) (cuts : List α) :
    let r := resolve ask w cuts
    (r.lo < t ∧ t ≤ r.hi) ∧ w.lo ≤ r.lo ∧ r.hi ≤ w.hi ∧
      (∀ c ∈ cuts, ¬ (r.lo < c ∧ c < r.hi)) ∧ r.calls ≤ w.calls + cuts.length := by
  induction cuts generalizing w with
  | nil => exact ⟨hw, le_rfl, le_rfl, by simp, le_rfl⟩
  | cons c cs ih =>
    obtain ⟨hw', hl, hh, hc, hn⟩ := test_spec ha w hw c
    obtain ⟨hr, hl', hh', hs, hn'⟩ := ih _ hw'
    refine ⟨hr, hl.trans hl', hh'.trans hh, ?_, ?_⟩
    · intro x hx h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hc ⟨hl'.trans_lt h.1, h.2.trans_le hh'⟩
      · exact hs x hmem h
    · change (resolve ask (test ask w c) cs).calls ≤ w.calls + (c :: cs).length
      rw [List.length_cons]
      omega

/-- A comparison program. The state records the current symbolic expressions and
control position. After termination the state can remain unchanged. -/
structure Program (α σ : Type*) [LinearOrder α] where
  /-- The next state when the actual parameter is known. -/
  step : σ → α → σ
  /-- The critical values for this state. -/
  cuts : σ → List α
  /-- The branch selected on a cut-free open interval. -/
  select : σ → α → α → σ
  /-- Branch selection agrees with every numeric execution inside the interval. -/
  correct : ∀ s l h, (∀ c ∈ cuts s, ¬ (l < c ∧ c < h)) →
    ∀ x, l < x → x < h → step s x = select s l h
  /-- Acceptance at the end of the computation. -/
  accept : σ → Bool

/-- The numeric decision at a given parameter after a prescribed number of comparisons. -/
def decideAt (p : Program α σ) : ℕ → σ → α → Bool
  | 0, s, _ => p.accept s
  | n + 1, s, x => decideAt p n (p.step s x) x

/-- Simulate the program on successive open intervals using a threshold oracle. -/
def simulate (p : Program α σ) (ask : α → Bool) : ℕ → σ → Window α → Window α
  | 0, _, w => w
  | n + 1, s, w =>
    let r := resolve ask w (p.cuts s)
    simulate p ask n (p.select s r.lo r.hi) r

/-- If the decision on the starting interval tests a threshold, symbolic execution
recovers it exactly, including when it is the initial upper endpoint. The bound counts
actual numeric queries, skipping critical values outside the current open interval. -/
theorem simulate_spec [DenselyOrdered α] (p : Program α σ) {d : ℕ}
    (hd : ∀ s, (p.cuts s).length ≤ d) (ha : ∀ x, ask x = true ↔ t ≤ x)
    (n : ℕ) (s : σ) (w : Window α) (hw : w.lo < t ∧ t ≤ w.hi)
    (h : ∀ x, w.lo < x → x < w.hi → (decideAt p n s x = true ↔ t ≤ x)) :
    (simulate p ask n s w).hi = t ∧
      (simulate p ask n s w).calls ≤ w.calls + n * d := by
  induction n generalizing s w with
  | zero =>
    simp only [simulate, Nat.zero_mul, Nat.add_zero, le_refl, and_true]
    apply le_antisymm _ hw.2
    by_contra! hlt
    obtain ⟨x, hx, hxt⟩ := exists_between hw.1
    have yes := (h t hw.1 hlt).mpr le_rfl
    exact hxt.not_ge ((h x hx (hxt.trans hlt)).mp yes)
  | succ n ih =>
    let r := resolve ask w (p.cuts s)
    obtain ⟨hr, hl, hh, hc, hn⟩ := resolve_spec ha w hw (p.cuts s)
    have h' : ∀ x, r.lo < x → x < r.hi →
        (decideAt p n (p.select s r.lo r.hi) x = true ↔ t ≤ x) := by
      intro x hx hy
      rw [← p.correct s r.lo r.hi hc x hx hy]
      exact h x (hl.trans_lt hx) (hy.trans_le hh)
    obtain ⟨he, hb⟩ := ih _ r hr h'
    refine ⟨he, hb.trans ?_⟩
    have hcount : r.calls ≤ w.calls + d := hn.trans (Nat.add_le_add_left (hd s) _)
    rw [Nat.succ_mul]
    omega

end Maths.ParametricSearch
