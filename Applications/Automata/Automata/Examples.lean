/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.Recovery

/-!
# Sharp bounds and reset examples

A three-state automaton shows that every return word can fix the seed even on a strongly
connected quotient with incompatible representatives. Unary counters attain the finite
word-pair bound for every positive quotient size.

## Main results

* `Automata.Examples.reset_fixed_without_section` separates return words from word pairs.
* `Automata.Examples.resetOn_isLeast_recoveryBits` realizes any bit budget with one root lift.
* `Automata.Examples.counter_sharp` gives the exact obstruction lengths for finite counters.
-/

@[expose] public section

namespace Automata.Examples

/-- A two-state observation which toggles on every letter. -/
def toggleOn (α : Type*) : DFA α Bool := ⟨fun q _ ↦ !q, false, Set.univ⟩

/-- Alternate between the root and a state remembering the most recent letter. -/
def resetOn (α : Type*) : DFA α (Option α) :=
  ⟨fun q a ↦ match q with
    | none => some a
    | some _ => none, none, Set.univ⟩

/-- Forgetting the remembered letter preserves transitions on every input alphabet. -/
theorem resetOn_projection (α : Type*) : RespectsStep (resetOn α) (toggleOn α) Option.isSome := by
  intro q a
  cases q <;> rfl

/-- Both Boolean letters toggle the quotient state. -/
def toggle : DFA Bool Bool := toggleOn Bool

/-- From the root each Boolean letter selects its own state. The next letter resets. -/
def reset : DFA Bool (Option Bool) := resetOn Bool

/-- Forgetting which Boolean letter selected a nonroot state commutes with the transitions. -/
theorem reset_projection : RespectsStep reset toggle Option.isSome := resetOn_projection Bool

/-- Every return fixes the seed, although the one-letter words disagree above their target. -/
theorem reset_fixed_without_section :
    FixesReturns toggle reset none ∧ ¬ ∃ s, IsSectionAt reset toggle Option.isSome none s := by
  constructor
  · intro w hw
    have he := (reset_projection.evalFrom none w).trans hw
    cases hq : reset.evalFrom none w with
    | none => rfl
    | some b => rw [hq] at he; contradiction
  · rintro ⟨s, hs⟩
    have he := (hs.eval [false]).symm.trans (hs.eval [true])
    exact Bool.noConfusion (Option.some.inj he)

/-- The return orbit consists of the root alone, for any alphabet size. -/
theorem resetOn_returnOrbit (α : Type*) :
    returnOrbit (toggleOn α) (resetOn α) none = {none} := by
  ext b
  constructor
  · rintro ⟨w, hw, rfl⟩
    have he := ((resetOn_projection α).evalFrom none w).trans hw
    cases hv : (resetOn α).evalFrom none w with
    | none => rfl
    | some a => rw [hv] at he; contradiction
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

/-- Over the other observable state every input letter is remembered and reachable. -/
theorem resetOn_otherFiber (α : Type*) :
    reachableFiber (toggleOn α) (resetOn α) none true = Set.range some := by
  ext b
  constructor
  · rintro ⟨w, hw, rfl⟩
    have he := ((resetOn_projection α).evalFrom none w).trans hw
    cases hv : (resetOn α).evalFrom none w with
    | none => rw [hv] at he; contradiction
    | some a => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨[a], rfl, rfl⟩

/-- With a letter for each string of `m` bits, recovery needs exactly `m` bits even though the
root orbit is a singleton. -/
theorem resetOn_isLeast_recoveryBits (m : ℕ) :
    IsLeast {k : ℕ | CanRecoverWith (toggleOn (Fin m → Bool)) (resetOn (Fin m → Bool)) none
      (Fin k → Bool)} m := by
  let α := Fin m → Bool
  have fits (k : ℕ) : CanRecoverWith (toggleOn α) (resetOn α) none (Fin k → Bool) ↔ m ≤ k := by
    rw [canRecoverWith_bits_iff, Bool.forall_bool]
    change (Nat.card (returnOrbit (toggleOn α) (resetOn α) none) ≤ 2 ^ k ∧ _) ↔ _
    rw [resetOn_returnOrbit, resetOn_otherFiber,
      Nat.card_range_of_injective (Option.some_injective α)]
    simp [α, Nat.pow_le_pow_iff_right, Nat.one_le_two_pow]
  exact ⟨(fits _).2 le_rfl, fun k hk ↦ (fits k).1 hk⟩

/-- The unary automaton counting letters up to a cap. It has `k + 1` states. -/
def counter (k : ℕ) : DFA Unit (Fin (k + 1)) where
  step q _ := ⟨min k (q.val + 1), by omega⟩
  start := 0
  accept := Set.univ

/-- Evaluation of a capped counter is saturated addition of word length. -/
theorem counter_evalFrom (k : ℕ) (q : Fin (k + 1)) (w : List Unit) :
    ((counter k).evalFrom q w).val = min k (q.val + w.length) := by
  induction w generalizing q with
  | nil => simp [Nat.min_eq_right (Nat.le_of_lt_succ q.isLt)]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, List.length_cons]
    change min k (min k (q.val + 1) + w.length) = _
    omega

/-- The counter started at zero computes the capped word length. -/
theorem counter_eval (k : ℕ) (w : List Unit) : ((counter k).eval w).val = min k w.length := by
  simpa [DFA.eval, counter] using counter_evalFrom k (counter k).start w

/-- Clipping the larger counter at the smaller cap defines a transition map. -/
def clip (k : ℕ) (s : Fin (k + 2)) : Fin (k + 1) := ⟨min k s.val, by omega⟩

/-- Consecutive finite counters give a state projection. -/
theorem counter_projection (k : ℕ) : RespectsStep (counter (k + 1)) (counter k) (clip k) := by
  intro s a
  apply Fin.ext
  change min k (min (k + 1) (s.val + 1)) = min k (min k s.val + 1)
  omega

/-- Every counter state is accessed by its own value in letters. -/
theorem counter_reaches (k : ℕ) : ReachesAll (counter k) (counter k).start := by
  intro q
  refine ⟨List.replicate q.val (), Fin.ext ?_⟩
  change ((counter k).eval _).val = _
  simp [counter_eval, Nat.min_eq_right (Nat.le_of_lt_succ q.isLt)]

/-- For the projection from cap `k + 1` to cap `k`, a pair of coinciding lower runs separates
upstairs iff one length is exactly `k` and the other is greater. -/
theorem counter_sharp (k : ℕ) (u v : List Unit) :
    ((counter k).eval u = (counter k).eval v ∧
      (counter (k + 1)).eval u ≠ (counter (k + 1)).eval v) ↔
      (u.length = k ∧ k < v.length) ∨ (v.length = k ∧ k < u.length) := by
  rw [Fin.ext_iff, ne_eq, Fin.ext_iff]
  rw [counter_eval k u, counter_eval k v, counter_eval (k + 1) u, counter_eval (k + 1) v]
  omega

/-- The one-state quotient of the two-state counter splits through its terminal state, while
the initial representative cannot give a section. -/
theorem terminal_splits_initial_fails :
    (∃ s, IsSectionAt (counter 1) (counter 0) (clip 0) 1 s) ∧
    ¬ ∃ s, IsSectionAt (counter 1) (counter 0) (clip 0) 0 s := by
  constructor
  · refine ⟨fun _ ↦ 1, ⟨fun q ↦ Fin.ext ?_, fun _ _ ↦ rfl, rfl⟩⟩
    have := q.isLt
    change 0 = q.val
    omega
  · rintro ⟨s, hs⟩
    have he := (hs.eval []).symm.trans (hs.eval [()])
    exact absurd he (by decide)

end Automata.Examples
