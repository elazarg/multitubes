/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.Orbits
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Fixed-length recovery of a hidden state

A decoder receives the observable state and an auxiliary message. Exact recovery requires
distinct messages for the reachable hidden states over each observable state. An injective
return from each reachable fiber makes the root orbit a largest fiber. Its cardinality
therefore determines the minimum number of bits needed for recovery.

## Main definitions

* `Automata.CanRecoverWith` specifies an encoder and a decoder exact on reachable states.

## Main results

* `Automata.canRecoverWith_iff_fiber_embeddings` characterizes admissible message alphabets.
* `Automata.canRecoverWith_bits_iff` characterizes feasible bit budgets for finite fibers.
* `Automata.isLeast_recoveryBits_of_returns` computes the optimum from the return orbit alone.
* `Automata.canRecoverWith_zeroBits_iff_section` identifies zero-bit recovery with splitting.
-/

@[expose] public section

namespace Automata

variable {α Q S C : Type*} {A : DFA α Q} {B : DFA α S} {π : S → Q} {p : S}

/-- A message depending on the observed and hidden states permits recovery of the hidden
state from the observation and the message, for every reachable pair. -/
def CanRecoverWith (A : DFA α Q) (B : DFA α S) (p : S) (C : Type*) : Prop :=
  ∃ encode : ∀ q, reachableFiber A B p q → C, ∃ decode : Q → C → S,
    ∀ q x, decode q (encode q x) = x.val

/-- A message alphabet suffices exactly when each reachable fiber embeds into it. -/
theorem canRecoverWith_iff_fiber_embeddings :
    CanRecoverWith A B p C ↔ ∀ q, Nonempty (reachableFiber A B p q ↪ C) := by
  constructor
  · rintro ⟨encode, decode, he⟩ q
    refine ⟨⟨encode q, fun x y hxy ↦ Subtype.ext ?_⟩⟩
    rw [← he q x, ← he q y, hxy]
  · intro h
    let e := fun q ↦ (h q).some
    exact ⟨fun q ↦ e q, fun q ↦ Function.extend (e q) Subtype.val (fun _ ↦ p),
      fun q ↦ (e q).injective.extend_apply _ _⟩

/-- A finite set embeds in the strings of exactly `k` bits iff it has at most `2 ^ k` members. -/
private theorem embedding_bits_iff (X : Type*) [Finite X] (k : ℕ) :
    Nonempty (X ↪ (Fin k → Bool)) ↔ Nat.card X ≤ 2 ^ k := by
  classical
  let := Fintype.ofFinite X
  simp [Function.Embedding.nonempty_iff_card_le, Nat.card_eq_fintype_card]

/-- For finite reachable fibers, a fixed bit budget suffices iff every fiber fits. -/
theorem canRecoverWith_bits_iff [∀ q, Finite (reachableFiber A B p q)] (k : ℕ) :
    CanRecoverWith A B p (Fin k → Bool) ↔ ∀ q, Nat.card (reachableFiber A B p q) ≤ 2 ^ k := by
  simp only [canRecoverWith_iff_fiber_embeddings, embedding_bits_iff]

/-- A fiber into which every reachable fiber embeds determines all feasible message alphabets. -/
theorem canRecoverWith_iff_of_largestFiber (r : Q)
    (hr : ∀ q, Nonempty (reachableFiber A B p q ↪ reachableFiber A B p r)) :
    CanRecoverWith A B p C ↔ Nonempty (reachableFiber A B p r ↪ C) := by
  rw [canRecoverWith_iff_fiber_embeddings]
  exact ⟨fun h ↦ h r, fun ⟨e⟩ q ↦ ⟨(hr q).some.trans e⟩⟩

/-- A return injective on each nonempty reachable fiber makes recovery equivalent to
encoding just the return orbit. -/
theorem canRecoverWith_iff_returnOrbit
    (hback : ∀ q, Nonempty (reachableFiber A B p q) → ∃ w, A.evalFrom q w = A.start ∧
      Set.InjOn (B.evalFrom · w) (reachableFiber A B p q)) :
    CanRecoverWith A B p C ↔ Nonempty (returnOrbit A B p ↪ C) := by
  apply canRecoverWith_iff_of_largestFiber A.start
  intro q
  by_cases hq : Nonempty (reachableFiber A B p q)
  · obtain ⟨w, hw, hi⟩ := hback q hq
    exact ⟨reachableFiberEmbedding w hw hi⟩
  · have := not_nonempty_iff.mp hq
    exact ⟨Function.Embedding.ofIsEmpty⟩

/-- If each nonempty fiber has an injective return and the root orbit is finite, the least
sufficient bit budget is the ceiling binary logarithm of the root orbit size. -/
theorem isLeast_recoveryBits_of_returns [Finite (returnOrbit A B p)]
    (hback : ∀ q, Nonempty (reachableFiber A B p q) → ∃ w, A.evalFrom q w = A.start ∧
      Set.InjOn (B.evalFrom · w) (reachableFiber A B p q)) :
    IsLeast {k : ℕ | CanRecoverWith A B p (Fin k → Bool)}
      (Nat.clog 2 (Nat.card (returnOrbit A B p))) := by
  have fits (k : ℕ) : CanRecoverWith A B p (Fin k → Bool) ↔
      Nat.clog 2 (Nat.card (returnOrbit A B p)) ≤ k := by
    rw [canRecoverWith_iff_returnOrbit hback, embedding_bits_iff,
      Nat.clog_le_iff_le_pow (by decide)]
  exact ⟨(fits _).2 le_rfl, fun k hk ↦ (fits k).1 hk⟩

/-- Zero auxiliary bits suffice exactly when the given representative extends uniquely to a
section of an accessible quotient. -/
theorem canRecoverWith_zeroBits_iff_section (h : RespectsStep B A π) (hp : π p = A.start)
    (hr : ReachesAll A A.start) :
    CanRecoverWith A B p (Fin 0 → Bool) ↔ ∃! s, IsSectionAt B A π p s := by
  rw [canRecoverWith_iff_fiber_embeddings, existsUnique_section_iff_wordPairs h hp hr]
  constructor
  · intro enc u v huv
    let x : reachableFiber A B p (A.eval u) := ⟨_, u, rfl, rfl⟩
    let y : reachableFiber A B p (A.eval u) := ⟨_, v, huv.symm, rfl⟩
    let e := (enc (A.eval u)).some
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e x) (e y)))
  · intro pairs q
    refine ⟨⟨fun _ _ ↦ false, fun x y _ ↦ Subtype.ext ?_⟩⟩
    obtain ⟨u, hu, hx⟩ := x.property
    obtain ⟨v, hv, hy⟩ := y.property
    exact hx.symm.trans ((pairs u v (hu.trans hv.symm)).trans hy)

end Automata
