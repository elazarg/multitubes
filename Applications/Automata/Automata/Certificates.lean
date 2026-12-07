/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.QuotientSplitting

/-!
# Word certificates for deterministic quotient splitting

One access word per quotient state reduces the word-pair criterion to one comparison per
transition. On a finite quotient, every failed comparison has witnesses whose lengths are
bounded solely by the number of quotient states.

## Main results

* `Automata.existsUnique_section_iff_access` tests a given table of access words.
* `Automata.exists_short_word` bounds access length by pruning a transition walk.
* `Automata.no_section_iff_short_conflict` bounds both words witnessing failure.
-/

@[expose] public section

namespace Automata

variable {α Q S : Type*} {A : DFA α Q} {B : DFA α S} {π : S → Q} {p : S}

/-- Reading a word is a typed walk in the transition graph. -/
def wordWalk (A : DFA α Q) (q : Q) : (w : List α) → (transitionGraph A).Walk q (A.evalFrom q w)
  | [] => .nil
  | a :: w => (Maths.EdgeGraph.Walk.singleton (q, a)).append (wordWalk A (A.step q a) w)

/-- The labels of the walk obtained by reading a word recover that word. -/
theorem letters_wordWalk (A : DFA α Q) (q : Q) (w : List α) :
    (wordWalk A q w).edges.map Prod.snd = w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    let edge := Maths.EdgeGraph.Walk.singleton (G := transitionGraph A) (q, a)
    have he := Maths.EdgeGraph.Walk.edges_append edge (wordWalk A (A.step q a) w)
    change (edge.append (wordWalk A (A.step q a) w)).edges.map Prod.snd = _
    rw [he, List.map_append]
    exact congrArg (a :: ·) (ih (A.step q a))

/-- Reading the labels of a transition walk recovers its endpoint. -/
theorem evalFrom_walk_letters {q r : Q} (w : (transitionGraph A).Walk q r) :
    A.evalFrom q (w.edges.map Prod.snd) = r := by
  induction w with
  | nil => rfl
  | concat e w ih =>
    rw [Maths.EdgeGraph.Walk.edges_concat, List.map_append]
    change A.evalFrom q (w.edges.map Prod.snd ++ [e.2]) = _
    rw [DFA.evalFrom_append_singleton, ih]
    rfl

/-- Every reachable state of a finite automaton has an access word shorter than its state count. -/
theorem exists_short_word [Fintype Q] {q r : Q} (hr : ∃ w, A.evalFrom q w = r) :
    ∃ w, A.evalFrom q w = r ∧ w.length < Fintype.card Q := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨walk, hn, -⟩ := (wordWalk A q u).exists_visited_nodup_subset
  refine ⟨_, evalFrom_walk_letters walk, ?_⟩
  have hc := hn.length_le_card
  rw [Maths.EdgeGraph.Walk.length_visited] at hc
  simpa using Nat.lt_of_succ_le hc

/-- A normalized access table reduces splitting to one equality per quotient transition. -/
theorem existsUnique_section_iff_access (h : RespectsStep B A π) (hp : π p = A.start)
    (w : Q → List α) (hw : ∀ q, A.eval (w q) = q) (hroot : w A.start = []) :
    (∃! s, IsSectionAt B A π p s) ↔
      ∀ q a, B.step (B.evalFrom p (w q)) a = B.evalFrom p (w (A.step q a)) := by
  constructor
  · rintro ⟨s, hs, -⟩ q a
    simpa only [← hs.eval, hw] using (hs.step q a).symm
  · intro he
    refine ⟨fun q ↦ B.evalFrom p (w q), ⟨fun q ↦ ?_, fun q a ↦ (he q a).symm, ?_⟩, ?_⟩
    · simpa only [h.evalFrom, hp, DFA.eval] using hw q
    · rw [hroot, DFA.evalFrom_nil]
    · intro t ht
      funext q
      simpa only [hw] using ht.eval (w q)

/-- A finite accessible quotient admits a normalized table of short access words. -/
theorem exists_short_access [Fintype Q] (hr : ReachesAll A A.start) :
    ∃ w : Q → List α, (∀ q, A.eval (w q) = q) ∧ w A.start = [] ∧
      ∀ q, (w q).length < Fintype.card Q := by
  classical
  choose words hw hlen using fun q ↦ exists_short_word (hr q)
  let w := fun q ↦ if q = A.start then [] else words q
  refine ⟨w, fun q ↦ ?_, by simp [w], fun q ↦ ?_⟩
  · by_cases hq : q = A.start <;> simp [w, hq, DFA.eval, hw]
  · by_cases hq : q = A.start
    · simpa [w, hq] using Nat.zero_lt_of_lt (hlen A.start)
    · simpa [w, hq] using hlen q

/-- Splitting fails iff two words ending together downstairs separate upstairs, one of length
at most the number of quotient states and the other strictly shorter. -/
theorem no_section_iff_short_conflict [Fintype Q] (h : RespectsStep B A π)
    (hp : π p = A.start) (hr : ReachesAll A A.start) :
    (¬ ∃ s, IsSectionAt B A π p s) ↔ ∃ u v, u.length ≤ Fintype.card Q ∧
      v.length < Fintype.card Q ∧ A.eval u = A.eval v ∧ B.evalFrom p u ≠ B.evalFrom p v := by
  classical
  constructor
  · intro hn
    obtain ⟨w, hw, hroot, hlen⟩ := exists_short_access hr
    have bad := mt (existsUnique_section_iff_access h hp w hw hroot).2
      (fun hs ↦ hn hs.exists)
    push Not at bad
    obtain ⟨q, a, hne⟩ := bad
    refine ⟨w q ++ [a], w (A.step q a), ?_, hlen _, ?_, ?_⟩
    · simpa using Nat.succ_le_of_lt (hlen q)
    · simp only [DFA.eval_append_singleton, hw]
    · simpa only [DFA.evalFrom_append_singleton] using hne
  · rintro ⟨u, v, -, -, he, hne⟩ ⟨s, hs⟩
    exact hne (by rw [← hs.eval, ← hs.eval, he])

/-- With shortest access words, comparisons at states of access length less than `d` detect
exactly the conflicts between words of length at most `d`. -/
theorem bounded_wordPairs_iff_access (w : Q → List α) (hw : ∀ q, A.eval (w q) = q)
    (hmin : ∀ u, (w (A.eval u)).length ≤ u.length) (d : ℕ) :
    (∀ u v, u.length ≤ d → v.length ≤ d → A.eval u = A.eval v →
      B.evalFrom p u = B.evalFrom p v) ↔
      ∀ q a, (w q).length < d →
        B.step (B.evalFrom p (w q)) a = B.evalFrom p (w (A.step q a)) := by
  constructor
  · intro pairs q a hq
    let u := w q ++ [a]
    have hu : A.eval u = A.step q a := by simp [u, hw]
    have hl : u.length ≤ d := by simpa [u] using Nat.succ_le_of_lt hq
    rw [← DFA.evalFrom_append_singleton]
    exact pairs u _ hl (hu ▸ (hmin u).trans hl) (hu.trans (hw _).symm)
  · intro checks
    have normalize (u : List α) (hl : u.length ≤ d) :
        B.evalFrom p u = B.evalFrom p (w (A.eval u)) := by
      induction u using List.reverseRecOn with
      | nil =>
        have hroot := hmin []
        simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hroot
        rw [hroot]
      | append_singleton u a ih =>
        have hu : u.length < d := Nat.lt_of_succ_le (by simpa using hl)
        rw [DFA.eval_append_singleton, DFA.evalFrom_append_singleton, ih hu.le]
        exact checks _ _ (lt_of_le_of_lt (hmin u) hu)
    intro u v hu hv he
    rw [normalize u hu, normalize v hv, he]

end Automata
