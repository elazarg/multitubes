/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.ReturnWords
import Mathlib.Logic.Equiv.Basic

/-!
# Sharp return-word length for permutation automata

On an interval with two sheets, adjacent transpositions move along each sheet. A marker exchanges
the sheets only at the far endpoint. Unfolding both sheets into a single interval makes the lower
bound a distance estimate: one letter moves by at most one position.

## Main results

* `Automata.Examples.shortest_moving_return` gives a shortest moving return of length
  twice the quotient state count minus one.
-/

@[expose] public section

namespace Automata.Examples

/-- The quotient interval has one letter per adjacent transposition and a stationary marker. -/
def interval (k : ℕ) : DFA (Option (Fin k)) (Fin (k + 1)) where
  step q
    | none => q
    | some i => Equiv.swap i.castSucc i.succ q
  start := 0
  accept := Set.univ

/-- Two copies of the interval, joined by the marker at their far ends. -/
def sheets (k : ℕ) : DFA (Option (Fin k)) (Fin (k + 1) × Bool) where
  step s a := ((interval k).step s.1 a,
    if a = none ∧ s.1 = Fin.last k then !s.2 else s.2)
  start := (0, false)
  accept := Set.univ

private theorem interval_access (k : ℕ) (q : Fin (k + 1)) :
    (∃ w, (interval k).eval w = q) ∧ (∃ r, (interval k).evalFrom q r = 0) := by
  induction q using Fin.induction with
  | zero => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | succ i ih =>
    obtain ⟨⟨w, hw⟩, r, hr⟩ := ih
    refine ⟨⟨w ++ [some i], ?_⟩, ⟨some i :: r, ?_⟩⟩
    · rw [DFA.eval_append_singleton, hw]
      exact Equiv.swap_apply_left ..
    · simpa [interval, Equiv.swap_apply_right] using hr

private theorem sheet_injective (k : ℕ) (a : Option (Fin k)) :
    Function.Injective (fun b ↦ (sheets k).step b a) := by
  rintro ⟨q, b⟩ ⟨r, c⟩ he
  cases a with
  | none =>
    have hq : q = r := congrArg Prod.fst he
    subst r
    by_cases h : q = Fin.last k <;> simpa [sheets, interval, h] using he
  | some i =>
    have hq := (Equiv.swap i.castSucc i.succ).injective (congrArg Prod.fst he)
    apply Prod.ext hq
    simpa [sheets] using congrArg Prod.snd he

/-- Position after unfolding the two sheets into a line, starting at zero on the first sheet. -/
private def position (k : ℕ) (s : Fin (k + 1) × Bool) : ℕ :=
  if s.2 then 2 * k + 1 - s.1.val else s.1.val

private theorem position_step (k : ℕ) (s : Fin (k + 1) × Bool) (a : Option (Fin k)) :
    position k ((sheets k).step s a) ≤ position k s + 1 := by
  obtain ⟨q, b⟩ := s
  cases a with
  | none =>
    by_cases h : q = Fin.last k
    · subst q
      cases b <;> simp [position, sheets, interval] <;> omega
    · simp [position, sheets, interval, h]
  | some i =>
    cases b <;> simp [position, sheets, interval, Equiv.swap_apply_def]
    all_goals split_ifs with h j
    all_goals try subst q
    all_goals first | omega | (simp only [Fin.val_castSucc, Fin.val_succ]; omega)

private theorem position_run (k : ℕ) (s : Fin (k + 1) × Bool) (w : List (Option (Fin k))) :
    position k ((sheets k).evalFrom s w) ≤ position k s + w.length := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    have hs := position_step k s a
    have ht := ih ((sheets k).step s a)
    rw [DFA.evalFrom_cons, List.length_cons]
    omega

/-- On a quotient with `k + 1` states and permutation letters, the minimum length of a word
returning downstairs and moving the seed upstairs is exactly `2 * k + 1`. -/
theorem shortest_moving_return (k : ℕ) :
    IsLeast {d | ∃ w, w.length = d ∧ (interval k).eval w = 0 ∧
      (sheets k).eval w ≠ (sheets k).start} (2 * k + 1) := by
  have proj : RespectsStep (sheets k) (interval k) Prod.fst := fun _ _ ↦ rfl
  have lower (w) (hr : (interval k).eval w = 0) (hm : (sheets k).eval w ≠ (sheets k).start) :
      2 * k + 1 ≤ w.length := by
    have hq := (proj.evalFrom (sheets k).start w).trans hr
    have he : (sheets k).eval w = (0, true) := by
      apply Prod.ext hq
      cases hv : ((sheets k).eval w).2 with
      | false => exact False.elim (hm (Prod.ext hq hv))
      | true => rfl
    have hd := position_run k (sheets k).start w
    change position k ((sheets k).eval w) ≤ 0 + w.length at hd
    simpa [he, position] using hd
  have noSection : ¬ ∃! s, IsSectionAt (sheets k) (interval k) Prod.fst (sheets k).start s := by
    rintro ⟨s, hs, -⟩
    have he := congrArg Prod.snd (hs.step (Fin.last k) none)
    have hq := hs.project (Fin.last k)
    change (s (Fin.last k)).2 = (if _ then !(s (Fin.last k)).2 else (s (Fin.last k)).2) at he
    simp [hq] at he
  have bad := mt (existsUnique_section_iff_short_returns proj rfl
    (fun q ↦ (interval_access k q).1) (fun q ↦ (interval_access k q).2) (sheet_injective k)).2
    noSection
  push Not at bad
  obtain ⟨w, hlen, hr, hm⟩ := bad
  have hl := lower w hr hm
  simp only [Fintype.card_fin] at hlen
  refine ⟨⟨w, by omega, hr, hm⟩, ?_⟩
  rintro d ⟨v, rfl, hv, hmv⟩
  exact lower v hv hmv

end Automata.Examples
