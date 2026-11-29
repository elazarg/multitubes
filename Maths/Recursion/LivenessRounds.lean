/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints

/-!
# Liveness rounds for guarded fixed-point equations

Let `Γ` be a finite set of guards, `α` a complete lattice of candidates, and `F` a monotone map
of `α` whose least fixed point is sought.  A *solver map* `solve` assigns to every set `S` of
enabled guards a candidate `solve S`, and a *liveness map* `live` assigns to every candidate the
set of guards live at it.  The *rounds* start with no guard enabled, and each round enables
exactly the guards live at the solution of the previous one: `S₀ = ∅` and
`S_{k+1} = live (solve S_k)` (`Maths.LivenessRounds.rounds`).

**Growth and stabilization.**  When `solve` and `live` are monotone, the rounds grow.  Once two
consecutive rounds agree, all later rounds agree, and a strictly growing chain of subsets of `g`
guards has at most `g + 1` terms.  So the rounds are stable from round `g` on:
`S_{g+1} = S_g` (`Maths.LivenessRounds.rounds_card_succ`).

**Exactness.**  Suppose that

* the solution of a set of guards containing every guard live at that solution is a pre-fixed
  point of `F`; and
* the solution of a set of guards all live at the least fixed point of `F` lies below that least
  fixed point.

Then the solution of the final round is the least fixed point of `F`
(`Maths.LivenessRounds.solve_rounds_card_eq_lfp`).  By induction, every round consists of guards
live at the least fixed point, since the solution of the previous round lies below it and
liveness is monotone; so every solution lies below the least fixed point.  The final round
contains every guard live at its solution, so its solution is a pre-fixed point, and lies above
the least fixed point.  The first hypothesis alone makes the solution with every guard enabled an
upper bound of the least fixed point (`Maths.LivenessRounds.lfp_le_solve_univ`): enabling every
guard at once is sound, but need not give the least fixed point.

In interval analysis with guards comparing one variable with a constant, `F` is the right-hand
side of the interval equations, `solve S` is the abstract value whose endpoints are the extreme
fixed points of the two endpoint networks with the guards of `S` enabled, and a guard is live at
an abstract value when its source program point is reached and the interval of its variable meets
the guard's interval.

## Main definitions

* `Maths.LivenessRounds.rounds`: the rounds `S₀ = ∅`, `S_{k+1} = live (solve S_k)`.

## Main results

* `Maths.LivenessRounds.monotone_rounds`: the rounds grow.
* `Maths.LivenessRounds.rounds_add_eq`: once two consecutive rounds agree, the rounds are
  constant.
* `Maths.LivenessRounds.rounds_card_succ` and `Maths.LivenessRounds.rounds_eq_of_card_le`:
  **stabilization within `g + 1` rounds**.
* `Maths.LivenessRounds.rounds_subset_live_lfp` and `Maths.LivenessRounds.solve_rounds_le_lfp`:
  every round consists of guards live at the least fixed point, and its solution lies below it.
* `Maths.LivenessRounds.lfp_le_solve` and `Maths.LivenessRounds.lfp_le_solve_univ`: a set of
  guards containing every guard live at its solution gives an upper bound.
* `Maths.LivenessRounds.solve_rounds_card_eq_lfp`: **exactness of the rounds**.

## Tags

liveness, guard, round, least fixed point, interval analysis, abstract interpretation,
dead code, widening
-/

@[expose] public section

namespace Maths.LivenessRounds

variable {Γ α : Type*}

/-- The rounds of a solver map and a liveness map: no guard is enabled at round `0`, and round
`k + 1` enables exactly the guards live at the solution of round `k`. -/
def rounds (solve : Finset Γ → α) (live : α → Finset Γ) : ℕ → Finset Γ
  | 0 => ∅
  | k + 1 => live (solve (rounds solve live k))

variable {solve : Finset Γ → α} {live : α → Finset Γ}

/-- No guard is enabled at round `0`. -/
@[simp] theorem rounds_zero : rounds solve live 0 = ∅ := rfl

/-- Round `k + 1` enables the guards live at the solution of round `k`. -/
theorem rounds_succ (k : ℕ) : rounds solve live (k + 1) = live (solve (rounds solve live k)) :=
  rfl

/-- Once two consecutive rounds agree, all later rounds agree with them. -/
theorem rounds_add_eq {k : ℕ} (h : rounds solve live (k + 1) = rounds solve live k) (n : ℕ) :
    rounds solve live (k + n) = rounds solve live k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show k + (n + 1) = k + n + 1 by omega, rounds_succ, ih,
    ← rounds_succ (solve := solve) (live := live) k, h]

/-- If the first `k` rounds strictly grow, round `k` enables at least `k` guards. -/
theorem le_card_rounds (hmono : Monotone (rounds solve live)) (k : ℕ)
    (hne : ∀ j < k, rounds solve live j ≠ rounds solve live (j + 1)) :
    k ≤ (rounds solve live k).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hlt : (rounds solve live k).card < (rounds solve live (k + 1)).card :=
        Finset.card_lt_card
          (lt_of_le_of_ne (hmono (Nat.le_succ k)) (hne k (Nat.lt_succ_self k)))
      exact Nat.succ_le_of_lt
        ((ih fun j hj => hne j (hj.trans (Nat.lt_succ_self k))).trans_lt hlt)

section Preorder

variable [Preorder α]

/-- **The rounds grow** when the solver map and the liveness map are monotone. -/
theorem monotone_rounds (hsolve : Monotone solve) (hlive : Monotone live) :
    Monotone (rounds solve live) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact hlive (hsolve ih)

/-- **Stabilization within `g + 1` rounds.**  With `g` guards, monotone solver and liveness maps
give `S_{g+1} = S_g`. -/
theorem rounds_card_succ [Fintype Γ] (hsolve : Monotone solve) (hlive : Monotone live) :
    rounds solve live (Fintype.card Γ + 1) = rounds solve live (Fintype.card Γ) := by
  by_contra hne
  have hall : ∀ j < Fintype.card Γ + 1, rounds solve live j ≠ rounds solve live (j + 1) := by
    intro j hj heq
    refine hne ?_
    have h1 := rounds_add_eq heq.symm (Fintype.card Γ + 1 - j)
    have h2 := rounds_add_eq heq.symm (Fintype.card Γ - j)
    rw [show j + (Fintype.card Γ + 1 - j) = Fintype.card Γ + 1 by omega] at h1
    rw [show j + (Fintype.card Γ - j) = Fintype.card Γ by omega] at h2
    rw [h1, h2]
  exact Nat.not_succ_le_self _
    ((le_card_rounds (monotone_rounds hsolve hlive) _ hall).trans (Finset.card_le_univ _))

/-- From round `g` on, with `g` guards, the rounds are constant. -/
theorem rounds_eq_of_card_le [Fintype Γ] (hsolve : Monotone solve) (hlive : Monotone live)
    {n : ℕ} (hn : Fintype.card Γ ≤ n) :
    rounds solve live n = rounds solve live (Fintype.card Γ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact rounds_add_eq (rounds_card_succ hsolve hlive) m

end Preorder

section CompleteLattice

variable [CompleteLattice α] (F : α →o α)

/-- Every round consists of guards live at the least fixed point, when the solution of a set of
guards live there lies below it. -/
theorem rounds_subset_live_lfp (hlive : Monotone live)
    (hsound : ∀ S, S ⊆ live (OrderHom.lfp F) → solve S ≤ OrderHom.lfp F) (k : ℕ) :
    rounds solve live k ⊆ live (OrderHom.lfp F) := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact hlive (hsound _ ih)

/-- The solution of every round lies below the least fixed point. -/
theorem solve_rounds_le_lfp (hlive : Monotone live)
    (hsound : ∀ S, S ⊆ live (OrderHom.lfp F) → solve S ≤ OrderHom.lfp F) (k : ℕ) :
    solve (rounds solve live k) ≤ OrderHom.lfp F :=
  hsound _ (rounds_subset_live_lfp F hlive hsound k)

/-- A set of guards containing every guard live at its solution gives an upper bound of the least
fixed point, when such solutions are pre-fixed points. -/
theorem lfp_le_solve (hpre : ∀ S, live (solve S) ⊆ S → F (solve S) ≤ solve S) {S : Finset Γ}
    (hS : live (solve S) ⊆ S) : OrderHom.lfp F ≤ solve S :=
  OrderHom.lfp_le F (hpre S hS)

/-- **Enabling every guard is sound.**  The solution with every guard enabled is an upper bound of
the least fixed point. -/
theorem lfp_le_solve_univ [Fintype Γ] (hpre : ∀ S, live (solve S) ⊆ S → F (solve S) ≤ solve S) :
    OrderHom.lfp F ≤ solve Finset.univ :=
  lfp_le_solve F hpre (Finset.subset_univ _)

/-- **Exactness of the rounds.**  With `g` guards, monotone solver and liveness maps, solutions
that are pre-fixed points of `F` whenever every guard live at them is enabled, and solutions below
the least fixed point of `F` whenever every enabled guard is live there, the solution of round `g`
is the least fixed point of `F`. -/
theorem solve_rounds_card_eq_lfp [Fintype Γ] (hsolve : Monotone solve) (hlive : Monotone live)
    (hpre : ∀ S, live (solve S) ⊆ S → F (solve S) ≤ solve S)
    (hsound : ∀ S, S ⊆ live (OrderHom.lfp F) → solve S ≤ OrderHom.lfp F) :
    solve (rounds solve live (Fintype.card Γ)) = OrderHom.lfp F :=
  le_antisymm (solve_rounds_le_lfp F hlive hsound _)
    (lfp_le_solve F hpre (rounds_card_succ hsolve hlive).le)

end CompleteLattice

end Maths.LivenessRounds
