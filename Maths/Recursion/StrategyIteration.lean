/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Strategy iteration on complete lattices

Let `F` be a monotone map on a complete lattice, and `f i` a family of monotone maps, the
*strategy operators*, with `f i ≤ F` pointwise for every strategy `i`.  Strategy iteration
computes the least fixed point of `F` by alternating two steps.

* **Improvement.**  Choose a strategy `j` *tight* at the current iterate `x`: `f j x = F x`.
* **Evaluation.**  Replace `x` by `Maths.StrategyIteration.lfpAbove (f j) x`, the least fixed
  point of `f j` above `x`.

The evaluation is the least fixed point of `y ↦ x ⊔ f j y`; when `x` is a post-fixed point of
`f j` it is the least fixed point of `f j` lying above `x`
(`Maths.StrategyIteration.isLeast_lfpAbove`).  Evaluating above the current iterate, rather
than by the least fixed point of `f j` outright, is what makes the iteration monotone: the least
fixed point of an improved strategy operator can lie strictly below the current iterate.

Starting from a post-fixed point of `F` below its least fixed point, the iterates
(`Maths.StrategyIteration.iterate`) are fixed points of their strategy operators, increase, stay
below every pre-fixed point of `F`, and dominate one step of Kleene iteration from the previous
iterate.  An iterate is unchanged by a step exactly when it is a fixed point of `F`, and then it
is the least fixed point.  None of this needs any hypothesis beyond monotonicity.

Termination needs more.  If, for every strategy, any two fixed points of its operator below the
least fixed point of `F` coincide, then distinct iterates have distinct strategies, so with
finitely many strategies the iteration reaches the least fixed point of `F` after at most as
many steps as there are strategies.  Without such a uniqueness hypothesis a strategy operator
may have a chain of fixed points, and a strategy may recur with a larger value.

## Main definitions

* `Maths.StrategyIteration.lfpAbove`: the least fixed point of a monotone map above a point.
* `Maths.StrategyIteration.iterate`: the sequence of strategies and iterates of strategy
  iteration.

## Main results

* `Maths.StrategyIteration.map_lfpAbove`, `Maths.StrategyIteration.lfpAbove_le`, and
  `Maths.StrategyIteration.isLeast_lfpAbove`: above a post-fixed point, `lfpAbove` is the least
  fixed point, and the least pre-fixed point, above it.
* `Maths.StrategyIteration.lfpAbove_eq_nextFixed`: there it is mathlib's `OrderHom.nextFixed`.
* `Maths.StrategyIteration.map_iterate_succ`: every iterate after the first is a fixed point of
  its strategy operator.
* `Maths.StrategyIteration.monotone_iterate`,
  `Maths.StrategyIteration.map_le_iterate_succ`, and `Maths.StrategyIteration.iterate_le`: the
  iterates increase, dominate Kleene iteration, and lie below every pre-fixed point of `F` above
  the starting point.
* `Maths.StrategyIteration.iterate_succ_eq_iff` and
  `Maths.StrategyIteration.iterate_succ_eq_iff_eq_lfp`: **optimality at termination**.
* `Maths.StrategyIteration.injective_fst_iterate_succ` and
  `Maths.StrategyIteration.iterate_eq_lfp_of_card_le`: **termination** under uniqueness of fixed
  points of the strategy operators, after at most as many steps as there are strategies.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960.
* J. Cochet-Terrasson, S. Gaubert and J. Gunawardena, *A constructive fixed point theorem for
  min-max functions*, Dynam. Stability Systems 14 (1999), 407-433.
* T. Gawlitza and H. Seidl, *Precise fixpoint computation through strategy iteration*, ESOP 2007,
  LNCS 4421, 300-315.

## Tags

strategy iteration, policy iteration, strategy improvement, Howard's algorithm, least fixed
point, Knaster-Tarski
-/

@[expose] public section

noncomputable section

namespace Maths.StrategyIteration

variable {α : Type*} [CompleteLattice α]

/-! ### The least fixed point above a point -/

/-- The least fixed point of a monotone map above a point `x`: the least fixed point of
`y ↦ x ⊔ f y`.  Above a post-fixed point it is the least fixed point of `f` above `x`
(`Maths.StrategyIteration.isLeast_lfpAbove`). -/
def lfpAbove (f : α →o α) (x : α) : α :=
  OrderHom.lfp ⟨fun y => x ⊔ f y, fun _ _ hle => sup_le_sup_left (f.mono hle) x⟩

variable {f : α →o α} {x z : α}

/-- The defining fixed-point equation of `Maths.StrategyIteration.lfpAbove`. -/
theorem sup_map_lfpAbove : x ⊔ f (lfpAbove f x) = lfpAbove f x :=
  OrderHom.map_lfp (⟨fun y => x ⊔ f y, fun _ _ hle => sup_le_sup_left (f.mono hle) x⟩ : α →o α)

/-- The least fixed point above `x` lies above `x`. -/
theorem le_lfpAbove : x ≤ lfpAbove f x :=
  le_sup_left.trans sup_map_lfpAbove.le

/-- The least fixed point above `x` is a pre-fixed point of `f`. -/
theorem map_lfpAbove_le : f (lfpAbove f x) ≤ lfpAbove f x :=
  le_sup_right.trans sup_map_lfpAbove.le

/-- The least fixed point above `x` dominates `f x`. -/
theorem map_le_lfpAbove : f x ≤ lfpAbove f x :=
  (f.mono le_lfpAbove).trans map_lfpAbove_le

/-- Above a post-fixed point `x`, `Maths.StrategyIteration.lfpAbove f x` is a fixed point of
`f`. -/
theorem map_lfpAbove (hx : x ≤ f x) : f (lfpAbove f x) = lfpAbove f x :=
  le_antisymm map_lfpAbove_le
    (sup_map_lfpAbove.ge.trans (sup_le (hx.trans (f.mono le_lfpAbove)) le_rfl))

/-- The least fixed point above `x` lies below every pre-fixed point of `f` above `x`. -/
theorem lfpAbove_le (hxz : x ≤ z) (hz : f z ≤ z) : lfpAbove f x ≤ z :=
  OrderHom.lfp_le _ (sup_le hxz hz)

/-- Above a post-fixed point `x`, `Maths.StrategyIteration.lfpAbove f x` is the least fixed
point of `f` above `x`. -/
theorem isLeast_lfpAbove (hx : x ≤ f x) :
    IsLeast {y | x ≤ y ∧ f y = y} (lfpAbove f x) :=
  ⟨⟨le_lfpAbove, map_lfpAbove hx⟩, fun _ hy => lfpAbove_le hy.1 hy.2.le⟩

/-- Above a pre-fixed point `x`, the least fixed point above `x` is `x`. -/
theorem lfpAbove_eq_self (hx : f x ≤ x) : lfpAbove f x = x :=
  le_antisymm (lfpAbove_le le_rfl hx) le_lfpAbove

/-- The least fixed point above a post-fixed point `x` is `x` exactly when `x` is a fixed
point. -/
theorem lfpAbove_eq_self_iff (hx : x ≤ f x) : lfpAbove f x = x ↔ f x = x :=
  ⟨fun h => h ▸ map_lfpAbove hx, fun h => lfpAbove_eq_self h.le⟩

/-- Above `⊥`, the least fixed point above is the least fixed point. -/
theorem lfpAbove_bot : lfpAbove f ⊥ = OrderHom.lfp f :=
  congrArg OrderHom.lfp (OrderHom.ext _ _ (funext fun _ => bot_sup_eq _))

/-- Above a post-fixed point `x`, `Maths.StrategyIteration.lfpAbove f x` is mathlib's
`OrderHom.nextFixed`, which `lfpAbove` extends to every `x`. -/
theorem lfpAbove_eq_nextFixed (hx : x ≤ f x) : lfpAbove f x = f.nextFixed x hx :=
  rfl

/-! ### Strategy iteration -/

variable {ι : Type*}

/-- Strategy iteration: the sequence of pairs of a strategy and an iterate, starting at `start`,
whose next strategy is `next` of the current pair, and whose next iterate is the least fixed point
above the current iterate of the next strategy operator. -/
def iterate (f : ι → α →o α) (next : ι → α → ι) (start : ι × α) : ℕ → ι × α
  | 0 => start
  | k + 1 =>
      (next (iterate f next start k).1 (iterate f next start k).2,
        lfpAbove (f (next (iterate f next start k).1 (iterate f next start k).2))
          (iterate f next start k).2)

variable {f : ι → α →o α} {F : α →o α} {next : ι → α → ι} {start : ι × α}

/-- Strategy iteration starts at the starting pair. -/
@[simp] theorem iterate_zero : iterate f next start 0 = start := rfl

/-- One step of strategy iteration: improvement by `next`, then evaluation above the current
iterate. -/
theorem iterate_succ (k : ℕ) :
    iterate f next start (k + 1) =
      (next (iterate f next start k).1 (iterate f next start k).2,
        lfpAbove (f (next (iterate f next start k).1 (iterate f next start k).2))
          (iterate f next start k).2) := rfl

/-- Each step dominates one step of Kleene iteration: `F x ≤ x'` for consecutive iterates
`x, x'`, as soon as every chosen strategy is tight. -/
theorem map_le_iterate_succ (hnext : ∀ i y, f (next i y) y = F y) (k : ℕ) :
    F (iterate f next start k).2 ≤ (iterate f next start (k + 1)).2 := by
  rw [iterate_succ, ← hnext]
  exact map_le_lfpAbove

/-- Consecutive iterates increase. -/
theorem iterate_le_succ (k : ℕ) :
    (iterate f next start k).2 ≤ (iterate f next start (k + 1)).2 :=
  le_lfpAbove

/-- The iterates form a monotone sequence. -/
theorem monotone_iterate : Monotone fun k => (iterate f next start k).2 :=
  monotone_nat_of_le_succ iterate_le_succ

/-- Every iterate is a post-fixed point of `F`, when the strategy operators lie below `F`, the
chosen strategies are tight, and the starting point is a post-fixed point of `F`. -/
theorem le_map_iterate (hle : ∀ i, f i ≤ F) (hnext : ∀ i y, f (next i y) y = F y)
    (hstart : start.2 ≤ F start.2) (k : ℕ) :
    (iterate f next start k).2 ≤ F (iterate f next start k).2 := by
  induction k with
  | zero => exact hstart
  | succ k ih =>
      have hpost := ih.trans
        (hnext (iterate f next start k).1 (iterate f next start k).2).ge
      rw [iterate_succ]
      exact (map_lfpAbove hpost).ge.trans (hle _ _)

/-- Every iterate after the first is a fixed point of its strategy operator. -/
theorem map_iterate_succ (hle : ∀ i, f i ≤ F) (hnext : ∀ i y, f (next i y) y = F y)
    (hstart : start.2 ≤ F start.2) (k : ℕ) :
    f (iterate f next start (k + 1)).1 (iterate f next start (k + 1)).2 =
      (iterate f next start (k + 1)).2 :=
  map_lfpAbove ((le_map_iterate hle hnext hstart k).trans
    (hnext (iterate f next start k).1 (iterate f next start k).2).ge)

/-- The iterates lie below every pre-fixed point of `F` above the starting point. -/
theorem iterate_le (hle : ∀ i, f i ≤ F) (hz : F z ≤ z) (hstart : start.2 ≤ z) (k : ℕ) :
    (iterate f next start k).2 ≤ z := by
  induction k with
  | zero => exact hstart
  | succ k ih => exact lfpAbove_le ih ((hle _ z).trans hz)

/-- The iterates lie below the least fixed point of `F` when the starting point does. -/
theorem iterate_le_lfp (hle : ∀ i, f i ≤ F) (hstart : start.2 ≤ OrderHom.lfp F) (k : ℕ) :
    (iterate f next start k).2 ≤ OrderHom.lfp F :=
  iterate_le hle F.map_lfp.le hstart k

/-- **Optimality at termination.**  A step leaves an iterate unchanged exactly when the iterate
is a fixed point of `F`. -/
theorem iterate_succ_eq_iff (hle : ∀ i, f i ≤ F) (hnext : ∀ i y, f (next i y) y = F y)
    (hstart : start.2 ≤ F start.2) (k : ℕ) :
    (iterate f next start (k + 1)).2 = (iterate f next start k).2 ↔
      F (iterate f next start k).2 = (iterate f next start k).2 := by
  rw [iterate_succ, ← hnext]
  exact lfpAbove_eq_self_iff ((le_map_iterate hle hnext hstart k).trans
    (hnext (iterate f next start k).1 (iterate f next start k).2).ge)

/-- **Optimality at termination.**  Starting below the least fixed point of `F`, a step leaves
an iterate unchanged exactly when the iterate is the least fixed point of `F`. -/
theorem iterate_succ_eq_iff_eq_lfp (hle : ∀ i, f i ≤ F) (hnext : ∀ i y, f (next i y) y = F y)
    (hstart : start.2 ≤ F start.2) (hstart' : start.2 ≤ OrderHom.lfp F) (k : ℕ) :
    (iterate f next start (k + 1)).2 = (iterate f next start k).2 ↔
      (iterate f next start k).2 = OrderHom.lfp F := by
  rw [iterate_succ_eq_iff hle hnext hstart]
  refine ⟨fun h => le_antisymm (iterate_le_lfp hle hstart' k) (OrderHom.lfp_le _ h.le),
    fun h => ?_⟩
  rw [h]
  exact F.map_lfp

/-- **Distinct iterates, distinct strategies.**  Suppose that, for every strategy, any two
fixed points of its operator below the least fixed point of `F` coincide.  If the iterates up to
index `n + 1` all differ from the least fixed point of `F`, then the strategies at indices
`1, …, n + 1` are pairwise distinct. -/
theorem injective_fst_iterate_succ (hle : ∀ i, f i ≤ F) (hnext : ∀ i y, f (next i y) y = F y)
    (hstart : start.2 ≤ F start.2) (hstart' : start.2 ≤ OrderHom.lfp F)
    (huniq : ∀ i y z, f i y = y → f i z = z → y ≤ OrderHom.lfp F → z ≤ OrderHom.lfp F → y = z)
    {n : ℕ} (hne : ∀ k ≤ n, (iterate f next start k).2 ≠ OrderHom.lfp F) :
    Function.Injective fun k : Fin (n + 1) => (iterate f next start (k + 1)).1 := by
  have key : ∀ j k : ℕ, j < k → k ≤ n →
      (iterate f next start (j + 1)).1 ≠ (iterate f next start (k + 1)).1 := by
    intro j k hjk hkn heq
    have hfix := map_iterate_succ hle hnext hstart (start := start) (next := next)
    have hval : (iterate f next start (j + 1)).2 = (iterate f next start (k + 1)).2 :=
      huniq _ _ _ (hfix j) (heq ▸ hfix k) (iterate_le_lfp hle hstart' _)
        (iterate_le_lfp hle hstart' _)
    have hsucc : (iterate f next start (j + 1 + 1)).2 = (iterate f next start (j + 1)).2 :=
      le_antisymm (hval ▸ monotone_iterate (by omega)) (iterate_le_succ _)
    exact hne (j + 1) (by omega)
      ((iterate_succ_eq_iff_eq_lfp hle hnext hstart hstart' _).1 hsucc)
  intro j k hjk
  rcases lt_trichotomy (j : ℕ) k with hlt | heq | hgt
  · exact absurd hjk (key j k hlt (by omega))
  · exact Fin.ext heq
  · exact absurd hjk.symm (key k j hgt (by omega))

/-- **Termination of strategy iteration.**  With finitely many strategies, suppose that, for
every strategy, any two fixed points of its operator below the least fixed point of `F`
coincide.  Starting from a post-fixed point of `F` below its least fixed point and choosing
tight strategies, the iterate at every index at least the number of strategies is the least
fixed point of `F`. -/
theorem iterate_eq_lfp_of_card_le [Finite ι] (hle : ∀ i, f i ≤ F)
    (hnext : ∀ i y, f (next i y) y = F y) (hstart : start.2 ≤ F start.2)
    (hstart' : start.2 ≤ OrderHom.lfp F)
    (huniq : ∀ i y z, f i y = y → f i z = z → y ≤ OrderHom.lfp F → z ≤ OrderHom.lfp F → y = z)
    {n : ℕ} (hn : Nat.card ι ≤ n) : (iterate f next start n).2 = OrderHom.lfp F := by
  set N := Nat.card ι
  suffices h : (iterate f next start N).2 = OrderHom.lfp F from
    le_antisymm (iterate_le_lfp hle hstart' n) (h ▸ monotone_iterate hn)
  by_contra hN
  have hne : ∀ k ≤ N, (iterate f next start k).2 ≠ OrderHom.lfp F := fun k hk heq =>
    hN (le_antisymm (iterate_le_lfp hle hstart' N) (heq ▸ monotone_iterate hk))
  have hcard := Nat.card_le_card_of_injective _
    (injective_fst_iterate_succ hle hnext hstart hstart' huniq hne)
  rw [Nat.card_fin] at hcard
  omega

end Maths.StrategyIteration
