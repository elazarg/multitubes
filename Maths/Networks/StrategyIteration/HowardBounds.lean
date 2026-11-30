/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Range

/-!
# Structural bounds for Howard's algorithm

For runs of Howard's algorithm (`Maths.HowardIteration.IsRun`) on a graph with `N` vertices,
this file bounds the number of consecutive steps that create no closed walk, and through it the
number of steps between rises of the means.

**Steps creating no closed walk.**  A bias step that creates no closed walk keeps every mean, so
the next step is again a bias step (`Maths.HowardIteration.IsRun.isBiasStep_succ`); a maximal
stretch of steps creating no closed walk is therefore mean steps followed by bias steps.  Each
part has at most `N - 1` steps (`Maths.HowardIteration.IsRun.length_le_of_isMeanStep`,
`Maths.HowardIteration.IsRun.length_le_of_isBiasStep`), so at most `2N - 2` consecutive steps
create no closed walk (`Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`).  The
proof follows a potential, the mean over mean steps and the bias over bias steps, which does not
decrease, equals its final value on the closed walks of the last strategy, and settles at a
vertex one step after it settles at the target of the last strategy's move there
(`Maths.HowardIteration.le_card_sub_one_of_potential`); every vertex reaches a closed walk of the
last strategy within `N - 1` moves, and a further step would strictly raise the potential at a
switched vertex.  The bias part uses the monotonicity of the bias, which is proved from the
description of the new bias as a least fixed point above the old one, with the bias inherited on
the closed walks each step keeps.

**Rises of the means.**  Among any `N` consecutive steps one raises the mean of some vertex
(`Maths.HowardIteration.IsRun.exists_mean_lt`): a mean step raises the mean of every switched
vertex, a bias step creating a closed walk raises the means on it, and at most `N - 1`
consecutive bias steps create nothing.  If all means of the run lie in a finite set `S`, each
vertex's mean rises at most `#S - 1` times, so the run has fewer than `N (N (#S - 1) + 1)` steps
(`Maths.HowardIteration.IsRun.lt_card_mul`).  On a strongly connected graph the top mean strictly
increases within every `2N - 1` steps (`Maths.HowardIteration.IsRun.exists_forall_mean_lt`): while
it stays constant, the vertices attaining it absorb every vertex with a move into them, so after
`N - 1` steps all means equal it, the next `N` steps are bias steps of which one creates a closed
walk, and the means on that closed walk rise above it.  The run then has fewer than `(2N - 1) #S`
steps (`Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul`).

**Cycle means.**  Every mean of a mean–bias pair is a cycle mean of a positional strategy
(`Maths.HowardIteration.cycleMeans`), a mean weight of a simple cycle of the graph, so the bounds
hold with `#S` the number of cycle means (`Maths.HowardIteration.IsRun.lt_card_mul_ncard`,
`Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`).  If the weights take at most
`d` values, a simple cycle's mean is a sum of at most `N` of them divided by their number, so
there are at most `C(N + d, d)` cycle means (`Maths.HowardIteration.ncard_cycleMeans_le`), and
runs have fewer than
`N (N (C(N + d, d) - 1) + 1)` steps, fewer than `(2N - 1) C(N + d, d)` on strongly connected
graphs, and fewer than `N² (2N)^d` when `d ≤ N`.  If the weights are integers of absolute value at
most `W`, a cycle mean is `s / j` with `1 ≤ j ≤ N` and `s` an integer with `|s| ≤ NW`, so there
are at most `N (2NW + 1)` cycle means (`Maths.HowardIteration.ncard_cycleMeans_le_of_abs_le`),
runs have fewer than `N³ (2NW + 1)` steps, and runs on strongly connected graphs fewer than
`(2N - 1) N (2NW + 1)`, which is `O(W N³)`.

## Main definitions

* `Maths.HowardIteration.cycleMeans`: the cycle means of the positional strategies of a graph.

## Main results

* `Maths.HowardIteration.le_card_sub_one_of_potential`: the potential argument.
* `Maths.HowardIteration.IsRun.isBiasStep_succ`,
  `Maths.HowardIteration.IsRun.length_le_of_isMeanStep`,
  `Maths.HowardIteration.IsRun.length_le_of_isBiasStep`, and
  `Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`: **at most `2N - 2`
  consecutive steps create no closed walk**.
* `Maths.HowardIteration.IsRun.exists_mean_lt` and `Maths.HowardIteration.IsRun.lt_card_mul`:
  **every `N` consecutive steps raise a mean**, and the resulting bound on the number of steps.
* `Maths.HowardIteration.IsRun.exists_forall_mean_lt` and
  `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul`: **on strongly connected graphs the
  top mean rises within every `2N - 1` steps**, and the resulting bound.
* `Maths.HowardIteration.IsRun.lt_card_mul_ncard` and
  `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`: the bounds in terms of the
  number of cycle means.
* `Maths.HowardIteration.ncard_cycleMeans_le`: **few weights give few cycle means**.
* `Maths.HowardIteration.IsRun.lt_card_mul_choose`,
  `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_choose`, and
  `Maths.HowardIteration.IsRun.lt_card_sq_mul_pow`: the bounds in terms of the number of distinct
  weights.
* `Maths.HowardIteration.ncard_cycleMeans_le_of_abs_le`,
  `Maths.HowardIteration.IsRun.lt_card_mul_of_abs_le`, and
  `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_of_abs_le`: **small integer weights
  give few cycle means**, and the resulting bounds on the number of steps.

## Tags

Howard's algorithm, policy iteration, iteration bound, cycle mean, max-plus, closed walk
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {weight : E → ℝ}

/-! ### Chains of inequalities -/

/-- A sequence that does not decrease from each index to the next on an interval does not
decrease across it. -/
theorem le_of_forall_le_succ {α : Type*} [Preorder α] {f : ℕ → α} {a b : ℕ}
    (hf : ∀ s, a ≤ s → s < b → f s ≤ f (s + 1)) (hab : a ≤ b) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih fun s h1 h2 => hf s h1 (by omega)).trans (hf b hab (by omega))

/-! ### The potential argument -/

/-- **The potential argument.**  Let `P t` be families on a finite type for `t ≤ K` that do not
decrease, equal their final value `P K` on the periodic points of a self-map `next`, and settle at
a vertex one step after they settle at its image: if `P t (next v) = P K (next v)` then
`P K v ≤ P (t + 1) v`.  If every step strictly raises `P` somewhere, then `K` is at most one less
than the number of vertices. -/
theorem le_card_sub_one_of_potential [Fintype V] {next : V → V} {P : ℕ → V → ℝ} {K : ℕ}
    (hmono : ∀ t < K, P t ≤ P (t + 1))
    (hcycle : ∀ t ≤ K, ∀ vertex ∈ periodicPts next, P t vertex = P K vertex)
    (hstep : ∀ t < K, ∀ vertex, P t (next vertex) = P K (next vertex) →
      P K vertex ≤ P (t + 1) vertex)
    (hstrict : ∀ t < K, ∃ vertex, P t vertex < P (t + 1) vertex) :
    K ≤ Fintype.card V - 1 := by
  have hle : ∀ t ≤ K, P t ≤ P K := fun t ht =>
    le_of_forall_le_succ (f := P) (fun s _ hs => hmono s hs) ht
  have hreach : ∀ τ vertex, next^[τ] vertex ∈ periodicPts next →
      ∀ t, τ ≤ t → t ≤ K → P t vertex = P K vertex := by
    intro τ
    induction τ with
    | zero => exact fun vertex hvertex t _ ht => hcycle t ht vertex hvertex
    | succ τ ih =>
      intro vertex hvertex t hτt htK
      rw [iterate_succ_apply] at hvertex
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hnext := ih (next vertex) hvertex s (by omega) (by omega)
      exact le_antisymm (hle (s + 1) htK vertex) (hstep s (by omega) vertex hnext)
  by_contra hK
  have hK : Fintype.card V - 1 < K := not_le.1 hK
  obtain ⟨vertex, hlt⟩ := hstrict (Fintype.card V - 1) hK
  have h1 := hreach _ vertex (iterate_card_sub_one_mem_periodicPts next vertex) _ le_rfl hK.le
  have h2 := hle (Fintype.card V - 1 + 1) hK vertex
  linarith

/-- Along consecutive steps creating no closed walk, every positional strategy makes the moves of
the last one along each closed walk of the last one. -/
theorem agree_of_forall_not_createsClosedWalk {choice : ℕ → G.PositionalStrategy} {s K : ℕ}
    (hcreate : ∀ t < K, ¬CreatesClosedWalk (choice (s + t)) (choice (s + t + 1)))
    {vertex : V} (hvertex : vertex ∈ periodicPts (choice (s + K)).next) {t : ℕ} (ht : t ≤ K)
    (k : ℕ) :
    choice (s + K) ((choice (s + K)).next^[k] vertex) =
      choice (s + t) ((choice (s + K)).next^[k] vertex) := by
  have key : ∀ d ≤ K, ∀ k, choice (s + K) ((choice (s + K)).next^[k] vertex) =
      choice (s + (K - d)) ((choice (s + K)).next^[k] vertex) := by
    intro d
    induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih =>
      intro hd k
      have hagree := ih (by omega)
      have hit := iterate_next_eq_of_agree hagree
      have hper := mem_periodicPts_of_agree hagree hvertex
      have hc := hcreate (K - (d + 1)) (by omega)
      have hidx : s + (K - (d + 1)) + 1 = s + (K - d) := by omega
      rw [hidx] at hc
      have hprev := agree_of_not_createsClosedWalk hc hper k
      rw [hit] at hprev
      rw [hagree k, hprev]
  have := key (K - t) (Nat.sub_le K t) k
  rwa [Nat.sub_sub_self ht] at this

namespace IsRun

variable {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}

/-- Along a run the means do not decrease from one step to the next. -/
theorem mean_le_succ [Fintype V] (hrun : IsRun weight choice mean bias n) {t : ℕ} (ht : t < n) :
    mean t ≤ mean (t + 1) :=
  (hrun.isStep t ht).mean_le (hrun.isMeanBias t ht.le) (hrun.isMeanBias (t + 1) ht)

/-- Along a run the means do not decrease. -/
theorem mean_mono [Fintype V] (hrun : IsRun weight choice mean bias n) {s t : ℕ} (hst : s ≤ t)
    (htn : t ≤ n) : mean s ≤ mean t :=
  le_of_forall_le_succ (fun _ _ hr => hrun.mean_le_succ (by omega)) hst

/-! ### Steps creating no closed walk -/

/-- **Consecutive mean steps.**  At most one less than the number of vertices consecutive steps of
a run are mean steps. -/
theorem length_le_of_isMeanStep [Fintype V] (hrun : IsRun weight choice mean bias n) {s K : ℕ}
    (hsK : s + K ≤ n)
    (hmean : ∀ t < K, IsMeanStep (choice (s + t)) (mean (s + t)) (choice (s + t + 1))) :
    K ≤ Fintype.card V - 1 := by
  have hgb : ∀ t ≤ K, IsMeanBias weight (choice (s + t)) (mean (s + t)) (bias (s + t)) :=
    fun t ht => hrun.isMeanBias _ (by omega)
  have hgb1 : ∀ t < K,
      IsMeanBias weight (choice (s + t + 1)) (mean (s + t + 1)) (bias (s + t + 1)) :=
    fun t ht => hrun.isMeanBias _ (by omega)
  have hcreate : ∀ t < K, ¬CreatesClosedWalk (choice (s + t)) (choice (s + t + 1)) :=
    fun t ht => (hmean t ht).not_createsClosedWalk (hgb t ht.le)
  refine le_card_sub_one_of_potential (next := (choice (s + K)).next)
    (P := fun t => mean (s + t))
    (fun t ht => (hmean t ht).mean_le (hgb t ht.le) (hgb1 t ht)) ?_ ?_ ?_
  · intro t ht vertex hvertex
    exact ((hgb t ht).mean_eq_of_agree (hgb K le_rfl) hvertex
      (agree_of_forall_not_createsClosedWalk hcreate hvertex ht)).symm
  · intro t ht vertex hnext
    change mean (s + t) ((choice (s + K)).next vertex) =
      mean (s + K) ((choice (s + K)).next vertex) at hnext
    change mean (s + K) vertex ≤ mean (s + t + 1) vertex
    have hK := hgb K le_rfl
    have hmK : mean (s + K) vertex = mean (s + K) ((choice (s + K)).next vertex) :=
      (hK.mean_next vertex).symm
    by_cases hlt : mean (s + t) vertex < mean (s + K) vertex
    · rw [hmK, ← hnext] at hlt
      have hmove : HasMeanMove G (mean (s + t)) vertex :=
        ⟨(choice (s + K) vertex).1, (choice (s + K) vertex).2, hlt⟩
      calc mean (s + K) vertex = mean (s + t) ((choice (s + K)).next vertex) := by
            rw [hmK, hnext]
        _ ≤ mean (s + t) ((choice (s + t + 1)).next vertex) :=
            (hmean t ht).le_mean_next vertex hmove _ (choice (s + K) vertex).2
        _ ≤ mean (s + t + 1) vertex :=
            (hmean t ht).mean_next_le (hgb t ht.le) (hgb1 t ht) vertex
    · exact (not_lt.1 hlt).trans ((hmean t ht).mean_le (hgb t ht.le) (hgb1 t ht) vertex)
  · intro t ht
    obtain ⟨vertex, hvertex⟩ := (hmean t ht).exists_hasMeanMove
    exact ⟨vertex, (hmean t ht).mean_lt_of_hasMeanMove (hgb t ht.le) (hgb1 t ht) hvertex⟩

/-- **Consecutive bias steps creating no closed walk.**  At most one less than the number of
vertices consecutive steps of a run are bias steps creating no closed walk. -/
theorem length_le_of_isBiasStep [Fintype V] (hrun : IsRun weight choice mean bias n) {s K : ℕ}
    (hsK : s + K ≤ n)
    (hbias : ∀ t < K,
      IsBiasStep weight (choice (s + t)) (mean (s + t)) (bias (s + t)) (choice (s + t + 1)))
    (hcreate : ∀ t < K, ¬CreatesClosedWalk (choice (s + t)) (choice (s + t + 1))) :
    K ≤ Fintype.card V - 1 := by
  have hgb : ∀ t ≤ K, IsMeanBias weight (choice (s + t)) (mean (s + t)) (bias (s + t)) :=
    fun t ht => hrun.isMeanBias _ (by omega)
  have hgb1 : ∀ t < K,
      IsMeanBias weight (choice (s + t + 1)) (mean (s + t + 1)) (bias (s + t + 1)) :=
    fun t ht => hrun.isMeanBias _ (by omega)
  have hinherit : ∀ t < K,
      InheritsBias (choice (s + t)) (choice (s + t + 1)) (bias (s + t)) (bias (s + t + 1)) :=
    fun t ht => hrun.inheritsBias _ (by omega)
  have hconst : ∀ t ≤ K, mean (s + t) = mean s := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih (by omega)]
      exact (hbias t (by omega)).mean_eq_of_not_createsClosedWalk (hgb t (by omega))
        (hgb1 t (by omega)) (hcreate t (by omega))
  have hmK : ∀ t ≤ K, mean (s + t) = mean (s + K) := fun t ht =>
    (hconst t ht).trans (hconst K le_rfl).symm
  have hbias_le : ∀ t < K, bias (s + t) ≤ bias (s + t + 1) := fun t ht =>
    (hbias t ht).bias_le (hgb t ht.le) (hgb1 t ht) (hcreate t ht) (hinherit t ht)
  have happ_le : ∀ t < K, ∀ vertex,
      appraisal G weight (mean (s + t)) (bias (s + t)) (choice (s + t + 1) vertex).1 ≤
        bias (s + t + 1) vertex := fun t ht =>
    (hbias t ht).appraisal_le_bias (hgb t ht.le) (hgb1 t ht) (hcreate t ht) (hinherit t ht)
  refine le_card_sub_one_of_potential (next := (choice (s + K)).next)
    (P := fun t => bias (s + t)) hbias_le ?_ ?_ ?_
  · intro t ht vertex hvertex
    have hstep : ∀ u < K, bias (s + u + 1) vertex = bias (s + u) vertex := by
      intro u hu
      have hA : ∀ k, choice (s + K) ((choice (s + K)).next^[k] vertex) =
          choice (s + u + 1) ((choice (s + K)).next^[k] vertex) :=
        agree_of_forall_not_createsClosedWalk hcreate hvertex (t := u + 1) hu
      have hB := agree_of_forall_not_createsClosedWalk hcreate hvertex (t := u) hu.le
      have hit := iterate_next_eq_of_agree hA
      refine hinherit u hu vertex (mem_periodicPts_of_agree hA hvertex) fun k => ?_
      rw [hit, ← hA, hB]
    have hsettle : ∀ u ≤ K, bias (s + u) vertex = bias s vertex := by
      intro u hu
      induction u with
      | zero => rfl
      | succ u ih => exact (hstep u (by omega)).trans (ih (by omega))
    exact (hsettle t ht).trans (hsettle K le_rfl).symm
  · intro t ht vertex hnext
    change bias (s + t) ((choice (s + K)).next vertex) =
      bias (s + K) ((choice (s + K)).next vertex) at hnext
    change bias (s + K) vertex ≤ bias (s + t + 1) vertex
    have hK := hgb K le_rfl
    have hmt := hmK t ht.le
    have hmean : mean (s + t) (G.target (choice (s + K) vertex).1) = mean (s + t) vertex := by
      change mean (s + t) ((choice (s + K)).next vertex) = _
      rw [hmt, hK.mean_next]
    have happ : appraisal G weight (mean (s + t)) (bias (s + t)) (choice (s + K) vertex).1 =
        bias (s + K) vertex := by
      change weight _ - mean (s + t) ((choice (s + K)).next vertex) +
        bias (s + t) ((choice (s + K)).next vertex) = _
      rw [hnext, hmt, hK.mean_next, ← hK.bias_eq]
    by_cases hlt : bias (s + t) vertex < bias (s + K) vertex
    · have hmove : HasBiasMove G weight (mean (s + t)) (bias (s + t)) vertex :=
        ⟨(choice (s + K) vertex).1, (choice (s + K) vertex).2, hmean, by rw [happ]; exact hlt⟩
      have h1 := (hbias t ht).appraisal_le_of_hasBiasMove vertex hmove _
        (choice (s + K) vertex).2 hmean
      rw [happ] at h1
      exact h1.trans (happ_le t ht vertex)
    · exact (not_lt.1 hlt).trans (hbias_le t ht vertex)
  · intro t ht
    obtain ⟨vertex, hvertex⟩ := (hbias t ht).exists_hasBiasMove
    exact ⟨vertex, ((hbias t ht).lt_appraisal_of_hasBiasMove hvertex).trans_le
      (happ_le t ht vertex)⟩

/-- **A bias step creating no closed walk is followed by a bias step.** -/
theorem isBiasStep_succ [Fintype V] (hrun : IsRun weight choice mean bias n) {t : ℕ}
    (ht : t + 1 < n)
    (hbias : IsBiasStep weight (choice t) (mean t) (bias t) (choice (t + 1)))
    (hcreate : ¬CreatesClosedWalk (choice t) (choice (t + 1))) :
    IsBiasStep weight (choice (t + 1)) (mean (t + 1)) (bias (t + 1)) (choice (t + 1 + 1)) := by
  have hm := hbias.mean_eq_of_not_createsClosedWalk (hrun.isMeanBias t (by omega))
    (hrun.isMeanBias (t + 1) ht.le) hcreate
  rcases hrun.isStep (t + 1) ht with hmean | hb
  · obtain ⟨vertex, hvertex⟩ := hmean.exists_hasMeanMove
    rw [hm] at hvertex
    exact absurd hvertex (hbias.not_hasMeanMove vertex)
  · exact hb

/-- **At most `2N - 2` consecutive steps create no closed walk.**  Consecutive steps of a run
that create no closed walk are mean steps followed by bias steps, each part of length at most one
less than the number of vertices. -/
theorem length_le_of_not_createsClosedWalk [Fintype V] (hrun : IsRun weight choice mean bias n)
    {s K : ℕ} (hsK : s + K ≤ n)
    (hcreate : ∀ t < K, ¬CreatesClosedWalk (choice (s + t)) (choice (s + t + 1))) :
    K ≤ 2 * (Fintype.card V - 1) := by
  classical
  by_cases hex : ∃ t, t < K ∧
      IsBiasStep weight (choice (s + t)) (mean (s + t)) (bias (s + t)) (choice (s + t + 1))
  · have haK : Nat.find hex < K := (Nat.find_spec hex).1
    have hbefore : ∀ t < Nat.find hex,
        IsMeanStep (choice (s + t)) (mean (s + t)) (choice (s + t + 1)) := by
      intro t ht
      rcases hrun.isStep (s + t) (by omega) with hm | hb
      · exact hm
      · exact absurd ⟨by omega, hb⟩ (Nat.find_min hex ht)
    have hcreate' : ∀ t < K - Nat.find hex, ¬CreatesClosedWalk (choice (s + Nat.find hex + t))
        (choice (s + Nat.find hex + t + 1)) := fun t ht => by
      have := hcreate (Nat.find hex + t) (by omega)
      rwa [← add_assoc] at this
    have hafter : ∀ t < K - Nat.find hex, IsBiasStep weight (choice (s + Nat.find hex + t))
        (mean (s + Nat.find hex + t)) (bias (s + Nat.find hex + t))
        (choice (s + Nat.find hex + t + 1)) := by
      intro t ht
      induction t with
      | zero => exact (Nat.find_spec hex).2
      | succ t ih =>
        exact hrun.isBiasStep_succ (t := s + Nat.find hex + t) (by omega) (ih (by omega))
          (hcreate' t (by omega))
    have h1 := hrun.length_le_of_isMeanStep (s := s) (K := Nat.find hex) (by omega) hbefore
    have h2 := hrun.length_le_of_isBiasStep (s := s + Nat.find hex) (K := K - Nat.find hex)
      (by omega) hafter hcreate'
    omega
  · have hall : ∀ t < K, IsMeanStep (choice (s + t)) (mean (s + t)) (choice (s + t + 1)) :=
      fun t ht => (hrun.isStep (s + t) (by omega)).resolve_right fun hb => hex ⟨t, ht, hb⟩
    have := hrun.length_le_of_isMeanStep hsK hall
    omega

/-! ### Rises of the means -/

/-- **Every `N` consecutive steps raise a mean.**  Among any steps of a run as many as there are
vertices, one strictly raises the mean of some vertex. -/
theorem exists_mean_lt [Fintype V] [Nonempty V] (hrun : IsRun weight choice mean bias n)
    {t : ℕ} (ht : t + Fintype.card V ≤ n) :
    ∃ s, t ≤ s ∧ s < t + Fintype.card V ∧ ∃ vertex, mean s vertex < mean (s + 1) vertex := by
  by_contra hno
  push Not at hno
  have hbias : ∀ u < Fintype.card V,
      IsBiasStep weight (choice (t + u)) (mean (t + u)) (bias (t + u)) (choice (t + u + 1)) := by
    intro u hu
    rcases hrun.isStep (t + u) (by omega) with hm | hb
    · obtain ⟨vertex, hvertex⟩ := hm.exists_hasMeanMove
      have hlt := hm.mean_lt_of_hasMeanMove (hrun.isMeanBias _ (by omega))
        (hrun.isMeanBias _ (by omega)) hvertex
      have hle := hno (t + u) (by omega) (by omega) vertex
      exact absurd hlt (not_lt.2 hle)
    · exact hb
  have hcreate : ∀ u < Fintype.card V,
      ¬CreatesClosedWalk (choice (t + u)) (choice (t + u + 1)) := by
    rintro u hu ⟨vertex, hvertex, hne⟩
    have hlt := (hbias u hu).mean_lt_of_reachesCreatedClosedWalk (hrun.isMeanBias _ (by omega))
      (hrun.isMeanBias _ (by omega)) ⟨0, hvertex, hne⟩
    have hle := hno (t + u) (by omega) (by omega) vertex
    exact absurd hlt (not_lt.2 hle)
  have := hrun.length_le_of_isBiasStep ht hbias hcreate
  have := Fintype.card_pos (α := V)
  omega

/-- **A bound on the number of steps.**  If all means of a run lie in a finite set `S`, the run
has fewer than `N (N (#S - 1) + 1)` steps, for `N` the number of vertices. -/
theorem lt_card_mul [Fintype V] [Nonempty V] (hrun : IsRun weight choice mean bias n)
    (S : Finset ℝ) (hS : ∀ t ≤ n, ∀ vertex, mean t vertex ∈ S) :
    n < Fintype.card V * (Fintype.card V * (#S - 1) + 1) := by
  set N := Fintype.card V with hN
  have hNpos : 0 < N := Fintype.card_pos
  let rank : ℝ → ℕ := fun a => #(S.filter (· < a))
  have hrank_le : ∀ a b, a ≤ b → rank a ≤ rank b := fun a b hab =>
    card_le_card fun x hx => by
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans_le hab⟩
  have hrank_lt : ∀ a b, a ∈ S → a < b → rank a < rank b := fun a b ha hab => by
    refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨a, ?_, ?_⟩)
    · simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · simp only [mem_filter]
      exact ⟨ha, hab⟩
    · simp
  have hrank_bound : ∀ a ∈ S, rank a ≤ #S - 1 := fun a ha => by
    rw [← card_erase_of_mem ha]
    refine card_le_card fun x hx => ?_
    simp only [mem_filter] at hx
    exact mem_erase.2 ⟨hx.2.ne, hx.1⟩
  let Φ : ℕ → ℕ := fun t => ∑ vertex, rank (mean t vertex)
  have hΦ_le : ∀ t < n, Φ t ≤ Φ (t + 1) := fun t ht =>
    sum_le_sum fun vertex _ => hrank_le _ _ (hrun.mean_le_succ ht vertex)
  have hΦ_lt : ∀ t < n, (∃ vertex, mean t vertex < mean (t + 1) vertex) → Φ t < Φ (t + 1) := by
    rintro t ht ⟨vertex, hvertex⟩
    exact sum_lt_sum (fun v _ => hrank_le _ _ (hrun.mean_le_succ ht v))
      ⟨vertex, mem_univ _, hrank_lt _ _ (hS t ht.le vertex) hvertex⟩
  have hΦ_bound : ∀ t ≤ n, Φ t ≤ N * (#S - 1) := fun t ht => by
    calc Φ t ≤ ∑ _vertex : V, (#S - 1) :=
          sum_le_sum fun vertex _ => hrank_bound _ (hS t ht vertex)
      _ = N * (#S - 1) := by rw [sum_const, card_univ, smul_eq_mul]
  have hΦ_mono : ∀ a b, a ≤ b → b ≤ n → Φ a ≤ Φ b := fun a b hab hbn =>
    le_of_forall_le_succ (f := Φ) (fun r _ hr => hΦ_le r (by omega)) hab
  have hΦ_step : ∀ t, t + N ≤ n → Φ t + 1 ≤ Φ (t + N) := by
    intro t ht
    obtain ⟨s, hts, hsN, hrise⟩ := hrun.exists_mean_lt ht
    have h1 := hΦ_mono t s hts (by omega)
    have h2 := hΦ_lt s (by omega) hrise
    have h3 := hΦ_mono (s + 1) (t + N) (by omega) ht
    omega
  have hΦ_grow : ∀ j, j * N ≤ n → j ≤ Φ (j * N) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      rw [Nat.succ_mul] at hj ⊢
      have := hΦ_step (j * N) hj
      have := ih (by omega)
      omega
  by_contra hn
  have hn : N * (N * (#S - 1) + 1) ≤ n := not_lt.1 hn
  have hj : (N * (#S - 1) + 1) * N ≤ n := by rwa [mul_comm]
  have h1 := hΦ_grow _ hj
  have h2 := hΦ_bound _ hj
  omega

/-- A walk from a vertex outside a set of vertices to a vertex inside it uses an edge entering the
set. -/
theorem exists_edge_of_walk {p : V → Prop} {start finish : V} (walk : G.Walk start finish)
    (hstart : ¬p start) (hfinish : p finish) : ∃ edge, ¬p (G.source edge) ∧ p (G.target edge) := by
  induction walk with
  | nil => exact absurd hfinish hstart
  | concat edge walk ih =>
    by_cases hsource : p (G.source edge)
    · exact ih hsource
    · exact ⟨edge, hsource, hfinish⟩

/-- **The top mean rises on strongly connected graphs.**  On a strongly connected graph with `N`
vertices, the largest mean of a run strictly increases within every `2N - 1` steps: some vertex
then has a mean above every earlier mean. -/
theorem exists_forall_mean_lt [Fintype V] [Nonempty V] (hrun : IsRun weight choice mean bias n)
    (hconnected : G.IsStronglyConnected) {t : ℕ} (ht : t + (2 * Fintype.card V - 1) ≤ n) :
    ∃ vertex, ∀ vertex', mean t vertex' < mean (t + (2 * Fintype.card V - 1)) vertex := by
  classical
  set N := Fintype.card V with hN
  have hNpos : 0 < N := Fintype.card_pos
  obtain ⟨top, htop⟩ := Finite.exists_max (mean t)
  by_contra hno
  push Not at hno
  have hbound : ∀ vertex, mean (t + (2 * N - 1)) vertex ≤ mean t top := fun vertex => by
    obtain ⟨vertex', hvertex'⟩ := hno vertex
    exact hvertex'.trans (htop vertex')
  have hle : ∀ s, t ≤ s → s ≤ t + (2 * N - 1) → ∀ vertex, mean s vertex ≤ mean t top :=
    fun s _ hs vertex => (hrun.mean_mono hs ht vertex).trans (hbound vertex)
  have hfill : ∀ j, j ≤ N - 1 →
      j + 1 ≤ #(univ.filter fun vertex => mean t top ≤ mean (t + j) vertex) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact card_pos.2 ⟨top, by simp⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hsub : (univ.filter fun vertex => mean t top ≤ mean (t + j) vertex) ⊆
          univ.filter fun vertex => mean t top ≤ mean (t + (j + 1)) vertex := by
        intro vertex hvertex
        simp only [mem_filter, mem_univ, true_and] at hvertex ⊢
        exact hvertex.trans (hrun.mean_mono (Nat.le_succ _) (by omega) vertex)
      by_cases hall : ∀ vertex, mean t top ≤ mean (t + j) vertex
      · have huniv : (univ.filter fun vertex => mean t top ≤ mean (t + (j + 1)) vertex) =
            univ := eq_univ_of_forall fun vertex => hsub (by simp [hall vertex])
        rw [huniv, card_univ]
        omega
      · push Not at hall
        obtain ⟨y, hy⟩ := hall
        obtain ⟨edge, hsource, htarget⟩ := exists_edge_of_walk
          (p := fun vertex => mean t top ≤ mean (t + j) vertex) (hconnected y top).some
          (not_le.2 hy) (hrun.mean_mono (Nat.le_add_right t j) (by omega) top)
        have hsource' : mean (t + j) (G.source edge) < mean t top := not_le.1 hsource
        have hmove : HasMeanMove G (mean (t + j)) (G.source edge) :=
          ⟨edge, rfl, hsource'.trans_le htarget⟩
        have hstep : IsMeanStep (choice (t + j)) (mean (t + j)) (choice (t + j + 1)) := by
          rcases hrun.isStep (t + j) (by omega) with hm | hb
          · exact hm
          · exact absurd hmove (hb.not_hasMeanMove _)
        have hin : G.source edge ∈
            univ.filter fun vertex => mean t top ≤ mean (t + (j + 1)) vertex := by
          simp only [mem_filter, mem_univ, true_and]
          calc mean t top ≤ mean (t + j) (G.target edge) := htarget
            _ ≤ mean (t + j) ((choice (t + j + 1)).next (G.source edge)) :=
                hstep.le_mean_next _ hmove edge rfl
            _ ≤ mean (t + j + 1) (G.source edge) :=
                hstep.mean_next_le (hrun.isMeanBias _ (by omega))
                  (hrun.isMeanBias _ (by omega)) _
        have hnotin : G.source edge ∉
            univ.filter fun vertex => mean t top ≤ mean (t + j) vertex := by
          simp only [mem_filter, mem_univ, true_and]
          exact hsource
        have hcard := card_le_card (insert_subset hin hsub)
        rw [card_insert_of_notMem hnotin] at hcard
        omega
  have hfull := hfill (N - 1) le_rfl
  have hall : ∀ vertex, mean t top ≤ mean (t + (N - 1)) vertex := by
    have huniv := eq_univ_of_card
      (univ.filter fun vertex => mean t top ≤ mean (t + (N - 1)) vertex)
      (le_antisymm (card_le_univ _) (by omega))
    intro vertex
    have hmem : vertex ∈ univ.filter fun vertex => mean t top ≤ mean (t + (N - 1)) vertex := by
      rw [huniv]
      exact mem_univ _
    simpa using hmem
  have hflat : ∀ u ≤ N, ∀ vertex, mean (t + (N - 1) + u) vertex = mean t top := by
    intro u hu vertex
    exact le_antisymm (hle _ (by omega) (by omega) vertex)
      ((hall vertex).trans (hrun.mean_mono (by omega) (by omega) vertex))
  have hbias : ∀ u < N, IsBiasStep weight (choice (t + (N - 1) + u)) (mean (t + (N - 1) + u))
      (bias (t + (N - 1) + u)) (choice (t + (N - 1) + u + 1)) := by
    intro u hu
    rcases hrun.isStep (t + (N - 1) + u) (by omega) with hm | hb
    · obtain ⟨vertex, edge, -, hlt⟩ := hm.exists_hasMeanMove
      rw [hflat u hu.le, hflat u hu.le] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hb
  have hcreate : ∀ u < N, ¬CreatesClosedWalk (choice (t + (N - 1) + u))
      (choice (t + (N - 1) + u + 1)) := by
    rintro u hu ⟨vertex, hvertex, hne⟩
    have hlt := (hbias u hu).mean_lt_of_reachesCreatedClosedWalk
      (hrun.isMeanBias _ (by omega)) (hrun.isMeanBias _ (by omega)) ⟨0, hvertex, hne⟩
    have h1 := hflat u hu.le vertex
    have h2 := hflat (u + 1) hu vertex
    rw [← add_assoc] at h2
    linarith
  have := hrun.length_le_of_isBiasStep (s := t + (N - 1)) (K := N) (by omega) hbias hcreate
  omega

/-- **A bound on the number of steps on strongly connected graphs.**  If all means of a run on a
strongly connected graph with `N` vertices lie in a finite set `S`, the run has fewer than
`(2N - 1) #S` steps. -/
theorem lt_two_mul_card_sub_one_mul [Fintype V] [Nonempty V]
    (hrun : IsRun weight choice mean bias n) (hconnected : G.IsStronglyConnected)
    (S : Finset ℝ) (hS : ∀ t ≤ n, ∀ vertex, mean t vertex ∈ S) :
    n < (2 * Fintype.card V - 1) * #S := by
  set L := 2 * Fintype.card V - 1 with hL
  have hLpos : 0 < L := by
    have := Fintype.card_pos (α := V)
    omega
  let top : ℕ → ℝ := fun t => univ.sup' univ_nonempty (mean t)
  have htop_mem : ∀ t ≤ n, top t ∈ S := fun t ht => by
    obtain ⟨vertex, -, hvertex⟩ := exists_mem_eq_sup' univ_nonempty (mean t)
    change univ.sup' univ_nonempty (mean t) ∈ S
    rw [hvertex]
    exact hS t ht vertex
  have htop_lt : ∀ t, t + L ≤ n → top t < top (t + L) := by
    intro t ht
    obtain ⟨vertex, hvertex⟩ := hrun.exists_forall_mean_lt hconnected ht
    obtain ⟨vertex', -, hvertex'⟩ := exists_mem_eq_sup' univ_nonempty (mean t)
    calc top t = mean t vertex' := hvertex'
      _ < mean (t + L) vertex := hvertex vertex'
      _ ≤ top (t + L) := le_sup' (mean (t + L)) (mem_univ vertex)
  by_contra hn
  have hn : L * #S ≤ n := not_lt.1 hn
  have hmul : ∀ j ≤ #S, j * L ≤ n := fun j hj =>
    (Nat.mul_le_mul_right L hj).trans (by rwa [mul_comm])
  have hstrict : ∀ i j, i < j → j ≤ #S → top (i * L) < top (j * L) := by
    intro i j hij hj
    have hij' : i + 1 ≤ j := hij
    induction j, hij' using Nat.le_induction with
    | base =>
      rw [Nat.succ_mul]
      exact htop_lt _ (by rw [← Nat.succ_mul]; exact hmul _ hj)
    | succ j hij ih =>
      refine (ih (by omega) (by omega)).trans ?_
      rw [Nat.succ_mul]
      exact htop_lt _ (by rw [← Nat.succ_mul]; exact hmul _ hj)
  have hinj : Set.InjOn (fun j => top (j * L)) (range (#S + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hstrict i j h (by omega)).ne hij
    · exact (hstrict j i h (by omega)).ne hij.symm
  have hcard := card_le_card_of_injOn (fun j => top (j * L)) (t := S)
    (fun j hj => htop_mem _ (hmul j (by simp only [coe_range, Set.mem_Iio] at hj; omega))) hinj
  simp at hcard

end IsRun

/-! ### Cycle means -/

variable (G weight) in
/-- The cycle means of the positional strategies of a graph: the mean weights of the simple
cycles reached by their plays. -/
def cycleMeans [Fintype V] : Set ℝ :=
  Set.range fun pair : G.PositionalStrategy × V => pair.1.cycleMean weight pair.2

variable (G weight) in
/-- A graph with finitely many edges has finitely many cycle means. -/
theorem finite_cycleMeans [Fintype V] [Finite E] : (cycleMeans G weight).Finite :=
  Set.finite_range _

/-- Every mean of a mean–bias pair is a cycle mean. -/
theorem IsMeanBias.mem_cycleMeans [Fintype V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias) (vertex : V) :
    mean vertex ∈ cycleMeans G weight :=
  ⟨(choice, vertex), (h.mean_eq_cycleMean vertex).symm⟩

/-- **Few weights give few cycle means.**  If every weight lies in a finite set `W`, a graph with
`N` vertices has at most `C(N + #W, #W)` cycle means: a cycle mean is a sum of at most `N` elements
of `W`, divided by their number. -/
theorem ncard_cycleMeans_le [Fintype V] (W : Finset ℝ) (hW : ∀ edge, weight edge ∈ W) :
    (cycleMeans G weight).ncard ≤ (Fintype.card V + #W).choose #W := by
  classical
  set N := Fintype.card V with hN
  let val : Option W → ℝ := fun o => o.elim 0 Subtype.val
  let g : Sym (Option W) N → ℝ := fun s =>
    ((s : Multiset (Option W)).map val).sum / ((N - (s : Multiset (Option W)).count none : ℕ) : ℝ)
  have hsub : cycleMeans G weight ⊆ Set.range g := by
    rintro _ ⟨⟨choice, vertex⟩, rfl⟩
    have hp : choice.cycleLength vertex ≤ N := cycleLength_le_card choice vertex
    let m : Multiset (Option W) :=
      (Multiset.range (choice.cycleLength vertex)).map
          (fun k => some ⟨weight (choice.playEdge (choice.cycleBase vertex) k), hW _⟩) +
        Multiset.replicate (N - choice.cycleLength vertex) none
    have hm : Multiset.card m = N := by
      simp only [m, Multiset.card_add, Multiset.card_map, Multiset.card_range,
        Multiset.card_replicate]
      omega
    refine ⟨Sym.mk m hm, ?_⟩
    have hcount : m.count none = N - choice.cycleLength vertex := by
      simp only [m, Multiset.count_add, Multiset.count_replicate_self]
      rw [Multiset.count_eq_zero.2 (by simp), zero_add]
    have hsum : (m.map val).sum =
        ∑ k ∈ range (choice.cycleLength vertex),
          weight (choice.playEdge (choice.cycleBase vertex) k) := by
      simp only [m, val, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Multiset.map_replicate, Multiset.sum_replicate, Function.comp_def, Option.elim_some,
        Option.elim_none, smul_zero, add_zero]
      rfl
    change (m.map val).sum / ((N - m.count none : ℕ) : ℝ) = _
    rw [hcount, hsum, Nat.sub_sub_self hp]
    rfl
  calc (cycleMeans G weight).ncard ≤ (Set.range g).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range g)
    _ ≤ (Set.univ : Set (Sym (Option W) N)).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le
    _ = (N + #W).choose #W := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
          Fintype.card_option, Fintype.card_coe,
          show #W + 1 + N - 1 = N + #W by omega, Nat.choose_symm_add]

/-- **Small integer weights give few cycle means.**  If every weight is an integer of absolute
value at most `W`, a graph with `N` vertices has at most `N (2NW + 1)` cycle means: a cycle mean
is `s / j` for a length `1 ≤ j ≤ N` and an integer `s` with `|s| ≤ jW ≤ NW`. -/
theorem ncard_cycleMeans_le_of_abs_le [Fintype V] (W : ℕ)
    (hW : ∀ edge, ∃ z : ℤ, weight edge = z ∧ |z| ≤ W) :
    (cycleMeans G weight).ncard ≤ Fintype.card V * (2 * Fintype.card V * W + 1) := by
  classical
  set N := Fintype.card V with hN
  choose z hz hzW using hW
  let g : ℕ × ℤ → ℝ := fun pair => (pair.2 : ℝ) / pair.1
  let box : Finset (ℕ × ℤ) := Icc 1 N ×ˢ Icc (-((N * W : ℕ) : ℤ)) (N * W : ℕ)
  have hsub : cycleMeans G weight ⊆ (box.image g : Set ℝ) := by
    rintro _ ⟨⟨choice, vertex⟩, rfl⟩
    have hpos := cycleLength_pos choice vertex
    have hle := cycleLength_le_card choice vertex
    let s : ℤ := ∑ k ∈ range (choice.cycleLength vertex),
      z (choice.playEdge (choice.cycleBase vertex) k)
    have hs : |s| ≤ ((N * W : ℕ) : ℤ) :=
      calc |s| ≤ ∑ k ∈ range (choice.cycleLength vertex),
            |z (choice.playEdge (choice.cycleBase vertex) k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range (choice.cycleLength vertex), (W : ℤ) := sum_le_sum fun _ _ => hzW _
        _ = ((choice.cycleLength vertex * W : ℕ) : ℤ) := by simp
        _ ≤ ((N * W : ℕ) : ℤ) := Nat.cast_le.2 (Nat.mul_le_mul_right W hle)
    refine mem_coe.2 (mem_image.2 ⟨(choice.cycleLength vertex, s), ?_, ?_⟩)
    · simp only [box, mem_product, mem_Icc]
      exact ⟨⟨hpos, hle⟩, abs_le.1 hs⟩
    · simp only [g, s, cycleMean, cycleWeight, Int.cast_sum, hz]
  calc (cycleMeans G weight).ncard ≤ (box.image g : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub (finite_toSet _)
    _ = #(box.image g) := Set.ncard_coe_finset _
    _ ≤ #box := card_image_le
    _ = N * (2 * N * W + 1) := by
        rw [card_product, Nat.card_Icc, Int.card_Icc, Nat.add_sub_cancel, mul_assoc 2 N W]
        congr 1
        omega

namespace IsRun

variable {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}

/-- The means of a run lie in the finite set of cycle means. -/
theorem mem_toFinset_cycleMeans [Fintype V] [Finite E] (hrun : IsRun weight choice mean bias n)
    {t : ℕ} (ht : t ≤ n) (vertex : V) : mean t vertex ∈ (finite_cycleMeans G weight).toFinset :=
  (Set.Finite.mem_toFinset _).2 ((hrun.isMeanBias t ht).mem_cycleMeans vertex)

/-- **A bound by the number of cycle means.**  A run on a graph with `N` vertices and `m` cycle
means has fewer than `N (N (m - 1) + 1)` steps. -/
theorem lt_card_mul_ncard [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) :
    n < Fintype.card V * (Fintype.card V * ((cycleMeans G weight).ncard - 1) + 1) := by
  have hlt := hrun.lt_card_mul _ fun t ht vertex => hrun.mem_toFinset_cycleMeans ht vertex
  rwa [← Set.ncard_eq_toFinset_card _ (finite_cycleMeans G weight)] at hlt

/-- **A bound by the number of cycle means on strongly connected graphs.**  A run on a strongly
connected graph with `N` vertices and `m` cycle means has fewer than `(2N - 1) m` steps. -/
theorem lt_two_mul_card_sub_one_mul_ncard [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (hconnected : G.IsStronglyConnected) :
    n < (2 * Fintype.card V - 1) * (cycleMeans G weight).ncard := by
  have hlt := hrun.lt_two_mul_card_sub_one_mul hconnected _
    fun t ht vertex => hrun.mem_toFinset_cycleMeans ht vertex
  rwa [← Set.ncard_eq_toFinset_card _ (finite_cycleMeans G weight)] at hlt

/-- **A bound by the number of distinct weights.**  If every weight lies in a finite set `W`, a
run on a graph with `N` vertices has fewer than `N (N (C(N + #W, #W) - 1) + 1)` steps. -/
theorem lt_card_mul_choose [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (W : Finset ℝ) (hW : ∀ edge, weight edge ∈ W) :
    n < Fintype.card V *
      (Fintype.card V * ((Fintype.card V + #W).choose #W - 1) + 1) :=
  hrun.lt_card_mul_ncard.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (ncard_cycleMeans_le W hW) 1)) 1))

/-- **A bound by the number of distinct weights on strongly connected graphs.**  If every weight
lies in a finite set `W`, a run on a strongly connected graph with `N` vertices has fewer than
`(2N - 1) C(N + #W, #W)` steps. -/
theorem lt_two_mul_card_sub_one_mul_choose [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (hconnected : G.IsStronglyConnected)
    (W : Finset ℝ) (hW : ∀ edge, weight edge ∈ W) :
    n < (2 * Fintype.card V - 1) * (Fintype.card V + #W).choose #W :=
  (hrun.lt_two_mul_card_sub_one_mul_ncard hconnected).trans_le
    (Nat.mul_le_mul_left _ (ncard_cycleMeans_le W hW))

/-- **Few weights, polynomially many steps.**  If every weight lies in a finite set `W` with at
most as many elements as there are vertices, a run on a graph with `N` vertices has fewer than
`N² (2N)^#W` steps.  So runs with `e^{cN}` steps need `Ω(N / log N)` distinct weights. -/
theorem lt_card_sq_mul_pow [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (W : Finset ℝ) (hW : ∀ edge, weight edge ∈ W)
    (hcard : #W ≤ Fintype.card V) :
    n < Fintype.card V ^ 2 * (2 * Fintype.card V) ^ #W := by
  set N := Fintype.card V with hN
  set C := (N + #W).choose #W with hC
  have hNpos : 0 < N := Fintype.card_pos
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  have hlt := hrun.lt_card_mul_choose W hW
  have hstep : N * (N * (C - 1) + 1) ≤ N ^ 2 * C := by
    calc N * (N * (C - 1) + 1) ≤ N * (N * (C - 1) + N) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hNpos _)
      _ = N ^ 2 * C := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hCpos]
          ring
  have hpow : C ≤ (2 * N) ^ #W :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  exact hlt.trans_le (hstep.trans (Nat.mul_le_mul_left _ hpow))

/-- **A bound for small integer weights.**  If every weight is an integer of absolute value at
most `W`, a run on a graph with `N` vertices has fewer than `N³ (2NW + 1)` steps. -/
theorem lt_card_mul_of_abs_le [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (W : ℕ)
    (hW : ∀ edge, ∃ z : ℤ, weight edge = z ∧ |z| ≤ W) :
    n < Fintype.card V ^ 3 * (2 * Fintype.card V * W + 1) := by
  set N := Fintype.card V with hN
  set M := N * (2 * N * W + 1) with hM
  have hNpos : 0 < N := Fintype.card_pos
  have hMpos : 0 < M := Nat.mul_pos hNpos (Nat.succ_pos _)
  have hstep : N * (N * (M - 1) + 1) ≤ N ^ 2 * M := by
    calc N * (N * (M - 1) + 1) ≤ N * (N * (M - 1) + N) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hNpos _)
      _ = N ^ 2 * M := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hMpos]
          ring
  calc n < N * (N * ((cycleMeans G weight).ncard - 1) + 1) := hrun.lt_card_mul_ncard
    _ ≤ N * (N * (M - 1) + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (ncard_cycleMeans_le_of_abs_le W hW) 1)) 1)
    _ ≤ N ^ 2 * M := hstep
    _ = N ^ 3 * (2 * N * W + 1) := by ring

/-- **Small integer weights, polynomially many steps on strongly connected graphs.**  If every
weight is an integer of absolute value at most `W`, a run on a strongly connected graph with `N`
vertices has fewer than `(2N - 1) N (2NW + 1)` steps, that is `O(W N³)` steps.  So integer
weights of `O(log N)` bits give polynomially many steps. -/
theorem lt_two_mul_card_sub_one_mul_of_abs_le [Fintype V] [Nonempty V] [Finite E]
    (hrun : IsRun weight choice mean bias n) (hconnected : G.IsStronglyConnected) (W : ℕ)
    (hW : ∀ edge, ∃ z : ℤ, weight edge = z ∧ |z| ≤ W) :
    n < (2 * Fintype.card V - 1) * (Fintype.card V * (2 * Fintype.card V * W + 1)) :=
  (hrun.lt_two_mul_card_sub_one_mul_ncard hconnected).trans_le
    (Nat.mul_le_mul_left _ (ncard_cycleMeans_le_of_abs_le W hW))

end IsRun

end Maths.HowardIteration
