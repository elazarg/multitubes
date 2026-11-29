/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ConcaveBellman
public import Maths.Recursion.ConcaveMultiplier

/-!
# Tight closed walks of nonnegative Möbius networks

Let `h` be a nonnegative Möbius map (`Maths.ConcaveCrossing.IsNonnegMobius`), the holonomy of a
closed walk of a network of such maps, and let `p ≥ 0` be a fixed point of `h`.  *Condition (K)*
for `h` asks `h 0 > 0` or `h y < y` for every `y > 0`; the *strict condition (K+)* asks `h 0 > 0`
or `h' 0 < 1`.  The *multiplier* of the fixed point is `h' p`; for the holonomy of a tight closed
walk it is the product of the slopes of its edges.

**Three kinds of tight closed walks.**  Under (K):

* at a positive fixed point `p`, the first alternative of (K) holds, `h 0 > 0`, and the multiplier
  satisfies `h' p ≤ 1 - h 0 / p < 1`
  (`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_holonomyCondition`);
* at the fixed point `0`, the upper right entry of the matrix vanishes
  (`Maths.ConcaveCrossing.IsNonnegMobius.entry_01_eq_zero_of_mobius_zero_eq_zero`), the multiplier
  is the ratio of the diagonal entries, and it is at most `1`
  (`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_zero_le_one`).  The multiplier `1` occurs:
  `y ↦ y / (y + 1)` satisfies (K) with `h' 0 = 1`
  (`Maths.ConcaveCrossing.exists_holonomyCondition_deriv_mobius_zero_eq_one`).

So under (K) the multiplier of a tight closed walk is below `1` except for fixed points `0` with
multiplier `1`.  The strict condition implies (K): if `h 0 = 0` and `h' 0 < 1`, concavity, here
the bound `h y ≤ (a / d) y`, gives `h y < y` for `y > 0`
(`Maths.ConcaveCrossing.IsNonnegMobius.holonomyCondition_of_strictHolonomyCondition`); and it
excludes the multiplier `1` at `0`, so every multiplier is below `1`
(`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_strictHolonomyCondition`).

**Along a tight closed walk.**  A map that is not the zero map, `a > 0` or `b > 0`, sends positive
values to positive values (`Maths.ConcaveCrossing.IsNonnegMobius.mobius_pos_of_pos`), and a
nonnegative value to `0` only if the value is `0` and `b = 0`
(`Maths.ConcaveCrossing.IsNonnegMobius.eq_zero_of_mobius_eq_zero`); the zero map has slope `0`
(`Maths.ConcaveCrossing.deriv_mobius_eq_zero`).  Hence along a closed walk of tight edges with
nonzero maps, a nonnegative family is either positive at every edge or vanishes at every edge, and
then `b = 0` on every edge (`Maths.Transport.tightCycle_pos_or_eq_zero`).

## Main results

* `Maths.ConcaveCrossing.IsNonnegMobius.zero_lt_mobius_zero_of_holonomyCondition`,
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_holonomyCondition`: positive fixed
  points under (K).
* `Maths.ConcaveCrossing.IsNonnegMobius.entry_01_eq_zero_of_mobius_zero_eq_zero`,
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_zero_le_one`: the fixed point `0` under (K).
* `Maths.ConcaveCrossing.exists_holonomyCondition_deriv_mobius_zero_eq_one`: the multiplier `1`
  occurs under (K).
* `Maths.ConcaveCrossing.IsNonnegMobius.mobius_lt_self_of_deriv_lt_one`,
  `Maths.ConcaveCrossing.IsNonnegMobius.holonomyCondition_of_strictHolonomyCondition`,
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_strictHolonomyCondition`: (K+)
  implies (K), and every multiplier is then below `1`.
* `Maths.Transport.tightCycle_pos_or_eq_zero`: the dichotomy along a tight closed walk.

## Tags

multiplier, linear stability, Möbius transformation, linear-fractional map, tight cycle,
critical cycle, cycle condition
-/

@[expose] public section

noncomputable section

open Set

namespace Maths

namespace ConcaveCrossing

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- The value at `0` of a linear-fractional map. -/
theorem mobius_zero_eq_div (M : Matrix (Fin 2) (Fin 2) ℝ) : mobius M 0 = M 0 1 / M 1 1 := by
  simp [mobius]

/-- The zero map has slope `0` everywhere. -/
theorem deriv_mobius_eq_zero (h00 : M 0 0 = 0) (h01 : M 0 1 = 0) (x : ℝ) :
    deriv (mobius M) x = 0 := by
  have : mobius M = fun _ => 0 := by
    funext y
    simp [mobius, h00, h01]
  rw [this, deriv_const]

/-- **The multiplier `1` occurs under (K).**  The map `y ↦ y / (y + 1)` of `!![1, 0; 1, 1]` fixes
`0`, lies strictly below the diagonal on `(0, ∞)`, and has derivative `1` at `0`. -/
theorem exists_holonomyCondition_deriv_mobius_zero_eq_one :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsNonnegMobius M ∧ mobius M 0 = 0 ∧
      (∀ y > 0, mobius M y < y) ∧ deriv (mobius M) 0 = 1 := by
  have hM : IsNonnegMobius !![1, 0; 1, 1] :=
    ⟨by simp, by simp, by simp, by simp, by simp [Matrix.det_fin_two_of]⟩
  refine ⟨!![1, 0; 1, 1], hM, by simp [mobius], fun y hy => ?_, ?_⟩
  · simp only [mobius, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, add_zero]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [hM.deriv_mobius_zero (by simp)]
    simp

namespace IsNonnegMobius

variable {p : ℝ}

/-- **Positive fixed points under (K).**  At a positive fixed point, the second alternative of (K)
fails, so the map is positive at `0`. -/
theorem zero_lt_mobius_zero_of_holonomyCondition
    (hK : 0 < mobius M 0 ∨ ∀ y > 0, mobius M y < y) (hp : 0 < p) (hfix : mobius M p = p) :
    0 < mobius M 0 :=
  hK.resolve_right fun h => (h p hp).ne hfix

/-- **Multipliers at positive fixed points.**  Under (K), at a positive fixed point `p` of a
nonnegative Möbius map, the multiplier satisfies `h' p ≤ 1 - h 0 / p < 1`. -/
theorem deriv_mobius_lt_one_of_holonomyCondition (hM : IsNonnegMobius M)
    (hK : 0 < mobius M 0 ∨ ∀ y > 0, mobius M y < y) (hp : 0 < p) (hfix : mobius M p = p) :
    deriv (mobius M) p ≤ 1 - mobius M 0 / p ∧ deriv (mobius M) p < 1 := by
  have h0 := zero_lt_mobius_zero_of_holonomyCondition hK hp hfix
  have hle := hM.deriv_mobius_le hp hfix
  exact ⟨hle, hle.trans_lt (sub_lt_self _ (div_pos h0 hp))⟩

/-- **The fixed point `0`.**  A nonnegative Möbius map fixing `0` has vanishing upper
right entry. -/
theorem entry_01_eq_zero_of_mobius_zero_eq_zero (hM : IsNonnegMobius M) (h0 : mobius M 0 = 0) :
    M 0 1 = 0 := by
  rw [mobius_zero_eq_div, div_eq_zero_iff] at h0
  exact h0.resolve_right hM.pos_11.ne'

/-- **The multiplier at the fixed point `0`.**  If a nonnegative Möbius map fixes `0` and lies
strictly below the diagonal on `(0, ∞)`, its multiplier `h' 0 = a / d` at `0` is at most `1`. -/
theorem deriv_mobius_zero_le_one (hM : IsNonnegMobius M) (h0 : mobius M 0 = 0)
    (hlt : ∀ y > 0, mobius M y < y) : deriv (mobius M) 0 ≤ 1 := by
  have h01 := hM.entry_01_eq_zero_of_mobius_zero_eq_zero h0
  have hd := hM.pos_11
  have hc := hM.nonneg_10
  rw [hM.deriv_mobius_zero h01, div_le_one hd]
  refine le_of_not_gt fun hlt' => ?_
  set y := (M 0 0 - M 1 1) / (2 * (M 1 0 + 1)) with hy_def
  have hy : 0 < y := div_pos (by linarith) (by linarith)
  have hcy : M 1 0 * y < M 0 0 - M 1 1 := by
    rw [hy_def, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have := hlt y hy
  simp only [mobius, h01, add_zero] at this
  rw [div_lt_iff₀ (by nlinarith)] at this
  nlinarith

/-- **(K+) gives (K) at `0`.**  If a nonnegative Möbius map fixes `0` with multiplier below `1`
there, it lies strictly below the diagonal on `(0, ∞)`. -/
theorem mobius_lt_self_of_deriv_lt_one (hM : IsNonnegMobius M) (h0 : mobius M 0 = 0)
    (hd : deriv (mobius M) 0 < 1) {y : ℝ} (hy : 0 < y) : mobius M y < y := by
  have h01 := hM.entry_01_eq_zero_of_mobius_zero_eq_zero h0
  have hd11 := hM.pos_11
  have hc := hM.nonneg_10
  rw [hM.deriv_mobius_zero h01, div_lt_one hd11] at hd
  simp only [mobius, h01, add_zero]
  rw [div_lt_iff₀ (by nlinarith)]
  nlinarith [mul_lt_mul_of_pos_right hd hy, mul_nonneg hc (sq_nonneg y)]

/-- **(K+) implies (K).** -/
theorem holonomyCondition_of_strictHolonomyCondition (hM : IsNonnegMobius M)
    (hK : 0 < mobius M 0 ∨ deriv (mobius M) 0 < 1) :
    0 < mobius M 0 ∨ ∀ y > 0, mobius M y < y := by
  rcases hK with h | h
  · exact Or.inl h
  · rcases (hM.mapsTo (mem_Ici.2 le_rfl) : 0 ≤ mobius M 0).lt_or_eq with h0 | h0
    · exact Or.inl h0
    · exact Or.inr fun y hy => hM.mobius_lt_self_of_deriv_lt_one h0.symm h hy

/-- **(K+) excludes the multiplier `1`.**  Under (K+), at every nonnegative fixed point of a
nonnegative Möbius map the multiplier is below `1`. -/
theorem deriv_mobius_lt_one_of_strictHolonomyCondition (hM : IsNonnegMobius M)
    (hK : 0 < mobius M 0 ∨ deriv (mobius M) 0 < 1) (hp : 0 ≤ p) (hfix : mobius M p = p) :
    deriv (mobius M) p < 1 := by
  rcases hp.lt_or_eq with hp | rfl
  · exact (hM.deriv_mobius_lt_one_of_holonomyCondition
      (hM.holonomyCondition_of_strictHolonomyCondition hK) hp hfix).2
  · exact hK.resolve_left fun h => h.ne' hfix

/-- A nonnegative Möbius map other than the zero map sends positive values to positive values. -/
theorem mobius_pos_of_pos (hM : IsNonnegMobius M) (hne : 0 < M 0 0 ∨ 0 < M 0 1) {a : ℝ}
    (ha : 0 < a) : 0 < mobius M a := by
  refine div_pos ?_ (hM.denom_pos ha.le)
  rcases hne with h | h
  · nlinarith [hM.nonneg_01]
  · nlinarith [hM.nonneg_00]

/-- A nonnegative Möbius map other than the zero map vanishes at a nonnegative value only at `0`,
and then its upper right entry vanishes. -/
theorem eq_zero_of_mobius_eq_zero (hM : IsNonnegMobius M) (hne : 0 < M 0 0 ∨ 0 < M 0 1) {a : ℝ}
    (ha : 0 ≤ a) (h : mobius M a = 0) : a = 0 ∧ M 0 1 = 0 := by
  rcases ha.lt_or_eq with ha | rfl
  · exact absurd h (hM.mobius_pos_of_pos hne ha).ne'
  · exact ⟨rfl, hM.entry_01_eq_zero_of_mobius_zero_eq_zero h⟩

end IsNonnegMobius

end ConcaveCrossing

namespace Transport

open ConcaveCrossing

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ} {x : V → ℝ}

/-- Along a walk of tight edges with nonzero nonnegative Möbius maps, positivity at the start
propagates to every edge and to the finish. -/
private theorem pos_of_tight_walk (hM : ∀ edge, IsNonnegMobius (M edge)) {a c : V}
    (walk : G.Walk a c)
    (htight : ∀ edge ∈ walk.edges, mobius (M edge) (x (G.source edge)) = x (G.target edge))
    (hne : ∀ edge ∈ walk.edges, 0 < M edge 0 0 ∨ 0 < M edge 0 1) (ha : 0 < x a) :
    0 < x c ∧ ∀ edge ∈ walk.edges, 0 < x (G.source edge) := by
  induction walk with
  | nil => exact ⟨ha, by simp⟩
  | concat edge walk ih =>
      have hw := ih (fun e he => htight e (by simp [he])) (fun e he => hne e (by simp [he]))
      refine ⟨?_, fun e he => ?_⟩
      · rw [← htight edge (by simp)]
        exact (hM edge).mobius_pos_of_pos (hne edge (by simp)) hw.1
      · rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hw.2 e he
        · exact hw.1

/-- **The dichotomy along a tight closed walk.**  Let a nonnegative family be carried exactly along
every edge of a closed walk by nonnegative Möbius maps, none of them the zero map.  Then either the
family is positive at the source of every edge of the walk, or it vanishes at the source of every
edge and every edge map has `b = 0`. -/
theorem tightCycle_pos_or_eq_zero (hM : ∀ edge, IsNonnegMobius (M edge)) (hx : ∀ v, 0 ≤ x v)
    {base : V} (cycle : G.Walk base base)
    (htight : ∀ edge ∈ cycle.edges, mobius (M edge) (x (G.source edge)) = x (G.target edge))
    (hne : ∀ edge ∈ cycle.edges, 0 < M edge 0 0 ∨ 0 < M edge 0 1) :
    (∀ edge ∈ cycle.edges, 0 < x (G.source edge)) ∨
      ∀ edge ∈ cycle.edges, x (G.source edge) = 0 ∧ M edge 0 1 = 0 := by
  rcases (hx base).lt_or_eq with hb | hb
  · exact Or.inl (pos_of_tight_walk hM cycle htight hne hb).2
  · refine Or.inr fun edge he => ?_
    have hzero := cycle.forall_mem_edges_of_finish (P := fun v => x v = 0)
      (fun e he' hte => ((hM e).eq_zero_of_mobius_eq_zero (hne e he') (hx _)
        ((htight e he').trans hte)).1) hb.symm
    have ht := (hzero.2 edge he).2
    exact ⟨(hzero.2 edge he).1, ((hM edge).eq_zero_of_mobius_eq_zero (hne edge he) (hx _)
      ((htight edge he).trans ht)).2⟩

end Transport

end Maths
