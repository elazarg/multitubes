/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A precision bound for comparing Min options after a gain chain

A comparison that requires a terminal value to lie within distance one of a second option
can be lost under either direction of a relative perturbation. A gain chain makes the terminal
value large, and a sufficiently wide positive box permits at least one perturbation.

## Main results

* `Maths.one_lt_abs_mul_and_div_sub_of_chain`: both perturbations leave the interval of radius
  one around a second option when the perturbation is smaller than one and its product with
  the chain gain is at least four.
* `Maths.mul_or_div_mem_Icc_of_four_mul_le`: at least one perturbation stays in a positive box
  whose upper endpoint is at least four times its lower endpoint.
* `Maths.exists_residual_of_gain_chain`: a monotone map preserving multiplicative comparison
  has an approximate point violating a necessary condition for correct option choices.
-/

@[expose] public section

namespace Maths

/-- A chain starting at a value at least one and growing by a nonnegative factor `A`
has terminal value at least `A ^ d`. -/
theorem pow_le_of_mul_le_succ {z : ℕ → ℝ} {A : ℝ} {d : ℕ} (hA : 0 ≤ A) (hz : 1 ≤ z 0)
    (hstep : ∀ i < d, A * z i ≤ z (i + 1)) : A ^ d ≤ z d := by
  suffices h : ∀ i ≤ d, A ^ i ≤ z i from h d le_rfl
  intro i
  induction i with
  | zero => exact fun _ => by simpa only [pow_zero] using hz
  | succ i ih =>
    intro hi
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) hA).trans
      (hstep i (Nat.lt_of_succ_le hi))

/-- If two values are within distance one and the relative perturbation times the first value
is at least four, multiplying or dividing that value by `1 + r` takes it outside the interval
for `-1 < r < 1`. -/
theorem one_lt_abs_mul_and_div_sub {z u r : ℝ} (hclose : |z - u| ≤ 1)
    (hr : -1 < r) (hr1 : r < 1) (hlarge : 4 ≤ r * z) :
    1 < |z * (1 + r) - u| ∧ 1 < |z / (1 + r) - u| := by
  have hsum : 0 < 1 + r := by linarith
  have hmove : 2 < z - z / (1 + r) := by
    calc
      2 < (r * z) / (1 + r) := (lt_div_iff₀ hsum).mpr (by linarith)
      _ = z - z / (1 + r) := by
        apply (div_eq_iff hsum.ne').mpr
        rw [sub_mul, div_mul_cancel₀ _ hsum.ne']
        ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  constructor
  · exact (show 1 < z * (1 + r) - u by nlinarith).trans_le (le_abs_self _)
  · exact (show 1 < -(z / (1 + r) - u) by linarith).trans_le (neg_le_abs _)

/-- A chain of length `d` makes each of the two relative perturbations separate the terminal
value by more than one from an option originally within distance one. -/
theorem one_lt_abs_mul_and_div_sub_of_chain {z : ℕ → ℝ} {A u r : ℝ} {d : ℕ}
    (hA : 0 ≤ A) (hz : 1 ≤ z 0) (hstep : ∀ i < d, A * z i ≤ z (i + 1))
    (hclose : |z d - u| ≤ 1) (hr1 : r < 1) (hlarge : 4 ≤ r * A ^ d) :
    1 < |z d * (1 + r) - u| ∧ 1 < |z d / (1 + r) - u| := by
  have hr : 0 ≤ r := by
    by_contra! hneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (pow_nonneg hA d)]
  exact one_lt_abs_mul_and_div_sub hclose (by linarith) hr1
    (hlarge.trans (mul_le_mul_of_nonneg_left (pow_le_of_mul_le_succ hA hz hstep) hr))

/-- A box whose endpoints can accommodate two factors of `1 + r` permits one of the two
perturbations of any nonnegative value in the box. -/
theorem mul_or_div_mem_Icc {z lo hi r : ℝ} (hz0 : 0 ≤ z) (hz : z ∈ Set.Icc lo hi)
    (hr : 0 ≤ r) (hwide : lo * (1 + r) ^ 2 ≤ hi) :
    z * (1 + r) ∈ Set.Icc lo hi ∨ z / (1 + r) ∈ Set.Icc lo hi := by
  have hs : 1 ≤ 1 + r := by linarith
  have hs0 : 0 < 1 + r := zero_lt_one.trans_le hs
  by_cases hdiv : lo ≤ z / (1 + r)
  · exact Or.inr ⟨hdiv, (div_le_self hz0 hs).trans hz.2⟩
  · have hlt : z < lo * (1 + r) := (div_lt_iff₀ hs0).mp (lt_of_not_ge hdiv)
    refine Or.inl ⟨hz.1.trans (le_mul_of_one_le_right hz0 hs), ?_⟩
    exact (mul_le_mul_of_nonneg_right hlt.le hs0.le).trans
      (by simpa only [pow_two, mul_assoc] using hwide)

/-- For `0 ≤ r ≤ 1`, a box with upper endpoint at least four times its nonnegative lower
endpoint permits one of the two relative perturbations. -/
theorem mul_or_div_mem_Icc_of_four_mul_le {z lo hi r : ℝ} (hlo : 0 ≤ lo) (hz : z ∈ Set.Icc lo hi)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hwide : 4 * lo ≤ hi) :
    z * (1 + r) ∈ Set.Icc lo hi ∨ z / (1 + r) ∈ Set.Icc lo hi := by
  apply mul_or_div_mem_Icc (hlo.trans hz.1) hz hr
  have hsq : (1 + r) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ lo * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hlo
    _ = 4 * lo := by ring
    _ ≤ hi := hwide

/-- A gain chain and two competing options obstruct uniform recovery on a box. Any
point satisfying `good` must grow along the chain and keep its final coordinate within one
of a multiple of a different coordinate. If the final coordinate has room to vary and the
chain gain is large, a monotone map preserving comparison by `1 + r` and admitting a fixed
point in the box has a point with residual factor `1 + r` failing `good`. -/
theorem exists_residual_of_gain_chain {V : Type*} {F : (V → ℝ) → V → ℝ}
    {lo hi x : V → ℝ} {r A g : ℝ} {d : ℕ} {v : ℕ → V} {j : V}
    (good : (V → ℝ) → Prop) (hx : x ∈ Set.Icc lo hi) (hfix : F x = x)
    (hlo : ∀ i, 0 ≤ lo i) (hwide : 4 * lo (v d) ≤ hi (v d))
    (hm : MonotoneOn F (Set.Icc lo hi))
    (hs : ∀ u ∈ Set.Icc lo hi, ∀ w ∈ Set.Icc lo hi,
      (∀ i, u i ≤ w i * (1 + r)) → ∀ i, F u i ≤ F w i * (1 + r))
    (ha : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1) (hlarge : 4 ≤ r * A ^ d) (hj : j ≠ v d)
    (hgood : ∀ y, good y → 1 ≤ y (v 0) ∧ (∀ i < d, A * y (v i) ≤ y (v (i + 1))) ∧
      |y (v d) - g * y j| ≤ 1) :
    ∃ y ∈ Set.Icc lo hi, ¬ good y ∧
      ∀ i, y i ≤ F y i * (1 + r) ∧ F y i ≤ y i * (1 + r) := by
  classical
  have hr' : 1 ≤ 1 + r := by linarith
  have hp : 0 < 1 + r := zero_lt_one.trans_le hr'
  have hxx (i : V) := le_mul_of_one_le_right ((hlo i).trans (hx.1 i)) hr'
  by_cases hg : good x
  · obtain ⟨h0, hstep, hclose⟩ := hgood x hg
    have hbad := one_lt_abs_mul_and_div_sub_of_chain (z := fun i => x (v i))
      ha h0 hstep hclose hr1 hlarge
    let y (t : ℝ) (i : V) := if i = v d then t else x i
    have hbox (t : ℝ) (ht : t ∈ Set.Icc (lo (v d)) (hi (v d))) : y t ∈ Set.Icc lo hi := by
      constructor
      · intro i
        by_cases h : i = v d
        · subst i
          simpa [y] using ht.1
        · simpa [y, h] using hx.1 i
      · intro i
        by_cases h : i = v d
        · subst i
          simpa [y] using ht.2
        · simpa [y, h] using hx.2 i
    have hfail (t : ℝ) (ht : 1 < |t - g * x j|) : ¬ good (y t) := by
      intro h
      exact ht.not_ge (by simpa [y, hj] using (hgood _ h).2.2)
    rcases mul_or_div_mem_Icc_of_four_mul_le (hlo _) ⟨hx.1 _, hx.2 _⟩ hr hr1.le hwide
      with hu | hl
    · let u := y (x (v d) * (1 + r))
      have hxu : x ≤ u := by
        intro i
        by_cases h : i = v d <;> simp [u, y, h, hxx]
      have hu' : ∀ i, u i ≤ x i * (1 + r) := by
        intro i
        by_cases h : i = v d <;> simp [u, y, h, hxx]
      have hfu := hm hx (hbox _ hu) hxu
      have huf := hs u (hbox _ hu) x hx hu'
      rw [hfix] at hfu huf
      exact ⟨u, hbox _ hu, hfail _ hbad.1, fun i =>
        ⟨(hu' i).trans (mul_le_mul_of_nonneg_right (hfu i) hp.le),
          (huf i).trans (mul_le_mul_of_nonneg_right (hxu i) hp.le)⟩⟩
    · let u := y (x (v d) / (1 + r))
      have hux : u ≤ x := by
        intro i
        by_cases h : i = v d
        · subst i
          simpa [u, y] using div_le_self ((hlo (v d)).trans (hx.1 _)) hr'
        · simp [u, y, h]
      have hu' : ∀ i, x i ≤ u i * (1 + r) := by
        intro i
        by_cases h : i = v d <;> simp [u, y, h, hxx, hp.ne']
      have hfu := hm (hbox _ hl) hx hux
      have huf := hs x hx u (hbox _ hl) hu'
      rw [hfix] at hfu huf
      exact ⟨u, hbox _ hl, hfail _ hbad.2, fun i =>
        ⟨(hux i).trans (huf i), (hfu i).trans (hu' i)⟩⟩
  exact ⟨x, hx, hg, fun i => by rw [hfix]; exact ⟨hxx i, hxx i⟩⟩

end Maths
