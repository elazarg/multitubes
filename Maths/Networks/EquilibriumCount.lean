/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.MinMaxRecovery
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Equilibrium counts from a feedback vertex set

On a finite min-max network with monotone subhomogeneous edge maps on `[0, ∞]` and a
feedback vertex set of size `k`, there are at most `3 ^ k` equilibria or their values
at one feedback vertex contain a nontrivial interval. Among equilibria finite everywhere
the same alternative holds with `2 ^ k`.
The comparison uses just one direction of the multiplicative bound between two equilibria.

## Main results

* `Maths.Transport.le_mul_of_feedback` extends a multiplicative bound on a feedback
  vertex set to the whole graph.
* `Maths.Transport.le_iff_feedback_of_finite` compares equilibria by zero and infinite
  values on the feedback set when the equilibrium set is finite.
* `Maths.Transport.equilibriumCount` gives the three-way count or an interval.
* `Maths.Transport.finiteEquilibriumCount` gives the two-way count or an interval.
-/

@[expose] public section

namespace Maths.Transport

open Subhomogeneous
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}
variable {isMax : V → Prop} {lower upper x y : V → ℝ≥0∞} [Finite E]

/-- Scaling a family by a finite factor at least one increases its min-max Bellman image
by at most the same factor. -/
theorem minMaxBellman_mul_le (hsub : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (isMax : V → Prop) (lower upper x : V → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) (ht : r ≠ ∞)
    (v : V) :
    T.minMaxBellman isMax lower upper (fun i => r * x i) v ≤
      r * T.minMaxBellman isMax lower upper x v := by
  have hconst (d : ℝ≥0∞) : d ≤ r * d := le_mul_of_one_le_left' hr
  by_cases hv : isMax v
  · rw [minMaxBellman_of_isMax hv, minMaxBellman_of_isMax hv]
    rcases bellman_eq_lower_or_exists (T := T) lower (fun i => r * x i) v with h | ⟨e, rfl, h⟩
    · rw [h]
      exact (hconst _).trans (mul_le_mul_right le_sup_left _)
    · rw [h]
      exact (hsub e r hr ht _).trans
        (mul_le_mul_right ((edgeMap_le_incomingSup x e).trans le_sup_right) _)
  · obtain ⟨o, ho⟩ := T.exists_minOptionValue_eq upper x v
    rw [← minMaxBellman_of_not_isMax (lower := lower) hv] at ho
    refine (minMaxBellman_le_minOptionValue hv _ o).trans ?_
    rw [← ho]
    rcases o with _ | ⟨e, rfl⟩
    · exact hconst _
    · exact hsub e r hr ht _

variable [Finite V] {S : Set V}

/-- A multiplicative bound on two equilibria needs to be checked only on a set meeting
every simple cycle. -/
theorem le_mul_of_feedback (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    (hx : T.minMaxBellman isMax lower upper x = x)
    (hy : T.minMaxBellman isMax lower upper y = y)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (ht : r ≠ ∞) (h : ∀ i ∈ S, x i ≤ r * y i) (v : V) :
    x v ≤ r * y v := by
  have bound := le_pow_mul_of_le_mul_minMaxBellman (isMax := isMax) (lower := lower)
    (upper := upper) (a := x) (b := y) hm hs le_rfl ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top hr ht (fun i => by rw [hx, one_mul]) (fun i => by rw [hy, one_mul])
    (fun b c hc _ edges _ _ => by
      obtain ⟨e, he, hv⟩ := hit b c hc
      exact ((edges e he).2.not_ge (h _ hv)).elim) v
  simpa using bound

private theorem scale_one_le {a b : ℝ≥0∞} (hb : b ≠ 0) (ht : b ≠ ∞) (h : b ≤ a) :
    1 ≤ a / b :=
  (ENNReal.le_div_iff_mul_le (.inl hb) (.inl ht)).2 (by simpa using h)

omit [Finite V] in
/-- If a multiplicative comparison is sharp at a positive finite coordinate, all intermediate
values occur at that coordinate. The new solution is bounded by a finite multiple of `y`. -/
theorem exists_minMaxBellman_eq_between_ratios (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hx : T.minMaxBellman isMax lower upper x = x)
    (hy : T.minMaxBellman isMax lower upper y = y)
    {i : V} (hi : y i ≠ 0) (ht : x i ≠ ∞)
    (h : ∀ j, x j ≤ x i / y i * y j) {z : ℝ≥0∞} (hz : z ∈ Set.Icc (y i) (x i)) :
    ∃ w, T.minMaxBellman isMax lower upper w = w ∧ w i = z ∧
      ∀ j, y j ≠ ∞ → w j ≠ ∞ := by
  have hz0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hi) hz.1)
  have hzt := ne_top_of_le_ne_top ht hz.2
  have hyt := ne_top_of_le_ne_top hzt hz.1
  let a := x i / z
  let b := z / y i
  have ha : 1 ≤ a := scale_one_le hz0 hzt hz.2
  have hb : 1 ≤ b := scale_one_le hi hyt hz.1
  have ha0 := ne_of_gt (zero_lt_one.trans_le ha)
  have hat : a ≠ ∞ := ENNReal.div_ne_top ht hz0
  have hbt : b ≠ ∞ := ENNReal.div_ne_top hzt hi
  let L := fun j => x j / a
  let U := fun j => b * y j
  let B := minMaxBellmanOrderHom hm isMax lower upper
  have hl : L ≤ B L := by
    intro j
    apply (ENNReal.div_le_iff ha0 hat).2
    rw [mul_comm]
    have he : (fun k => a * L k) = x := funext fun k => ENNReal.mul_div_cancel ha0 hat
    have hh := minMaxBellman_mul_le hs isMax lower upper L ha hat j
    rw [he, hx] at hh
    exact hh
  have hu : B U ≤ U := by
    intro j
    have hh := minMaxBellman_mul_le hs isMax lower upper y hb hbt j
    rw [hy] at hh
    exact hh
  have hab : a * b = x i / y i := by
    change a * (z * (y i)⁻¹) = _
    rw [← mul_assoc, show a * z = x i from ENNReal.div_mul_cancel hz0 hzt]
    rfl
  have hlu : L ≤ U := by
    intro j
    apply (ENNReal.div_le_iff ha0 hat).2
    change x j ≤ b * y j * a
    rw [mul_comm _ a, ← mul_assoc, hab]
    exact h j
  let w := B.nextFixed L hl
  have hw : w.val ≤ U := (OrderHom.const _ L ⊔ B).lfp_le (sup_le hlu hu)
  refine ⟨w.val, w.property, le_antisymm ((hw i).trans ?_) (le_trans ?_ (B.le_nextFixed hl i)),
    fun j hj => ne_top_of_le_ne_top (ENNReal.mul_ne_top hbt hj) (hw j)⟩
  · exact (ENNReal.div_mul_cancel hi hyt).le
  · exact (ENNReal.div_div_cancel (ne_of_gt ((pos_iff_ne_zero.mpr hz0).trans_le hz.2)) ht).ge

private theorem interval_of_gap (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    (hx : T.minMaxBellman isMax lower upper x = x)
    (hy : T.minMaxBellman isMax lower upper y = y)
    (hxy : ¬ x ≤ y) (htag : ∀ i ∈ S, y i < x i → y i ≠ 0 ∧ x i ≠ ∞) :
    ∃ i ∈ S, y i < x i ∧ y i ≠ 0 ∧ x i ≠ ∞ ∧ ∀ z ∈ Set.Icc (y i) (x i),
      ∃ w, T.minMaxBellman isMax lower upper w = w ∧ w i = z ∧
        ∀ j, y j ≠ ∞ → w j ≠ ∞ := by
  classical
  let D := {i | i ∈ S ∧ y i < x i}
  have hD : D.Nonempty := by
    by_contra h
    apply hxy
    intro v
    simpa using le_mul_of_feedback hm hs hit hx hy le_rfl ENNReal.one_ne_top (fun i hi => by
      rw [one_mul]
      exact le_of_not_gt fun hlt => h ⟨i, hi, hlt⟩) v
  obtain ⟨i, hi, hmax⟩ := D.toFinite.toFinset.exists_max_image (fun i => x i / y i)
    (by simpa using hD)
  obtain ⟨hiS, hlt⟩ := (Set.Finite.mem_toFinset _).mp hi
  obtain ⟨hi0, hitop⟩ := htag i hiS hlt
  have hr := scale_one_le hi0 (ne_top_of_le_ne_top hitop hlt.le) hlt.le
  have hscale : ∀ j ∈ S, x j ≤ x i / y i * y j := by
    intro j hj
    rcases le_or_gt (x j) (y j) with h | h
    · exact h.trans (le_mul_of_one_le_left' hr)
    obtain ⟨hj0, hjt⟩ := htag j hj h
    exact (ENNReal.div_le_iff hj0 (ne_top_of_le_ne_top hjt h.le)).mp
      (hmax j ((Set.Finite.mem_toFinset _).mpr ⟨hj, h⟩))
  exact ⟨i, hiS, hlt, hi0, hitop, fun _ hz =>
    exists_minMaxBellman_eq_between_ratios hm hs hx hy hi0 hitop
      (le_mul_of_feedback hm hs hit hx hy hr (ENNReal.div_ne_top hitop hi0) hscale) hz⟩

/-- When the equilibrium set is finite, the zero and infinite coordinates on a feedback
vertex set determine even the order between equilibria. -/
theorem le_iff_feedback_of_finite (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    (hx : T.minMaxBellman isMax lower upper x = x)
    (hy : T.minMaxBellman isMax lower upper y = y)
    (hf : {w | T.minMaxBellman isMax lower upper w = w}.Finite) :
    x ≤ y ↔ ∀ i ∈ S, (y i = 0 → x i = 0) ∧ (x i = ∞ → y i = ∞) := by
  constructor
  · exact fun h i _ => ⟨fun he => (le_trans (h i) he.le).antisymm bot_le,
      fun he => le_antisymm le_top (he.ge.trans (h i))⟩
  intro h
  by_contra hn
  obtain ⟨i, _, hlt, _, _, hw⟩ := interval_of_gap hm hs hit hx hy hn fun i hi hlt =>
    ⟨fun he => hlt.not_ge (((h i hi).1 he).le.trans bot_le),
      fun he => hlt.not_ge (le_top.trans ((h i hi).2 he).ge)⟩
  apply Set.Icc_infinite hlt
  refine (hf.image fun w => w i).subset ?_
  intro z hz
  obtain ⟨w, hw, hwi, _⟩ := hw z hz
  exact ⟨w, hw, hwi⟩

private theorem count_or_interval (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    {P : (V → ℝ≥0∞) → Prop}
    (hfix : ∀ x, P x → T.minMaxBellman isMax lower upper x = x)
    (hkeep : ∀ y, P y → ∀ w, T.minMaxBellman isMax lower upper w = w →
      (∀ j, y j ≠ ∞ → w j ≠ ∞) → P w)
    {n : ℕ} (tag : ℝ≥0∞ → Fin n)
    (htags : ∀ x, P x → ∀ y, P y → ∀ i ∈ S, tag (x i) = tag (y i) →
      y i < x i → y i ≠ 0 ∧ x i ≠ ∞) :
    (Finite {x // P x} ∧ Nat.card {x // P x} ≤ n ^ Nat.card S) ∨
      ∃ i ∈ S, ∃ a b : ℝ≥0∞, a < b ∧ a ≠ 0 ∧ b ≠ ∞ ∧
        ∀ z ∈ Set.Icc a b, ∃ w, P w ∧ w i = z := by
  let encode : {x // P x} → S → Fin n := fun x i => tag (x.val i.val)
  by_cases hinj : Function.Injective encode
  · left
    exact ⟨Finite.of_injective encode hinj, by
      simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective encode hinj⟩
  right
  have gap : ∃ x y : {x // P x}, encode x = encode y ∧ ¬ x.val ≤ y.val := by
    by_contra h
    apply hinj
    intro x y he
    exact Subtype.ext (le_antisymm (by_contra fun hn => h ⟨x, y, he, hn⟩)
      (by_contra fun hn => h ⟨y, x, he.symm, hn⟩))
  obtain ⟨x, y, he, hxy⟩ := gap
  obtain ⟨i, hi, hlt, ha, hb, hw⟩ := interval_of_gap hm hs hit (hfix _ x.property)
    (hfix _ y.property) hxy fun j hj =>
      htags _ x.property _ y.property j hj (congrFun he ⟨j, hj⟩)
  refine ⟨i, hi, _, _, hlt, ha, hb, fun z hz => ?_⟩
  obtain ⟨w, hw, heq, hfin⟩ := hw z hz
  exact ⟨w, hkeep _ y.property w hw hfin, heq⟩

/-- The equilibria are at most three to the power of the size of any feedback vertex set,
or their projection to one feedback vertex contains a nontrivial positive finite interval. -/
theorem equilibriumCount (hm : T.IsMonotone) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    (isMax : V → Prop) (lower upper : V → ℝ≥0∞) :
    (Finite {x // T.minMaxBellman isMax lower upper x = x} ∧
      Nat.card {x // T.minMaxBellman isMax lower upper x = x} ≤ 3 ^ Nat.card S) ∨
      ∃ i ∈ S, ∃ a b : ℝ≥0∞, a < b ∧ a ≠ 0 ∧ b ≠ ∞ ∧ ∀ z ∈ Set.Icc a b,
        ∃ w, T.minMaxBellman isMax lower upper w = w ∧ w i = z := by
  refine count_or_interval hm hs hit (fun _ h => h) (fun _ _ _ h _ => h)
    (fun t => if t = 0 then 0 else if t = ∞ then 2 else 1) ?_
  intro x _ y _ i _ he hlt
  have hx : x i ≠ 0 := ne_of_gt (bot_le.trans_lt hlt)
  have hy : y i ≠ ∞ := ne_of_lt (hlt.trans_le le_top)
  simp only [hx, hy, ↓reduceIte] at he
  constructor
  · intro h
    rw [ite_eq_left h] at he
    split at he <;> contradiction
  · intro h
    rw [ite_eq_left h] at he
    split at he <;> contradiction

/-- The finite-valued equilibria satisfy the same alternative with two choices per feedback
vertex, recording whether its value vanishes. -/
theorem finiteEquilibriumCount (hm : T.IsMonotone) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ S)
    (isMax : V → Prop) (lower upper : V → ℝ≥0∞) :
    let P := fun x => T.minMaxBellman isMax lower upper x = x ∧ ∀ j, x j ≠ ∞
    (Finite {x // P x} ∧ Nat.card {x // P x} ≤ 2 ^ Nat.card S) ∨
      ∃ i ∈ S, ∃ a b : ℝ≥0∞, a < b ∧ a ≠ 0 ∧ b ≠ ∞ ∧ ∀ z ∈ Set.Icc a b,
        ∃ w, P w ∧ w i = z := by
  intro P
  refine count_or_interval hm hs hit (fun _ h => h.1)
    (fun _ h _ hw hf => ⟨hw, fun j => hf j (h.2 j)⟩)
    (fun t => if t = 0 then 0 else 1) ?_
  intro x hx y _ i _ he hlt
  refine ⟨fun hy => ?_, hx.2 i⟩
  have hp : x i ≠ 0 := ne_of_gt (bot_le.trans_lt hlt)
  simp [hy, hp] at he

end Maths.Transport
