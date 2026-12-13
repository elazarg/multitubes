/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Divisibility of two-port counts at equality

Consider the completions of each central state by two types of omissions or two types
of additions. The families of omissions are largest at the least central state, those
of additions at the greatest. If the first family is nonempty there, counting pairs
bounds the second family. Equality of its total with the sum of the uniform bounds
forces exactly the same choices at every central state. A fixed compatibility relation
then counts each compatible mixed pair once for every central state.

## Main results

* `Maths.TwoPortDivisibility.constant_of_saturation` forces the second family to be constant.
* `Maths.TwoPortDivisibility.dvd_mixed_count` gives a divisibility test for the mixed count.
-/

@[expose] public section

namespace Maths.TwoPortDivisibility

open Finset

variable {T X Y : Type*} [Fintype T]

/-- If both families attain their largest sets at the same state and the first
is nonempty somewhere, the total pair count bounds each second set. Attaining
this bound on average forces all the second sets to coincide. -/
theorem constant_of_saturation (a : T) (f : T → Finset X) (g : T → Finset Y) (n : ℕ)
    (hf : ∀ t, f t ⊆ f a) (hg : ∀ t, g t ⊆ g a) (hpos : 0 < ∑ t, (f t).card)
    (hpair : ∑ t, (f t).card * (g t).card ≤ n)
    (heq : ∑ t, (g t).card = Fintype.card T * n) (t : T) : g t = g a := by
  have ha : 0 < (f a).card := by
    by_contra! hn
    exact hpos.ne' (sum_eq_zero fun i _ =>
      Nat.eq_zero_of_le_zero ((card_le_card (hf i)).trans hn))
  have hbound : (g a).card ≤ n :=
    (Nat.le_mul_of_pos_left _ ha).trans
      ((single_le_sum (f := fun i => (f i).card * (g i).card)
        (fun _ _ => Nat.zero_le _) (mem_univ a)).trans hpair)
  have hsum : ∑ i, (g i).card = ∑ _i : T, n := by simpa using heq
  have hcard := (sum_eq_sum_iff_of_le (fun i _ =>
    (card_le_card (hg i)).trans hbound)).mp hsum
  exact eq_of_subset_of_card_le (hg t) (hbound.trans_eq (hcard t (mem_univ t)).symm)

variable {U V : Type*}

/-- At simultaneous saturation the number of compatible mixed pairs, counted over
all central states, is divisible by the number of central states. -/
theorem dvd_mixed_count (lo hi : T) (f : T → Finset X) (g : T → Finset Y)
    (h : T → Finset U) (k : T → Finset V) (r s : ℕ)
    (hf : ∀ t, f t ⊆ f lo) (hg : ∀ t, g t ⊆ g lo)
    (hh : ∀ t, h t ⊆ h hi) (hk : ∀ t, k t ⊆ k hi)
    (hpos : 0 < ∑ t, (f t).card) (kpos : 0 < ∑ t, (k t).card)
    (hlow : ∑ t, (f t).card * (g t).card ≤ r)
    (hhigh : ∑ t, (k t).card * (h t).card ≤ s)
    (hgeq : ∑ t, (g t).card = Fintype.card T * r)
    (hheq : ∑ t, (h t).card = Fintype.card T * s)
    (compatible : Y × U → Prop) [DecidablePred compatible] :
    Fintype.card T ∣ ∑ t, ((g t ×ˢ h t).filter compatible).card := by
  have hg' := constant_of_saturation lo f g r hf hg hpos hlow hgeq
  have hh' := constant_of_saturation hi k h s hk hh kpos hhigh hheq
  refine ⟨((g lo ×ˢ h hi).filter compatible).card, ?_⟩
  calc
    _ = ∑ _t : T, ((g lo ×ˢ h hi).filter compatible).card :=
      sum_congr rfl fun i _ => by rw [hg' i, hh' i]
    _ = _ := by simp

end Maths.TwoPortDivisibility
