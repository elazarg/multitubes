/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Maths.Multitubes.RaisedEquilibria

/-!
# Counting internal extensions at a fixed port tuple

Fix a visible tuple `z`. The candidate states satisfy all hidden equations at `z`.
The supply at a port is the join of the original floor and the incoming signals.
Discard candidates whose supply exceeds `z` anywhere. For the remaining candidates a
request at most `z` is sufficient exactly when it meets every deficit at equality.
The counts by deficit set and the response counts determine one another.

## Main definitions

* `Maths.PortMultiplicity.deficits` records the coordinates with insufficient supply.
* `Maths.PortMultiplicity.histogram` counts candidates by their deficit set.
* `Maths.PortMultiplicity.response` counts extensions at a specified request.

## Main results

* `Maths.PortMultiplicity.response_eq_sum` computes a count by summing over subsets.
* `Maths.PortMultiplicity.response_eq_iff` characterizes equality of all response counts.
* `Maths.Transport.ncard_raised_supply_le` bounds the number of raised solutions with
  original supply in any lower set by the number of original solutions in that set.
-/

@[expose] public section

noncomputable section

namespace Maths.PortMultiplicity

open Finset

variable {P X Y : Type*} [Fintype P] [DecidableEq P] {B : P → Type*}
  [∀ p, LinearOrder (B p)]

/-- The ports whose original supplies fall strictly below the proposed tuple. -/
def deficits (z b : ∀ p, B p) : Finset P := univ.filter fun p => b p < z p

/-- Count states with all supplies bounded by the tuple and the specified deficits. -/
def histogram (z : ∀ p, B p) (states : Finset X) (supply : X → ∀ p, B p)
    (d : Finset P) : ℕ :=
  (states.filter fun x => supply x ≤ z ∧ deficits z (supply x) = d).card

/-- Count states satisfying every port equation after adding the requested floors. -/
def response (z : ∀ p, B p) (states : Finset X) (supply : X → ∀ p, B p)
    (u : ∀ p, B p) : ℕ :=
  (states.filter fun x => ∀ p, max (supply x p) (u p) = z p).card

variable {z u : ∀ p, B p}

omit [DecidableEq P] in
/-- A request above the proposed tuple anywhere makes that tuple impossible. -/
theorem response_eq_zero (states : Finset X) (supply : X → ∀ p, B p) (hu : ¬ u ≤ z) :
    response z states supply u = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr fun x _ h => hu fun p => (le_max_right _ _).trans_eq (h p)

private theorem sum_counts (states : Finset X) (supply : X → ∀ p, B p)
    (a : Finset P) (h : ∀ b : ∀ p, B p,
      (∀ p, max (b p) (u p) = z p) ↔ b ≤ z ∧ deficits z b ⊆ a) :
    response z states supply u = ∑ d ∈ a.powerset, histogram z states supply d := by
  unfold response
  rw [card_eq_sum_card_fiberwise (f := fun x => deficits z (supply x)) (t := a.powerset)
    (fun x hx => mem_powerset.mpr ((h _).mp (mem_filter.mp hx).2).2)]
  refine sum_congr rfl fun d hd => congrArg Finset.card ?_
  ext x
  simp only [mem_filter, h]
  constructor
  · rintro ⟨⟨hx, hz, _⟩, he⟩
    exact ⟨hx, hz, he⟩
  · rintro ⟨hx, hz, he⟩
    exact ⟨⟨hx, hz, he.symm ▸ mem_powerset.mp hd⟩, he⟩

/-- A request bounded by the display supports precisely the states whose deficit sets
are subsets of the ports where the request attains the display. -/
theorem response_eq_sum (states : Finset X) (supply : X → ∀ p, B p) (hu : u ≤ z) :
    response z states supply u =
      ∑ d ∈ (univ.filter fun p => u p = z p).powerset, histogram z states supply d := by
  apply sum_counts
  intro b
  constructor
  · intro h
    refine ⟨fun p => (le_max_left _ _).trans_eq (h p), fun p hp => ?_⟩
    have hlt := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, le_antisymm (hu p)
      ((le_max_iff.mp (h p).ge).resolve_left hlt.not_ge)⟩
  · rintro ⟨hb, hd⟩ p
    refine le_antisymm (max_le (hb p) (hu p)) ?_
    rcases (hb p).eq_or_lt with he | hl
    · exact he.ge.trans (le_max_left _ _)
    · exact (mem_filter.mp (hd (mem_filter.mpr ⟨mem_univ _, hl⟩))).2.ge.trans
        (le_max_right _ _)

variable [∀ p, OrderBot (B p)]

/-- Asking for the displayed value just on a subset gives its entire subset sum.
A port at bottom can never be in a deficit set. -/
theorem response_mask (z : ∀ p, B p) (states : Finset X) (supply : X → ∀ p, B p)
    (a : Finset P) :
    response z states supply (fun p => if p ∈ a then z p else ⊥) =
      ∑ d ∈ a.powerset, histogram z states supply d := by
  apply sum_counts
  intro b
  constructor
  · intro h
    refine ⟨fun p => (le_max_left _ _).trans_eq (h p), fun p hp => ?_⟩
    by_contra hn
    have he := h p
    rw [ite_eq_right hn, max_eq_left bot_le] at he
    exact (mem_filter.mp hp).2.ne he
  · rintro ⟨hb, hd⟩ p
    split
    · exact max_eq_right (hb p)
    · next hn =>
        rw [max_eq_left bot_le]
        exact (hb p).eq_or_lt.resolve_right fun hl =>
          hn (hd (mem_filter.mpr ⟨mem_univ _, hl⟩))

omit [Fintype P] in
private theorem subset_sums_injective {f g : Finset P → ℕ}
    (h : ∀ a : Finset P, ∑ d ∈ a.powerset, f d = ∑ d ∈ a.powerset, g d) : f = g := by
  funext a
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    have he : ∑ d ∈ a.powerset.erase a, f d = ∑ d ∈ a.powerset.erase a, g d := by
      refine sum_congr rfl fun d hd => ih d ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp hd
      exact (mem_powerset.mp hm).ssubset_of_ne hne
    have ha := h a
    rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl a)),
      ← add_sum_erase _ g (mem_powerset.mpr (Subset.refl a)), he] at ha
    exact Nat.add_right_cancel ha

/-- Two pieces with possibly different internal state types give the same counts
at all requests exactly when their deficit histograms agree at the display. -/
theorem response_eq_iff (z : ∀ p, B p) (s : Finset X) (f : X → ∀ p, B p)
    (r : Finset Y) (g : Y → ∀ p, B p) :
    response z s f = response z r g ↔ histogram z s f = histogram z r g := by
  constructor
  · intro h
    apply subset_sums_injective
    intro a
    rw [← response_mask, ← response_mask, h]
  · intro h
    funext u
    by_cases hu : u ≤ z
    · rw [response_eq_sum _ _ hu, response_eq_sum _ _ hu, h]
    · rw [response_eq_zero _ _ hu, response_eq_zero _ _ hu]

end Maths.PortMultiplicity

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*}
  [∀ v, CompleteLinearOrder (F v)] {T : Transport G F}

/-- The number of raised equilibria whose original supply lies in a lower set is
bounded by the number of unforced equilibria there. One original equilibrium gives
at most one raised equilibrium by joining with the raised least solution. -/
theorem ncard_raised_supply_le (hm : T.IsMonotone) (b r : ∀ v, F v)
    {D : Set (∀ v, F v)} (hd : IsLowerSet D)
    (hf : {y | T.bellman b y = y ∧ y ∈ D}.Finite) :
    {x | T.bellman (b ⊔ r) x = x ∧ T.bellman b x ∈ D}.ncard ≤
      {y | T.bellman b y = y ∧ y ∈ D}.ncard := by
  let lift := fun y => T.leastLaxMajorant (b ⊔ r) ⊔ y
  refine le_trans (Set.ncard_le_ncard ?_ (hf.image lift)) (Set.ncard_image_le hf)
  rintro x ⟨hx, hD⟩
  obtain ⟨y, hy, he⟩ := (bellman_sup_eq_iff_exists_fixed hm b r x).mp hx
  have hyx : y ≤ x := le_sup_right.trans he.ge
  have hle : y ≤ T.bellman b x := hy.ge.trans (hm.monotone_bellman b hyx)
  exact ⟨y, ⟨hy, hd hle hD⟩, he.symm⟩

end Maths.Transport
