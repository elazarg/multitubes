/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Rooted lax sections of order isomorphisms

In a strongly connected graph, a return walk bounds the values arriving along all walks
from a root. Conditional completeness therefore suffices to extend a prescribed root value.

## Main results

* `Maths.Transport.exists_isLaxSection_iff_holonomy_le_of_orderIso`: a root value extends
  exactly when it is a common pre-fixed point of all holonomies based there.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*}
variable [∀ v, ConditionallyCompleteLattice (F v)]
variable {T : Transport G F}

/-- A return walk bounds every outward walk when its composite with each is pre-fixed
at the root. Order isomorphisms along the edges preserve the bounded rooted suprema. -/
theorem exists_isLaxSection_iff_holonomy_le_of_orderIso
    (iso : ∀ e, F (G.source e) ≃o F (G.target e)) (hedge : ∀ e, T.edgeMap e = iso e)
    (hconn : G.IsStronglyConnected) {base : V} (p : F base) :
    (∃ x, T.IsLaxSection x ∧ x base = p) ↔ ∀ c : G.Walk base base, T.holonomy c p ≤ p := by
  have hm : T.IsMonotone := fun e => hedge e ▸ (iso e).monotone
  constructor
  · rintro ⟨x, hx, rfl⟩ c
    exact hx.walkMap_le hm c
  intro hc
  let values (v : V) := Set.range fun w : G.Walk base v => T.walkMap w p
  have hne (v : V) : (values v).Nonempty :=
    (hconn base v).elim fun w => ⟨_, w, rfl⟩
  have hiso {u v : V} (w : G.Walk u v) : ∃ f : F u ≃o F v, T.walkMap w = f := by
    induction w with
    | nil => exact ⟨OrderIso.refl _, rfl⟩
    | concat e w ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨f.trans (iso e), funext fun t => by simp [hf, hedge]⟩
  have hbdd (v : V) : BddAbove (values v) := by
    obtain ⟨r⟩ := hconn v base
    obtain ⟨f, hf⟩ := hiso r
    refine ⟨f.symm p, ?_⟩
    rintro _ ⟨w, rfl⟩
    apply f.le_symm_apply.mpr
    simpa [holonomy, walkMap_append, hf] using hc (w.append r)
  refine ⟨fun v => sSup (values v), ?_, ?_⟩
  · intro e
    rw [hedge, (iso e).map_csSup' (hne _) (hbdd _)]
    apply csSup_le ((hne _).image _)
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    apply le_csSup (hbdd _)
    exact ⟨w.concat e, by simp [hedge]⟩
  · apply le_antisymm (csSup_le (hne _) ?_)
    · exact le_csSup (hbdd _) ⟨.nil, rfl⟩
    · rintro _ ⟨w, rfl⟩
      exact hc w

end Maths.Transport
