/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice

/-!
# Decomposition of least lax majorants over seeds

For edge maps that preserve binary joins, the least lax majorant of lower data joined with
finitely many seeds is the join of the least lax majorant of the lower data with the least
lax majorant of the data raised by each seed. If the edge maps preserve nonempty suprema,
the decomposition holds for any family of seeds. The lower data contribute even when there
are no seeds, so preservation of bottom is unnecessary.

## Main results

* `Maths.Transport.leastLaxMajorant_sup_iSup_eq_of_finite`: decomposition over finitely many
  seeds for edge maps that preserve binary joins.
* `Maths.Transport.leastLaxMajorant_sup_iSup_eq`: decomposition over arbitrary seeds for
  edge maps that preserve nonempty suprema.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
  [∀ v, CompleteLattice (F v)]

private theorem map_sup_iSup_of_finite {α β ι : Type*} [CompleteLattice α] [CompleteLattice β]
    [Finite ι] {f : α → β} (hmap : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (a : α) (q : ι → α) :
    f (a ⊔ ⨆ i, q i) = f a ⊔ ⨆ i, f (q i) := by
  classical
  let := Fintype.ofFinite ι
  simp only [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    rw [sup_left_comm a, hmap, ih, sup_left_comm (f (q i))]

private theorem leastLaxMajorant_sup_iSup_eq_of_map {ι : Sort*} (hmono : T.IsMonotone)
    (hmap : ∀ (edge : E) (a : F (G.source edge)) (q : ι → F (G.source edge)),
      T.edgeMap edge (a ⊔ ⨆ i, q i) = T.edgeMap edge a ⊔ ⨆ i, T.edgeMap edge (q i))
    (lower : ∀ v, F v) (seed : ι → ∀ v, F v) :
    T.leastLaxMajorant (lower ⊔ ⨆ i, seed i) =
      T.leastLaxMajorant lower ⊔ ⨆ i, T.leastLaxMajorant (lower ⊔ seed i) := by
  have hclosure : Monotone T.leastLaxMajorant := (leastLaxMajorantClosure hmono).monotone
  refine le_antisymm (leastLaxMajorant_le ?_ ?_) (sup_le (hclosure le_sup_left) ?_)
  · refine sup_le ((le_leastLaxMajorant lower).trans le_sup_left) (iSup_le fun i => ?_)
    exact le_sup_right.trans ((le_leastLaxMajorant (lower ⊔ seed i)).trans
      (le_sup_of_le_right (le_iSup (fun i => T.leastLaxMajorant (lower ⊔ seed i)) i)))
  · intro edge
    simp only [Pi.sup_apply, iSup_apply]
    rw [hmap]
    exact sup_le_sup (isLaxSection_leastLaxMajorant hmono lower edge)
      (iSup_mono fun i => isLaxSection_leastLaxMajorant hmono (lower ⊔ seed i) edge)
  · exact iSup_le fun i => hclosure (sup_le_sup_left (le_iSup seed i) lower)

/-- If the edge maps preserve binary joins, closing lower data raised by finitely many seeds
is the join of the original closure and the closures with each seed separately. -/
theorem leastLaxMajorant_sup_iSup_eq_of_finite {ι : Type*} [Finite ι] (hmono : T.IsMonotone)
    (hsup : ∀ (edge : E) (a b : F (G.source edge)),
      T.edgeMap edge (a ⊔ b) = T.edgeMap edge a ⊔ T.edgeMap edge b)
    (lower : ∀ v, F v) (seed : ι → ∀ v, F v) :
    T.leastLaxMajorant (lower ⊔ ⨆ i, seed i) =
      T.leastLaxMajorant lower ⊔ ⨆ i, T.leastLaxMajorant (lower ⊔ seed i) :=
  leastLaxMajorant_sup_iSup_eq_of_map hmono (fun edge => map_sup_iSup_of_finite (hsup edge))
    lower seed

/-- If the edge maps preserve nonempty suprema, the least lax majorant of lower data raised
by any family of seeds is the join of the original closure and each single-seed closure. -/
theorem leastLaxMajorant_sup_iSup_eq {ι : Sort*} (hsup : T.PreservesNonemptySSup)
    (lower : ∀ v, F v) (seed : ι → ∀ v, F v) :
    T.leastLaxMajorant (lower ⊔ ⨆ i, seed i) =
      T.leastLaxMajorant lower ⊔ ⨆ i, T.leastLaxMajorant (lower ⊔ seed i) := by
  refine leastLaxMajorant_sup_iSup_eq_of_map hsup.isMonotone (fun edge a q => ?_) lower seed
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ => rw [hsup.map_sup, hsup.map_iSup]

end Maths.Transport
