/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
import Maths.Multitubes.HolonomyGeneration

/-!
# Fixed points after raising the lower data

With monotone edge maps on complete chains, raising the lower data sends every original
Bellman fixed point to its join with the new least fixed point. Every fixed point of the raised
Bellman operator has this form. Keeping the values only at vertices where a raised fixed point
exceeds the new least fixed point gives a family dominated by its own incoming join.

## Main results

* `Maths.Transport.bellman_sup_eq_iff_exists_fixed`: the fixed points for raised lower data
  are exactly the joins of the new least fixed point with original fixed points.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
  [∀ v, CompleteLinearOrder (F v)]

/-- After raising the lower data, the Bellman fixed points are exactly the joins of the new
least fixed point with fixed points for the original lower data. -/
theorem bellman_sup_eq_iff_exists_fixed (hmono : T.IsMonotone)
    (lower request x : ∀ v, F v) :
    T.bellman (lower ⊔ request) x = x ↔
      ∃ y, T.bellman lower y = y ∧ x = T.leastLaxMajorant (lower ⊔ request) ⊔ y := by
  constructor
  · intro hx
    obtain ⟨hdata, hlax⟩ := bellman_le_iff.1 hx.le
    let least := T.leastLaxMajorant (lower ⊔ request)
    have hleast : T.bellman (lower ⊔ request) least = least :=
      bellman_leastLaxMajorant hmono _
    have hle : least ≤ x := leastLaxMajorant_le hdata hlax
    let seed (v : V) := if least v < x v then x v else ⊥
    have hxseed : x = least ⊔ seed := by
      funext v
      simp only [Pi.sup_apply, seed]
      split_ifs with hlt
      · exact (sup_eq_right.2 (hle v)).symm
      · rw [sup_bot_eq]
        exact le_antisymm (not_lt.1 hlt) (hle v)
    have hsplit : x = least ⊔ T.incomingSup seed := calc
      x = T.bellman (lower ⊔ request) x := hx.symm
      _ = T.bellman (lower ⊔ request) (least ⊔ seed) := congrArg _ hxseed
      _ = least ⊔ T.incomingSup seed := by
        rw [bellman, incomingSup_sup hmono, ← sup_assoc]
        change T.bellman (lower ⊔ request) least ⊔ T.incomingSup seed = _
        rw [hleast]
    have hsupport : seed ≤ T.incomingSup seed := by
      intro v
      by_cases hlt : least v < x v
      · have hv : x v ≤ least v ⊔ T.incomingSup seed v := congrFun hsplit v |>.le
        simpa [seed, hlt] using (le_sup_iff.1 hv).resolve_left hlt.not_ge
      · simp [seed, hlt]
    let y := T.leastLaxMajorant (lower ⊔ seed)
    have hsy : seed ≤ y := le_sup_right.trans (le_leastLaxMajorant _)
    have hyx : y ≤ x := leastLaxMajorant_le
      (sup_le (le_sup_left.trans hdata) (hxseed ▸ le_sup_right)) hlax
    exact ⟨y, bellman_leastLaxMajorant_sup_of_le_incomingSup hmono lower seed hsupport,
      le_antisymm (hxseed.le.trans (sup_le_sup_left hsy least)) (sup_le hle hyx)⟩
  · rintro ⟨y, hy, rfl⟩
    have hraised : T.bellman (lower ⊔ request) y = request ⊔ y := by
      calc
        T.bellman (lower ⊔ request) y = request ⊔ T.bellman lower y := by
          simp only [bellman]
          ac_rfl
        _ = request ⊔ y := by rw [hy]
    have hreq : request ≤ T.leastLaxMajorant (lower ⊔ request) :=
      le_sup_right.trans (le_leastLaxMajorant _)
    rw [bellman_sup hmono, bellman_leastLaxMajorant hmono, hraised, ← sup_assoc,
      sup_eq_left.2 hreq]

end Maths.Transport
