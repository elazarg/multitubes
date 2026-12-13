/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryEquilibria

/-!
# Hidden chain values as lower data

A transport can be extended by hidden vertices with identity self-loops, bottom lower data,
and monotone maps to the visible fibers. The hidden values are free at a Bellman fixed point.
For each choice of hidden values, their outputs enter the visible equations as additional
lower data. If the outputs at bottom are dominated by the initial lower data, the extension
preserves the visible boundary closure.

## Main definitions

* `Maths.Transport.withOptionalChains` adds the hidden modes to the transport.

## Main results

* `Maths.Transport.bellman_withOptionalChains_eq_iff` eliminates the hidden equations.
* `Maths.Transport.portEquilibria_withOptionalChains` projects the fixed points.
* `Maths.Transport.boundaryClosure_withOptionalChains` preserves the visible closure.
-/

@[expose] public section

namespace Maths.Transport

universe uF

variable {P E H : Type*}

/-- The visible graph, identity-loop slots on the hidden vertices, and slots from each
hidden vertex to each visible vertex. -/
abbrev optionalChainGraph (G : EdgeGraph P E) (H : Type*) :
    EdgeGraph (P ⊕ H) (E ⊕ H ⊕ (H × P)) where
  source := Sum.elim (fun e => .inl (G.source e)) (Sum.elim Sum.inr fun e => .inr e.1)
  target := Sum.elim (fun e => .inl (G.target e)) (Sum.elim Sum.inr fun e => .inl e.2)

/-- The original fiber on each side of the extended graph. -/
abbrev optionalChainFiber (F : P → Type uF) (K : H → Type uF) : P ⊕ H → Type uF
  | .inl p => F p
  | .inr h => K h

variable {G : EdgeGraph P E} {F : P → Type uF} {K : H → Type uF}

/-- Combine visible and hidden families at their respective vertices. -/
def optionalChainFamily (z : ∀ p, F p) (y : ∀ h, K h) : ∀ v, optionalChainFiber F K v
  | .inl p => z p
  | .inr h => y h

variable [∀ p, CompleteLinearOrder (F p)] [∀ h, CompleteLinearOrder (K h)]

/-- Each extended fiber carries its original complete linear order. -/
instance optionalChainFiberCompleteLinearOrder (v : P ⊕ H) :
    CompleteLinearOrder (optionalChainFiber F K v) :=
  match v with
  | .inl p => inferInstanceAs (CompleteLinearOrder (F p))
  | .inr h => inferInstanceAs (CompleteLinearOrder (K h))

variable (T : Transport G F) (emit : ∀ h, K h →o (∀ p, F p))

/-- Extend the transport by hidden identity loops with monotone outputs to the visible fibers. -/
def withOptionalChains : Transport (optionalChainGraph G H) (optionalChainFiber F K) where
  edgeMap
    | .inl e => T.edgeMap e
    | .inr (.inl _) => id
    | .inr (.inr (h, p)) => fun x => emit h x p

/-- A monotone visible transport gives a monotone extension. -/
theorem isMonotone_withOptionalChains (hmono : T.IsMonotone) :
    (T.withOptionalChains emit).IsMonotone := by
  rintro (e | h | ⟨h, p⟩)
  · exact hmono e
  · exact monotone_id
  · exact fun _ _ hxy => (emit h).monotone hxy p

private theorem incomingSup_withOptionalChains (z : ∀ p, F p) (y : ∀ h, K h) :
    (T.withOptionalChains emit).incomingSup (optionalChainFamily z y) =
      optionalChainFamily (T.incomingSup z ⊔ ⨆ h, emit h (y h)) y := by
  apply le_antisymm
  · apply incomingSup_le_iff.mpr
    rintro (e | h | ⟨h, p⟩)
    · exact (T.edgeMap_le_incomingSup z e).trans le_sup_left
    · exact le_rfl
    · exact ((le_iSup (fun h => emit h (y h)) h) p).trans le_sup_right
  · rintro (p | h)
    · change (T.incomingSup z ⊔ ⨆ h, emit h (y h)) p ≤ _
      rw [Pi.sup_apply, iSup_apply]
      refine sup_le ?_ (iSup_le fun h => ?_)
      · apply iSup_le
        rintro ⟨e, he⟩
        subst p
        exact (T.withOptionalChains emit).edgeMap_le_incomingSup
          (optionalChainFamily z y) (.inl e)
      · exact (T.withOptionalChains emit).edgeMap_le_incomingSup
          (optionalChainFamily z y) (.inr (.inr (h, p)))
    · exact (T.withOptionalChains emit).edgeMap_le_incomingSup
        (optionalChainFamily z y) (.inr (.inl h))

/-- The hidden values stay fixed and their outputs enter the visible Bellman operator as
additional lower data. -/
theorem bellman_withOptionalChains (lower z : ∀ p, F p) (y : ∀ h, K h) :
    (T.withOptionalChains emit).bellman (optionalChainFamily lower (⊥ : ∀ h, K h))
      (optionalChainFamily z y) =
        optionalChainFamily (T.bellman (lower ⊔ ⨆ h, emit h (y h)) z) y := by
  rw [bellman, incomingSup_withOptionalChains]
  funext v
  cases v with
  | inl p =>
    change lower p ⊔ (T.incomingSup z p ⊔ (⨆ h, emit h (y h)) p) =
      (lower p ⊔ (⨆ h, emit h (y h)) p) ⊔ T.incomingSup z p
    ac_rfl
  | inr h => exact bot_sup_eq _

/-- A pair of visible and hidden families is fixed exactly when the visible family is fixed
with the chosen hidden outputs added to the lower data. -/
theorem bellman_withOptionalChains_eq_iff (lower z : ∀ p, F p) (y : ∀ h, K h) :
    (T.withOptionalChains emit).bellman (optionalChainFamily lower (⊥ : ∀ h, K h))
      (optionalChainFamily z y) = optionalChainFamily z y ↔
        T.bellman (lower ⊔ ⨆ h, emit h (y h)) z = z := by
  rw [bellman_withOptionalChains]
  exact ⟨fun h => funext fun p => congrFun h (.inl p), fun h => by rw [h]⟩

/-- The projected equilibria are precisely the visible families fixed with some choice of
hidden outputs added to the lower data. -/
theorem portEquilibria_withOptionalChains (lower : ∀ p, F p) :
    (T.withOptionalChains emit).portEquilibria (optionalChainFamily lower (⊥ : ∀ h, K h))
      Sum.inl = {z | ∃ y : ∀ h, K h, T.bellman (lower ⊔ ⨆ h, emit h (y h)) z = z} := by
  ext z
  constructor
  · rintro ⟨x, hx, hp⟩
    let y : ∀ h, K h := fun h => x (.inr h)
    have he : optionalChainFamily z y = x := by
      funext v
      rcases v with p | h
      · exact (hp p).symm
      · rfl
    refine ⟨y, (T.bellman_withOptionalChains_eq_iff emit lower z y).mp ?_⟩
    rwa [he]
  · rintro ⟨y, hy⟩
    exact ⟨optionalChainFamily z y,
      (T.bellman_withOptionalChains_eq_iff emit lower z y).mpr hy, fun _ => rfl⟩

/-- If the hidden outputs at bottom lie below the visible lower data, adding the hidden
vertices preserves the visible boundary closure. -/
theorem boundaryClosure_withOptionalChains [DecidableEq P] [DecidableEq H]
    (hmono : T.IsMonotone) (lower : ∀ p, F p) (hbot : ∀ h, emit h ⊥ ≤ lower) :
    (T.withOptionalChains emit).boundaryClosure (T.isMonotone_withOptionalChains emit hmono)
      (optionalChainFamily lower (⊥ : ∀ h, K h)) Sum.inl = T.boundaryClosure hmono lower id := by
  let C := (T.withOptionalChains emit).boundaryClosure
    (T.isMonotone_withOptionalChains emit hmono) (optionalChainFamily lower (⊥ : ∀ h, K h)) Sum.inl
  let D := T.boundaryClosure hmono lower id
  have hclosed (z : ∀ p, F p) : C.IsClosed z ↔ D.IsClosed z := by
    dsimp only [C, D]
    rw [isClosed_boundaryClosure_iff, isClosed_boundaryClosure_iff]
    constructor
    · rintro ⟨x, hl, hx, hp⟩
      refine ⟨fun p => x (.inl p), fun p => hl (.inl p), ?_, hp⟩
      intro e
      exact hx (.inl e)
    · rintro ⟨x, hl, hx, hp⟩
      refine ⟨optionalChainFamily x (⊥ : ∀ h, K h), ?_, ?_, hp⟩
      · rintro (p | h)
        · exact hl p
        · exact le_rfl
      · rintro (e | h | ⟨h, p⟩)
        · exact hx e
        · exact le_rfl
        · exact ((hbot h) p).trans (hl p)
  apply ClosureOperator.ext C D
  intro z
  exact le_antisymm (C.closure_min (D.le_closure z) ((hclosed _).2 (D.isClosed_closure z)))
    (D.closure_min (C.le_closure z) ((hclosed _).1 (C.isClosed_closure z)))

end Maths.Transport
