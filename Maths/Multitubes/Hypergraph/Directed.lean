/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Mathlib.Order.FixedPoints

/-!
# Monotone transport on directed hypergraphs

Each hyperedge computes one output from an indexed family of inputs. Input vertices may repeat,
and a nullary hyperedge supplies a constant. A lax section dominates every output at its target.

## Main definitions

* `Maths.HypergraphTransport` gives the incidence data and the map on every input tuple.
* `Maths.HypergraphTransport.bellman` joins prescribed lower data and the incoming outputs.
* `Maths.HypergraphTransport.ofTransport` regards an ordinary edge as having one input.

## Main results

* `Maths.HypergraphTransport.bellman_le_iff` characterizes pre-fixed points.
* `Maths.HypergraphTransport.isLeast_lfp` gives the least lax section above prescribed data.
-/

@[expose] public section

namespace Maths

/-- A directed hyperedge has one input vertex per position, one target, and a map of fibers. -/
structure HypergraphTransport (V E : Type*) (Input : E → Type*) (F : V → Type*) where
  /-- The input vertex at a position of a hyperedge. -/
  source (e : E) : Input e → V
  /-- The output vertex of a hyperedge. -/
  target : E → V
  /-- The output as a function of the tuple of input values. -/
  edgeMap (e : E) : ((i : Input e) → F (source e i)) → F (target e)

namespace HypergraphTransport

variable {V E : Type*} {I : E → Type*} {F : V → Type*} (D : HypergraphTransport V E I F)

/-- Each ordinary edge reads one input. -/
def ofTransport {G : EdgeGraph V E} (T : Transport G F) :
    HypergraphTransport V E (fun _ => Unit) F where
  source e _ := G.source e
  target := G.target
  edgeMap e x := T.edgeMap e (x ())

/-- The output contributions of a vertex family. -/
def outputs (x : ∀ v, F v) (e : E) : F (D.target e) :=
  D.edgeMap e (fun i => x (D.source e i))

/-- A lax section dominates each hyperedge output at its target. -/
def IsLaxSection [∀ v, LE (F v)] (x : ∀ v, F v) : Prop :=
  ∀ e, D.outputs x e ≤ x (D.target e)

/-- The one-input construction preserves the lax-section predicate. -/
theorem isLaxSection_ofTransport_iff [∀ v, LE (F v)] {G : EdgeGraph V E} (T : Transport G F)
    (x : ∀ v, F v) : (ofTransport T).IsLaxSection x ↔ T.IsLaxSection x := Iff.rfl

/-- Each hyperedge map is monotone in the product order on its inputs. -/
def IsMonotone [∀ v, Preorder (F v)] : Prop := ∀ e, Monotone (D.edgeMap e)

variable [∀ v, CompleteLattice (F v)]

/-- Adjoin one prescribed contribution per hyperedge at its target to the lower data. -/
def seed (lower : ∀ v, F v) (s : ∀ e, F (D.target e)) (v : V) : F v :=
  lower v ⊔ ⨆ (e : E) (h : D.target e = v), h ▸ s e

/-- A family bounds the seeded data exactly when it bounds the floors and each contribution. -/
theorem seed_le_iff {lower x : ∀ v, F v} {s : ∀ e, F (D.target e)} :
    D.seed lower s ≤ x ↔ lower ≤ x ∧ ∀ e, s e ≤ x (D.target e) := by
  constructor
  · intro h
    refine ⟨fun v => le_sup_left.trans (h v), fun e => ?_⟩
    apply le_trans _ (le_sup_right.trans (h (D.target e)))
    apply le_iSup_of_le e
    exact le_iSup (fun h : D.target e = D.target e => h ▸ s e) rfl
  · rintro ⟨hl, hs⟩ v
    refine sup_le (hl v) (iSup_le fun e => iSup_le fun h => ?_)
    subst v
    exact hs e

/-- The Bellman operator on vertex families. -/
def bellman (lower x : ∀ v, F v) := D.seed lower (D.outputs x)

/-- Bellman pre-fixed points are the lax sections above the lower data. -/
theorem bellman_le_iff {lower x : ∀ v, F v} :
    D.bellman lower x ≤ x ↔ lower ≤ x ∧ D.IsLaxSection x := D.seed_le_iff

/-- The Bellman operator bundled with its monotonicity proof. -/
def bellmanOrderHom (hm : D.IsMonotone) (lower : ∀ v, F v) : (∀ v, F v) →o (∀ v, F v) where
  toFun := D.bellman lower
  monotone' := by
    intro x y h
    obtain ⟨hl, hy⟩ := D.seed_le_iff.mp (le_refl (D.seed lower (D.outputs y)))
    exact D.seed_le_iff.mpr ⟨hl, fun e => (hm e (fun i => h (D.source e i))).trans (hy e)⟩

/-- The least Bellman fixed point is the least lax section above the lower data. -/
theorem isLeast_lfp (hm : D.IsMonotone) (lower : ∀ v, F v) :
    IsLeast {x | lower ≤ x ∧ D.IsLaxSection x} (D.bellmanOrderHom hm lower).lfp := by
  let B := D.bellmanOrderHom hm lower
  exact ⟨D.bellman_le_iff.mp B.map_lfp.le, fun _ hx => B.lfp_le (D.bellman_le_iff.mpr hx)⟩

end HypergraphTransport

end Maths
