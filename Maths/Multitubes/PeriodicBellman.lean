/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ThresholdGraph
public import Maths.Graph.TimeExpansion
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Periodic points of finite Bellman operators

The time expansion at a positive period has a copy of each vertex and edge at each phase.
An edge joins its source in one phase to its target in the next phase, with the final phase
returning to the initial phase. Bellman fixed points of this transport are precisely the
periodic trajectories of the original operator.

For monotone edge maps on finite chains, the points fixed by a given positive iterate are
identified, by their trajectories, with the upward-closed sets of unforced cyclic components
of the threshold graph of the time expansion.

## Main definitions

* `Maths.EdgeGraph.timeExpansion` and `Maths.Transport.timeExpansion`: the graph and transport
  with each edge advancing the phase by one.
* `Maths.Transport.PeriodicTrajectory`: trajectories indexed by phases modulo the period.

## Main results

* `Maths.Transport.finiteBellman_timeExpansion_apply`: a round at the next phase agrees with
  an original Bellman round on the current phase.
* `Maths.Transport.timeExpansionFixedPointsOrderIso`: periodic trajectories correspond to
  Bellman fixed points of the time expansion.
* `Maths.Transport.periodicTrajectoryOrderIso`: evaluation at phase zero identifies periodic
  trajectories with the fixed points of the corresponding iterate.
* `Maths.Transport.periodicPointComponentOrderIso`: the classification of periodic points by
  upward-closed sets of unforced cyclic threshold components of the time expansion.
-/

@[expose] public section

namespace Maths

variable {V E : Type*}

namespace Transport

variable {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
variable (period : ℕ) [NeZero period]

/-- Use the original fiber and edge map at each phase of the time expansion. -/
abbrev timeExpansion (T : Transport G F) :
    Transport (G.timeExpansion period) (fun q => F q.1) where
  edgeMap e := T.edgeMap e.1

/-- Time expansion preserves monotonicity of the edge maps. -/
theorem isMonotone_timeExpansion [∀ v, Preorder (F v)] (hm : T.IsMonotone) :
    (T.timeExpansion period).IsMonotone := fun e => hm e.1

section SemilatticeSup

variable [Finite E] [∀ v, SemilatticeSup (F v)]

private theorem finiteBellman_timeExpansion_le_iff (lower : ∀ v, F v)
    (x y : ∀ q : V × Fin period, F q.1) :
    (T.timeExpansion period).finiteBellman (fun q => lower q.1) x ≤ y ↔
      ∀ t, T.finiteBellman lower (fun v => x (v, t)) ≤ fun v => y (v, t + 1) := by
  constructor
  · intro h t
    obtain ⟨hl, he⟩ := finiteBellman_le_iff.mp h
    exact finiteBellman_le_iff.mpr ⟨fun v => hl (v, t + 1), fun e => he (e, t)⟩
  · intro h
    refine finiteBellman_le_iff.mpr ⟨?_, fun e => (finiteBellman_le_iff.mp (h e.2)).2 e.1⟩
    rintro ⟨v, t⟩
    have hl : lower v ≤ y (v, t - 1 + 1) := (finiteBellman_le_iff.mp (h (t - 1))).1 v
    rwa [sub_add_cancel t (1 : Fin period)] at hl

/-- A Bellman round into the next phase uses exactly the terms of the original round at the
current phase. -/
theorem finiteBellman_timeExpansion_apply (lower : ∀ v, F v)
    (x : ∀ q : V × Fin period, F q.1) (v : V) (t : Fin period) :
    (T.timeExpansion period).finiteBellman (fun q => lower q.1) x (v, t + 1) =
      T.finiteBellman lower (fun u => x (u, t)) v := by
  let y (q : V × Fin period) := T.finiteBellman lower (fun u => x (u, q.2 - 1)) q.1
  have hy : (T.timeExpansion period).finiteBellman (fun q => lower q.1) x ≤ y := by
    apply (finiteBellman_timeExpansion_le_iff period lower x y).mpr
    intro s u
    change _ ≤ T.finiteBellman lower (fun w => x (w, s + 1 - 1)) u
    rw [add_sub_cancel_right s (1 : Fin period)]
  have hl := (finiteBellman_timeExpansion_le_iff (T := T) period lower x _).mp le_rfl t v
  refine le_antisymm ?_ hl
  have hu := hy (v, t + 1)
  change _ ≤ T.finiteBellman lower (fun w => x (w, t + 1 - 1)) v at hu
  rwa [add_sub_cancel_right t (1 : Fin period)] at hu

/-- A periodic trajectory for a Bellman operator, recording one family at each phase. -/
abbrev PeriodicTrajectory (T : Transport G F) (lower : ∀ v, F v) :=
  {x : Fin period → (∀ v, F v) // ∀ t, x (t + 1) = T.finiteBellman lower (x t)}

/-- The Bellman fixed equation of the time expansion is the periodic trajectory equation. -/
theorem timeExpansion_fixed_iff (lower : ∀ v, F v) (x : ∀ q : V × Fin period, F q.1) :
    (T.timeExpansion period).finiteBellman (fun q => lower q.1) x = x ↔
      ∀ t : Fin period, (fun v => x (v, t + 1)) = T.finiteBellman lower (fun v => x (v, t)) := by
  constructor
  · intro hx t
    funext v
    exact (congrFun hx (v, t + 1)).symm.trans
      (finiteBellman_timeExpansion_apply period lower x v t)
  · intro hx
    funext q
    obtain ⟨v, t⟩ := q
    have h := finiteBellman_timeExpansion_apply (T := T) period lower x v (t - 1)
    have heq : (T.timeExpansion period).finiteBellman (fun q => lower q.1) x (v, t - 1 + 1) =
        x (v, t - 1 + 1) := h.trans (congrFun (hx (t - 1)) v).symm
    rwa [sub_add_cancel t (1 : Fin period)] at heq

/-- The time expansion's Bellman fixed points and periodic trajectories are order isomorphic
by reading a family phase by phase. -/
noncomputable def timeExpansionFixedPointsOrderIso (T : Transport G F) (lower : ∀ v, F v) :
    {x : ∀ q : V × Fin period, F q.1 //
      (T.timeExpansion period).finiteBellman (fun q => lower q.1) x = x} ≃o
        T.PeriodicTrajectory period lower where
  toFun x := ⟨fun t v => x.val (v, t), (timeExpansion_fixed_iff period lower x.val).mp x.property⟩
  invFun x := ⟨fun q => x.val q.2 q.1, (timeExpansion_fixed_iff period lower _).mpr x.property⟩
  left_inv _ := Subtype.ext (funext fun ⟨_, _⟩ => rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := ⟨fun h q => h q.2 q.1, fun h t v => h (v, t)⟩

open Fin.NatCast in
private theorem trajectory_apply_natCast {α : Type*} {f : α → α} {x : Fin period → α}
    (hx : ∀ t, x (t + 1) = f (x t)) (n : ℕ) : x n = f^[n] (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, hx, ih, Function.iterate_succ_apply']

open Fin.NatCast in
/-- Evaluating a periodic trajectory at phase zero gives a fixed point of the Bellman iterate.
The inverse reads the successive iterates of this point at each phase. -/
noncomputable def periodicTrajectoryOrderIso (hm : T.IsMonotone) (lower : ∀ v, F v) :
    T.PeriodicTrajectory period lower ≃o
      {x // (T.finiteBellman lower)^[period] x = x} where
  toFun x := ⟨x.val 0, by
    simpa only [Fin.natCast_self] using
      (trajectory_apply_natCast period x.property period).symm⟩
  invFun x := ⟨fun t => (T.finiteBellman lower)^[t.val] x.val, fun t => by
    have hx : Function.IsPeriodicPt (T.finiteBellman lower) period x.val := x.property
    have ht : t + 1 = ((t.val + 1 : ℕ) : Fin period) := by rw [Nat.cast_succ, Fin.cast_val_eq_self]
    change (T.finiteBellman lower)^[((t + 1 : Fin period) : ℕ)] x.val =
      T.finiteBellman lower ((T.finiteBellman lower)^[t.val] x.val)
    rw [ht, Fin.val_natCast, hx.iterate_mod_apply, Function.iterate_succ_apply']⟩
  left_inv x := Subtype.ext (funext fun t => by
    simpa only [Fin.cast_val_eq_self] using (trajectory_apply_natCast period x.property t.val).symm)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {x y} := by
    change x.val 0 ≤ y.val 0 ↔ ∀ t, x.val t ≤ y.val t
    refine ⟨fun h t => ?_, fun h => h 0⟩
    have hx := trajectory_apply_natCast period x.property t.val
    have hy := trajectory_apply_natCast period y.property t.val
    simp only [Fin.cast_val_eq_self] at hx hy
    rw [hx, hy]
    exact ((monotone_finiteBellman hm lower).iterate t.val) h

end SemilatticeSup

/-- Periodic points of the Bellman operator on finite chains correspond under pointwise order
to upward-closed sets of unforced cyclic components of the threshold graph of the time
expansion. The period may be any positive multiple of a point's least period. -/
noncomputable def periodicPointComponentOrderIso [Finite V] [Finite E]
    [∀ v, LinearOrder (F v)] [∀ v, Finite (F v)] (hm : T.IsMonotone) (lower : ∀ v, F v) :
    {x // (T.finiteBellman lower)^[period] x = x} ≃o
      {U : Set ((T.timeExpansion period).thresholdGraph.UnforcedCyclicSCC
        (forcedThresholds (fun q => lower q.1))) // IsUpperSet U} :=
  (periodicTrajectoryOrderIso period hm lower).symm.trans
    ((timeExpansionFixedPointsOrderIso period T lower).symm.trans
      (thresholdComponentOrderIso (isMonotone_timeExpansion period hm) (fun q => lower q.1)))

end Transport

end Maths
