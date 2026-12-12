/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.RaisedMajorants
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Attainment by raised majorants

Over complete chains on a finite graph, a Bellman fixed point is a finite join of raised
majorants and the least fixed point. At any vertex where it exceeds the least fixed point,
one of these raised majorants attains its value.

## Main results

* `Maths.Transport.exists_tightRaisedMajorant_apply_eq`: a raised majorant below a Bellman fixed
  point attains its value at a vertex where that value exceeds the least fixed point.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {Fiber : V → Type*} {T : Transport G Fiber}
variable [Finite V] [Finite E] [DecidableEq V] [∀ v : V, CompleteLinearOrder (Fiber v)]

/-- With monotone edge maps on complete chains and finitely many vertices and edges, if a
Bellman fixed point exceeds the least fixed point at a vertex, then a raised majorant at a
tight cycle vertex lies below that fixed point and attains its value at the given vertex. -/
theorem exists_tightRaisedMajorant_apply_eq (hmono : T.IsMonotone)
    {lower x : ∀ v, Fiber v} (hx : T.bellman lower x = x) (v : V)
    (hv : T.leastLaxMajorant lower v < x v) :
    ∃ p ∈ T.tightRaisedMajorants lower, p ≤ x ∧ p v = x v := by
  let IsBase (base : V) := T.IsTightCycleVertex x base ∧ T.leastLaxMajorant lower base < x base
  let raised (base : V) := T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (x base))
  have hjoin : x v = T.leastLaxMajorant lower v ⊔
      ⨆ base : {base // IsBase base}, raised base v := by
    simpa only [iSup_subtype', Pi.sup_apply, iSup_apply] using
      congrFun (eq_leastLaxMajorant_sup_iSup hmono hx) v
  cases isEmpty_or_nonempty {base // IsBase base} with
  | inl hempty =>
    have heq : x v = T.leastLaxMajorant lower v := by simpa using hjoin
    exact (hv.ne heq.symm).elim
  | inr hnonempty =>
    obtain ⟨base, hbase⟩ := exists_eq_ciSup_of_finite
      (f := fun base : {base // IsBase base} => raised base v)
    rw [← hbase] at hjoin
    have hle : raised base ≤ x := leastLaxMajorant_sup_update_le hx.le le_rfl
    refine ⟨raised base, ⟨x, hx, base.1, base.2.1, base.2.2, rfl⟩, hle, (hle v).antisymm ?_⟩
    exact (le_sup_iff.mp hjoin.le).resolve_left hv.not_ge

end Maths.Transport
