/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.RaisedMajorants

/-!
# Distributivity of Bellman fixed points

For monotone max-coupled networks on complete chains with finitely many vertices and edges,
the Bellman fixed points form a distributive lattice. The join is coordinatewise and the meet
is the greatest fixed point below the coordinatewise meet. Every fixed point is a finite join
of join-prime raised majorants, even when the set of all raised majorants at tight cycle
vertices is infinite.

## Main definitions

* `Maths.Transport.fixedPointsDistribLattice`: the distributive lattice of Bellman fixed
  points under the coordinatewise order.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {Fiber : V → Type*} {T : Transport G Fiber}
variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)] [Finite V] [Finite E]

/-- Bellman fixed points of a monotone max-coupled network on complete chains with finitely many
vertices and edges form a distributive lattice. The join is coordinatewise and the meet is the
greatest fixed point below the coordinatewise meet. -/
noncomputable abbrev fixedPointsDistribLattice (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) : DistribLattice {y // T.bellman lower y = y} := by
  classical
  let meet : SemilatticeInf {y // T.bellman lower y = y} :=
    inferInstanceAs (SemilatticeInf (Function.fixedPoints (bellmanOrderHom hmono lower)))
  letI : Lattice {y // T.bellman lower y = y} :=
    { fixedPointsSemilatticeSup hmono lower, meet with }
  letI := fixedPointsOrderBot hmono lower
  refine DistribLattice.ofInfSupLe fun a b c => ?_
  obtain ⟨s, hs, hsup⟩ := exists_finset_sup_eq hmono (a ⊓ (b ⊔ c))
  rw [← hsup]
  refine Finset.sup_le fun g hg => ?_
  have hle : g ≤ a ⊓ (b ⊔ c) := hsup ▸ Finset.le_sup (f := id) hg
  have hprime := supPrime_of_mem_tightRaisedMajorants hmono g (hs hg)
  rcases hprime.le_sup.mp (hle.trans inf_le_right) with hb | hc
  · exact le_sup_of_le_left (le_inf (hle.trans inf_le_left) hb)
  · exact le_sup_of_le_right (le_inf (hle.trans inf_le_left) hc)

end Maths.Transport
