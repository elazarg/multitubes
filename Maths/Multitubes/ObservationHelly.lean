/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.CyclePacking
public import Maths.Multitubes.ObservationBounds
public import Maths.Multitubes.GeneratorAttainment
import Maths.Graph.SimplePaths

/-!
# Coordinate bounds on max-equation solutions

In a finite graph with at most `k` vertex-disjoint simple cycles, an incompatible collection
of coordinate bounds on a solution has an incompatible subcollection of at most `k + 1`
bounds. The lower data of the max-equations stay fixed throughout. Two generators supported
on intersecting cycles can both be based at the common vertex, so they are comparable.

## Main results

* `Maths.Transport.card_antichain_tightRaisedMajorants_le` bounds the size of an antichain
  of generators by the cycle packing bound.
* `Maths.Transport.exists_infeasible_bellman_bounds` gives the Helly bound for observations.
-/

@[expose] public section

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E} {k : ℕ}

namespace Transport

variable {F : V → Type*} [∀ v, CompleteLinearOrder (F v)] {T : Transport G F}
variable {lower : ∀ v, F v}

section Generators

variable [DecidableEq V]

private theorem exists_cycle_of_generator (hm : T.IsMonotone) {p : ∀ v, F v}
    (hp : p ∈ T.tightRaisedMajorants lower) :
    ∃ b, ∃ c : G.Walk b b, c.IsSimpleCycle ∧ ∀ e ∈ c.edges, ∃ t : F (G.target e),
      p = T.leastLaxMajorant (lower ⊔ Function.update ⊥ (G.target e) t) := by
  obtain ⟨x, _, b, ⟨w, hw, htw⟩, _, rfl⟩ := hp
  obtain ⟨c, hc, hsub⟩ := w.exists_isSimpleCycle_same_base hw
  refine ⟨b, c, hc, fun e he => ?_⟩
  obtain ⟨u, v, hs⟩ := w.exists_splitAtEdge e (hsub he)
  exact ⟨x _, leastLaxMajorant_sup_update_eq_of_isTightAt hm lower (u.concat e)
    (fun f hf => htw f (by simpa [hs, or_assoc] using
      (show f ∈ (u.concat e).edges ∨ f ∈ v.edges from Or.inl hf)))
    v (fun f hf => htw f (by simp [hs, hf]))⟩

private theorem comparable_of_same_base (hm : T.IsMonotone)
    {p q : ∀ v, F v} {i j : V} (h : i = j)
    (hp : ∃ t : F i, p = T.leastLaxMajorant (lower ⊔ Function.update ⊥ i t))
    (hq : ∃ t : F j, q = T.leastLaxMajorant (lower ⊔ Function.update ⊥ j t)) :
    p ≤ q ∨ q ≤ p := by
  subst j
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact (le_total a b).imp
    (fun h => leastLaxMajorant_sup_update_mono hm lower i h)
    (fun h => leastLaxMajorant_sup_update_mono hm lower i h)

/-- Incomparable raised majorants at tight cycle vertices have vertex-disjoint witnessing
cycles, even when their witnessing fixed points are different. -/
theorem card_antichain_tightRaisedMajorants_le (hm : T.IsMonotone)
    (hk : G.CyclePackingBound k) (A : Finset (∀ v, F v))
    (hA : (↑A : Set (∀ v, F v)) ⊆ T.tightRaisedMajorants lower)
    (hanti : IsAntichain (· ≤ ·) (↑A : Set (∀ v, F v))) : A.card ≤ k := by
  let p := A.equivFin.symm
  choose base c hc hg using fun i => exists_cycle_of_generator hm (hA (p i).property)
  refine hk A.card base c hc ?_
  intro i j e he f hf h
  apply p.injective
  apply Subtype.ext
  by_contra hne
  rcases comparable_of_same_base hm h (hg i e he) (hg j f hf) with hle | hle
  · exact hanti (p i).property (p j).property hne hle
  · exact hanti (p j).property (p i).property (Ne.symm hne) hle

end Generators

/-- **Helly bound for observations.** If no solution meets the given finite list of lower
and upper observations, some subsystem of at most `k + 1` observations, including at most
one lower observation, already excludes all solutions. -/
theorem exists_infeasible_bellman_bounds [Finite V] [Finite E] (hm : T.IsMonotone)
    (hk : G.CyclePackingBound k) {L U : Finset (Σ v, F v)}
    (h : ¬ ObservationBounds.Feasible {x | T.bellman lower x = x} L U) :
    ∃ L' ⊆ L, ∃ U' ⊆ U, L'.card ≤ 1 ∧ L'.card + U'.card ≤ k + 1 ∧
      ¬ ObservationBounds.Feasible {x | T.bellman lower x = x} L' U' := by
  classical
  refine ObservationBounds.exists_infeasible_subset (b := T.leastLaxMajorant lower)
    (P := T.tightRaisedMajorants lower) (bellman_leastLaxMajorant hm lower) ?_
    (fun _ hx _ hy => isFixedPt_bellman_sup hm hx hy)
    (fun _ hp => bellman_eq_of_mem_tightRaisedMajorants hm hp)
    (fun _ hx => exists_tightRaisedMajorant_apply_eq hm hx)
    (card_antichain_tightRaisedMajorants_le hm hk) h
  intro x hx
  obtain ⟨hl, hs⟩ := bellman_le_iff.mp (show T.bellman lower x = x from hx).le
  exact leastLaxMajorant_le hl hs

end Transport

end Maths
