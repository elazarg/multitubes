/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.SimplePaths
public import Maths.Multitubes.Basic
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Simple loop residues and simple paths on chains

Intersect the pre-fixed point sets of all simple loops at each vertex. Choose an order-connected
component of each intersection. It suffices that every vertex-simple path have some value in
its source component whose image lies below some value in its target component. Both witnesses
may depend on the entire path. Taking minima of the source witnesses and then maxima of the
transported values gives one lax section. This uses neither endpoints nor continuity.

## Main definitions

* `Maths.Transport.loopResidue`: the common pre-fixed points of the simple loops at a vertex.

## Main results

* `Maths.Transport.exists_isLaxSection_mem_iff_simplePaths`: pathwise feasibility is sufficient
  inside order-connected domains satisfying all local simple loop residues.
* `Maths.Transport.exists_isLaxSection_iff_loopResidue_components`: feasibility is equivalent
  to compatibility of one component per vertex along every simple path.
* `Maths.Transport.exists_isLaxSection_iff_exists_ordConnected_subset`: feasibility is
  equivalent to compatibility, along every simple path, of one order-connected subset of the loop
  residue per vertex.
* `Maths.Transport.exists_isLaxSection_iff_cyclewise`: when every simple-cycle holonomy pre-fixes
  every point or none, each simple cycle may be tested alone.

## References

* R. Shostak, *Deciding linear inequalities by computing loop residues*, J. ACM 28 (1981),
  769-779, for simple loop residues in the affine case.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} [∀ v, LinearOrder (F v)]
variable (T : Transport G F)

/-- Values that satisfy the inequality obtained by composition around every simple loop. -/
def loopResidue (v : V) : Set (F v) :=
  {a | ∀ c : G.Walk v v, c.IsSimpleCycle → T.holonomy c a ≤ a}

private theorem exists_minimizer {ι α : Type*} [Finite ι] [LinearOrder α] (f : ι → α) (i₀ : ι) :
    ∃ i, ∀ j, f i ≤ f j := by
  let := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f ⟨i₀, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

variable {T}

/-- Within order-connected domains of common simple-loop pre-fixed points, existence of
separate endpoint witnesses for every simple path is equivalent to global feasibility. -/
theorem exists_isLaxSection_mem_iff_simplePaths [Finite E] (hm : T.IsMonotone)
    (D : ∀ v, Set (F v)) (hconv : ∀ v, (D v).OrdConnected)
    (hloop : ∀ v, D v ⊆ T.loopResidue v) :
    (∃ x, T.IsLaxSection x ∧ ∀ v, x v ∈ D v) ↔
      ∀ u v (w : G.Walk u v), w.visited.Nodup →
        ∃ a ∈ D u, ∃ b ∈ D v, T.walkMap w a ≤ b := by
  constructor
  · rintro ⟨x, hx, hd⟩ u v w _
    exact ⟨_, hd u, _, hd v, hx.walkMap_le hm w⟩
  intro hp
  let Out (u : V) := (v : V) × {w : G.Walk u v // w.visited.Nodup}
  let Into (v : V) := (u : V) × {w : G.Walk u v // w.visited.Nodup}
  choose a ha b hb hab using fun u (p : Out u) => hp u p.1 p.2.1 p.2.2
  choose first hfirst using fun u => exists_minimizer (a u) (⟨u, .nil, by simp⟩ : Out u)
  let seed (u : V) := a u (first u)
  let value (v : V) (p : Into v) := T.walkMap p.2.1 (seed p.1)
  choose last hlast using fun v => exists_minimizer (α := (F v)ᵒᵈ) (value v)
    (⟨v, .nil, by simp⟩ : Into v)
  let x (v : V) := value v (last v)
  have hmax {u v : V} (w : G.Walk u v) (hw : w.visited.Nodup) : T.walkMap w (seed u) ≤ x v :=
    hlast v ⟨u, w, hw⟩
  have hx (v : V) : x v ∈ D v := by
    let w := last v
    let p : Out w.1 := ⟨v, w.2⟩
    apply (hconv v).out (ha v (first v)) (hb w.1 p)
    exact ⟨hmax (.nil : G.Walk v v) (by simp),
      ((hm.walkMap w.2.1) (hfirst w.1 p)).trans (hab w.1 p)⟩
  refine ⟨x, ?_, hx⟩
  intro e
  let w := last (G.source e)
  change T.walkMap (w.2.1.concat e) (seed w.1) ≤ x (G.target e)
  rcases w.2.1.nodup_concat_or_simpleCycle e w.2.2 with hn | ⟨pre, c, hpre, hc, heq⟩
  · exact hmax _ hn
  · rw [heq, walkMap_append]
    exact ((hm.walkMap c) (hmax pre hpre)).trans (hloop _ (hx _) c hc)

/-- Choose one order-connected component of the loop residue at each vertex. The original
monotone transport has a lax section if and only if such a choice passes all simple-path
tests between the chosen components. The empty paths test their nonemptiness. -/
theorem exists_isLaxSection_iff_loopResidue_components [Finite E] (hm : T.IsMonotone) :
    (∃ x, T.IsLaxSection x) ↔ ∃ p : ∀ v, F v, ∀ u v (w : G.Walk u v), w.visited.Nodup →
      ∃ a ∈ (T.loopResidue u).ordConnectedComponent (p u),
        ∃ b ∈ (T.loopResidue v).ordConnectedComponent (p v), T.walkMap w a ≤ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h (v) : x v ∈ (T.loopResidue v).ordConnectedComponent (x v) :=
      Set.self_mem_ordConnectedComponent.2 fun c _ => hx.walkMap_le hm c
    exact ⟨x, fun u v w _ => ⟨_, h u, _, h v, hx.walkMap_le hm w⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx, _⟩ := (exists_isLaxSection_mem_iff_simplePaths hm
      (fun v => (T.loopResidue v).ordConnectedComponent (p v)) (fun _ => inferInstance)
      (fun _ => Set.ordConnectedComponent_subset)).2 hp
    exact ⟨x, hx⟩

/-- Choose one order-connected subset of the loop residue at each vertex. The original monotone
transport has a lax section if and only if some such choice passes all simple-path tests
between the chosen subsets; singletons of a lax section do. The empty paths test their
nonemptiness. -/
theorem exists_isLaxSection_iff_exists_ordConnected_subset [Finite E] (hm : T.IsMonotone) :
    (∃ x, T.IsLaxSection x) ↔ ∃ D : ∀ v, Set (F v),
      (∀ v, (D v).OrdConnected ∧ D v ⊆ T.loopResidue v) ∧
        ∀ u v (w : G.Walk u v), w.visited.Nodup → ∃ a ∈ D u, ∃ b ∈ D v, T.walkMap w a ≤ b := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => {x v}, fun v => ⟨Set.ordConnected_singleton, ?_⟩,
      fun u v w _ => ⟨_, rfl, _, rfl, hx.walkMap_le hm w⟩⟩
    rintro _ rfl c _
    exact hx.walkMap_le hm c
  · rintro ⟨D, hD, hp⟩
    obtain ⟨x, hx, _⟩ := (exists_isLaxSection_mem_iff_simplePaths hm D (fun v => (hD v).1)
      (fun v => (hD v).2)).2 hp
    exact ⟨x, hx⟩

/-- **Cyclewise test.** Suppose the holonomy of every simple cycle pre-fixes every point of its
fiber or none, as a translation of a linearly ordered group does. On nonempty chains and
finitely many edges, a monotone transport then has a lax section if and only if the holonomy of
every simple cycle has a pre-fixed point of its own: each cycle may be tested alone. -/
theorem exists_isLaxSection_iff_cyclewise [Finite E] [∀ v, Nonempty (F v)] (hm : T.IsMonotone)
    (h : ∀ v (c : G.Walk v v), c.IsSimpleCycle →
      (∀ a, T.holonomy c a ≤ a) ∨ ∀ a, ¬T.holonomy c a ≤ a) :
    (∃ x, T.IsLaxSection x) ↔
      ∀ v (c : G.Walk v v), c.IsSimpleCycle → ∃ a, T.holonomy c a ≤ a := by
  constructor
  · rintro ⟨x, hx⟩ v c _
    exact ⟨x v, hx.walkMap_le hm c⟩
  · intro hc
    refine (exists_isLaxSection_iff_exists_ordConnected_subset hm).2
      ⟨fun _ => Set.univ, fun v => ⟨Set.ordConnected_univ, fun a _ c hs => ?_⟩,
        fun u v w _ => ⟨Classical.arbitrary _, trivial, _, trivial, le_rfl⟩⟩
    obtain ⟨b, hb⟩ := hc v c hs
    exact ((h v c hs).resolve_right fun hn => hn b hb) a

end Maths.Transport
