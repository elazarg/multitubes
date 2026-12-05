/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.FiniteBellman
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Reconstruction from jointly supporting edges

Several incomparable incoming contributions may jointly determine a vertex value. If their
join with the lower bound is the required value, a comparison failure must propagate back
through at least one of the chosen edges. On a finite edge set, such a failure reaches a cycle.

## Main definitions

* `Maths.Transport.IsJointSupport`: at each vertex the lower bound and the selected incoming
  contributions have the family value as their least upper bound.

## Main results

* `Maths.Transport.IsJointSupport.isLeast_of_meets_cycles`: a lax section is the least one
  above its lower bounds and its values on a set meeting every cycle of its supporting edges.
* `Maths.Transport.isJointSupport_iff_bellman_restrictEdges`: on complete lattices, support
  is precisely preservation of the Bellman equation when the other edges are discarded.
* `Maths.Transport.IsJointSupport.iterate_bellman_of_meets_cycles`: seeding one vertex on
  each supported cycle recovers the original solution in at most one Bellman round per edge.
  `Maths.Transport.IsJointSupport.iterate_finiteBellman_of_meets_cycles` needs only finite joins.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}

section Preorder

variable [∀ v, Preorder (F v)]

/-- The lower bound and the contributions of the selected incoming edges jointly generate
each value as a least upper bound. -/
def IsJointSupport (T : Transport G F) (lower x : ∀ v, F v) (edges : Set E) : Prop :=
  ∀ v, IsLUB (insert (lower v) {t | ∃ (e : E) (_ : e ∈ edges) (h : G.target e = v),
    fiberCast F h (T.edgeMap e (x (G.source e))) = t}) (x v)

variable {lower x : ∀ v, F v} {edges : Set E}

/-- A candidate upper bound below the required join must miss at least one selected
contribution if it dominates the lower data. -/
theorem IsJointSupport.exists_edge_of_not_le (hs : T.IsJointSupport lower x edges)
    {v : V} {bound : F v} (hl : lower v ≤ bound) (hb : ¬ x v ≤ bound) :
    ∃ (e : E) (_ : e ∈ edges) (h : G.target e = v),
      ¬ fiberCast F h (T.edgeMap e (x (G.source e))) ≤ bound := by
  contrapose! hb
  apply (hs v).2
  rintro _ (rfl | ⟨e, he, h, rfl⟩)
  · exact hl
  · exact hb e he h

/-- A lax section with joint support is the least lax section above the lower bounds and its
own values on any set of vertices meeting every nonempty supported closed walk. -/
theorem IsJointSupport.isLeast_of_meets_cycles [Finite E] (hs : T.IsJointSupport lower x edges)
    (hmono : T.IsMonotone) (hx : T.IsLaxSection x) {cut : Set V}
    (hcut : ∀ (b : V) (c : G.Walk b b), 0 < c.length → (∀ e ∈ c.edges, e ∈ edges) →
      ∃ e ∈ c.edges, G.target e ∈ cut) :
    IsLeast {y | lower ≤ y ∧ T.IsLaxSection y ∧ ∀ v ∈ cut, x v ≤ y v} x := by
  refine ⟨⟨fun v => (hs v).1 (Set.mem_insert _ _), hx, fun _ _ => le_rfl⟩, ?_⟩
  rintro y ⟨hl, hy, hc⟩ v
  by_contra hv
  let bad (v : V) := ¬ x v ≤ y v
  have step (u : V) (hu : bad u) :
      ∃ e, G.target e = u ∧ (e ∈ edges ∧ G.target e ∉ cut) ∧ bad (G.source e) := by
    obtain ⟨e, he, rfl, hb⟩ := hs.exists_edge_of_not_le (hl u) hu
    exact ⟨e, rfl, ⟨he, fun h => hu (hc _ h)⟩, fun h => hb ((hmono e h).trans (hy e))⟩
  obtain ⟨b, _, c, hpos, hgood⟩ := G.exists_closedWalk_of_forall_exists_incoming step hv
  obtain ⟨e, he, hmem⟩ := hcut b c hpos fun e he => (hgood e he).1
  exact (hgood e he).2 hmem

/-- On a finite edge set, every joint support contains an inclusion-minimal joint support. -/
theorem IsJointSupport.exists_minimal [Finite E] (hs : T.IsJointSupport lower x edges) :
    ∃ s ⊆ edges, Minimal (T.IsJointSupport lower x) s := by
  let candidates := {s | s ⊆ edges ∧ T.IsJointSupport lower x s}
  obtain ⟨s, ⟨hsub, hsup⟩, hmin⟩ := candidates.toFinite.exists_minimal ⟨edges, Set.Subset.rfl, hs⟩
  exact ⟨s, hsub, hsup, fun t ht hts => hmin ⟨hts.trans hsub, ht⟩ hts⟩

end Preorder

/-- All edges jointly support a family exactly when it solves the finite Bellman equations.
In particular every solution has a minimal joint support on a finite-edge graph. -/
theorem isJointSupport_univ_iff [Finite E] [∀ v, SemilatticeSup (F v)] (lower x : ∀ v, F v) :
    T.IsJointSupport lower x Set.univ ↔ T.finiteBellman lower x = x := by
  have h (v : V) : IsLUB (insert (lower v) {t | ∃ (e : E) (_ : e ∈ (Set.univ : Set E))
      (he : G.target e = v), fiberCast F he (T.edgeMap e (x (G.source e))) = t})
      (T.finiteBellman lower x v) := by
    have ht := (finiteBellman_apply_le_iff (T := T) lower x v _).1 le_rfl
    constructor
    · rintro _ (rfl | ⟨e, _, he, rfl⟩)
      · exact ht.1
      · exact ht.2 ⟨e, he⟩
    · intro z hz
      exact (finiteBellman_apply_le_iff lower x v z).2
        ⟨hz (.inl rfl), fun ⟨e, he⟩ => hz (.inr ⟨e, Set.mem_univ _, he, rfl⟩)⟩
  exact ⟨fun hs => funext fun v => (h v).unique (hs v), fun he v => congrFun he v ▸ h v⟩

/-- Joint support is equivalent to the Bellman fixed point equation on the selected edges. -/
theorem isJointSupport_iff_bellman_restrictEdges [∀ v, CompleteLattice (F v)]
    (lower x : ∀ v, F v) (edges : Set E) :
    T.IsJointSupport lower x edges ↔ (T.restrictEdges edges).bellman lower x = x := by
  have hlub (v : V) : IsLUB (insert (lower v) {t | ∃ (e : E) (_ : e ∈ edges)
      (h : G.target e = v), fiberCast F h (T.edgeMap e (x (G.source e))) = t})
      ((T.restrictEdges edges).bellman lower x v) := by
    constructor
    · rintro _ (rfl | ⟨e, he, rfl, rfl⟩)
      · exact le_sup_left
      · exact (edgeMap_le_incomingSup (T := T.restrictEdges edges) x ⟨e, he⟩).trans le_sup_right
    · intro z hz
      apply sup_le (hz (Set.mem_insert _ _))
      exact iSup_le fun ⟨⟨e, he⟩, h⟩ => hz (.inr ⟨e, he, h, rfl⟩)
  exact ⟨fun hs => funext fun v => (hlub v).unique (hs v),
    fun h v => congrFun h v ▸ hlub v⟩

/-- On join-semilattices, seeding the solution on a vertex of every supported cycle
reconstructs the entire solution by at most one Bellman round per edge of the graph. -/
theorem IsJointSupport.iterate_finiteBellman_of_meets_cycles [Finite E] [∀ v, SemilatticeSup (F v)]
    {lower x seed : ∀ v, F v} {edges : Set E} (hs : T.IsJointSupport lower x edges)
    (hmono : T.IsMonotone) (hx : T.IsLaxSection x) (hl : lower ≤ seed) (hu : seed ≤ x)
    (hcut : ∀ (b : V) (c : G.Walk b b), 0 < c.length → (∀ e ∈ c.edges, e ∈ edges) →
      ∃ e ∈ c.edges, x (G.target e) ≤ seed (G.target e)) :
    (T.finiteBellman seed)^[Nat.card E] seed = x := by
  classical
  let y (n : ℕ) := (T.finiteBellman seed)^[n] seed
  have terms (z : ∀ v, F v) := finiteBellman_le_iff.1 (le_refl (T.finiteBellman seed z))
  have hy (n : ℕ) : seed ≤ y n := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      change seed ≤ (T.finiteBellman seed)^[n + 1] seed
      rw [Function.iterate_succ_apply']
      exact (terms _).1
  have hyx (n : ℕ) : y n ≤ x := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      change (T.finiteBellman seed)^[n + 1] seed ≤ x
      rw [Function.iterate_succ_apply']
      exact finiteBellman_le_iff.2 ⟨hu, fun e => ((hmono e) (ih _)).trans (hx e)⟩
  let Q (e : E) := e ∈ edges ∧ ¬ x (G.target e) ≤ seed (G.target e)
  have trace (n : ℕ) (v : V) (hv : ¬ x v ≤ y n v) :
      ∃ u, ∃ w : G.Walk u v, w.length = n + 1 ∧ ∀ e ∈ w.edges, Q e := by
    induction n generalizing v with
    | zero =>
      obtain ⟨e, he, rfl, _⟩ := hs.exists_edge_of_not_le (hl v) hv
      exact ⟨_, .singleton e, rfl, by simpa [Q, y] using And.intro he hv⟩
    | succ n ih =>
      obtain ⟨e, he, rfl, hbad⟩ := hs.exists_edge_of_not_le ((hl v).trans (hy _ v)) hv
      have hstep : T.edgeMap e (y n (G.source e)) ≤ y (n + 1) (G.target e) := by
        change _ ≤ ((T.finiteBellman seed)^[n + 1] seed) _
        rw [Function.iterate_succ_apply']
        exact (terms _).2 e
      obtain ⟨u, w, hlen, hw⟩ := ih (G.source e) fun h => hbad ((hmono e h).trans hstep)
      refine ⟨u, w.concat e, by simp [hlen], ?_⟩
      simp only [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton]
      rintro f (hf | rfl)
      · exact hw f hf
      · exact ⟨he, fun h => hv (h.trans (hy _ _))⟩
  refine le_antisymm (hyx _) fun v => ?_
  by_contra hv
  obtain ⟨u, w, hlen, hw⟩ := trace (Nat.card E) v hv
  let := Fintype.ofFinite E
  have hdup : ¬ w.visited.Nodup := by
    intro hn
    have hle := (w.edges_nodup_of_visited_nodup hn).length_le_card
    rw [EdgeGraph.Walk.edges_length, hlen, Nat.card_eq_fintype_card] at hle
    omega
  obtain ⟨b, before, c, after, hpos, hlist⟩ := w.exists_closedSubwalk_of_not_nodup hdup
  have hc (e : E) (he : e ∈ c.edges) : Q e := hw e (by rw [hlist]; simp [he])
  obtain ⟨e, he, hseed⟩ := hcut b c hpos fun e he => (hc e he).1
  exact (hc e he).2 hseed

/-- On arbitrary complete lattices, seeding the solution on a vertex of every supported cycle
reconstructs the entire solution by at most one Bellman round per edge of the graph. -/
theorem IsJointSupport.iterate_bellman_of_meets_cycles [Finite E] [∀ v, CompleteLattice (F v)]
    {lower x seed : ∀ v, F v} {edges : Set E} (hs : T.IsJointSupport lower x edges)
    (hmono : T.IsMonotone) (hx : T.IsLaxSection x) (hl : lower ≤ seed) (hu : seed ≤ x)
    (hcut : ∀ (b : V) (c : G.Walk b b), 0 < c.length → (∀ e ∈ c.edges, e ∈ edges) →
      ∃ e ∈ c.edges, x (G.target e) ≤ seed (G.target e)) :
    (T.bellman seed)^[Nat.card E] seed = x := by
  simpa only [finiteBellman_eq_bellman] using hs.iterate_finiteBellman_of_meets_cycles
    hmono hx hl hu hcut

end Maths.Transport
