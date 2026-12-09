/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph
import Mathlib.Data.Set.Finite.List

/-!
# Extending simple paths

Appending an edge to a vertex-simple path either preserves simplicity or closes a simple
cycle after a vertex-simple prefix. From or to a specified vertex there are only finitely
many simple paths when the edge set is finite, even with infinitely many isolated vertices.

## Main results

* `Maths.EdgeGraph.Walk.nodup_concat_or_simpleCycle`: decomposition of a one-edge extension.
* `Maths.EdgeGraph.Walk.finite_simplePathsFrom` and `Maths.EdgeGraph.Walk.finite_simplePathsTo`:
  finiteness with one endpoint free.
* `Maths.EdgeGraph.Walk.exists_isSimpleCycle_same_base`: pruning a nonempty closed walk to a
  simple cycle at its base.
* `Maths.EdgeGraph.Walk.finite_simpleCyclesAt`: finitely many simple cycles at each base.
-/

@[expose] public section

namespace Maths.EdgeGraph.Walk

variable {V E : Type*} {G : EdgeGraph V E} {u v z : V}

/-- The visited vertices are the sources of the edges followed by the terminal vertex. -/
theorem visited_eq_sources (w : G.Walk u v) : w.visited = w.edges.map G.source ++ [v] := by
  induction w with
  | nil => rfl
  | concat e w ih => simp [ih, List.append_assoc]

/-- The visited vertices are the initial vertex followed by the targets of the edges. -/
theorem visited_eq_targets (w : G.Walk u v) : w.visited = u :: w.edges.map G.target := by
  induction w with
  | nil => rfl
  | concat e w ih => simp [ih]

private theorem start_mem_sources (w : G.Walk u v) (h : 0 < w.length) :
    u ∈ w.edges.map G.source := by
  have hn : w.edges ≠ [] := by
    intro he
    simp [← w.edges_length, he] at h
  exact List.mem_map.mpr ⟨w.edges.head hn, List.head_mem hn, w.source_head hn⟩

/-- A nonempty closed walk with distinct edge sources is a simple cycle. -/
theorem isSimpleCycle_of_sources_nodup (c : G.Walk u u) (hp : 0 < c.length)
    (hn : (c.edges.map G.source).Nodup) : c.IsSimpleCycle := by
  refine ⟨hp, ?_⟩
  intro b a d r hed hd hrest
  rw [hed, List.map_append, List.map_append, List.nodup_append] at hn
  have hm := start_mem_sources d hd
  by_cases h : 0 < r.length
  · exact hn.2.2 b (List.mem_append_right _ hm) b (start_mem_sources r h) rfl
  · have hz := Nat.eq_zero_of_not_pos h
    obtain rfl := r.eq_of_length_eq_zero hz
    have ha : 0 < a.length := by omega
    exact (List.nodup_append.mp hn.1).2.2 _ (start_mem_sources a ha) _ hm rfl

/-- Extending a vertex-simple path by one edge gives either another such path or a simple
cycle following a vertex-simple prefix ending at the target of the edge. -/
theorem nodup_concat_or_simpleCycle (e : E) (w : G.Walk u (G.source e)) (hw : w.visited.Nodup) :
    (w.concat e).visited.Nodup ∨ ∃ (a : G.Walk u (G.target e)) (c : G.Walk (G.target e)
      (G.target e)), a.visited.Nodup ∧ c.IsSimpleCycle ∧ w.concat e = a.append c := by
  by_cases hm : G.target e ∈ w.visited
  · right
    obtain ⟨a, r, h⟩ := w.exists_split_of_mem_visited hm
    have ha : a.visited.Nodup := by
      rw [visited_eq_targets, h, List.map_append, ← List.cons_append] at hw
      simpa only [visited_eq_targets] using (List.nodup_append.mp hw).1
    have hr : r.visited.Nodup := by
      rw [visited_eq_sources, h, List.map_append, List.append_assoc] at hw
      simpa only [visited_eq_sources] using (List.nodup_append.mp hw).2.1
    refine ⟨a, r.concat e, ha, isSimpleCycle_of_sources_nodup _ (by simp) ?_, ?_⟩
    · simpa [visited_eq_sources] using hr
    · apply Walk.ext
      simp [h, List.append_assoc]
  · left
    simp only [visited_concat, List.nodup_append, hw, List.nodup_singleton, true_and]
    rintro a ha b hb rfl
    exact hm ((List.mem_singleton.mp hb) ▸ ha)

/-- Every nonempty closed walk contains the edges of a simple cycle at the same base. -/
theorem exists_isSimpleCycle_same_base (w : G.Walk u u) (hp : 0 < w.length) :
    ∃ c : G.Walk u u, c.IsSimpleCycle ∧ c.edges ⊆ w.edges := by
  obtain ⟨e, before, rfl, he⟩ := w.exists_last_edge hp
  obtain ⟨p, hn, hsub⟩ := before.exists_visited_nodup_subset
  refine ⟨p.concat e, isSimpleCycle_of_sources_nodup _ (by simp) ?_, ?_⟩
  · simpa [visited_eq_sources] using hn
  · rw [edges_concat, he]
    simp only [List.subset_def, List.mem_append, List.mem_singleton] at *
    exact fun h => h.imp (fun hmem => hsub hmem) id

/-- A vertex predicate met by every simple cycle using admissible edges is met by every
nonempty closed walk using admissible edges. -/
theorem meets_of_forall_isSimpleCycle {P : E → Prop} {Q : V → Prop}
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → (∀ e ∈ c.edges, P e) →
      ∃ e ∈ c.edges, Q (G.target e)) (b : V) (w : G.Walk b b) (hp : 0 < w.length)
    (hw : ∀ e ∈ w.edges, P e) : ∃ e ∈ w.edges, Q (G.target e) := by
  obtain ⟨c, hc, hsub⟩ := w.exists_isSimpleCycle_same_base hp
  obtain ⟨e, he, h⟩ := hit b c hc fun e he => hw e (hsub he)
  exact ⟨e, hsub he, h⟩

private theorem finite_encoding [Finite E] {α : Type*} (encode : α → List E)
    (hi : Function.Injective encode) (hn : ∀ x, (encode x).Nodup) : Finite α := by
  let := Fintype.ofFinite E
  let B := {l : List E | l.length ≤ Fintype.card E}
  let := (List.finite_length_le E (Fintype.card E)).fintype
  exact Finite.of_injective (fun x => (⟨encode x, (hn x).length_le_card⟩ : B))
    fun _ _ h => hi (congrArg Subtype.val h)

/-- Only finitely many vertex-simple paths start at a fixed vertex of a finite-edge graph. -/
instance finite_simplePathsFrom [Finite E] (u : V) :
    Finite ((v : V) × {w : G.Walk u v // w.visited.Nodup}) := by
  apply finite_encoding (fun w => w.2.val.edges) _
    fun w => w.2.val.edges_nodup_of_visited_nodup w.2.2
  rintro ⟨v, a, ha⟩ ⟨z, b, hb⟩ h
  obtain ⟨rfl, he⟩ := heq_of_edges_eq a b h
  cases eq_of_heq he
  rfl

/-- Only finitely many vertex-simple paths end at a fixed vertex of a finite-edge graph. -/
instance finite_simplePathsTo [Finite E] (v : V) :
    Finite ((u : V) × {w : G.Walk u v // w.visited.Nodup}) := by
  apply finite_encoding (fun w => w.2.val.edges) _
    fun w => w.2.val.edges_nodup_of_visited_nodup w.2.2
  rintro ⟨u, a, ha⟩ ⟨z, b, hb⟩ h
  obtain ⟨rfl, _⟩ := heq_of_edges_eq a.reverse b.reverse (by simp [h])
  cases Walk.ext h
  rfl

/-- Only finitely many simple cycles are based at a fixed vertex of a finite-edge graph. -/
instance finite_simpleCyclesAt [Finite E] (u : V) :
    Finite {c : G.Walk u u // c.IsSimpleCycle} := by
  apply finite_encoding (fun c => c.val.edges) (fun _ _ h => Subtype.ext (Walk.ext h))
  intro c
  have hn := c.property.visited_dropLast_nodup
  rw [visited_eq_sources, List.dropLast_concat] at hn
  exact hn.of_map _

end Maths.EdgeGraph.Walk
