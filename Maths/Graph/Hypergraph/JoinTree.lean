/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Join trees of hypergraphs

In a join tree the hyperedges containing a given vertex form a connected subtree whenever
nonempty. Every hyperedge on the simple path between two hyperedges contains their intersection.

## Main definitions

* `Maths.Hypergraph.IsJoinTree` states the running intersection condition.

## Main results

* `Maths.Hypergraph.IsJoinTree.mem_of_mem_path` propagates any shared vertex to each hyperedge
  along the unique simple path.
-/

@[expose] public section

namespace Maths.Hypergraph

variable {V : Type*} {H : _root_.Hypergraph V}

/-- A tree on the hyperedges in which the hyperedges containing each vertex are connected. -/
structure IsJoinTree (H : _root_.Hypergraph V) (T : SimpleGraph H.edgeSet) : Prop where
  /-- The graph on hyperedges is a tree. -/
  tree : T.IsTree
  /-- Two occurrences of a vertex can be joined entirely through hyperedges containing it. -/
  runningIntersection {e f : H.edgeSet} (v : V) (he : v ∈ e.val) (hf : v ∈ f.val) :
    ∃ p : T.Walk e f, ∀ g ∈ p.support, v ∈ g.val

/-- Every hyperedge along the simple path between two occurrences contains the shared vertex. -/
theorem IsJoinTree.mem_of_mem_path {T : SimpleGraph H.edgeSet} (ht : IsJoinTree H T)
    {e f g : H.edgeSet} (p : T.Path e f) (hg : g ∈ p.val.support) {v : V}
    (he : v ∈ e.val) (hf : v ∈ f.val) : v ∈ g.val := by
  classical
  obtain ⟨q, hq⟩ := ht.runningIntersection v he hf
  have h := (ht.tree.isAcyclic.subsingleton_path e f).elim p q.toPath
  exact hq g (q.support_toPath_subset_support (h ▸ hg))

end Maths.Hypergraph
