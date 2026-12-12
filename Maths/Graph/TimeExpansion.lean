/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Time expansion of a directed graph

A walk advances the phase each time it crosses an edge, with phases taken modulo
a fixed positive period.

## Main definitions

* `Maths.EdgeGraph.timeExpansion` puts a copy of the graph at each phase and routes
  each edge into the next phase.
-/

@[expose] public section

namespace Maths

variable {V E : Type*}

/-- Place each edge at each phase, with its target in the next phase modulo the period. -/
abbrev EdgeGraph.timeExpansion (G : EdgeGraph V E) (period : ℕ) [NeZero period] :
    EdgeGraph (V × Fin period) (E × Fin period) where
  source e := (G.source e.1, e.2)
  target e := (G.target e.1, e.2 + 1)

end Maths
