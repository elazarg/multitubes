/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph

/-!
# Traversal in a symmetrized graph

## Main definitions

* `Maths.EdgeGraph.Walk.forward` traverses a walk using forward orientations.
* `Maths.EdgeGraph.Walk.backward` retraces a walk using backward orientations.
-/

@[expose] public section

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

namespace EdgeGraph.Walk

/-- Follow a walk using the forward orientations of its edges. -/
def forward {u : V} : {v : V} → G.Walk u v → G.symmetrization.Walk u v
  | _, .nil => .nil
  | _, .concat e p => (forward p).concat (e, false)

/-- Retrace a walk using the backward orientations of its edges. -/
def backward {u : V} : {v : V} → G.Walk u v → G.symmetrization.Walk v u
  | _, .nil => .nil
  | _, .concat e p => (singleton (G := G.symmetrization) (e, true)).append (backward p)

end EdgeGraph.Walk

end Maths
