# Periodic max-equations on finite chains

A Boolean network with two identity edges, one in each direction, swaps its coordinates each
round. A reading of $(1,0)$ rules out an equilibrium but is consistent with the alternating
trajectory $(1,0),(0,1)$. The question is whether a list of readings taken at specified phases
can be part of a trajectory repeating after $p$ rounds.

## Classification

Let $B$ be the max-equation update of a finite monotone network on finite chains. For an
integer $p>0$, the points fixed by $B^p$ correspond in order to the upward-closed sets of
unforced cyclic components of a finite graph. A point qualifies if its least period **divides**
$p$. Phase zero is distinguished, so rotations can give different points.

First expand time. For each vertex $v$ make copies $(v,t)$ indexed by $t$ modulo $p$.
Copy each edge $u\to v$ as $(u,t)\to(v,t+1)$ with the original map, and copy each floor
to every phase. The fixed point equation on this graph reads $x_{t+1}=B(x_t)$. Evaluation
at zero gives a point fixed by $B^p$. Conversely iteration recovers all phases from that point,
and monotonicity of iteration preserves order in this direction too.

Now form the [threshold graph](../../../Maths/Multitubes/ThresholdGraph.lean) of the expanded
network. Thresholds attached to the same time and vertex have downward cover edges, and
each copied transport edge propagates its input levels. Call a component cyclic when it
contains a nonempty closed walk. Choose an upward-closed set of cyclic components unreachable
from the forced floor thresholds, in the order of reachability. Activating everything reached
from the floors and the chosen components gives exactly one trajectory. Every trajectory is
obtained this way. This uses the fixed point correspondence **after** time expansion.
A downward cover step does not consume a round of the original system.

## Observations

Apply the [finite observation solver](finite-observations.md) to this expansion. It gives
the greatest trajectory consistent with all observations or an inclusion-minimal conflict.
The Helly bound uses the packing number of the expanded graph. If the original graph has a
feedback set of size $k$, its $p$ copies meet every expanded cycle, so $pk+1$ observations
always suffice for a conflict.

The [implementation](periodic_observations.py) numbers vertex $v$ at time $t$ by $tn+v$.
A feasibility test with $q$ observations uses $O(p(N+M)+q)$ time and space, where $N,M$
count the thresholds and edges of the original threshold graph. The expansion is linear
in the numeric period. To reproduce the swapping example and the [direct iteration
check](periodic_observations_check.py), run from the repository root.

```sh
python3 Applications/Networks/algorithms/periodic_observations.py
python3 Applications/Networks/algorithms/periodic_observations_check.py
```

## Formalization

[PeriodicBellman](../../../Maths/Multitubes/PeriodicBellman.lean) proves
`Maths.Transport.timeExpansionFixedPointsOrderIso` and
`Maths.Transport.periodicTrajectoryOrderIso`. Their composition with the threshold
classification gives `Maths.Transport.periodicPointComponentOrderIso`.
The application to observations and the $pk+1$ corollary follow by the reductions above.
The check enumerates all initial states on 1,500 seeded small instances and checks each
returned conflict after all single deletions.

For Boolean dynamics see [Jarrah, Laubenbacher and Veliz-Cuba](https://arxiv.org/abs/0805.0275).
