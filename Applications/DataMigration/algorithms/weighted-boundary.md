# Cheapest changed returns across a migration boundary

A directed store graph has a finite record set at each store. Each edge carries a total
conversion and a nonnegative integer cost shared by all records that use that edge. A walk
transports a record by composing its conversions and costs the sum of its edge costs. Given
a root store and seed record, the observation is the least cost of a walk that returns to
the root with a different record, or $\infty$ if no such walk exists.

A piece meets a surrounding store graph only at named ports. Each port has a specified
record set. Gluing identifies corresponding port records with records at their attachment
store, with relabeling if needed. The piece and the surroundings may each contain walks
between ports, and multiple ports may attach to the same store. This extends port record
reachability to weighted conversions. [Unweighted boundary result](boundary-orbits.md)

## Exact composition and interchangeability

Write $D_P(a,b)$ for the least cost inside a piece $P$ from port record $a$ to port record $b$.
Port names are part of the indices. The empty walk has cost zero, so the diagonal is zero.
An unreachable entry is $\infty$. Every finite entry is attained because the costs of all
walks realizing the pair form a nonempty subset of the nonnegative integers.

**Composition.** Lift the context to a graph with one vertex per store record and one arc per
application of an edge conversion. For each finite $D_P(a,b)$, add an arc between the attached
context records with that cost. In this graph, compute the minimum distance from the seed to
any other record at its root. This gives exactly the cheapest changed return after gluing.

To see both inequalities, cut any return in the glued graph whenever it switches between the
piece and the context. Each portion through the piece can be replaced by a boundary arc of
cost at most that portion's cost. Conversely, expand each boundary arc of a return in the
reduced graph into a walk in the piece attaining its recorded cost. Consecutive arcs match at
their common attachment record, so the expanded walk has the same final record and exact cost.
Repeated excursions are allowed in both directions. Record identifications can equivalently be
modeled by zero-cost arcs in both directions before contraction. This also accounts for two
port names referring to the same local record or attaching to the same context record.

**Interchangeability.** Two pieces with the same named port record sets preserve the cheapest
changed return for every surrounding graph, external root, and seed if and only if their port
record distance matrices agree. The composition rule gives sufficiency. To recover an entry
from record $x$ at port $p$ to record $y$ at port $q$, introduce a fresh root with records $0$
and $1$. Attach one zero-cost conversion from the root to $p$ sending both records to $x$.
Attach one zero-cost conversion from $q$ to the root sending $y$ to $1$ and every other record
to $0$. These are total conversions.

Starting at root record $0$, any return as $1$ must have a last excursion between the two root
edges that takes $x$ to $y$ inside the piece. Earlier excursions have nonnegative cost, so the
whole return costs at least $D_P((p,x),(q,y))$. A walk attaining that entry yields a return of
exactly that cost using just the two root edges. If the entry is $\infty$, there is no last
excursion that can return as $1$. The observation therefore recovers the entry, including zero
and $\infty$, even for $p=q$.

## Fixed-width lower bound

Fix integers $d\ge 1$ and $W\ge 0$. Use an input port with $d$ records and an output port with
$d$ ordinary records and one dummy record. The fixed graph has $d^2$ parallel edge slots from
input to output, one for each input record $i$ and ordinary output record $j$. Slot $(i,j)$
sends $i$ to $j$ and every other input record to the dummy. Choose its cost $c_{ij}$ independently
in $\{0,\ldots,W\}$.

Every walk from input $i$ to ordinary output $j$ takes exactly one edge, and only slot $(i,j)$
has the required image. Thus that port distance is exactly $c_{ij}$. The two-record test
recovers each cost, giving $(W+1)^{d^2}$ distinguishable behaviours with fixed ports, slots,
and conversions. A fixed-width exact summary for this family must use at least
$\lceil d^2\log_2(W+1)\rceil$ bits because each different behaviour requires a distinct encoding.

## Implementation and verification

`summarize` uses Dijkstra's algorithm from each port record, keeping the full distance matrix
in port order and then record order. `glue_summary` adds finite matrix entries as arcs to the
lifted context, ready for repeated queries. `cheapest_changed_return` runs Dijkstra from the
seed until another record at the root is settled. Costs remain Python integers throughout.
An unreachable entry or query result is `None`. Inputs use the round-trip audit's numbered
stores and image tables, with a cost appended to each edge. [Implementation](weighted_boundary.py)

From the repository root, run the differential checker.

```sh
python3 Applications/DataMigration/algorithms/weighted_boundary_check.py
```

The checker independently computes all-pairs distances by Floyd–Warshall on the explicit
record graph. It compares complete port matrices and answers for all context seeds on 500
seeded random assemblies. Targeted checks cover zero costs, unreachable entries, costs of
$10^{400}$, repeated excursions, and port identifications. The checker also enumerates all 81
cost assignments for $d=W=2$ and performs 324 two-record tests.
[Differential checker](weighted_boundary_check.py)

## Formalization

[Result 23](../../../RESULTS.md#result-23) has Lean proofs of the characterization
and the counting bound. The proofs allow arbitrary vertex and edge sets. The costs
are natural numbers, and the minimum of an empty set of feasible budgets is infinity.

* [Cost-bounded reachability](../../../Maths/Graph/BoundaryCost.lean) lifts a vertex
  to a pair consisting of the vertex and the accumulated cost. Free switches preserve
  that cost. Waiting steps let a walk use up any remaining budget.
  `Maths.EdgeGraph.glue_budget_reaches_iff` and
  `Maths.EdgeGraph.glue_budget_reaches_congr` handle repeated excursions and allow
  noninjective attachments on either side.
* [Boundary distances](../../../Maths/Graph/BoundaryDistance.lean) gives
  `Maths.EdgeGraph.boundaryDistance_le_iff`. The corresponding budget query in a
  graph of elements is realized by a typed walk with the same cost, by
  [`Maths.Transport.boundaryBudgetReach_elementsGraph_iff`](../../../Maths/Multitubes/BoundaryCostStability.lean).
* [Changed returns](../../../Maths/Multitubes/ChangedReturnCost.lean) proves
  `Maths.Transport.changedReturnCost_boundaryProbe` and
  `Maths.Transport.boundaryDistance_eq_iff_changedReturnCost`. The surrounding
  transport has the named ports and an arbitrary collection of external stores.
  The probe recovers one distance, including zero or infinity.
* [The two-store family](../../../Maths/Multitubes/BoundaryEncoding.lean) uses
  total conversions. `Maths.BoundaryEncoding.boundaryBudgetReach_slotTransport_iff`
  reads a single slot. By the characterization, equal summaries preserving all
  observations give equal budget queries. Under this hypothesis
  `Maths.BoundaryEncoding.card_slotCosts_le_pow_of_encoding` proves
  $(W+1)^{d^2}\le 2^b$ for a $b$-bit summary.

Taking logarithms gives the rounded bound above. The executable algorithms and the
implementation of port identifications are covered by the differential checks.

## Related work

Jade Master studies the composition of shortest-path distances on weighted graphs with a
shared boundary. The construction here applies that compositional distances viewpoint to
records transported by total conversions and a cheapest-changed-return query.
[Jade Master, *How to Compose Shortest Paths*](https://arxiv.org/abs/2205.15306)
