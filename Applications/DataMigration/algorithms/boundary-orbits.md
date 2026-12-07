# What a graph piece must remember about round trips

A store graph has a set of records over each vertex and a conversion along each directed edge.
A query fixes one store and one seed record and asks which records can come back to that store.
Suppose a piece of the graph meets its surroundings only at named stores, called ports. Even if
the *only* question the surroundings ask is whether a seed ever comes back changed, they can
observe ordinary reachability between any two port records. This determines precisely what a
reusable piece may forget.

## When two pieces are interchangeable

Fix the names and record sets of the ports. Let $R_P$ be reachability inside a piece $P$
restricted to port records. Both ends carry their port names. Walks of length zero are included.
Two pieces have the same $R_P$ **if and only if** replacing one by the other preserves the
stability of every external seed in every surrounding graph of total conversions. Stability
means that every walk returning to the seed's store brings back the seed itself. The surroundings
may attach arbitrary conversions at the ports and may introduce a fresh two-record store.

* **Sufficiency.** Cut a returning walk at each switch between the piece and the surroundings.
  An excursion through the piece starts and ends at ports. Equality of the relations supplies
  a replacement excursion with those same endpoint records. Concatenation gives a return with
  the same final record. Exchanging the two pieces proves equality of entire return orbits.
* **Necessity.** To test whether record $x$ at port $p$ reaches $y$ at $q$, add a fresh
  store with records 0 and 1. Give it one outgoing conversion to $p$, sending both records
  to $x$. Add one conversion from $q$ back to the new store, sending $y$ to 1 and
  everything else to 0. The seed 0 can return as 1 exactly when the tested pair is in $R_P$.
  Even a walk that visits the new store many times has to pass this test on its last excursion.
  This works for $p=q$, noninjective conversions and pieces with cycles.

For example, take a single arrow between distinct ports. An identity conversion and a swap on
two records have identical internal closed walks. Attach the test for input 0 and output 1.
Only the swap lets the external seed change. A lookup table built solely from a piece's
internal closed walks loses an observation even on this acyclic piece.

There is a counting consequence **on a single fixed directed multigraph shape**. Take two ports
with $d\ge 1$ records each and $d$ parallel forward edge slots. Their total conversions can
realize every table of nonempty target sets, independently in each input row. For each row,
list its desired targets across the slots, repeating one target to fill the row. This gives
$(2^d-1)^d$ distinguishable behaviours. A fixed-width exact summary for arbitrary surroundings
therefore needs at least $\lceil d\log_2(2^d-1)\rceil$ bits in the worst case, already for
these two ports. Restricted conversion families or restricted tests can reduce that cost.
A catalogue of all multigraph shapes also needs a bound on edge slots to be finite even at two
vertices.

## Computing with the interface

For computation it suffices to keep a table for each ordered port pair of the record pairs
connected by a **nonempty** walk whose intermediate vertices are private. Cutting at every port
visit gives such segments. Conversely, every chain of segments with matching records expands
to a walk. Taking reflexive transitive closure on the assembled port graph therefore recovers
the required reachability, including walks that revisit a port. These segment tables can
distinguish pieces with equal $R_P$. The equivalence above characterizes observable behaviour,
and allows any representation that determines it.

The experiment evaluates the same segment tables in two ways. One searches locally from every
port record and stops each branch at the next port. The other compiles a vertex elimination
order from the shape. At a private vertex $k$, it adds all bypasses
$R_{ik}(R_{kk})^*R_{kj}$ to $R_{ij}$, in walk order. After each elimination the surviving
relations describe the nonempty segments with intermediate vertices among those eliminated.
Parallel slots contribute by union. The shape includes ordered port, vertex and edge slots.
Two differently numbered presentations may miss the cache. The checker compares the actual
tables from the two algorithms as well as the assembled orbit answers.
[Implementation](boundary_orbits.py) · [Differential checker](boundary_orbits_check.py)

A third method answers **all seeds at one root** without a decomposition. Lift each store to its
records, compute the strongly connected components (SCCs), and label each component with a bit
for each root record it contains. In reverse topological order, union in each successor's mask.
A component's mask now records exactly the root records reachable from it. Reading the masks
at the seeds gives all the orbits. With $N$ lifted vertices, $M$ lifted edges and $D$
distinct condensation arcs, this costs linear graph work plus the mask operations. Each arc
union uses at most $\lceil d/w\rceil$ words for a root with $d$ records and word size $w$.
The existing all-store audit is preferable for its own output of stability flags and moving
walks. It can avoid materializing these orbit sets. [Round-trip audit](round-trip-audit.md)

## Measurements

Each input is a ring of 48 supplied pieces. Each piece has two named ports, six private vertices
and 17 directed edge slots, including loops and parallel edges. A store has $d$ records.
Random total maps keep records in bands of width $b$. At $b=4$, one seed can explore at
most four records per store. At $b=d$, it can explore the whole fiber. Label sets are either
identical at all 48 pieces or sampled separately. All 48 distinct sets in each fresh-label
workload also produced distinct segment tables.

The table gives milliseconds to **build / query all distinct seeds** on one graph. “Direct”
keeps the edge functions and searches from each seed. “SCC” uses the whole lifted graph.
“Plan” reuses the elimination schedule and evaluates it at every piece. “Label cache” also
reuses equal labelled evaluations. “Local cache” uses the same label key with local search.
All indexes and caches start empty for each timing.

| Records | Band | Label sets | Direct | SCC | Plan | Label cache | Local cache |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 4 | 1 | 0.20 / 3.36 | 7.82 / <0.01 | 9.26 / 1.03 | 0.56 / 1.67 | 0.29 / 1.12 |
| 8 | 4 | 48 | 0.17 / 2.92 | 8.02 / <0.01 | 9.34 / 0.95 | 9.62 / 0.98 | 8.01 / 0.96 |
| 32 | 4 | 1 | 0.23 / 14.98 | 51.60 / 0.01 | 58.55 / 4.70 | 1.35 / 4.90 | 0.87 / 5.04 |
| 32 | 4 | 48 | 0.26 / 23.14 | 52.46 / 0.01 | 56.61 / 4.36 | 59.81 / 4.62 | 33.62 / 4.73 |
| 32 | 32 | 1 | 0.21 / 138.30 | 55.74 / 0.01 | 260.98 / 37.32 | 5.46 / 35.16 | 5.36 / 36.08 |
| 32 | 32 | 48 | 0.18 / 150.48 | 51.90 / 0.01 | 259.41 / 41.80 | 241.48 / 38.04 | 247.89 / 38.74 |

For 32 records and a band of four, reusing one labelled piece paid across all seeds. One cold
seed still favoured direct search (0.62 ms including setup versus 1.02 ms with the local
cache). With 48 label sets, direct search won even across all seeds at that width. Allowing
the maps to mix all 32 records changed the outcome again. With fresh labels the whole-graph
SCC index took about 52 ms for all seeds, compared with 151 ms for direct search and 286 ms
for cached local search. Its separately measured peak traced allocation was about 8.2 MiB,
compared with 208 KiB direct and 264 KiB for cached local search in that case.

A second sweep varied how often a labelled piece recurred on the same ring, at 32 records in
bands of four. The figures include setup and all 32 seed queries, in milliseconds.

| Distinct label sets among 48 pieces | 1 | 2 | 4 | 8 | 12 | 16 | 24 | 48 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 23.99 | 16.41 | 15.48 | 16.71 | 18.17 | 14.74 | 14.88 | 14.70 |
| Cached local search | 5.88 | 6.23 | 7.10 | 9.97 | 12.92 | 14.14 | 19.18 | 34.28 |

Four uses per labelled piece gave a clear gain here (12 sets). Three uses were close to a tie.
At two uses direct search won. The crossover depends on the queries, maps and runtime.

These are medians of seven runs on CPython 3.14.4 on a Haswell-class virtual CPU. Setup includes
hashing and comparing separate equal slot and label tuples. The inputs already specify the
pieces, their ports and their numbering. Finding a decomposition or recognizing a graph up to
isomorphism would add to this cost. Timings exclude input generation. Peak Python allocation
is measured in a separate run and excludes the input. Queries cover each distinct seed once.
Repeating an identical query on an unchanged graph also admits ordinary answer memoization.
The experiment returns sets. Recovering a particular edge sequence or a shortest witness
would need extra data. No deployment workload was measured.

From the repository root run the following command. The checker also compares all orbits on
three targeted and 500 random assemblies, including identified ports, and exhausts all
343 three-record tables in the counting example, testing all nine entries of each with the
two-record probe.

```sh
python3 Applications/DataMigration/algorithms/boundary_orbits_check.py --bench
```

## Related work

Tarjan constructs path expressions by solving graph components and combining the results.
Jade Master's open algebraic path problem treats the composition of open networks under gluing.
Both place the elimination and boundary-composition idea in an established setting. Keeping
all ordered port pairs and closing after gluing permits walks to cross an interface repeatedly.
[Tarjan, *Fast Algorithms for Solving Path Problems*](https://doi.org/10.1145/322261.322273) ·
[Master, *The Open Algebraic Path Problem*](https://doi.org/10.4230/LIPIcs.CALCO.2021.20)

Goranci, Henzinger and Peng preserve reachability among named terminals with a graph minor.
Here the relevant terminals are port **records**, and a dense relation is an admissible output.
Chatterjee, Ibsen-Jensen, Pavlogiannis and Goyal study the preprocessing/query tradeoff for
algebraic paths in recursive state machines of constant treewidth. The measured times above
come from the two-port experiment. [Goranci et al.](https://arxiv.org/abs/1702.01136) ·
[Chatterjee et al.](https://arxiv.org/abs/1410.7724)

## Formalization

The graph lemma first forgets the grouping of records into stores.
`Maths.EdgeGraph.glue_reaches_iff` proves that a walk between surrounding vertices exists
exactly when one can use surrounding edges and port-to-port excursions. A walk can switch
sides any number of times. The two boundary maps can identify vertices.
[Graph theorem](../../../Maths/Graph/BoundaryReachability.lean)

For a piece given by total conversions, `Maths.Transport.boundaryReach_elementsGraph_iff`
identifies an entry of the port relation with a typed walk carrying its input to its output.
`Maths.Transport.boundaryReach_eq_iff_stableAfterGluing` proves the interchangeability theorem
for every surrounding transport of total conversions and every seed at an external store.
The distinguishing context is itself a transport with two edges.
`Maths.Transport.stable_boundaryProbe_iff` proves that its false seed is stable exactly when
the selected input cannot reach the selected output. These theorems allow infinite graphs
and fibers. The equality test on an arbitrary output fiber uses classical decidability.
[Transport theorems](../../../Maths/Multitubes/BoundaryStability.lean)

Two related results identify relational path closure with reachability along a typed walk and,
for deterministic automaton quotients, the return orbit with the range of closed-walk holonomy.
[Relational closure](../../../Maths/Multitubes/RelationalClosure.lean) ·
[Return orbits](../../Automata/Automata/Orbits.lean)

The counting lower bound has a written proof above and an exhaustive three-record Python check.
General Lean verification of the bound and of the Python algorithms remains open.
[Checker](boundary_orbits_check.py)
