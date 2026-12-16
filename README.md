# Multitubes

Multitubes is a Lean 4 library about constraints on directed multigraphs whose edges carry
transformations. Edge data compose along walks, closed walks act by their holonomy, and a family
of values at the vertices satisfies each edge constraint exactly, one-sidedly, or in a mixed mode.
Weighted graphs, gain graphs, max-plus algebra and monotone fixed-point problems are special
cases.

The repository has two layers.

- **The core library** formalizes this framework in the generality the mathematics needs: typed
  walks on multigraphs, transports with arbitrary fibers and edge maps, sections and lax sections,
  least solutions by path closure and Bellman iteration, mixed constraints, and the additive,
  gain-graph, relational and max-affine specializations. The sections up to
  [Using the library](#using-the-library) describe it.
- **Results built on the core** concern networks of monotone maps, in which every vertex takes the
  maximum, or for a second player the minimum, of maps of its predecessors. They ask which
  equilibria exist, which are stable, how they move with a parameter, and how fast they can be
  computed. Most are formalized in Lean, and each comes with an executable algorithm and an
  independent checker under [`Applications/`](Applications/). [Capstone results](#capstone-results)
  summarizes them in the library's vocabulary. [`RESULTS.md`](RESULTS.md) states them for readers
  who do not need the framework.

The [thermal graph state manuscripts](RESEARCH.md#manuscripts)
study when a single partial transpose certifies full separability and
[how hard it is to compute the entanglement threshold](RESEARCH.md#the-complexity-of-entanglement-thresholds-in-thermal-graph-states).

> [!IMPORTANT]
> **Entanglement can be easy to decide and hard to certify.**
> On certain degree-three trees, one measurement setting suffices
> if the thermal model is trusted. Without that promise, even the
> exact outcome tables of exponentially many local bases can agree
> with a single fully separable state. See [the construction](RESULTS.md#result-216),
> [the sharp Pauli rate](RESULTS.md#result-218) and
> [the arbitrary-axis bound](RESULTS.md#result-219).

The Lean package is named `maths`, and its modules live under the `Maths` namespace.

## From weighted and gain graphs to transports and constraints

The library starts with familiar graph constructions and progressively removes their customary
algebraic assumptions. It includes the classical group-valued gain-graph picture, but does not
require labels to form a group, edge actions to be invertible, or even all vertices to carry the
same type of value.

The basic graph is a directed multigraph: edges are objects in their own right, so parallel edges
retain their identities. Its finite walks are indexed by both endpoints, making composability
part of the Lean type.

Several increasingly general kinds of edge data can be placed on this graph.

1. **Flows and additive weights.** A walk has an edge-multiplicity vector satisfying flow
   conservation up to its endpoints; a closed walk gives a circulation. If an edge has a weight
   `w e`, a walk has the sum of its edge weights. This leads to cycle sums, difference constraints,
   node potentials, circulation duality, and max-plus spectral theory.
2. **Gains.** If an edge has a label `g e` in a monoid, a walk has the ordered product of its edge
   labels. For group-valued labels this recovers the usual gain-graph and voltage-graph theory:
   balance, switching, and switching-triviality in the sense of Zaslavsky. The formalization also
   proves versions over monoids, using units exactly where inverses are mathematically needed.
3. **Operators.** An edge may act by an arbitrary function rather than by addition or a group
   action. Different vertices may carry different state spaces. Walk labels are then replaced by
   chronological composition of the edge functions.
4. **Relations.** An edge may carry a binary relation rather than a function. Relations compose
   existentially along walks and embed faithfully as functions between powersets. This supports
   nondeterministic and set-valued transitions without making powersets foundational.
5. **Mixed constraints.** For function-labelled edges, a chosen value at each vertex may satisfy
   an equality, a forward comparison, or the reversed comparison on each edge. The comparison
   need not initially be an order; ordered, lattice, additive, and residuated results are later
   layers.

The central abstraction is a transport on a directed multigraph. Let `G` be a directed
multigraph. Each vertex `v` has a type `F v`, called its fiber, and a transport gives each edge
`e : s → t` a function

```text
Tₑ : F s → F t.
```

A walk has a walk map, the composite of its edge maps in traversal order. The walk map of a
closed walk acts on the fiber over its base vertex; it is the holonomy of the walk.

A family chooses one value `x v : F v` at every vertex. Depending on the application, an edge
can require

```text
exact:  Tₑ (x s) = x t
lax:    Tₑ (x s) ≤ x t
oplax:  x t ≤ Tₑ (x s).
```

A family meeting the exact condition on every edge is a section, and the other two
conditions give lax and oplax sections. A mixed section chooses one of these three modes
independently for each edge. More generally, `≤` can be replaced by a fiberwise relation `R`;
the core definition does not assume that `R` is an order.

Hypergraphs fit this picture by giving each hyperedge a fiber of allowed tuples. An incidence
map reads a tuple at one vertex. Every satisfying vertex family extends uniquely to an exact
section on this incidence graph. For weak coloring, the allowed tuples are the ones using at
least two colors. On three vertices with two colors, every pair of colors extends to an allowed
triple, even though an all-red triple is forbidden.
[Hypergraph constraints](Maths/Multitubes/HypergraphConstraints.lean)

On a join tree, if neighboring hyperedges allow the same tuples on their overlap and isolated
vertices have inhabited fibers, every allowed tuple extends to a global solution.
[Join-tree extension](Maths/Multitubes/Hypergraph/JoinTree.lean)

A directed hyperedge can compute a target value from several inputs. In a monotone network on
complete lattices, the least solution above given floors can be recovered by solving a fixed-point
problem with one value per distinct target of the multi-input hyperedges, using ordinary
transport closure for the unary edges. For finite arity and maps preserving nonempty suprema in each input, the least solution is
also the supremum of derivation-tree values. Pulling a ceiling back through a tree retains joint
constraints on its inputs. When a hyperedge computes a join of unary contributions, those bounds
split across the inputs.
[Reduction](Maths/Multitubes/Hypergraph/Reduction.lean) ·
[Derivation trees](Maths/Multitubes/Hypergraph/Derivation.lean) ·
[Backward constraints](Maths/Multitubes/Hypergraph/Backward.lean)

In the ordered picture, a pair of lax and oplax constraints bounds an admissible tube along an
edge, while exact compatibility is the zero-width case. The name *Multitubes* evokes the
interacting tubes of a branching quiver. This is an intuition, not an assumption: the walk maps
need no order, and the mixed-constraint layer can use an arbitrary relation.

According to the application, this same object can be read as:

- a representation of the free path category of a quiver;
- a discrete connection, with parallel transport and holonomy;
- a labelled transition system, with walks as compositional semantics;
- inductive invariants and superharmonic families, as lax sections;
- a gain or voltage graph when labels act on a common fiber;
- a system of additive difference constraints or feasible node potentials;
- a max-plus subeigenvector or eigenvector problem; or
- a max-affine or reflected scalar recurrence.

## Is this the library you are looking for?

It is likely a good fit if you need to formalize one of the following.

| Your problem | Relevant part of the library |
| --- | --- |
| Typed directed walks with parallel edges and composition | [`Maths.Graph.EdgeGraph`](Maths/Graph/EdgeGraph.lean) |
| Walk multiplicities, flow conservation, circulations, and Eulerian realization | [`Maths.Graph.Circulation`](Maths/Graph/Circulation.lean) and [`EulerianTrail`](Maths/Graph/EulerianTrail.lean) |
| Additive difference constraints and cycle feasibility | [`Additive.Potentials`](Maths/Multitubes/Additive/Potentials.lean) and [`Additive.Mixed`](Maths/Multitubes/Additive/Mixed.lean) |
| Gain-graph and voltage-graph switching and balance | [`Maths.Multitubes.Switching`](Maths/Multitubes/Switching.lean) and [`Symmetric`](Maths/Multitubes/Symmetric.lean) |
| Frustration index and balancing deletions | [`Maths.Multitubes.Frustration`](Maths/Multitubes/Frustration.lean) |
| Counting internal extensions | [Deficit histograms and exact counting](RESULTS.md#result-26) |
| What can a scalar count observe? | [Full abstraction and exact linear dimension](RESULTS.md#result-29) |
| Realizing counts on two Boolean ports | [Pinned counts, full response and minimum hidden size](RESULTS.md#result-27) |
| Recognizing all nine extension counts | [Divisibility and the limits of polynomial tests](RESULTS.md#result-28) |
| Which common scales are possible? | [Ratio tests and the exact multiplier in the divisibility family](RESULTS.md#result-30) |
| Pinned counts at three or more ports | [Hidden independence, exact scale and Fourier support](RESULTS.md#result-31) |
| Which ports belong together? | [Independent factors from graph structure or scalar experiments](RESULTS.md#result-32) |
| Pinned counts at selected pairs | [Sharp change at the first cycle](RESULTS.md#result-33) |
| Realizing doubled counts | [Optimal orientations on the observation graph](RESULTS.md#result-36) |
| Tripled counts | [Three-state rounding and the obstruction at four](RESULTS.md#result-42) |
| Exactness at arbitrary scale | [Divisibility and endpoint allocations](RESULTS.md#result-39) |
| Inferring independence from samples | [Sharp cost of knowing the total](RESULTS.md#result-37) |
| Preserving every visible equilibrium | [Minimum hidden vertices and an optimality certificate](RESULTS.md#result-25) |
| Replacing nonlinear network pieces under feedback | [Boundary closure and single-port tests](RESULTS.md#result-24) |
| Cheapest changed returns under gluing | [Port distances, the two-record test and summary size](RESULTS.md#result-23) |
| Interchangeability under external round trips | [Port reachability and the two-record test](RESULTS.md#result-19) |
| Graphs of elements, derived graphs, path lifting, and monodromy | [`Maths.Multitubes.ElementsGraph`](Maths/Multitubes/ElementsGraph.lean) |
| Graph morphisms and isomorphisms | [`Maths.Graph.Morphism`](Maths/Graph/Morphism.lean) |
| Parallel relational walks and closed-walk certificates for Boolean constraints | [Relational symmetry](Maths/Multitubes/RelationalSymmetry.lean) and [Boolean constraints](Maths/Multitubes/BooleanConstraints.lean) |
| Functors from the integer groupoid and the inertia groupoid | [Inertia](Maths/CategoryTheory/Inertia.lean) |
| Limits from endomorphisms at one base object | [Base invariants](Maths/Graph/BaseInvariants.lean) |
| Fixed-point objects under rotation of a closed walk | [Fixed-point rotation](Maths/Graph/FixedPointRotation.lean) |
| Path categories, mathlib quivers, and flat functors on paths | [`Maths.Graph.PathCategory`](Maths/Graph/PathCategory.lean), [`Quiver`](Maths/Graph/Quiver.lean), and [`FlatPathFunctor`](Maths/Graph/FlatPathFunctor.lean) |
| Max-plus cycle means, critical graphs, and eigenvectors | [`Additive.CycleMean`](Maths/Multitubes/Additive/CycleMean.lean), [`CriticalGraph`](Maths/Multitubes/Additive/CriticalGraph.lean), and [`Eigenvector`](Maths/Multitubes/Additive/Eigenvector.lean) |
| Maximizing circulations and rotation sets of edge rewards | [Directed circulations](Maths/Multitubes/Additive/DirectedCirculation.lean) and [rotation sets](Maths/Multitubes/Additive/RotationSet.lean) |
| Functions between possibly different fibers along edges | [`Maths.Multitubes.Basic`](Maths/Multitubes/Basic.lean) |
| Morphisms, lax and oplax morphisms, and closure soundness | [`Maths.Multitubes.Morphism`](Maths/Multitubes/Morphism.lean) |
| Relations between possibly different fibers along edges | [`Maths.Multitubes.Relational`](Maths/Multitubes/Relational.lean) |
| Path independence, trivial holonomy, or exact-section normal forms | [`Maths.Multitubes.Exact`](Maths/Multitubes/Exact.lean) and [`NormalForms`](Maths/Multitubes/NormalForms.lean) |
| Least solutions of monotone graph inequalities | [`Maths.Multitubes.Closure`](Maths/Multitubes/Closure.lean) |
| Feasibility of monotone piecewise-affine edge inequalities on the real line | [Result 17](RESULTS.md#result-17) |
| Bellman fixed points generated by holonomy fixed points, and their uniqueness | [`Maths.Multitubes.HolonomyGeneration`](Maths/Multitubes/HolonomyGeneration.lean) |
| Counterexamples showing which hypotheses of the section theorems cannot be dropped | [`Maths.Multitubes.Examples`](Maths/Multitubes/Examples.lean) |
| Path closure filtered by walk weight, and greedy Dijkstra-ordered closure | [`Maths.Multitubes.FilteredClosure`](Maths/Multitubes/FilteredClosure.lean) |
| Fair local relaxation and finite covering sweeps | [`Maths.Multitubes.Worklist`](Maths/Multitubes/Worklist.lean) |
| Exact, lax, oplax, or per-edge mixed constraints | [`Maths.Multitubes.Mixed`](Maths/Multitubes/Mixed/Basic.lean) |
| Mixed constraints reducible through lower adjoints | [`Mixed.AdjointOrder`](Maths/Multitubes/Mixed/AdjointOrder.lean) and [`Mixed.Closure`](Maths/Multitubes/Mixed/Closure.lean) |
| Finite inequalities and executable rational witness checking | [`FiniteInequality.Basic`](Maths/LinearProgramming/FiniteInequality/Basic.lean) and [`CertificateCheck`](Maths/LinearProgramming/FiniteInequality/CertificateCheck.lean) |
| Balanced active certificates for least residual levels | [`FiniteInequality.OptimalCertificate`](Maths/LinearProgramming/FiniteInequality/OptimalCertificate.lean) |
| Maps of the form `x ↦ max a (b + c * x)` | [`Maths.Multitubes.MaxAffine`](Maths/Multitubes/MaxAffine/Basic.lean) |
| Finite-policy description of max-affine spectra | [`MaxAffine.PolicySpectrum`](Maths/Multitubes/MaxAffine/PolicySpectrum.lean) |
| Reachability criteria for max-affine eigenvectors | [`MaxAffine.ReachableLowerBounds`](Maths/Multitubes/MaxAffine/ReachableLowerBounds.lean) and [`ReducibleExamples`](Maths/Multitubes/MaxAffine/ReducibleExamples.lean) |
| Strict contractive gauges from finite closed-walk checks | [`MaxAffine.ContractiveGauge`](Maths/Multitubes/MaxAffine/ContractiveGauge.lean) |
| Least max-affine radii and contractive Bellman iteration | [`MaxAffine.RadiusFixedPoint`](Maths/Multitubes/MaxAffine/RadiusFixedPoint.lean) |
| Deterministic quotient splitting, short conflicting words and the Myhill–Nerode projection | [Automata dossier](Applications/Automata/) and [sharp witness bounds](RESULTS.md#result-18) |
| Executable finite-state reachability | [`ProgramSemantics.FiniteReachability`](Applications/ProgramSemantics/ProgramSemantics/FiniteReachability.lean) |
| Finite abstract analysis of infinite concrete state spaces | [`ProgramSemantics.AbstractAnalysis`](Applications/ProgramSemantics/ProgramSemantics/AbstractAnalysis.lean) |
| Affine sensor consistency and optimal uniform tolerance | [`CellularSheaves.OptimalTolerance`](Applications/CellularSheaves/CellularSheaves/OptimalTolerance.lean) |
| Finite-horizon hitting and barrier certificates | [`StochasticProcesses.HittingBarrier`](Applications/StochasticProcesses/StochasticProcesses/HittingBarrier.lean) |
| Harmonicity under stationary laws and rigidity under ergodic holonomy | [Stationary sections](Applications/StochasticProcesses/StochasticProcesses/StationarySections.lean) and [ergodic sections](Applications/StochasticProcesses/StochasticProcesses/ErgodicSections.lean) |
| Quantum detector report sensitivity and exactness under faithful states | [Minimum suppression costs](RESULTS.md#result-16) and [faithful sections](Applications/QuantumChannels/QuantumTransport/FaithfulSections.lean) |
| Entanglement after local dephasing | [A separability test for forests and sharp phase bounds](RESULTS.md#result-34) |
| Dephasing with cycles | [Even rings, cacti and a partial-transpose test on crossing graphs](RESULTS.md#result-35) |
| Overlapping cycles | [Two squares sharing an edge](RESULTS.md#result-38) |
| Composition at a shared vertex | [Multiplying coherence capacities and adding integer costs](RESULTS.md#result-40) |
| Cycles through one edge | [An exact separability criterion for any number of even rings](RESULTS.md#result-41) |
| Larger boundaries | [Recoverable subset profiles for dephasing and integer demands](RESULTS.md#result-43) |
| Parallel paths | [Exact separability and sampling, including a threshold reversal](RESULTS.md#result-44) |
| Complete bipartite graphs | [Linear decision and product-state sampling](RESULTS.md#result-45) |
| Noise allocation | [A convex region from a zero-free polydisc](RESULTS.md#result-46) |
| Learning a hidden graph's response | [Small experiments and exact parity compression](RESULTS.md#result-47) |
| Dense graph states | [Partial transpose by binary cut rank](RESULTS.md#result-48) |
| Entanglement on small blocks | [One certificate for a continuum of noise levels](RESULTS.md#result-49) |
| Learning from imprecise thresholds | [Matching precision bounds in the worst case](RESULTS.md#result-50) |
| Perturbations beyond graph states | [Local equivalence of one cut test and full separability](RESULTS.md#result-51) |
| Coherent gate errors | [The threshold response of all pairs in one reverse pass](RESULTS.md#result-52) |
| Thermal graph states | [Counting independent sets from separability thresholds](RESULTS.md#result-53) |
| Fixed accuracy | [Local positivity tests](RESULTS.md#result-54) and [tree neighbourhoods](RESULTS.md#result-55) |
| Shared neighbours and paths | [Relative threshold bound](RESULTS.md#result-56) and [exact boundary patches](RESULTS.md#result-57) |
| Many shared neighbours | [Exactness from a weighted independent set bound](RESULTS.md#result-58) |
| Finite graph covers | [Exact criterion and strict separations between preparation methods](RESULTS.md#result-59) |
| Kay’s fixed-cut conjecture | [PPT decides separability across any cut](RESULTS.md#result-60) |
| Full separability at rank-width one | [A linear product preparation for nested complete bipartite joins](RESULTS.md#result-61) |
| Replacing adjacent sites in graph states | [Full separability for nested joins around an even cycle and other certified cores](RESULTS.md#result-62) |
| Graph states with six terminals | [A finite reduction for arbitrary neighbourhood multiplicities](RESULTS.md#result-63) |
| A limit of the graph-state substitution proof | [An entangled remainder on a union of four-cycles](RESULTS.md#result-64) |
| Joint substitution in a certified graph state | [Degree seven, ten terminals and unbounded junctions](RESULTS.md#result-65) |
| Squarefree graph-state certificates | [A dedicated neighbour for every pair](RESULTS.md#result-66) |
| Squarefree graph-state certificates | [One missing pair and the orientation formula](RESULTS.md#result-67) |
| Thermal graph states | [Six terminals with pairs and one larger neighbourhood](RESULTS.md#result-68) |
| Squarefree graph-state certificates | [A matching of missing pairs](RESULTS.md#result-69) |
| Squarefree graph-state certificates | [Separating the components of the missing pairs](RESULTS.md#result-70) |
| Squarefree graph-state certificates | [A triangle of missing pairs and a clique reduction](RESULTS.md#result-71) |
| Thermal graph states | [Shortening paths and four independent cycles](RESULTS.md#result-72) |
| Thermal graph states | [One vertex meeting every cycle](RESULTS.md#result-73) |
| Thermal graph states | [Arbitrary incidence graphs and one extra site](RESULTS.md#result-74) |
| Thermal graph states | [Three sites of arbitrary degree](RESULTS.md#result-75) |
| Thermal graph states | [Deleting one vertex to reach an outerplanar graph](RESULTS.md#result-76) |
| Thermal graph states | [Deleting gates and testing parity](RESULTS.md#result-77) |
| Thermal graph states | [One variable phase at arbitrary strength](RESULTS.md#result-78) |
| Thermal graph states | [Copying a terminal of unbounded degree](RESULTS.md#result-79) |
| Thermal graph states | [A uniform separable part at the singular face](RESULTS.md#result-80) |
| Thermal graph states | [Cut separability of the entire squarefree simplex](RESULTS.md#result-81) |
| Thermal graph states | [Subtracting a control and going beyond Pauli products](RESULTS.md#result-82) |
| Thermal graph states | [Resolving the degree-four Pauli obstruction](RESULTS.md#result-83) |
| Thermal graph states | [Exponentially many forbidden Pauli coefficients](RESULTS.md#result-84) |
| Thermal graph states | [An optimal product preparation on parallel paths](RESULTS.md#result-85) |
| Thermal graph states | [A fully PPT obstruction to the marked induction](RESULTS.md#result-86) |
| Thermal graph states | [Choosing a mark with only two singular cuts](RESULTS.md#result-87) |
| Thermal graph states | [Counting singular cuts without diagonalization](RESULTS.md#result-88) |
| Thermal graph states | [Reducing at an oriented edge](RESULTS.md#result-89) |
| Thermal graph states | [The sharp cost of splitting a marked vertex](RESULTS.md#result-90) |
| Thermal graph states | [An unbounded gap in the diagonal comparison](RESULTS.md#result-91) |
| Thermal graph states | [The exact cost of a simultaneous split](RESULTS.md#result-92) |
| Thermal graph states | [Entanglement with only two singular cuts](RESULTS.md#result-93) |
| Thermal graph states | [The exact growth rate with two shared vertices](RESULTS.md#result-94) |
| Thermal graph states | [Replacing an edge by a graph](RESULTS.md#result-95) |
| Thermal graph states | [Growing a separable threshold inside an arbitrary graph](RESULTS.md#result-96) |
| Thermal graph states | [Several components near their separability thresholds](RESULTS.md#result-97) |
| Thermal graph states | [A smallest failure stays away from zero coherence](RESULTS.md#result-98) |
| Thermal graph states | [One functional must detect every edge](RESULTS.md#result-99) |
| Thermal graph states | [Repeated edge splitting can produce entanglement](RESULTS.md#result-100) |
| Thermal graph states | [Shortening paths using only independent noise](RESULTS.md#result-101) |
| Thermal graph states | [Five independent cycles](RESULTS.md#result-102) |
| Thermal graph states | [Removing a degree-two site between nested neighbourhoods](RESULTS.md#result-103) |
| Thermal graph states | [Using polynomial certificates at physical noise levels](RESULTS.md#result-104) |
| Thermal graph states | [One representative for a pair](RESULTS.md#result-105) |
| Thermal graph states | [Substitution at a physical threshold](RESULTS.md#result-106) |
| Thermal graph states | [Keeping formal copies at a fixed noise level](RESULTS.md#result-107) |
| Thermal graph states | [A sixth terminal with no restriction on repetitions](RESULTS.md#result-108) |
| Thermal graph states | [Adding common neighbours to two of six terminals](RESULTS.md#result-109) |
| Thermal graph states | [Restoring repeated sites around an oriented edge](RESULTS.md#result-110) |
| Thermal graph states | [Matching the flips at one end of an edge](RESULTS.md#result-111) |
| Thermal graph states | [How much can one colour pay?](RESULTS.md#result-112) |
| Thermal graph states | [Three sign words at one temperature](RESULTS.md#result-113) |
| Thermal graph states | [Full-separability thresholds multiply at a shared qubit](RESULTS.md#result-114) |
| Thermal graph states | [Recovering a thermal threshold from integer tables](RESULTS.md#result-115) |
| Thermal graph states | [A finite simplex around each threshold](RESULTS.md#result-116) |
| Thermal graph states | [Two free endpoints and descent on an oriented edge](RESULTS.md#result-117) |
| Thermal graph states | [Pairing two copies of the spectrum](RESULTS.md#result-118) |
| Thermal graph states | [Sharp Bloch caps and a one-qubit reduction](RESULTS.md#result-119) |
| Thermal graph states | [A lower bound for independent filters](RESULTS.md#result-120) |
| Thermal graph states | [Complete bipartite graphs minus a matching](RESULTS.md#result-121) |
| Thermal graph states | [A rank obstruction to adaptive auxiliary edges](RESULTS.md#result-122) |
| Thermal graph states | [Full separability on dense graphs of small discrepancy](RESULTS.md#result-123) |
| Thermal graph states | [Exceptional sites in a random background](RESULTS.md#result-124) |
| Thermal graph states | [Eliminating ordinary sites before the exceptions](RESULTS.md#result-125) |
| Thermal graph states | [Arbitrary exceptions on one colour](RESULTS.md#result-126) |
| Thermal graph states | [When neither colour works as the marked set](RESULTS.md#result-127) |
| Thermal graph states | [A coherence budget independent of the surrounding graph](RESULTS.md#result-128) |
| Thermal graph states | [Matching both orientations with three tilted axes](RESULTS.md#result-129) |
| Thermal graph states | [The exact price of closing a cycle](RESULTS.md#result-130) |
| Thermal graph states | [Keeping the price when replacing other edges](RESULTS.md#result-131) |
| Thermal graph states | [Replacing a two-edge path by a graph](RESULTS.md#result-132) |
| Thermal graph states | [Forgetting the order at a boundary](RESULTS.md#result-133) |
| Thermal graph states | [Which edges did the selection miss?](RESULTS.md#result-134) |
| Thermal graph states | [What a counterexample must reveal](RESULTS.md#result-135) |
| Thermal graph states | [Any number of disjoint missed edges](RESULTS.md#result-136) |
| Thermal graph states | [When the missed edges share endpoints](RESULTS.md#result-137) |
| Thermal graph states | [Long paths on an arbitrary bipartite graph](RESULTS.md#result-138) |
| Thermal graph states | [Keeping a spanning forest intact](RESULTS.md#result-139) |
| Thermal graph states | [Changing the simplex on the original graph](RESULTS.md#result-140) |
| Thermal graph states | [When all the weights must return to one](RESULTS.md#result-141) |
| Thermal graph states | [How many simplex vertices must be prepared together?](RESULTS.md#result-142) |
| Thermal graph states | [The optimal shortcut for a whole path](RESULTS.md#result-143) |
| Thermal graph states | [Keeping every edge of the core](RESULTS.md#result-144) |
| Thermal graph states | [Comparing two attachments in every exterior](RESULTS.md#result-145) |
| Thermal graph states | [Why a product basis has to adapt](RESULTS.md#result-146) |
| Thermal graph states | [Two vertices that never meet](RESULTS.md#result-147) |
| Thermal graph states | [Reconnecting paths after deleting a cycle vertex](RESULTS.md#result-148) |
| Thermal graph states | [Two marked vertices and a hub of arbitrary degree](RESULTS.md#result-149) |
| Thermal graph states | [Four marks, two hubs and three families of paths](RESULTS.md#result-150) |
| Thermal graph states | [A fourth index and three hubs](RESULTS.md#result-151) |
| Thermal graph states | [Removing one-colour terms from the zero pattern](RESULTS.md#result-152) |
| Thermal graph states | [Superadditivity of squared eigenvalue gains](RESULTS.md#result-153) |
| Thermal graph states | [Eight qubits that separate across every cut](RESULTS.md#result-154) |
| Thermal graph states | [How restoring a vertex pays for a split](RESULTS.md#result-155) |
| Thermal graph states | [Independent coins for singleton parts](RESULTS.md#result-156) |
| Thermal graph states | [Removing odd groups from a parity kernel](RESULTS.md#result-157) |
| Thermal graph states | [Sharing mixed coefficients on four terminals](RESULTS.md#result-158) |
| Thermal graph states | [A stabilizer retains its bias after distant measurements](RESULTS.md#result-159) |
| Thermal graph states | [One sign stays biased, several can count solutions](RESULTS.md#result-160) |
| Thermal graph states | [Splitting one generator into two in the zero replica](RESULTS.md#result-161) |
| Thermal graph states | [The cost of a common contact](RESULTS.md#result-162) |
| Thermal graph states | [Changing one connected component at a time](RESULTS.md#result-163) |
| Thermal graph states | [One worst choice of signs for many components](RESULTS.md#result-164) |
| Thermal graph states | [Packing even cuts before preparing the state](RESULTS.md#result-165) |
| Thermal graph states | [Two incompatible ways to split a seven-site selection](RESULTS.md#result-166) |
| Thermal graph states | [Three ways to finish the split](RESULTS.md#result-167) |
| Thermal graph states | [Two marked twins in an arbitrary graph](RESULTS.md#result-168) |
| Thermal graph states | [One merge for a whole set of sites](RESULTS.md#result-169) |
| Thermal graph states | [Every pattern on an incidence graph with one extra site](RESULTS.md#result-170) |
| Thermal graph states | [A sharp sign comparison for every pattern](RESULTS.md#result-171) |
| Thermal graph states | [Charging a parity of sites](RESULTS.md#result-172) |
| Thermal graph states | [One preparation for every root](RESULTS.md#result-173) |
| Thermal graph states | [Preserving the cost at a shared vertex](RESULTS.md#result-174) |
| Thermal graph states | [One preparation for overlapping cycles](RESULTS.md#result-175) |
| Thermal graph states | [From a triangular expansion to all root comparisons](RESULTS.md#result-176) |
| Thermal graph states | [Separating two sets of contacts](RESULTS.md#result-177) |
| Thermal graph states | [Removing tags across arbitrary paths](RESULTS.md#result-178) |
| Thermal graph states | [Keeping just one colour whole](RESULTS.md#result-179) |
| Thermal graph states | [Splitting a root by its selected neighbours](RESULTS.md#result-180) |
| Thermal graph states | [Positive grouped weights can still require entanglement](RESULTS.md#result-181) |
| Thermal graph states | [A single eigenvalue tests each restriction after splitting](RESULTS.md#result-182) |
| Thermal graph states | [When two centres cancel at an old site](RESULTS.md#result-183) |
| Thermal graph states | [Which first layers can be prepared separately?](RESULTS.md#result-184) |
| Thermal graph states | [How much of the first layer can we remove?](RESULTS.md#result-185) |
| Thermal graph states | [Three exact thresholds on a tree](RESULTS.md#result-186) |
| Thermal graph states | [Three thresholds for isolating a thermal centre](RESULTS.md#result-187) |
| Thermal graph states | [When do Pauli axes suffice for a separable graph state?](RESULTS.md#result-188) |
| Thermal graph states | [Every bipartite graph through thirteen sites](RESULTS.md#result-189) |
| Thermal graph states | [Keeping both ends of every edge in a matching separate](RESULTS.md#result-190) |
| Thermal graph states | [When does the extension from an arbitrary slice work?](RESULTS.md#result-191) |
| Thermal graph states | [Compressing a joint party and separating three arbitrary sites](RESULTS.md#result-192) |
| Thermal graph states | [Compressing the joint party to one qubit per control](RESULTS.md#result-193) |
| Thermal graph states | [Four individual qubits and one joint party](RESULTS.md#result-194) |
| Thermal graph states | [Which auxiliary neighbourhoods can convex mixing remove?](RESULTS.md#result-195) |
| Thermal graph states | [One neighbourhood forces the entire Bell table](RESULTS.md#result-196) |
| Thermal graph states | [How many copies can detect a failure of full separability?](RESULTS.md#result-197) |
| Thermal graph states | [Which local Bloch magnitudes can stay fixed?](RESULTS.md#result-198) |
| Thermal graph states | [Relative accuracy for full separability at fixed binary rank](RESULTS.md#result-199) |
| Thermal graph states | [Full separability at binary rank three and beyond](RESULTS.md#result-200) |
| Thermal graph states | [Simultaneous substitution with overlapping neighbourhoods](RESULTS.md#result-201) |
| Thermal graph states | [Full separability through binary rank four](RESULTS.md#result-202) |
| Thermal graph states | [After averaging, all interpolation remainders pass every partial transpose](RESULTS.md#result-203) |
| Thermal graph states | [A bad preparation of a good state](RESULTS.md#result-204) |
| Thermal graph states | [Copying a vertex of unbounded degree](RESULTS.md#result-205) |
| Thermal graph states | [Incidence graphs with repeated exceptional neighbourhoods](RESULTS.md#result-206) |
| Thermal graph states | [Copying both ends of an edge](RESULTS.md#result-207) |
| Thermal graph states | [Five neighbour types suffice for copying](RESULTS.md#result-208) |
| Thermal graph states | [The squarefree simplex through binary rank three](RESULTS.md#result-209) |
| Thermal graph states | [Copying with six neighbour types or local rank four](RESULTS.md#result-210) |
| Thermal graph states | [Correlated errors after copying both ends of an edge](RESULTS.md#result-211) |
| Thermal graph states | [Can a distant graph change a separability threshold?](RESULTS.md#result-212) |
| Thermal graph states | [What five stabilizer generators can see](RESULTS.md#result-213) |
| Thermal graph states | [Full separability under repetition with several shared qubits](RESULTS.md#result-214) |
| Thermal graph states | [Three sign changes allow thermal mixtures and four can fail](RESULTS.md#result-215) |
| Thermal graph states | [Exponentially many local settings on a noisy tree](RESULTS.md#result-216) |
| Thermal graph states | [Cancellation among the contacts of shared qubits](RESULTS.md#result-217) |
| Thermal graph states | [Dominating sets count Pauli settings on forests](RESULTS.md#result-218) |
| Thermal graph states | [Arbitrary local bases on a noisy path](RESULTS.md#result-219) |
| Thermal graph states | [A connected zero-sum test for shared qubits](RESULTS.md#result-220) |
| Thermal graph states | [Testing exclusive contacts by components](RESULTS.md#result-221) |
| Thermal graph states | [Leading constants for repeated backgrounds](RESULTS.md#result-222) |
| Thermal graph states | [Exactness after finitely many repetitions](RESULTS.md#result-223) |
| Thermal graph states | [A coherent common neighbour](RESULTS.md#result-224) |
| Thermal graph states | [A nearly noiseless site of arbitrary degree](RESULTS.md#result-225) |
| Quantum correlations | [Full equatorial correlations at zero fidelity](RESULTS.md#result-226) |
| Quantum correlations | [A certified ball of correlations](RESULTS.md#result-227) |
| Quantum correlations | [The sharp equatorial radius for graph states](RESULTS.md#result-228) |
| Quantum correlations | [Zero fidelity and spanning-tree parity](RESULTS.md#result-229) |
| Certified optimal timing from max-plus bottleneck cycles | [`DiscreteEventSystems.CertifiedSchedule`](Applications/DiscreteEventSystems/DiscreteEventSystems/CertifiedSchedule.lean) |
| Error bounds and least radii for switched and hybrid executions | [`SwitchedHybridControl.LeastRadius`](Applications/SwitchedHybridControl/SwitchedHybridControl/LeastRadius.lean) |
| Affine, max-affine, Loynes, or two-sided clamped recurrences | [`Maths.Recursion`](Maths/Recursion/TransferSummary.lean) and [`ClampedAffineFixedPoint`](Maths/Recursion/ClampedAffineFixedPoint.lean) |
| Single crossing and unique fixed points of concave maps; Möbius and upper-clamped affine composition | [`Maths.Recursion.ConcaveCrossing`](Maths/Recursion/ConcaveCrossing.lean) |
| Fourier–Motzkin elimination, Farkas alternatives, or LP duality | [`Maths.LinearProgramming`](Maths/LinearProgramming/FourierMotzkin.lean) |

This is not intended to replace a general-purpose graph-algorithms package: in particular, it is
not a max-flow/min-cut implementation. Its flow results concern walk multiplicities,
circulations, decomposition, and the certificates used by the transport theory. Likewise, the
core theory is discrete; continuous-time or analytic structure must be supplied by an
application-specific layer.

The [`Applications/`](Applications/) directory contains domain interpretations and downstream
client packages built on the reusable transport specializations. Max-plus and max-affine
transport belong to the library independently of the queueing, stopping, or control models that
may use them. Compiled capstones connect finite reachability with typed-walk execution and least
path closure. Finite abstract saturation also proves safety for infinite concrete state spaces
through lax transport morphisms. Other capstones connect finite-horizon hitting with stopped-kernel
probabilities and barriers, timed synchronization with optimal bottleneck-cycle schedules, and
affine sensor consistency with rational certificates and an attained least uniform tolerance.
The switched and hybrid control client proves geometric error bounds in a contractive gauge,
robustness under bounded bias perturbations, a least invariant-radius construction with an exact
upper-budget criterion, and executable rational checking of radius and infeasibility certificates.
These results concern finite executions or explicitly defined finite-horizon suprema; they do
not introduce continuous-time semantics or an infinite-trajectory probability measure.

## How general is the infrastructure?

The assumptions increase only when the mathematics needs them.

| Layer | Required structure |
| --- | --- |
| Graphs, walks, transport, and holonomy | Arbitrary vertex and edge types; arbitrary fiber types and edge functions |
| Relation-labelled transport | Arbitrary endpoint relations; no order or algebraic structure |
| Exact sections | Equality only |
| Mixed edge constraints | An arbitrary relation on each fiber |
| Propagation of lax or oplax constraints along walks | Preordered fibers and monotone edge maps |
| Path closure and least Bellman majorants | Complete-lattice fibers, with the relevant monotonicity or join preservation |
| Additive potential and cycle criteria | Ordered additive structure; finiteness and cancellation only where stated |
| Gain-graph switching | Monoid labels and unit-valued switching functions; groups recover the classical case |
| Max-affine theory | Real scalar maps with the hypotheses stated by each theorem |

In particular, the generic infrastructure is not restricted to group actions. Group-valued gain
graphs are one specialization. Exact transport works for arbitrary functions, including
noninvertible ones. Mixed transport does not require an order merely to state or manipulate its
edge constraints. Complete lattices, adjoints, finiteness, and scalar algebra enter in separate
theorems rather than in the definition of transport.

## What the core formalizes

The core library includes the following theorem families.

- **Graphs, walks, and flows.** Typed finite walks retain edge identities and encode endpoint
  compatibility. Their edge multiplicities satisfy endpoint-corrected flow conservation; closed
  walks produce circulations. Directed multigraphs present mathlib quivers: typed walks are quiver paths,
  and the path category is mathlib's free category. The graph layer also includes Eulerian
  realization, infinite walks, zero-charge lassos, and the condensation into strongly connected
  components. Bounded potentials and walk budgets belong to the additive
  specialization.
- **Additive potentials.** On an arbitrary real-weighted graph, a potential above lower data
  exists exactly when the starting value plus walk weight is bounded above at each destination.
  The vertexwise suprema give the least such potential. With zero lower data these are the
  ordinary incoming walk weights. One uniform bound on all walk weights characterizes a
  potential bounded above and below. With finitely many vertices, an unrestricted real
  potential exists exactly when the edge weights are bounded above and closed walks have
  nonpositive weight. With finitely many edges the cycle test alone works over a linearly
  ordered additive monoid when translations preserve order and left translations reflect it.
  For partially ordered additive groups, binary joins suffice in place of a linear order.
  [Potential criteria](Maths/Multitubes/Additive/Potentials.lean) ·
  [Uniform walk budgets](Maths/Multitubes/Additive/Budget.lean) ·
  [Infinite-graph counterexamples](Maths/Multitubes/Examples.lean).
  The additive theory also includes circulation duals, strongly connected decompositions, shortest
  closed-walk witnesses, quantitative defect bounds, and mixed-mode closed-walk and path-closure
  criteria.
- **Max-plus spectral theory.** The additive layer includes cycle means, Karp's formula, critical
  graphs, Kleene-star generators, subeigenvectors, and eigenvectors.
- **Gain graphs.** Monoid-valued walk labels compose in path order. Switching acts through
  unit-valued vertex functions, balance is switching-invariant, and when every edge lies on a
  closed walk balance is equivalent to switching-triviality. On the symmetrization this gives
  Zaslavsky's balance theorem for unit-valued gains with no connectivity hypothesis. Constraints
  given by bijections are satisfiable exactly at the common fixed points of the base holonomies.
  Frustration indices are characterized by deletion and bounded below by disjoint unbalanced
  cycles.
- **Graphs of elements.** Every transport unfolds into a graph over its base: the derived graph
  of a voltage graph, or the state graph of a relation. Walks lift uniquely, holonomy is
  monodromy, sections are sheets, and switching acts by graph isomorphism.
- **Function-labelled walk semantics.** Arbitrary edge functions compose chronologically.
  Transport respects concatenation, and exact, lax, and oplax edge constraints propagate along
  suitable walks. Fiberwise morphisms commute with all walk maps and preserve sections;
  lax and oplax morphisms preserve the corresponding ordered sections and give a global soundness
  bound between least lax-majorant closures. A section is itself a morphism out of the transport
  with one-point fibers.
- **Relation-labelled walk semantics.** Arbitrary edge relations compose existentially. Their
  native walk relations agree exactly with ordinary walk maps under the existential-image
  embedding into powersets; point-valued relational sections become singleton-valued oplax
  sections, and optional path closure is exact reachability.
  For Boolean fibers, inconsistency has a certificate of two closed walks at one vertex,
  each ruling out one of its values. A one-vertex example needs both walks.
  [Certificates, reduction graphs and the HoTT interpretation](Applications/THEORY_DICTIONARY.md#walks-in-logic-and-type-theory)
- **Exact transport.** Trivial holonomy, path independence, rooted and strongly connected normal
  forms, categorical retract formulations, and rigidity of potentials are developed without
  assuming a group of labels. A functor on the path category that is flat at both ends of a walk
  with a return sends it to an isomorphism, which is an equivalence of fibers for transport and a
  unit for monoid labels.
- **Fixed points under cyclic rotation.** For arrows $f:X\to Y$ and $g:Y\to X$, an equalizer of
  $gf$ and the identity exists exactly when one exists for $fg$. The two legs induce inverse
  isomorphisms between the fixed-point objects. If $gf=1_X$, then $f$ itself exhibits $X$ as
  the fixed-point object of the projector $fg$ on $Y$.
  [Lean statements and references](Maths/Graph/FixedPointRotation.lean) ·
  [Set-level bijection in mathlib (Yury Kudryashov)](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Dynamics/FixedPoints/Basic.html#Function.bijOn_fixedPoints_comp) ·
  [Universal property of equalizers (Emily Riehl, Definition 3.1.13)](https://emilyriehl.github.io/files/context.pdf#page=106) ·
  [Equalizer API (Kim Morrison and Markus Himmel)](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.html) ·
  [Splitting idempotents (Joël Riou)](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Idempotents/Basic.html)
- **Limits from one base object.** Suppose every object is reachable from a base and has a return
  arrow whose image under the diagram is monic. Evaluation at the base identifies cones of any
  fixed apex with arrows fixed by every base endomorphism. The diagram has a limit exactly when
  those endomorphism images have a wide equalizer, and its inclusion is the base projection.
  For set-valued diagrams the return condition means injectivity. A return that identifies two
  values can hide conflicting outward routes.
  [Categorical criterion and sources](Maths/Graph/BaseInvariants.lean) ·
  [Set-valued counterexample](Maths/Multitubes/Examples.lean)
- **Lax closure.** On complete lattices, the infimum of all lax sections above given lower
  data defines a closure operator for arbitrary edge maps. It gives a lax section for every
  choice of lower data exactly when lax sections are closed under arbitrary infima. Monotone
  edge maps guarantee this. For fixed lower data, monotonicity of the assembled Bellman operator
  makes this infimum its least fixed point. Edge maps preserving the required joins also give an
  explicit formula as a join over walks. For monotone edge maps, fair schedules of local
  relaxations eventually reach the least lax majorant when the product order satisfies ACC.
  Repeated finite sweeps have the same conclusion when each sweep list covers every edge.
  A bound on a finite run can be checked against the seed and the edge contributions actually
  processed. [Closure](Maths/Multitubes/Closure.lean) · [Worklists](Maths/Multitubes/Worklist.lean).
  Filtering the path closure by a natural-number walk weight gives a graded Bellman equation
  and a least graded lax section. A set of weighted generators computes it exactly when the edge image of each
  generator lies below the join of the generators whose weight is at most its own plus the
  edge weight. This is the correctness criterion of Dijkstra-ordered greedy closure, and the
  height of the fiber bounds its number of acceptances.
- **Holonomy generation.** On totally ordered fibers with finitely many edges, every Bellman
  fixed point is the least lax majorant of the lower data joined with its values at the bases
  of tight closed walks, and those values are holonomy fixed points. The fixed points are closed
  under joins. If every holonomy has its fixed points below its pre-fixed points, the fixed
  point is unique. The scalar input for concave maps, together with single crossing of running
  composites and the Möbius and upper-clamped affine composition laws, is in
  `Maths.Recursion`.
- **Equilibrium observations.** On a finite graph with complete chains the solutions form a
  distributive lattice. The maximum number of vertex-disjoint cycles bounds the size of a
  minimal observation conflict ([Result 21](RESULTS.md#result-21)). On finite chains the
  same solver handles readings at specified phases of a repeating trajectory
  ([Result 22](RESULTS.md#result-22)).
- **Feedback and multiplicity.** On monotone subhomogeneous min-max networks, a feedback
  vertex set of size `k` gives a sharp bound of `3^k` equilibria or an interval of values
  at a feedback vertex ([Result 20](RESULTS.md#result-20)).
- **Mixed modes.** Lax, exact, and oplax edges share one relation-parametric interface. When
  appropriate lower adjoints exist, reversing and relabelling the oplax edges reduces the system to
  ordinary lax transport, yielding least-majorant and bounded-sandwich criteria. Separately, a
  complete-lattice Bellman interval characterizes mixed sections without assuming residuals.
- **Finite inequalities.** Farkas-style alternatives, quantitative certificates, arithmetic
  consequences, and sparse witnesses are provided for finite systems. Exact rational arithmetic
  checks externally supplied feasible points and infeasibility certificates, with soundness over
  both rational and real systems. Every attained least worst-residual level has a matching
  normalized balanced certificate; it can be supported on active rows with cardinality at most
  the rank of the row-vector span plus one. With fixed rows and affinely varying offsets, each
  basic normalized certificate gives an affine function of the parameter. Their finite maximum
  is the least feasible level, and each maximizing support tests feasibility throughout its active
  parameter interval. If there are no normalized certificates, every real level is feasible.
- **Max-affine transport.** Max-affine labels are closed under composition and support path
  summaries, scalar fixed-point classifications, contraction results, gauge feasibility,
  holonomy, duality, relaxation levels and thresholds, and spectral results. On finite graphs with
  nonnegative slopes and an incoming edge at every vertex, the spectrum equals the relaxation set
  when vertices carrying constant branches or contracting closed walks reach every vertex. At the
  least level, reachable critical vertices of an optimal certificate also suffice, without strong
  connectivity. A strict contractive gauge selects the least feasible radius above arbitrary lower
  data, with geometric Bellman iteration bounds and no incoming-edge assumption. For finite graphs
  with an incoming edge at every vertex, the spectrum is represented as a finite union of closed
  convex policy-level sets.
- **Related foundations.** Independent modules cover Eulerian trails, circulations, infinite
  walks, zero-charge lassos, join-semidirect labels, reflected recurrences,
  Fourier–Motzkin elimination, and standard-form linear-programming duality.

Every source file begins with a module docstring listing its main definitions and results,
with implementation notes and references where they help. Those docstrings are the most direct API guide once you have
chosen a topic from the table above.

## Capstone results

These results are built on the core and use its vocabulary.
- [`RESULTS.md`](RESULTS.md) states each one self-contained.
- [Research programme](RESEARCH.md) connects the results and lists the outstanding proofs.
- [`PRIOR_ART.md`](PRIOR_ART.md) records the closest known results.
- The algorithm notes under [`Applications/`](Applications/README.md) give the algorithms, proofs
  and checkers.

Each row links to its statement and status in [`RESULTS.md`](RESULTS.md#status-tags); the
Lean declarations are listed in the Formalization section of the result's note.

| Result | Modules |
| --- | --- |
| **Equilibrium selection.** Among the finite Bellman fixed points of a network of continuous concave nondecreasing maps without identity holonomies, only the greatest can be Lyapunov stable. It is stable exactly when no closed walk in its zero set has slope at zero above one, and it attracts every orbit positive on its support. Linearization gives exponential stability for monotone networks. ([Result 10](RESULTS.md#result-10)) | [`ConcaveSelection`](Maths/Networks/ConcaveSelection.lean), [`ConcaveDynamics`](Maths/Networks/ConcaveDynamics.lean), [`Linearization`](Maths/Networks/Linearization.lean), [`ConcaveLinearization`](Maths/Networks/ConcaveLinearization.lean) |
| **Every fixed point of a Möbius network** is the least fixed point joined with generators of three kinds. Without live rays the fixed points correspond to the downsets of the generators and form a finite distributive lattice, and counting them is #P-hard. Top values, such as certainty in belief networks, are covered too. ([Result 11](RESULTS.md#result-11); top values: [result 12](RESULTS.md#result-12)) | [`MobiusFixedLevels`](Maths/Networks/MobiusFixedLevels.lean), [`MobiusFixedLattice`](Maths/Networks/MobiusFixedLattice.lean), [`MobiusTopValues`](Maths/Networks/MobiusTopValues.lean), [`MobiusActivated`](Maths/Networks/MobiusActivated.lean) |
| **Strongly polynomial least lax majorants** for networks of monotone, continuous, subhomogeneous unary maps such as nonnegative Möbius and clamped maps. The method is an exact decision oracle by backward relaxation plus parametric search, with serial and batched comparison schedules. Such an oracle exists exactly when every constraint preserves joins. ([Result 2](RESULTS.md#result-2); where the method stops: [result 3](RESULTS.md#result-3)) | [`Subhomogeneous`](Maths/Recursion/Subhomogeneous.lean), [`BackwardRelaxation`](Maths/Multitubes/BackwardRelaxation.lean), [`SubhomogeneousNetwork`](Maths/Networks/SubhomogeneousNetwork.lean) |
| **Two-player networks.** Finiteness for positive affine data is equivalent to mean-payoff games. One logarithmic residual query and one maximizing-player solve recover the least solution of a rational Möbius network, including clamped edges, infinite coordinates and identity cycles. ([Results 4](RESULTS.md#result-4), [5](RESULTS.md#result-5) and [6](RESULTS.md#result-6)) | [`MeanPayoffEncoding`](Maths/Networks/MeanPayoffEncoding.lean), [`MeanPayoffGate`](Maths/Networks/MeanPayoffGate.lean), [`MinMaxRecovery`](Maths/Networks/MinMaxRecovery.lean), [`ClippedRecovery`](Maths/Networks/ClippedRecovery.lean), [`MobiusPrecision`](Maths/Networks/MobiusPrecision.lean) |
| **Germs of equilibria.** Under the cycle condition, least fixed points of min-max networks have one-sided Taylor germs of every order. They are computed by order-by-order min-max affine systems, which are deterministic discounted games, with the players exchanged at odd orders on the left. First-order germs are as hard as mean-payoff games. ([Result 13](RESULTS.md#result-13)) | [`MinMaxGerm`](Maths/Networks/MinMaxGerm.lean), [`MinMaxGermHigher`](Maths/Networks/MinMaxGermHigher.lean), [`MinMaxLeastFixedPoint`](Maths/Networks/MinMaxLeastFixedPoint.lean), [`MinMaxStrategyGerm`](Maths/Networks/MinMaxStrategyGerm.lean) |
| **Howard's algorithm and strategy iteration.** Every admissible run of the two-case rule obeys structural bounds: at most 2N − 2 steps without creating a closed walk, and O(N^(d+1)) iterations with d distinct weights on strongly connected graphs (O(N^(d+2)) in general). An exponential family refutes the 1998 conjecture of Cochet-Terrasson et al. that the number of iterations is polynomial in the number of arcs, even with positive integer weights and even for halving the optimality gap. On the same family Howard's lexicographic rule is exponential, and so is the library's own strategy iteration for Möbius networks from its all-floor start, on affine and strictly concave Riccati maps and in its nested two-player form. ([Result 7](RESULTS.md#result-7)) | [`MaxAffine.HowardIteration`](Maths/Networks/StrategyIteration/HowardIteration.lean), [`MaxAffine.HowardBounds`](Maths/Networks/StrategyIteration/HowardBounds.lean), [`MaxAffine.HowardGatedRun`](Maths/Networks/StrategyIteration/HowardGatedRun.lean), [`MaxAffine.HowardGatedConsequences`](Maths/Networks/StrategyIteration/HowardGatedConsequences.lean), [note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md) |
| **Exact algebraic degree 2^k.** A closed walk through k concave degree-2 rational maps can have a fixed point of algebraic degree exactly 2^k, so an exact least fixed point need not have polynomial size. ([Result 1](RESULTS.md#result-1)) | [`QuadraticFixedPointDegree`](Maths/Recursion/QuadraticFixedPointDegree.lean) |
| **Certificates of least solutions.** A lax section above the lower data that every vertex attains by a worst-case execution (a seed value carried along a walk) is the least lax majorant. Such certificates exist for every monotone, continuous, subhomogeneous network. ([Result 14](RESULTS.md#result-14)) | [`WorstCaseExecution`](Maths/Networks/WorstCaseExecution.lean) |

## Using the library

Add the repository to a Lake project:

```toml
[[require]]
name = "maths"
git = "https://github.com/elazarg/multitubes"
rev = "main"
```

For a reproducible project, replace `main` with a commit hash. Then fetch dependencies and build:

```sh
lake update
lake exe cache get
lake build
```

Import only the layer you need. Module names follow the directory path, while declaration names
use shallow namespaces. For example, importing `Maths.Multitubes.Basic` exposes
`Maths.Transport`, and importing `Maths.Graph.EdgeGraph` exposes `Maths.EdgeGraph`.

The structural interface is intentionally narrow:

```lean
import Maths.Multitubes.Basic

#check Maths.EdgeGraph
#check Maths.Transport
#check Maths.Transport.walkMap_append
#check Maths.Transport.IsSection
#check Maths.Transport.IsLaxSection
#check Maths.Transport.IsOplaxSection
```

A complete one-edge example shows the shape of the definitions:

```lean
import Maths.Multitubes.Basic

open Maths

def oneEdgeGraph : EdgeGraph Bool Unit where
  source _ := false
  target _ := true

def successorTransport : Transport oneEdgeGraph (fun _ => Nat) where
  edgeMap _ := Nat.succ

example (x : Bool → Nat) :
    successorTransport.IsLaxSection x ↔ Nat.succ (x false) ≤ x true := by
  constructor
  · intro h
    simpa [oneEdgeGraph, successorTransport] using h ()
  · intro h edge
    cases edge
    simpa [oneEdgeGraph, successorTransport] using h
```

For mixed-mode constraints:

```lean
import Maths.Multitubes.Mixed.Basic

#check Maths.EdgeMode
#check Maths.Transport.IsMixedSectionFor
```

For the finite-edge additive cycle criterion:

```lean
import Maths.Multitubes.Additive.Potentials

#check Maths.AdditiveTransport.exists_isPotential_iff_forall_closedWalk_nonpos
```

Use `import Maths` only when you want the complete library. Narrow imports avoid unrelated
algebraic or analytic dependencies and make theorem search more focused.

## Repository layout

The six graph, transport and network groups sit under the `Maths` namespace. The first four are reusable foundations built on
mathlib; the Multitubes layer consumes them, and the Networks layer builds on all five.

| Directory | Contents |
| --- | --- |
| `Maths/Graph/` | Directed multigraphs, typed walks, walk labels, the path category and its quiver presentation, flat path functors, graph morphisms, condensation, circulations, Eulerian trails, infinite walks, zero-charge lassos, and positional strategies |
| `Maths/Recursion/` | Affine, max-affine, and clamped-affine summaries, fixed points, and one-sided and two-sided reflections; scalar theory of concave, Möbius, subhomogeneous and piecewise-linear maps, one-sided germs, and fixed-point degrees |
| `Maths/LinearProgramming/` | Fourier–Motzkin elimination, alternatives, standard-form LP, sparsity, and duality; certificates for finite inequality systems |
| `Maths/Algebra/` | The join-semidirect label algebra |
| `Maths/Multitubes/` | Generic, exact, lax, oplax, mixed, relational, additive, gain-graph, and max-affine transport; the Bellman operator of a monotone transport, holonomy generation of its fixed points, and backward relaxation |
| `Maths/Networks/` | The network theory of the capstone results: Bellman fixed points of concave, Möbius and subhomogeneous networks, min-max networks, germs, dynamics, mean-payoff games; in `StrategyIteration/`, strategy iteration and Howard's algorithm |

The standalone category-theory module in [`Maths/CategoryTheory/`](Maths/CategoryTheory/) depends
only on mathlib.

The umbrella module [`Maths.lean`](Maths.lean) imports everything. Each group is also a separate
Lake target: `MathsGraph`, `MathsRecursion`, `MathsLinearProgramming`, `MathsAlgebra`,
`MathsMultitubes`, and `MathsNetworks`.

[`TERMINOLOGY.md`](TERMINOLOGY.md) fixes the vocabulary used in docstrings and in this README.

[`Applications/`](Applications/) contains domain dossiers, and in
[`Applications/Networks/`](Applications/Networks/) the network algorithms that several of them
share. Selected dossiers also contain independent downstream Lake packages; they import `Maths`
without entering its module or dependency graph.
The [executable application index](Applications/README.md#executable-application-algorithms)
links to the algorithm derivations, Python implementations and reproduction commands.

## Building this repository

The Lean toolchain and the matching mathlib release are pinned in `lean-toolchain` and
`lakefile.toml`. The only additional dependency is
[`fixed-point-theorems`](https://github.com/elazarg/fixed-point-theorems-lean4), used for
Brouwer's theorem in the max-affine eigenproblem. Only `MaxAffine/Eigenproblem` imports it; the
modules that need Brouwer's theorem reach it through that file.

```sh
lake exe cache get
lake build
```

The first command downloads precompiled mathlib artifacts; building mathlib locally can take
substantially longer.

## Verification and maturity

The repository is a standalone research library rather than a finished mathlib contribution.
Its public APIs may continue to evolve as the theory develops.

[`scripts/check.sh`](scripts/check.sh) enforces a clean build with zero errors and zero warnings,
checks that no declaration depends on `sorryAx`, resolves names promised by module docstrings,
and checks style and dependency layering. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. Results that rest on written proofs or external theorems
say so in [`RESULTS.md`](RESULTS.md); nothing in the Lean build depends on them.

[`Paper.lean`](Paper.lean) restates the statements of the paper *Closed-walk criteria for
equations and inequalities on graphs* (`overleaf/closed-walks.tex`) in the paper's order
and under its numbers. Each proof cites the library. Each definition is checked against
the library's by `rfl`, and the file ends with a check that its declarations depend on no axioms
beyond the three above. To audit the formalization of the paper, read the statements of
`Paper.lean` against the printed ones; the build checks the proofs. It is the Lake target `Paper`,
built by `lake build`.

The same target builds [`Paper/Equilibria.lean`](Paper/Equilibria.lean), the companion to
*How many hidden vertices does a max-network need?* The manuscript lives in the separate
Overleaf checkout at `overleaf/hidden-vertices.tex`. The companion follows the numbering
of its formalized results and runs its own axiom audit. [Result 25](RESULTS.md#result-25)
links to the written proofs and the minimization algorithm.

[`Paper/Mobius.lean`](Paper/Mobius.lean) checks the numbered mathematical ingredients of
*Exact least solutions of max-networks with fractional linear edges* in
`overleaf/mobius.tex`. [Result 2](RESULTS.md#result-2) links to the algorithms and the
scope of their proofs. The index at `overleaf/00-index.tex` lists all seven manuscripts.

[`Paper/Counting.lean`](Paper/Counting.lean) accompanies *Counting equilibria under feedback*
in `overleaf/counting-equilibria.tex`. It covers the counting identities, scalar monitors,
local generators and several steps in the two-port realization arguments.
[Result 29](RESULTS.md#result-29) gives the abstraction theorem and
[Result 28](RESULTS.md#result-28) gives the divisibility obstruction.

The code follows mathlib conventions, uses mathlib's style linters, and is licensed under the
[Apache License 2.0](LICENSE).
