# Results

Results built on this library that may interest readers outside it, each stated for someone in or near its field. Each links to a note with the proof, the algorithm and the checks; the note's Formalization section says exactly what is proved in Lean. "New" means unreferenced in the sources checked ([PRIOR_ART.md](PRIOR_ART.md)), which is weaker than new. Several proofs are by Codex, OpenAI's coding agent; the notes say which.

> [!IMPORTANT]
> **An exponential separation on a tree.** At one fixed temperature,
> [entangled degree-three trees](#result-216) require
> [$\Omega(3^{n/2})$ arbitrary local bases](#result-219) or
> [$\Theta(1.839286\ldots^n)$ Pauli bases](#result-218) to rule out
> every fully separable state, even with exact joint probabilities.

<a id="status-tags"></a>**Status.** *Lean*: kernel-checked. *Proof + check*: a written proof, tested by exact computation. *Proof*: a written proof only. *Sketch*: an argument with steps not written out. *Conditional*: rests on a named external theorem not verified here (a *lead*).

**Setting.** A *max-network* is a finite directed graph ($n$ vertices, $m$ edges) with a nondecreasing map $f_e$ on each edge $u\to v$ and a floor $\ell_v\ge0$ at each vertex; its *least solution* is the least $x\ge0$ with $x_v=\max(\ell_v,\max_e f_e(x_u))$. In a *min-max network* some vertices take a minimum instead, which makes it a two-player game. A *nonnegative Möbius map* is $y\mapsto(ay+b)/(cy+d)$ with $a,b,c,d\ge0$ and $ad\ge bc$: the scalar Kalman–Riccati recursion, Beverton–Holt maps, Bayes updates in odds; affine maps are the case $c=0$. $L$ is the bit length of the data.

### <a id="result-1"></a>1. Fixed points of algebraic degree $2^k$
For the concave increasing maps $f(y)=y(y+5)/(2y+1)$ and $g(y)=(y^2+4y+2)/(5(y+1))$, the composite $g\circ f^{\circ(k-1)}$ has a unique positive fixed point, of algebraic degree exactly $2^k$ (reduce modulo 5). Composites of $k$ maps $ay+b-c/(y+d)$ with generic coefficients behave the same. Classical results (Odoni, Morton) concern iterates of one map. So exact least solutions of networks of degree-2 concave maps can need exponential size. *Lean.* [Note](Applications/Networks/algorithms/piecewise-linear-networks.md)

### <a id="result-2"></a>2. Strongly polynomial least solutions for nonlinear single-input constraints
For a max-network of nonnegative Möbius maps with rational data and optional clamps,
the least solution takes $O(n^3(n+m)\log(2+n+m))$ exact operations by batched
backward relaxation. Each finite answer is a quadratic surd with $O(nL)$-bit data.
The decision oracle works for continuous monotone subhomogeneous maps. Exact
parametric search also requires access to the critical values of comparisons.
A forward search with the same asymptotic bound additionally returns attaining
paths and cycles. Even the rule that jumps to the threshold of a best returning
walk takes polynomially many jumps, including on clamped networks.

*Lean* for the decision theorem, numeric residual heights, the abstract parametric
simulation and the forward search seeds and jump rule. *Proof + check* for the
concrete algorithms, their operation counts and intermediate storage bounds.
[Note](Applications/Networks/algorithms/strongly-polynomial-networks.md), [forward search](Applications/Networks/algorithms/lasso-selection.md)

### <a id="result-3"></a>3. Where exact strong polynomiality stops
It extends to concave piecewise-linear maps, minima of Möbius maps, and minimizing vertices whose inputs within their component come from one source. A second source makes finiteness as hard as mean-payoff games: a one-player least solution preserves maxima of the floors, a two-input minimum does not. Outside the bit model, monomials $cy^p$ give values like $2^{2^L}$, and $\log(1+ky)$ or $1-e^{-ky}$ give transcendental fixed points (Hermite–Lindemann). *Lean* for the dividing fact and the reductions; *proof + check* for the complexity bounds; *proof* for transcendence. [Note](Applications/Networks/algorithms/piecewise-linear-networks.md)

### <a id="result-4"></a>4. Two-player affine networks are mean-payoff games
Deciding whether the least solution of a min-max network of affine maps with positive rational data is finite is polynomial-time equivalent to solving mean-payoff games: weights $w$ become gains $1+\varepsilon w'$ of $O(\log nW)$ bits, and back by rounding $K\ln g$. With gains $\lambda^w$ the finite set does not depend on $\lambda>1$, and $(\lambda-1)x_v(\lambda)\to-1/\mathrm{val}(v)$ as $\lambda\to1^+$. *Lean*, with positional values in place of game values; *proof + check* for the limit. [Note](Applications/Networks/algorithms/min-max-networks.md)

### <a id="result-5"></a>5. Two-player networks: small residuals, exact recovery, certificates
For rational nonnegative Möbius maps with optional rational edge clamps, one
approximate fixed point on a logarithmic box and one maximizing-player solve
recover the exact least solution. Identity cycles, zero and infinite values are
allowed. Ranking the original options directly from any admissible answer takes
$\Theta(nL)$ bits of residual precision in the worst case for $n$ vertices and
$L$-bit data. The lower bound holds on strongly connected affine graphs even
after arbitrary positive diagonal rescaling. Even with the exact upper bounds,
interval propagation can take $2^{\Omega(nL)}$ rounds to eliminate its first
option on such a graph. Every option can survive even a test imposing all
one-sided row inequalities and equality in the tested row. Without identity
cycles on the positive support, a finite candidate for the unclamped problem
with that support can also be certified by substitution.

*Lean* for recovery with explicit precision on positive support, the certificate
and the comparison obstruction. *Proof + check* for the full reduction, sharp
precision and both pruning bounds. Polynomial bit time is *conditional* on a
polynomial-time approximate fixed-point solver. [Note](Applications/Networks/algorithms/minmax-recovery.md)

### <a id="result-6"></a>6. Strongly polynomial two-player networks, given mean-payoff games
If integer mean-payoff games are solvable in polynomial time, least solutions of min-max networks of nonnegative Möbius maps, infinite values included and with no cycle condition, are computable in strongly polynomial time; conversely, strongly polynomial finiteness for affine networks would make mean-payoff games polynomial. The proof decides multiplicative cycle signs by an ellipsoid search with integer proxy rewards and adapts policy halving to log coordinates. *Proof + check*, the implementation steps *proof*; *conditional* on mean-payoff games, claimed polynomial by a 2026 preprint (OpenAI). [Note](Applications/Networks/algorithms/minmax-strong-polynomiality.md)

### <a id="result-7"></a>7. Howard's policy iteration is exponential, and so is strategy iteration
Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat (1998) conjectured that Howard's algorithm for max-plus spectral problems needs polynomially many iterations in the number of arcs. It does not: on a family with $55d$ vertices and $146d$ arcs, from a suitable start, every admissible run of their rule takes exactly $6\cdot2^d+3$ iterations, also with positive integer weights of $O(d)$ bits, and the means stay below half the optimum for all but the last six. The same family is exponential for Howard's lexicographic rule, and a perturbation, a discount and a start gadget carry it to deterministic discounted MDPs and to the library's strategy iteration on affine and on concave Riccati networks: exactly $6\cdot2^d+4$ improvements from the all-floor start, for every tie-breaking. Every run of the two-case rule makes fewer than $(2N-1)m_c$ iterations on a strongly connected graph with $m_c$ distinct cycle means, so $O(WN^3)$ with integer weights of absolute value at most $W$, while padding the family keeps its runs, so weights of $O(\log^2N)$ bits allow $N^{\Theta(\log N)}$ iterations. *Lean*, with explicit rational coefficients of $O(d)$ bits; the nested two-player version is *proof + check*. [Note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md)

### <a id="result-8"></a>8. Exact interval analysis without widening
For loops with single-variable assignments $x:=ay+b$ or $x:=(ay+b)/(cy+d)$ with nonnegative coefficients, increasing or decreasing (such as $x:=1/y$), and guards comparing with constants, the least fixed point of the real interval semantics is computed exactly in strongly polynomial time, both bounds, with no widening. Example: `while (*) { assume x <= 100; x := x/2 + 3 }` has exact bound 6, which Kleene iteration never reaches. Exact analysis was strongly polynomial over the integers (Su–Wagner) and exponential over the reals (Gawlitza–Seidl). *Lean* for exactness, the guard rounds on the doubled network ending at the least solution of the interval equations, and for the form $p+q\sqrt r$ of every finite bound; *proof + check* for the operation count. [Note](Applications/ProgramSemantics/algorithms/exact-intervals.md)

### <a id="result-9"></a>9. Cheapest distinguishing words with letter costs
For weighted automata over a field with nonnegative integer letter costs, a cheapest word on which two automata differ is found for all states at once with $O(md^3)$ field operations, $d$ the dimension, by a Dijkstra-ordered basis search that accepts at most $d$ vectors per state. Tzeng's algorithm is the unit-cost case. Forward and backward bases also give a cheapest detected walk through each prescribed edge of a rational linear transport. *Lean* for the one-sided filtration criterion; *proof + check* for the algorithms and their costs. [Note](Applications/CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md)

### <a id="result-10"></a>10. Coupled concave recursions: at most one stable equilibrium
For $x_v\leftarrow\max(\ell_v,\max_e f_e(x_u))$ with continuous concave nondecreasing maps (Riccati, $\sqrt y$, $1-e^{-y}$, Hill functions), barring tight closed walks through positive values of an equilibrium whose composite is the identity below the value at their base, there can be exponentially many equilibria but only the greatest finite one can be stable. It is stable exactly when no closed walk in its zero set has a composite of slope above 1 at 0, and it then attracts every orbit positive on its support. This selects the observable operating point of coupled filters and power control, beyond the uniqueness results of Krause and Yates. *Lean*; *proof + check* for the decay rates and the algorithm. [Note](Applications/Networks/algorithms/concave-selection.md)

### <a id="result-11"></a>11. All equilibria of coupled Möbius recursions
For $x_v=\max(\ell_v,\max_e T_e(x_u))$ with increasing Möbius maps, every solution is the least one joined with some of at most $2n$ explicit generators: a cycle driven to the top value, a dormant cycle with gain above 1 activated, or a ray along a cycle with identity composite. Without live rays the solutions correspond to the downsets of the generators' order, a finite distributive lattice listable with polynomial delay. Counting them is as hard as counting independent sets of a bipartite graph, even approximately, already for the single map $2y/(1+y)$ with equilibria in $\{0,1\}$. *Lean*; *proof + check* for the listing and the hardness. [Note](Applications/Networks/algorithms/mobius-fixed-levels.md)

### <a id="result-12"></a>12. Belief in endorsement networks
Agents adopt the most persuasive incoming belief, each endorsement acting by a Bayes update, a binary symmetric relay, discounting or mixing toward a base rate. Unless a ring of Bayes updates has likelihood ratios multiplying to exactly 1, at most one self-consistent state is stable, possibly with certainty, and certainty on a ring is stable exactly when its ratios multiply to more than 1. Earlier work on (max, ×) trust propagation assumed cycles away (Theodorakopoulos–Baras; Jøsang). *Lean*; *proof + check* for the rates and the #P-hardness of counting states. [Note](Applications/WebOfTrust/algorithms/trust-states.md)

### <a id="result-13"></a>13. Higher-order derivatives of equilibria and game values
If the maps of a max- or min-max network are $C^k$ in a parameter and every tight closed walk contracts, the least solution has one-sided Taylor expansions to order $k$. Each coefficient solves a min-max affine system on the maps tight so far, a deterministic discounted game, and every such game arises at first order. Earlier work covers first order (Danskin; Scholtes; Stechlinski–Khan–Barton). *Lean*; *proof + check* for the hardness of first derivatives. [Note](Applications/Networks/algorithms/minmax-sensitivity.md)

### <a id="result-14"></a>14. Switched systems: the least invariant error radius
For transitions $r_v\ge\min(K_e,a_er_u+b_e)$ above floors, with $a_e,b_e\ge0$, the least invariant radius is computed exactly with a worst-case switching execution for every mode. A radius that is invariant and attained by such executions is the least one, and such certificates exist for every monotone, continuous, subhomogeneous system. *Lean* for the certificates; *proof + check* for the algorithm. [Note](Applications/SwitchedHybridControl/algorithms/least-radius.md)

### <a id="result-15"></a>15. Smaller applied results
- **Parametric tolerance curves.** For fixed rational rows and affine offsets, the least feasible residual tolerance has one sparse certificate per affine piece. An exact solver finds all $k$ pieces in $O(k)$ optimization queries after one feasibility test. *Lean* for the envelope and sparse subsystems, *proof + check* for the solver. [Note](Applications/CellularSheaves/algorithms/tolerance-curve.md)
- **Worst Kalman covariance under a budget of shared outage causes**, exactly, in $G+1$ sweeps; earlier work treats one jammed slot at a time. *Proof + check.* [Note](Applications/DiscreteEventSystems/algorithms/outage-budgets.md)
- **Single crossing.** Running composites of concave nondecreasing maps, or of monotone 1-Lipschitz maps, cross at most once, so first-breach and peak queries search over the starting level. *Lean.* [Notes](Applications/ObstacleProblems/algorithms/concave-windows.md), [storage](Applications/ObstacleProblems/algorithms/storage-windows.md)
- **Budgeted scenario selection under max-merges**, exact for any nondecreasing stage maps. *Proof + check.* [Note](Applications/DiscreteEventSystems/algorithms/max-affine-calendars.md)
- **New edges under a cap.** For networks of monotone, continuous, subhomogeneous maps (Möbius maps included), one extra solve decides which new edges into a vertex keep a cap on the least fixed point, all candidates at once with one shared witness; for affine maps this removes the gain restriction of the earlier feedback-margin test. *Lean.* [Note](Applications/Networks/algorithms/edge-retuning.md)
- **Affine charts for Möbius networks.** A near-linear test decides whether one projective change of coordinates per vertex makes every edge of a network of Möbius maps affine; when a second such section exists, the network is solved in two blocks of Bellman–Ford sweeps, $O(n(n+m))$ operations. For one recursion this is the classical reduction of a Riccati equation by particular solutions. *Proof + check.* [Note](Applications/Networks/algorithms/projective-charts.md)

### <a id="result-16"></a>16. Which quantum detector reports affect detection?

A detector continues to run when its reports are suppressed. For each report, a set of other suppressions makes that report affect detection by the deadline exactly when it admits a Kraus trajectory with a nonzero terminal amplitude and a hit at that report. The least cost is detected by a reachable-subspace test, which also gives a witness. *Lean* for the probability identity, budget test, and witness characterization. *Proof + check* for computing all reports' costs in two passes. [Note](Applications/QuantumChannels/algorithms/README.md#formalization)

### <a id="result-17"></a>17. Strongly polynomial feasibility for monotone piecewise-affine maps

On a finite graph, suppose each edge carries a continuous nondecreasing map $f_e$ on the real line, given by explicit rational affine pieces and breakpoints. One can find rational vertex values satisfying $f_e(x_u) \le x_v$ on every edge $e:u\to v$, or decide that no real solution exists, in strongly polynomial time. For decision, one constraint per piece suffices by the bend algorithm of Bodirsky and Mamino. To construct a witness, a breakpoint search crosses each outgoing breakpoint at most once per source vertex and solves linear systems with at most two variables per inequality. This also works when the values allowed by the loops at a vertex form several disjoint intervals.

*Lean* for the bend reduction, rational feasibility, and endpoint lemmas. *Proof + check* for the breakpoint search and its call bound. Hochbaum–Naor gives the strongly polynomial bound for those calls. The reference implementation uses exact Fourier–Motzkin elimination. [Proof, implementation and checks](Applications/Networks/algorithms/piecewise-affine-feasibility.md)

### <a id="result-18"></a>18. Sharp witness lengths and recovery costs for deterministic automaton quotients

Choose a representative above the start of an accessible deterministic quotient with $n$ states.
If it cannot extend to a transition-preserving choice at every state, two words end together in
the quotient and apart in the implementation. One has length at most $n$, the other at most
$n-1$. If every quotient state can return to the start and each upper letter acts injectively,
one return word of length at most $2n-1$ witnesses failure by moving the representative. Both
bounds are attained for every positive $n$, including the return bound with permutation letters.

For exact recovery of the implementation state from the quotient state and an auxiliary message,
suppose each nonempty reachable fiber admits a return word that is injective on that fiber.
If $d$ implementation states can be reached by return words from the chosen representative,
with $d$ finite, the minimum message length is $\lceil\log_2 d\rceil$ bits. Merging returns
can leave $d=1$ even when the minimum is arbitrarily large.

*Lean* for the criteria, sharp bounds, earliest conflict depth and exact recovery cost. *Proof + check* for the
breadth-first search returning a section or a minimum-depth pair.
[Proofs and sharp examples](Applications/Automata/README.md#formalization) ·
[Algorithm and checks](Applications/Automata/algorithms/)

### <a id="result-19"></a>19. What external round trips can observe about a graph piece

Two pieces preserve the same external round-trip stability tests in every surrounding network
of total conversions exactly when they agree on which ordered pairs of port records are
connected by a directed walk. One fresh two-record store with two conversions can detect any
difference, even for infinite graphs and fibers.

*Lean* for the characterization and the two-record test. *Proof + check* for the finite
counting lower bound. [Proofs and checks](Applications/DataMigration/algorithms/boundary-orbits.md#formalization)

### <a id="result-20"></a>20. A sharp equilibrium count or a continuum

In a finite min-max network on $[0,\infty]$ with nondecreasing subhomogeneous edge maps,
let $k$ vertices meet every directed cycle. Either there are at most $3^k$ equilibria,
or at one of those vertices the equilibrium values contain a positive interval of nonzero
length. For equilibria finite everywhere the bound is $2^k$. Both bounds are sharp.
When there are finitely many equilibria, the reports zero, intermediate or infinite at
the chosen vertices determine even the order between equilibria. *Lean* for both
alternatives, comparison and sharp examples.
[Proof](Applications/Networks/algorithms/equilibrium-count.md)

### <a id="result-21"></a>21. How many observations can rule out every equilibrium?

For a finite max-network on complete chains with arbitrary nondecreasing edge maps,
the equilibria form a distributive lattice. If no equilibrium satisfies a finite list of
coordinate bounds, at most one lower observation and at most $\nu+1$ observations in
total already conflict, where $\nu$ is the maximum number of vertex-disjoint directed
cycles. This is sharp even for Boolean values. *Lean* for distributivity, the bound,
sharpness and the finite-chain feasibility test. *Proof + check* for the solver returning
the greatest feasible equilibrium or an inclusion-minimal conflict, and for the Set Cover
reduction showing that finding a smallest conflict is NP-hard.
[Proof and solver](Applications/Networks/algorithms/finite-observations.md)

### <a id="result-22"></a>22. Periodic trajectories from finite-chain thresholds

For each positive $p$, the states of a finite monotone max-network on finite chains
that repeat after $p$ rounds correspond to upward-closed choices of cyclic components
in a graph with a copy of each threshold at each phase. This includes shorter periods
dividing $p$. *Lean* for the order correspondence. *Proof + check* for recovering a
greatest trajectory from partial readings or returning a minimal conflict.
[Proof and solver](Applications/Networks/algorithms/periodic-observations.md)

### <a id="result-23"></a>23. Cheapest changed returns through a graph piece

With nonnegative integer conversion costs, two finite pieces preserve the cheapest
changed return for every external seed in every context exactly when their port record
distance matrices agree. With $d$ input records and $d+1$ output records, one fixed
family of conversions with costs in $0,\ldots,W$ requires at least
$\lceil d^2\log_2(W+1)\rceil$ bits in any fixed-width exact summary.
*Lean* for interchangeability and the counting bound. *Proof + check* for the
algorithm. [Note](Applications/DataMigration/algorithms/weighted-boundary.md)

### <a id="result-24"></a>24. Which port tests determine a nonlinear network?

The least response to simultaneous port requests characterizes replacement in every
monotone surrounding system with feedback. With finitely many ports and complete
chains throughout, single-port tests suffice and give a replacement on the ports
alone. One hidden product lattice permits every closure operator. For $n$ Boolean
inputs and one output, an exact summary can then require at least
$\binom n{\lfloor n/2\rfloor}$ bits, compared with quadratic width on chains.
*Lean* for elimination, both realization results and the binomial lower bound.
*Proof* for quadratic width. [Note and checks](Applications/Networks/algorithms/boundary-closure.md)

### <a id="result-25"></a>25. Preserving every equilibrium with the fewest hidden vertices

For monotone max-equations on complete chains, the visible equilibria after raising
port floors are the joins of the new least response with the original port equilibria.
These two observations characterize replacement under feedback. For finite networks
on finite chains, the minimum number of hidden vertices equals the largest number
of incomparable join-irreducible port equilibria that no single-port request produces
as its least response. A solver finds a minimum replacement without listing the
equilibria. Limiting each hidden vertex to at most $k$ levels above bottom makes
the decision problem NP-complete for every fixed $k\ge3$, even for Boolean input
networks. Exact summaries can take exponentially many bits in the number of ports.

*Lean* for the response, the realization from a chain cover, the antichain lower
bound and the Boolean encoding bound. *Proof + check* for matching the bounds by
Dilworth's theorem, minimization and the bounded chain reduction.
[Proof and solver](Applications/Networks/algorithms/boundary-equilibria.md)

### <a id="result-26"></a>26. Counting hidden extensions of an equilibrium

At a fixed display, count extensions by the subset of ports that need outside
support. These counts and the numbers of extensions at all requests determine
one another by subset sums. Even equal unforced counts and equal least responses
can conceal different counts in feedback. For one Boolean port the three counts
determine feasibility and the minimum product of hidden chain sizes. One
hidden chain suffices whenever the counts are feasible.
Exact counting is #P-complete already
for one forced Boolean port. The hardness follows from known Boolean counting
results.

*Lean* for the count formula, its converse and a lower-set inequality.
*Proof + check* for one-port synthesis, the component description and counting reduction.
[Note and checks](Applications/Networks/algorithms/boundary-multiplicity.md)

### <a id="result-27"></a>27. Which counts can two Boolean ports realize?

In a finite max-network on finite chains, let $a,b,c,d$ count extensions at
displays $00,01,10,11$ when the request equals the display. A nonnegative
integer table is realizable exactly when $d>0$ and $ad\ge bc$. For positive
counts, one hidden chain suffices exactly when $\min(b,c)\le\min(a,d)$ and
$b+c\le a+d$. Then the minimum number of hidden configurations is
$a+d-\min(b,c)$. For all nine request and display counts there is a direct
test if $b=1$ or $c=1$, and a finite search in general that minimizes both
the number of hidden vertices and the product of their chain sizes.

*Lean* for the status minors and integer matrix reduction. *Proof + check* for realization and minimization.
[Proof and solvers](Applications/Networks/algorithms/two-port-multiplicity.md)

### <a id="result-28"></a>28. Divisibility in two-port extension counts

No fixed finite Boolean combination of polynomial inequalities and
fixed-modulus congruences recognizes the nine counts of a max-network
on finite chains with two Boolean ports. One family is realizable exactly
when a variable count divides another. With both mixed displays present,
the first failures of the minor and deletion tests have eleven unforced
equilibria. A construction decides feasibility by matching two extensions
of a common order. Its search bound depends on five transformed counts.

*Lean* for divisibility of compatible-pair counts and one-chain interval bounds.
*Proof + check* for network realization and the first failures.
*Proof* for the impossibility of fixed polynomial tests.
[Proof and solver](Applications/Networks/algorithms/two-port-completion.md)

### <a id="result-29"></a>29. Exact abstraction from scalar equilibrium counts

Two max-networks on finite chains have the same number of equilibria in every
closed context exactly when their deficit histograms agree. Even if the observer
sees only the total, contexts made of isolated ports with floors and threshold
loops recover the histogram by integer linear combinations. For port chain
sizes $a_p$, the connection matrix has rank $\prod_p(2a_p-1)$ over every field.
This is the minimum dimension of a representation with linear readouts.

*Lean* for gluing, scalar recovery, weighted feedback tests and local generators.
*Proof + check* for their network interpretation and the rank theorem.
[Proof and checks](Applications/Networks/algorithms/counting-abstraction.md)

### <a id="result-30"></a>30. Common scaling of two-port counts

When both ports can simultaneously need outside support, nonnegativity
of the table after removing the marks and four product inequalities
characterize feasibility up to common scaling. The simultaneous-deficit
count $m$ itself always works and can be necessary. For the family of
[Result 28](#result-28), a multiplier $t$ works exactly when $m$
divides $jt^2$. For example $m=4,j=1$ requires only doubling the counts.

*Lean* for the product table, minor identities and corner corrections.
*Proof + check* for network synthesis, covariance criterion and scale formula.
[Proof and algorithms](Applications/Networks/algorithms/two-port-scaling.md)

### <a id="result-31"></a>31. What pinned counts reveal about hidden independence

For three Boolean ports, a nonnegative integer table with positive all-on
count is realizable up to scale exactly when it is log-supermodular. A
Boolean witness takes linearly many vertices and wires in the input bit
length. Exact counts already require variable divisibility. If the counts
per display with zero, one, two and three active ports are $j,j,nj,n^2j$,
the least multiplier is $n/\gcd(n,j)$ for positive integers $n,j$.

More generally, a product away from one or both extreme displays can
force the hidden order to split. This gives an exact scale algorithm
for products of one- and two-port factors with enough blocks. The same
connectivity test determines which Fourier coefficients of the product
of complementary counts vanish. At four ports it excludes tables that
pass all the Fourier sign tests.

*Proof + check* for factorization, exact multipliers, Boolean synthesis and Fourier support.
[Proofs, prior work and algorithms](Applications/Networks/algorithms/pinned-scales.md)

### <a id="result-32"></a>32. Recovering the finest independent partition

A finite-chain max-network splits into independent pieces on a unique
finest partition of its ports. The same partition works for pinned
displays, for displays with original supplies and for all scalar
feedback counts. It can be recovered in linear time on the threshold
graph or with $O(k\log(k+1))$ scalar counts for $k$ ports. Even adaptive
uniform equilibrium sampling can take exponentially many trials.

*Lean* for conditional association of conjunctions. *Proof + check* for decomposition and recovery. *Proof* for the sampling bound.
[Proof and algorithms](Applications/Networks/algorithms/observation-partition.md)

### <a id="result-33"></a>33. A cycle of observations can force an arbitrary multiplier

Prescribe pinned counts of one at the empty display and each singleton,
$n$ at the pairs of a connected graph on $k\ge3$ Boolean ports, and
$d\ge n^{k-1}$ at the full display. Leave other entries free. A tree
needs no scaling. With one independent cycle the least multiplier is
$\lceil n^k/d\rceil$. At $d=n^{k-1}+1$ adding one edge to a tree can
raise the minimum from one to $n$. For three ports this happens even
with every square determinant strictly positive.

*Proof + check* for the general graph inequality, thresholds and constructions.
[Proof and algorithms](Applications/Networks/algorithms/pinned-cycles.md)

### <a id="result-34"></a>34. Separability after local dephasing on a forest

For a pure qubit state with nonzero complex pair factors across a cut
forming a forest, independent local dephasing leaves a separable state
across the cut exactly when the partial transpose is positive. A linear
number of scalar operations decides this. For a whole forest with
one-site factors the test determines full separability. The sharp uniform
coherence threshold for paths of every length is the square of the
two-qubit threshold. For a fixed nontrivial interaction the shortest
entangled path grows as the inverse square root of the distance to
that threshold. All its proper reduced states are fully separable.

*Proof + check* using the two-qubit separability theorem. Numerical checks compare with dense partial transposes.
[Proof and algorithm](Applications/QuantumChannels/algorithms/forest-dephasing.md)

### <a id="result-35"></a>35. Dephasing on even rings and bipartite cacti

For a controlled-Z graph state on a bipartite cactus, independent
local dephasing gives a fully separable state exactly when the
partial transpose across the two colors is positive. The proof
gives a separable decomposition on every even ring and a linear
arithmetic test on cacti. A positive pattern on an even ring can be
built from separately separable edges exactly when every cyclic
repetition remains fully separable. For general crossing graphs one pass of
variable elimination decides positivity of the partial transpose,
with cost exponential in the induced width of the chosen order.

*Proof + check* with exact rational spectra and ring decompositions.
[Proof and algorithms](Applications/QuantumChannels/algorithms/ring-dephasing.md)

### <a id="result-36"></a>36. Exactly when doubling suffices

In [Result 33](#result-33), doubling on a graph with a cycle reduces
to balancing an orientation of the observed edges. The smallest
possible all-on count after doubling is the minimum product of
$\lfloor n/2\rfloor^h+\lceil n/2\rceil^h$ over the vertex
outdegrees $h$, for $n\ge2$. On four mutually adjacent ports the
earlier lower bound can underestimate this by an unbounded amount.

*Lean* for rounding and log-convexity. *Proof + check* for the reduction and optimal witnesses.
[Proof and solver](Applications/Networks/algorithms/pinned-doubling.md)

### <a id="result-37"></a>37. The sample cost of recovering independence

With a fixed number of at least two ports and at most $B$ equilibria after looping
the ports, the worst-case sample complexity of recovering the finest
independent partition is $\Theta(B^2)$ if the exact total is given
and $\Theta(B^3)$ with only the bound, at success probability $2/3$.
Independent uniform draws suffice. Adaptive feedback experiments
cannot improve the worst-case exponents. At every known
composite total $M$ the cost is $\Theta(M^2)$. At prime totals it
is $\Theta(M)$ for passive draws and one draw in a tailored context.

*Proof + check* for the estimators and hard pairs. *Proof* for the adaptive lower bounds.
[Proof and estimators](Applications/Networks/algorithms/observation-sampling.md)

### <a id="result-38"></a>38. When two squares share an edge

On the six-qubit controlled-Z graph of two squares sharing an edge,
independent dephasing at arbitrary site strengths leaves a fully
separable state exactly when its partial transpose on one color is
positive. The equivalence extends to trees of such pieces, even
rings and edges attached at single vertices.

*Proof + check* with exact coefficient identities and boundary tests.
[Proof and decomposition](Applications/QuantumChannels/algorithms/domino-dephasing.md)

### <a id="result-39"></a>39. Equality in the pinned count bound at every scale

On a connected observation graph containing a cycle, prescribe $t$
at the empty display and singletons and $tn_e$ at each edge, with
$n_e\ge t\ge1$. The full count can attain $t^{|V|}\prod_e(n_e/t)$
exactly when for every vertex set $W$ the product of $t/\gcd(t,n_e)$
over edges internal to $W$ divides $t^{|W|}$. A polynomial-time
algorithm returns a factor allocation or a violating set, without
prime factorization.

*Proof + check* for the equality criterion and network witnesses.
[Proof and solver](Applications/Networks/algorithms/pinned-equality.md)

### <a id="result-40"></a>40. Composing through one shared vertex

For independently dephased states with nonzero amplitudes multiplied
at a common qubit, the largest allowed coherence for a positive
partial transpose multiplies across pieces whenever zero is feasible.
This preserves sufficiency for separability and allows complex pair
interactions to join controlled-Z rings and pairs of squares.
The same tree algorithm handles local factor allocations in
[Result 39](#result-39) by adding integer costs.

*Proof* for general composition. *Proof + check* for the block algorithms, with numerical tests for complex interactions.
[Proof and algorithms](Applications/Networks/algorithms/separator-budget.md)

### <a id="result-41"></a>41. Full separability on rings sharing one edge

Take any number of even cycles of arbitrary lengths sharing one
edge and otherwise disjoint. For the controlled-Z graph state with
independent site-dependent Z dephasing, positivity under partial
transpose on one color is equivalent to full separability.
Three products of path ratios decide the question in linear
arithmetic time, with separate rules at singularities. Lengthening
any page lowers the uniform coherence threshold for full separability.
With $r$ pages the threshold is asymptotic to $\log(r)/(2r)$,
uniformly in their lengths.

*Proof + check* for the decomposition and exact decision rule.
[Proof and algorithms](Applications/QuantumChannels/algorithms/fused-rings.md)

### <a id="result-42"></a>42. Exactly when tripling suffices

In [Result 33](#result-33) on a graph containing a cycle, tripling
has an exact orientation formula. Split $n\ge3$ into three positive
integers as evenly as possible. A vertex of outdegree $h$ costs the
sum of their $h$th powers. The smallest tripled full count is the
minimum product of the vertex costs. This extends the doubling rule.
The analogous prescription at scale four can be strictly suboptimal.

*Proof + check* for the rounding theorem, minimum and construction.
[Proof and solver](Applications/Networks/algorithms/pinned-tripling.md)

### <a id="result-43"></a>43. What a boundary must remember

For $k$ shared vertices, both edge demand allocation and the
partial-transpose test on bipartite controlled-Z graphs have exact
summaries indexed by nonempty terminal subsets. They add for demands
and multiply for dephasing, with separate failure and forced-zero
cases. Boundary experiments determine the summaries. In both models
one fixed graph can realize $M^{2^k-1}$ distinct response regions
using $M$ choices per internal parameter.

*Proof + check* for composition, recovery and algorithms. *Proof* for worst-case size.
[Quantum profiles](Applications/QuantumChannels/algorithms/ppt-boundary.md) ·
[Integer budgets](Applications/Networks/algorithms/token-boundary.md)

### <a id="result-44"></a>44. Parallel paths and a reversal under lengthening

On a controlled-Z graph consisting of internally disjoint paths of
the same parity between two vertices, independent site-dependent
Z dephasing leaves a fully separable state exactly when the partial
transpose on one color is positive. Both testing and drawing a
product state from the mixture take linear arithmetic time.
Among twelve two-edge paths, lengthening just one to four edges
lowers the uniform coherence threshold. Lengthening all twelve raises it.

*Proof + check* for the decomposition, decision rule, sampler and reversal.
[Proof](Applications/QuantumChannels/algorithms/theta-dephasing.md) ·
[Linear sampler](Applications/QuantumChannels/algorithms/parallel-sampler.md)

### <a id="result-45"></a>45. Full separability on complete bipartite graphs

For an independently Z-dephased controlled-Z graph state on
$K_{m,n}$, one partial-transpose eigenvalue decides full separability.
The test and an exact sampler of product states use $O(m+n)$
arithmetic operations without constructing the $mn$ edges.

*Proof + check* with exact density-matrix reconstruction on small inputs.
[Proofs and sampler](Applications/QuantumChannels/algorithms/complete-bipartite.md)

### <a id="result-46"></a>46. A convex region of noise exposures

For any fixed cut of a controlled-Z graph state, strict positivity
after partial transpose is equivalent to a signed partition polynomial
having no zeros on a closed complex polydisc. The passing region,
including the boundary, is convex in the negative logarithms of the
retained coherences. A positive connected expansion proves this
for real pair weights in $[-1,1]$ in the polynomial model.

*Proof + check* for coefficient signs and interpolation. *Proof* for convergence.
[Proof and checks](Applications/QuantumChannels/algorithms/signed-log.md)

### <a id="result-47"></a>47. Recovering a hidden graph's response from small tests

The logarithm of the partial-transpose profile in [Result 43](#result-43)
has a unique nonnegative expansion in odd-intersection indicators.
Binary row spaces give its exact support. With $s$ nonzero factors
and $k$ terminals, at most $k(s+1)$ exact one-site threshold queries
recover a feasible profile. Each query activates at most
$1+\lfloor\log_2(s+1)\rfloor$ sites at the boundary. Bounded
attachments also allow smaller summaries for integer demands.

*Proof + check* under exact threshold or minimum-payment access.
[Compression](Applications/QuantumChannels/algorithms/parity-profile.md) ·
[Recovery](Applications/QuantumChannels/algorithms/parity-recovery.md) ·
[Integer analogue](Applications/Networks/algorithms/token-boundary.md#bounded-attachments-in-both-models)

### <a id="result-48"></a>48. A rank-based partial-transpose test

For a controlled-Z graph state under independent Z dephasing,
given a binary rank decomposition of width $r$ for the graph of
crossing edges, two passes decide positivity under partial transpose
using $O(n4^r)$ arithmetic operations and $O(n2^r)$ table entries.
The second pass tests every prefix of a vertex order.

For a single crossing matrix of binary rank $k$, merging equal
neighbourhoods reduces both PPT and cut separability to at most
$2^k-1$ qubits per party. PPT costs $O(n+k2^k)$ rational operations
after graph processing and binary elimination. It decides cut separability
at every rank by [Result 60](#result-60).
At each rank bound the thermal cut conjecture reduces to one explicit
graph with independent noise. For both of Kay’s separability questions
over all graphs, common temperature and independent noise give
equivalent conjectures.

*Proof + check* with two additional integer certificates and 1,131
comparisons to full spectra.
[Rank decomposition](Applications/QuantumChannels/algorithms/rank-ppt.md) ·
[Single cut and solver](Applications/QuantumChannels/algorithms/cut-ppt.md)

### <a id="result-49"></a>49. Integer certificates for all local noise levels

Suppose each block of a bipartite controlled-Z graph has at most
three independent cycles, has at most twelve vertices, is complete
bipartite or is built on up to three terminals. The last construction
allows internally disjoint paths between pairs of terminals and any
number of additional sites joined to all three. Also allow any block with
at most five vertices in one colour. Independent site-dependent Z
dephasing leaves a fully separable state exactly when the partial
transpose on one colour is positive. This includes every subgraph of
$K_{5,n}$ for arbitrary $n$. On any graph PPT decides separability
across any cut with at most five sites on one side and every cut on
up to twelve qubits. Testing and sampling a product preparation take
linear arithmetic time with exact biased coins on the stated bipartite blocks.

On every bipartite graph all passing states lie in a simplex positive
under every partial transpose. With five terminals we certify the
entire simplex on the 31-site graph with one site per nontrivial
neighbourhood. Restoring arbitrary repetitions uses independence.
For the whole simplex [one representative per pair](#result-105)
and two per larger type suffice, leaving a stronger 47-site question open.

*Proof + check* with integer proofs for 73,723 small blocks, arbitrary
subdivisions at cycle rank three and the constructions on three to five
terminals. The five-terminal checks cover 442,044 representatives
through ten opposite sites and 508,924 more with distinct neighbourhoods.
Two eleven-site examples require going beyond columns with positive
leading sign. The sampler has a written proof.
[Reduction and sampling](Applications/QuantumChannels/algorithms/squarefree.md) ·
[Path compression](Applications/QuantumChannels/algorithms/squarefree-rank3.md) ·
[Three terminals](Applications/QuantumChannels/algorithms/squarefree-bundles.md) ·
[Four terminals](Applications/QuantumChannels/algorithms/squarefree-four.md) ·
[Five terminals with arbitrary pairs](Applications/QuantumChannels/algorithms/squarefree-pairs.md) ·
[Repeated neighbourhoods and triples](Applications/QuantumChannels/algorithms/squarefree-twins.md) ·
[Ten distinct types](Applications/QuantumChannels/algorithms/squarefree-layers.md) ·
[All distinct types](Applications/QuantumChannels/algorithms/squarefree-flow.md) ·
[Successive splitting](Applications/QuantumChannels/algorithms/squarefree-split.md)

### <a id="result-50"></a>50. The precision cost of learning a boundary

If all observable ratios have reduced numerator and denominator at
most $H$, the recovery in [Result 47](#result-47) tolerates adversarial
errors. A query using $w$ active terminals needs at most
$O(w\log(2wH))$ bits of absolute accuracy. For some families on
$k$ terminals even unlimited adaptive queries require
$\Omega(k\log(kH))$ bits in at least one answer.

*Proof + check* for exact reconstruction and the worst-case obstruction.
[Proof and tests](Applications/QuantumChannels/algorithms/parity-precision.md)

### <a id="result-51"></a>51. One partial transpose decides separability in a neighborhood

At a positive-coherence threshold on a connected bipartite graph of
at least two sites covered by [Result 49](#result-49), the color test
decides full separability even for arbitrary small perturbations of
the density matrix. An explicit Hilbert–Schmidt radius applies throughout
this class. On the uniform open three-by-three grid the bound is
$10^{-260}$, too small for experimental use. The negative eigenvalue, when
present, gives the exact local Hilbert–Schmidt distance to separability.
The same test and distance apply to separability across a cut in an
arbitrary graph if its crossing edges form such a connected graph on
all sites.

*Proof + check* with a product parametrization and rational grid bounds.
[Proof and nearest state](Applications/QuantumChannels/algorithms/local-separability.md)

### <a id="result-52"></a>52. A weak closing gate can raise the separability threshold

At the thresholds in [Result 51](#result-51), the critical common
coherence scale has a positive diagonal Hessian in the controlled
phase angles across the cut, including on missing edges. On a four-site
path a weak closing gate can have a larger quadratic effect than changing
any one existing gate. A reverse pass through variable elimination gives
all coefficients at once.

*Proof + check* with exact coefficients and numerical threshold comparisons.
[Proof and algorithm](Applications/QuantumChannels/algorithms/phase-response.md)

### <a id="result-53"></a>53. Counting independent sets from thermal thresholds

For a uniformly dephased graph state, comparing a rational coherence
with the threshold for full separability or for positivity under
partial transpose on one color is #P-hard under polynomial-time
Turing reductions. This holds even for connected bipartite graphs
of diameter three with degrees at most three on one color, on which
the two thresholds coincide. A separate reduction gives hardness at
maximum degree three. Both tests are polynomial at maximum degree two.
The partial-transpose decision is
PP-complete under these reductions. At diameter two both tests are linear.

*Proof + check* with tests of both constructions and their decoders.
[Reduction](Applications/QuantumChannels/algorithms/threshold-hardness.md)
and [Kay's questions in the literature](Applications/QuantumChannels/algorithms/kay-questions.md)

### <a id="result-54"></a>54. Local tests for a global thermal threshold

At fixed additive accuracy the uniform colour-PPT threshold on any
bipartite graph takes linearly many arithmetic operations. A bounded
number of logarithmic coefficients per site also tests membership in
Shearer's region at bounded degree and fixed fractional slack.

*Proof + check* with exact signed sums and independent series.
[Certificate and algorithm](Applications/QuantumChannels/algorithms/local-threshold.md)

### <a id="result-55"></a>55. A common interval from tree neighbourhoods

If every radius-$h$ ball in a bipartite graph is a tree, the smallest
of their colour-PPT thresholds bounds the global threshold from above.
The global full-separability threshold lies at most $36/h^2$ below
that bound. A weighted average of tree recursions gives a
computable product decomposition.

*Proof + check* with exact product expansions and ring intervals.
[Proof and algorithm](Applications/QuantumChannels/algorithms/local-threshold.md#a-common-interval-for-full-separability-and-ppt)

### <a id="result-56"></a>56. A relative bound from shared neighbours

On every independently dephased bipartite graph passing the colour
partial-transpose test, suppose each right site retains at least a
fraction $u$ of its coherence. Multiplying the left coherences by
$2u/(1+u)$ suffices for full separability. As the right coherences
approach one, the rescaled thresholds converge to the same classical
independent-set threshold on the graph of shared neighbours.

*Proof + check* with 27,648 coefficient comparisons and 562 boundary tests.
[Comparison and preparation](Applications/QuantumChannels/algorithms/colour-overlap.md)

### <a id="result-57"></a>57. An exact part of every bipartite graph's boundary

Leave one site $v$ free. If $\prod_{i\ne v}(1+t_i)\le\sqrt2$,
the colour test decides full separability on every bipartite graph.
With strict bound, positive coherences and connectivity on at least
two sites, the equivalence extends to arbitrary small perturbations
at the singular threshold. The leading contributions to the product
preparation are indexed by induced paths.

*Proof + check* with 47,292 path bounds and an eight-site obstruction
to extending the simple decomposition.
[Path proof](Applications/QuantumChannels/algorithms/colour-overlap.md#a-free-site-and-the-first-paths)

### <a id="result-58"></a>58. Exactness from shared neighbours and disjoint stars

Let $\alpha$ be the maximum number of left vertices with pairwise
disjoint right neighbourhoods. If every overlapping pair $i,k$ has
$\prod_{j\sim i,k}(1-t_j)/(1+t_j)\le1/(100\alpha^2)$, the colour test
decides full separability for every left coherence vector. When
every pair overlaps, seven common neighbours of coherence $1/3$
per pair suffice at any size. A weighted version allows different
bounds at different sites. At a positive singular threshold on a
connected graph the equivalence is locally stable under arbitrary
perturbations.

*Proof + check* with 429,084 deletion bounds and 12,304 transformed rows.
[Construction and weighted bound](Applications/QuantumChannels/algorithms/overlap-frame.md)

### <a id="result-59"></a>59. The exact threshold over finite covers

Copy the noise at each vertex to every copy of that vertex.
Full separability on every finite cover is equivalent to positivity
of the colour partial transpose on every bipartite finite cover.
A finite system of directed inequalities decides both. Along any
positive profile on a connected cyclic bipartite graph the common
infimum is strictly below full separability's threshold on every
finite cover. Every connected cover of more than one sheet strictly
lowers the colour-PPT threshold. Preparing edges separately reaches the infimum exactly
when the graph has at most one independent cycle.

*Proof + check* with 512 labelled graphs, six preparations, four intervals
and 639 connected double covers.
[Cover theorem and cycle correction](Applications/QuantumChannels/algorithms/thermal-covers.md)

### <a id="result-60"></a>60. Kay's fixed-cut conjecture

For any graph state with independent Z dephasing, PPT across a
specified cut is equivalent to separability across that cut.
The proof works for independent qubits controlling commuting
involutions on an arbitrary quantum system. It keeps the controls
individually separate. On a connected crossing graph at a positive
singular threshold, the cut equivalence persists under arbitrary
small perturbations. A binary rank $r$ cut takes $O(n+r2^r)$
rational operations after graph processing and binary elimination.
Full separability over all individual qubits remains open in general.

*Proof + check* with 25,200 matrix entries, 36 compressions, 35 rank
comparisons, 1,131 full spectra and 205 singular inputs.
[Proof, algorithm and local geometry](Applications/QuantumChannels/algorithms/cut-preparation.md)

### <a id="result-61"></a>61. Full separability at rank-width one

On every bipartite distance-hereditary graph, the colour partial
transpose decides full separability under arbitrary independent
dephasing. A rank decomposition of width one gives a linear-size
circuit for sampling a product state. The equivalence persists under
arbitrary small perturbations at connected positive singular thresholds.
Both the colour cut rank and the number of independent cycles can
be arbitrarily large.

*Proof + check* with 277 exact singular preparations and 275 additional
decisions. [Construction and local geometry](Applications/QuantumChannels/algorithms/rank-one.md)

### <a id="result-62"></a>62. Full separability under simultaneous substitution

In a bipartite core with squarefree Pauli certificates on every induced
subgraph, replace any vertices of degree at most three by arbitrary
trees of marked unions and complete bipartite joins. Every core edge
joins all marks at its two ends. The colour partial transpose still
decides full separability under independent dephasing, with local
stability at connected positive singular thresholds. This includes
replacing every vertex of an even cycle or a bipartite subdivision
of $K_4$ at once.

*Proof + check* with 2,325 exact tensor coefficients.
[Substitution proof and sampler](Applications/QuantumChannels/algorithms/substitution.md)

### <a id="result-63"></a>63. A finite reduction for six terminals

Suppose a bipartite core has at most six left sites and squarefree
Pauli certificates on every induced subgraph. All right sites may
be replaced simultaneously by marked trees of bipartite joins and
unions. The colour partial transpose decides full separability with
local stability at connected positive singular thresholds. In
particular, arbitrary multiplicities are allowed for any six distinct
right neighbourhoods of size at least two, with leaves and isolates
unrestricted. To cover every subgraph of $K_{6,n}$ it suffices to
certify the graph on 63 sites with one representative of each of
the 57 types and its induced subgraphs. [Result 66](#result-66)
certifies the full graph. The full set of induced certificates remains open.

*Proof + check* for the reduction, including three partition identities,
6,715 contact cases, 20,474 assignments and a counterexample at seven
to the scalar estimate. [Proof and checks](Applications/QuantumChannels/algorithms/six-terminal.md)

### <a id="result-64"></a>64. An entangled remainder in the substitution argument

For four-cycles sharing a single vertex, the thermal state is fully
separable whenever it passes the colour test. Yet a remainder in the
substitution proof can be separable across every bipartition and fail
full separability. This occurs for a squarefree coefficient with
19 cycles and for actual positive coherences at a singular colour
pass with 640 cycles. The inequality also fails after making
the graph two-connected by adding one twin. This rules out the general neighbourhood
inequality used in the proof. The thermal conjecture remains open.

*Proof + check* with a three-qubit witness and exact tensor powers.
[Proof and checks](Applications/QuantumChannels/algorithms/neighbourhood-obstruction.md)

### <a id="result-65"></a>65. Joint substitution in certified bipartite cores

Suppose every induced subgraph of a bipartite core has a squarefree
Pauli certificate. Replace sites simultaneously by marked expressions
at sites where each component after deletion contains at most three
neighbours, allowing one component to contain up to seven. This includes
all sites of degree at most seven. With at most ten left sites, all
right sites are also eligible. The colour test still decides full separability under
independent noise, including local stability at connected positive
singular thresholds. This covers every bipartite cactus
with all vertices replaced. On four-cycles the correction can require
terms involving a linear number of branches.

For repeated right neighbourhoods of size at most seven, or with at
most ten left sites, two representatives suffice for the entire simplex
certificate. One suffices for the independent-noise implication given
induced certificates. The general core problem remains open.

*Proof + check* with 131 rational terms in ten identities, a branch
lower bound and 2,329 tensor checks for the degree-seven construction.
[Proof and checks](Applications/QuantumChannels/algorithms/joint-substitution.md)

### <a id="result-66"></a>66. A dedicated neighbour for every pair

In a bipartite graph let every pair in one colour have a site in the
other colour adjacent to exactly that pair. The squarefree operator has
a preparation over single-qubit Pauli eigenstates. Both colours can be
arbitrarily large and all additional sites on the second side are free
to have any neighbourhood. For six terminals this covers the 63-site
operator and all $2^{42}$ choices of the extra neighbourhoods.
The unrestricted thermal conjecture still needs a way to handle
deletions of the dedicated sites. A separate two-terminal identity
determines the minimum singleton coefficients for a local decomposition.

*Proof + check* with 376,120 stabilizer coefficients on 154 graphs and
19,200 additional coefficients with varying powers.
[Proof and checks](Applications/QuantumChannels/algorithms/pair-cover.md)

### <a id="result-67"></a>67. One pair can lose its dedicated neighbour

The [dedicated-pair certificate](#result-66) still works if one pair
has no site adjacent to exactly its two ends. On six terminals this
certifies $2^{46}$ labelled choices of the right neighbourhoods.
For an arbitrary set of missing pairs the scalar coefficients count
weighted acyclic orientations after contracting independent blocks.
This lets us charge several terms to the same coefficient by checking
which vertices can be sources together. Allocating the terms for
general missing pairs remains open.

*Proof + check* with 1,359,392 stabilizer coefficients on 435 graphs
and 12,800 additional coefficients with varying powers.
[Proof and checks](Applications/QuantumChannels/algorithms/missing-pair.md)

### <a id="result-68"></a>68. Six terminals with pairs and one larger neighbourhood

On six terminals allow any pairs and at most one distinct larger
neighbourhood on the other side. All multiplicities are arbitrary.
PPT on one colour decides full separability under independent phase
flips, with local stability at connected positive singular thresholds.
The result includes the incidence graph of every multigraph on six
vertices with any number of additional sites adjacent to all six.

*Computer-assisted proof* using induced certificates on 1,833
two-connected representatives and the one-missing-pair theorem.
[Proof and checks](Applications/QuantumChannels/algorithms/six-pairs.md)

### <a id="result-69"></a>69. A matching of missing pairs

The [dedicated-pair certificate](#result-66) allows arbitrarily many
missing pairs with disjoint endpoints. Extra sites are unrestricted.
Two gaps leave a four-cycle. Complementary selections on that cycle
cancel each other's identity costs. The result concerns the squarefree
operators. Arbitrary further deletions may destroy the matching condition.

*Proof + check* with 1,093,376 stabilizer coefficients on 391 graphs
and 179,200 additional coefficients with varying powers. A three-gap
test covers another 262,144 coefficients.
[Proof and checks](Applications/QuantumChannels/algorithms/matching-pairs.md)

### <a id="result-70"></a>70. Separating the components of the missing pairs

Draw a graph on one colour joining pairs that have no dedicated
neighbour on the other side. If this graph is triangle-free, induced
squarefree certificates on its separate components suffice for the
full squarefree operator. In particular all components of size at most
four qualify. On six terminals this covers $976\cdot 2^{42}$ labelled
choices. On either side of a smallest squarefree counterexample the
missing pairs must be connected or contain a triangle.

*Proof + check* with 1,615,616 stabilizer coefficients on 474 graphs
and 65,536 additional coefficients with varying powers.
[Proof and checks](Applications/QuantumChannels/algorithms/initial-blocks.md)

### <a id="result-71"></a>71. A triangle of missing pairs

The squarefree certificate still works if all missing pairs lie among
three terminals. Extra sites are unrestricted. More generally a clique
of designated pairs reduces the proof to local operators meeting a
bounded number of its vertices, under an explicit counting bound.
On a side of at most fourteen terminals a smallest squarefree
counterexample has at most two terminals with a dedicated pair site
to every other terminal.

*Proof + check* with rational bounds, 6,692,864 stabilizer coefficients
in 392 reconstructions and 589,824 additional coefficients with varying powers.
[Proof and checks](Applications/QuantumChannels/algorithms/universal-terminals.md)

### <a id="result-72"></a>72. Two adjacent degree-two sites and four independent cycles

Remove two consecutive degree-two sites from a bipartite graph.
Squarefree Pauli certificates on the remaining graph and on the
graph with the edge between the ends toggled suffice, provided
both include induced subgraphs. A smallest squarefree counterexample
of cycle rank $r$ has at most $5(r-1)$ sites. The colour partial
transpose decides full separability under independent phase flips
when every block has at most four independent cycles.

*Proof + check* with 32,768 stabilizer coefficients and direct
integer certificates on the eight remaining blocks.
[Proof and checks](Applications/QuantumChannels/algorithms/path-reduction.md)

### <a id="result-73"></a>73. One vertex meeting every cycle

The colour partial transpose decides full separability under independent
phase flips if each bipartite block has a vertex meeting every cycle.
After removing that vertex one may even leave a cactus, provided each
surviving cycle has at most one site of the removed vertex's colour
with degree above two in the original block. The whole squarefree
simplex is certified.

*Proof + check* with 1,929,216 exact scalar comparisons and reductions
on 26,778 labelled graphs.
[Proof and checks](Applications/QuantumChannels/algorithms/hub-reduction.md)

### <a id="result-74"></a>74. Arbitrary incidence graphs and one extra site

Insert a qubit in each edge of any loopless multigraph. Add one
more qubit adjacent to any subset of the original vertices.
The colour partial transpose decides full separability under
independent phase flips. This holds throughout the squarefree
simplex. The proof constructs one preparation at a marked terminal
that works for every division of its contacts, including overlapping
sets whose common contacts cancel.

*Proof + check* with 4,194,304 target coefficients in 32,768 mask
and background choices.
[Proof and checks](Applications/QuantumChannels/algorithms/incidence-split.md)

### <a id="result-75"></a>75. Three sites of arbitrary degree

The colour partial transpose decides full separability under independent
phase flips if each bipartite block has a colour with at most three
vertices of degree above two. This includes all blocks with at most
seven such vertices in total. All induced squarefree operators have
Pauli product preparations.

*Proof + check* with 11,059,200 exact scalar comparisons.
[Proof and checks](Applications/QuantumChannels/algorithms/three-extra.md)

### <a id="result-76"></a>76. Deleting one vertex to reach an outerplanar graph

The colour partial transpose decides full separability under independent
phase flips if each bipartite block becomes outerplanar on deleting one
vertex. This includes every bipartite subdivision of a wheel. The same
preparation at the deleted vertex works for every split of its contacts.

*Proof + check* with 64 parity cases and exact coefficient tests.
[Proof and checks](Applications/QuantumChannels/algorithms/outerplanar.md)

### <a id="result-77"></a>77. Deleting gates and testing parity

Undoing any subset of the controlled-Z gates maps the squarefree
simplex into that of the new graph. A connected positive singular
colour pass becomes strict on every proper subgraph. A sharper bound
proves that the odd part proposed for a one-site induction is PPT on
all cuts, although at degree four it can lack a Pauli product preparation.

*Proof + check* with 258,436 coefficient comparisons and a seven-site witness.
[Proof and checks](Applications/QuantumChannels/algorithms/odd-parity.md)

### <a id="result-78"></a>78. One variable phase at arbitrary strength

For a bipartite graph with one variable controlled phase, colour PPT
decides PPT across every cut. After two endpoint deletions pass,
four signed sums determine the entire interval in the squared sine
of the half-angle. An intermediate angle can give full separability
even when both endpoint angles give entangled states.

*Proof + check* with 302 exact intervals and 1,556 dense partial transposes.
[Proof and checks](Applications/QuantumChannels/algorithms/phase-interval.md)

### <a id="result-79"></a>79. Copying a terminal of unbounded degree

Insert a site in each edge of a loopless multigraph and add three
more sites with arbitrary sets of original neighbours. Replace one
original vertex by any number of vertices with its neighbourhood.
The colour partial transpose decides full separability for independent
noise. With at most one extra site the whole squarefree simplex has
Pauli product preparations for every copy count. For independent
noise one can also copy a vertex whose deletion leaves an outerplanar
graph if at most seven of its neighbours have degree above two.

*Proof + check* with 163,840 exact coefficient comparisons.
[Proof and checks](Applications/QuantumChannels/algorithms/terminal-copies.md)

### <a id="result-80"></a>80. A uniform separable part at the singular face

At the full squarefree vertex of every connected bipartite graph
the colour transpose has a simple kernel. On all other cuts its
minimum eigenvalue admits a lower bound in terms of lost cycle rank.
Removing a uniform separable part leaves every transpose positive
semidefinite. For blocks through twelve vertices, even cycles and
complete bipartite blocks the remainder is fully separable. The
local separability and distance formulas then extend to correlated
noise up to and including the full vertex.

*Proof + check* with 566,056 cut eigenvalues and 73,723 block certificates.
[Proof and checks](Applications/QuantumChannels/algorithms/uniform-reserve.md)

### <a id="result-81"></a>81. Cut separability of the entire squarefree simplex

For any graph, every simplex point is separable across every cut,
with one party per connected component on one chosen side and the
other side grouped. For a connected bipartite graph the local
colour test and distance formula hold at the full vertex and its
singular mixtures of positive full weight, keeping the qubits
of either colour separate. The two preparations may differ.
On every connected bipartite graph, even the remainder after
the uniform subtraction of Result 80 is separable across each cut.

*Proof + check* with 3,060,740 exact mixed differences and reconstructed eigenvalues.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-cut.md)

### <a id="result-82"></a>82. Subtracting a control and going beyond Pauli products

In the squarefree preparation of a bipartite graph, subtract any
fraction of the terms using the auxiliary edge at a given control.
Every cut stays separable. On a four-cycle the Pauli product limit
is one half, while arbitrary product axes allow at least five sevenths.
Conditioning on the new bit gives exact limits of 9/11 and about
0.942415 respectively. A formula on induced stars supplies the
additional product states.

*Proof + check* with 136,194 coefficients and 4,186,594 cut eigenvalues.
[Proof and checks](Applications/QuantumChannels/algorithms/control-residual.md)

### <a id="result-83"></a>83. Resolving the degree-four Pauli obstruction

The seven-qubit odd operator in Result 77 and its six-qubit
conditional block are fully separable. One product orbit outside
the Pauli axes suffices with 33 ordinary Pauli terms. At every size,
full separability of the odd operators with a leaf at the marked
vertex would imply the unrestricted bipartite conjecture.

*Proof + check* with an exact certificate for all 64 stabilizer coefficients.
[Proof and checks](Applications/QuantumChannels/algorithms/odd-parity.md#one-additional-product-restores-separability)

### <a id="result-84"></a>84. Exponentially many forbidden Pauli coefficients

Add $k$ parallel paths of length three to an edge and mark one endpoint.
For the intermediate operator in Result 83, the zero eigenvalues of
partial transposes force $2^{k-1}-1$ positive coefficients to vanish
in any Pauli preparation. The obstruction persists with two arbitrary
axes per product. Even allowing arbitrary axes everywhere, a single product orbit
can supply at most one of the required coefficients. A construction
supplies those coefficients at every size and gives full separability
through six branches.

*Proof + check* with 21,840 coefficients, 126 zero eigenvalues and 820 orbit sums.
[Proof and checks](Applications/QuantumChannels/algorithms/branch-parity.md)

### <a id="result-85"></a>85. An optimal product preparation on parallel paths

The marked operator in Result 84 is fully separable for every
number $k$ of paths. Exactly $2^{k-1}-1$ stabilizer orbits of
products outside the Pauli axes are necessary and sufficient.
One can choose any two special branches independently in each
even set. An explicit pairing of stabilizers covers the remainder.

*Proof + check* with 7,282 paired columns and 55,986 group evaluations.
[Proof and checks](Applications/QuantumChannels/algorithms/branch-routing.md)

### <a id="result-86"></a>86. A fully PPT obstruction to the marked induction

If several paths share their first internal vertex, the marked
operator of Result 85 can be entangled even though it passes every
partial transpose. The first example has eight qubits. Adding a leaf
disproves the proposed universal odd-operator test on nine qubits.
The original graph states still satisfy the colour criterion.

*Proof + check* with 2,008 zero evaluations and 1,212,416 cut eigenvalues.
[Proof and checks](Applications/QuantumChannels/algorithms/shared-branches.md)

### <a id="result-87"></a>87. Choosing a mark with only two singular cuts

For the unrestricted bipartite conjecture it suffices to prepare the
marked operator at one vertex whose deletion preserves two-connectivity
in each block without adjacent degree-two vertices. Each such operator
has only two singular transposes, related by moving the mark alone,
each with a simple kernel. The extra zeros of Result 86 are excluded.
Result 93 shows that
a prescribed mark of this kind can still fail.

*Conditional reduction + spectral proof*. The graph alternative is
checked on 1,159 blocks, including 90,908 choices of a prescribed
nonspanning two-connected subgraph.
[Proof and checks](Applications/QuantumChannels/algorithms/mark-choice.md)

### <a id="result-88"></a>88. Counting singular cuts without diagonalization

For any mark in a two-connected bipartite graph, cut vertices
after deletion of the mark determine exactly which partial
transposes of the marked operator are singular. Each has a simple
kernel with an explicit graph label. A product formula counts the
cuts in polynomial time, even when there are exponentially many.

*Proof + check* of all 2,112 null labels through eight vertices.
All 318 marks with exactly two singular cuts have rational Pauli
certificates in that range.
[Proof and checks](Applications/QuantumChannels/algorithms/mark-choice.md#exactly-which-transposes-are-singular)

### <a id="result-89"></a>89. Reducing at an oriented edge

Keep the diagonal at all but one neighbour in the marked induction.
On any prescribed edge of a two-connected bipartite graph one
orientation leaves just the colour cut singular, with a simple
kernel. The only exception is the direct edge between parallel
three-edge paths, a family already solved. Product preparations
in the single-cut case would settle the unrestricted conjecture.

*Conditional reduction + spectral proof*. Checked 35,890 orientations
through ten vertices. All 1,234 through eight have exact Pauli certificates.
[Proof and checks](Applications/QuantumChannels/algorithms/oriented-edge.md)

### <a id="result-90"></a>90. The sharp cost of splitting a marked vertex

Give each subset of the marked contacts a decreasing weight on
the diagonal. The smallest universal factor for copying that
diagonal to one side of a split is the sum of the weights on
subsets of its private contacts. A star attains the factor.
One oriented-edge certificate at a degree-four mark pays for
every split. Symmetric singleton weights
meet the same cost bound at every degree.

*Proof + check* of 10,240,000 scalar
comparisons and exact Pauli certificates for the symmetric
singleton weights at all 431 marks of two-connected blocks
through eight vertices.
[Proof and checks](Applications/QuantumChannels/algorithms/diagonal-weights.md)

### <a id="result-91"></a>91. An unbounded gap in the diagonal comparison

Even at minimum degree three, every decreasing choice of diagonal
weights giving a fully separable operator can exceed an arbitrarily
large prescribed cost on both sides of one split. The actual
transverse cost for that split admits factor one. The proof uses
a local compression to eight qubits and a map that removes whole
pieces joined at a vertex.

*Proof + check* of 65,536 compressed terms and 2,592 contraction
coefficients. The size threshold is qualitative.
[Proof and checks](Applications/QuantumChannels/algorithms/joined-weights.md)

### <a id="result-92"></a>92. The exact cost of a simultaneous split

Minimize the common factor needed to supply the terms that flip a
marked qubit in a Pauli preparation. The cost multiplies under joining
at that qubit. Attaching a graph elsewhere leaves the cost unchanged
when the enlarged graph minus the mark has all induced preparations.
Any finite uniform bound on all graphs would therefore give factor
one and settle the unrestricted conjecture.

*Proof + check* of 3,145,728 scalar and as many gluing coefficients,
with rational factor-one certificates for 96 marked examples.
[Proof and checks](Applications/QuantumChannels/algorithms/transverse-price.md)

### <a id="result-93"></a>93. Entanglement with only two singular cuts

Even when deleting the mark preserves two-connectivity, the marked
operator can be entangled. Both singular transposes have simple
kernels. The diagonal obstruction of Result 91 persists on individual
two-connected blocks of arbitrarily high minimum degree. If any cost in
Result 92 exceeds one, some sequence of such blocks has exponential
cost even though removing three vertices leaves bounded components.

*Proof + check* of 77,600 coefficients. A chain of length $m$
gives an exact parameter $1-1/m$. The existence proof gives
no numerical chain length for entanglement.
[Proof and checks](Applications/QuantumChannels/algorithms/chain-limit.md)

### <a id="result-94"></a>94. The exact growth rate with two shared vertices

Repeat a connected branch between two shared vertices. Assuming
induced Pauli preparations on the branch with the second vertex,
two linear programs on one branch give the exact exponential rate
of the first vertex's transverse price. The price is at most
$267/2$ for arbitrary mixtures of branches through six vertices.
For the unrestricted conjecture it suffices to solve the first
program with the second vertex attached by a single even path.

*Proof + exact checks* of 1,914 branch types, including 767
opposite-colour types with both colours at the merged mark.
[Proof and checks](Applications/QuantumChannels/algorithms/two-hub-rate.md)

### <a id="result-95"></a>95. Replacing an edge by a graph

Glue bipartite graphs of order at most eight along edges, as
many times as desired, then take any subgraph. Colour PPT
decides full separability under independent phase flips. More
generally one can remove up to six internal vertices attached
through two opposite-colour sites if the remaining graph has
induced Pauli preparations with and without the edge between
the two sites.

*Proof + exact checks* of all 767 connected branches through
six internal vertices meeting both sites.
[Proof and checks](Applications/QuantumChannels/algorithms/edge-replacement.md)

### <a id="result-96"></a>96. Growing a separable threshold inside an arbitrary graph

Start at a positive singular colour-PPT threshold on a connected
induced subgraph where the colour test decides full separability
locally among arbitrary states. Add the rest of any connected
bipartite graph. The test stays exact near the original settings
when the added sites retain sufficiently little coherence, at
independent rates. The local property holds at the resulting
positive thresholds too.

*Written proof* using general product states, with exact checks
of the path cancellation. For a bound independent of the
surrounding graph see [Result 128](#result-128).
[Proof and checks](Applications/QuantumChannels/algorithms/weak-extension.md)

### <a id="result-97"></a>97. Several components near their separability thresholds

Choose mutually nonadjacent connected pieces near positive singular
thresholds where the colour test works locally for arbitrary states.
For independent noise the test decides full separability throughout
this range, with arbitrary coherences elsewhere, if connected exterior
sets touching each piece at most once have interior squarefree operators
on the colour face. This includes all attachments for which every
exterior cycle touches some piece at two or more sites.
The [nested argument](#result-98) removes the need for squarefree
operators here.

*Written proof* with integer checks of the limiting expansion. The
distances to the thresholds can vary independently.
[Proof and checks](Applications/QuantumChannels/algorithms/multiple-thresholds.md)

### <a id="result-98"></a>98. A smallest failure stays away from zero coherence

Consider the colour test for full separability together with its
local validity at positive singular passes. If this joint assertion
holds on every proper connected induced subgraph, it holds whenever
any coherence is sufficiently small. Hence a smallest failure must
occur in a compact region of the positive singular boundary.
If the assertion holds on the graph too, one finite list of rational
product directions suffices at all passing settings. On the support
of the transpose the separable radius is comparable to its spectral gap.

*Written proof* with exact checks of nested changes of coordinates.
The unrestricted assertion remains open.
[Proof and checks](Applications/QuantumChannels/algorithms/nested-thresholds.md)

### <a id="result-99"></a>99. One functional must detect every edge

If the [joint global and local assertion](#result-98) fails, a
smallest failure admits a positive threshold and one functional
that detects entanglement in a specific mixture on every edge.
The mixed second derivatives, after rescaling, are squared
Euclidean distances. On each edge it suffices to test one
orientation, with four times the single-endpoint weight of the
[oriented edge construction](#result-89). The minimum weight
needed for separability is finite in either direction. Bounds
on these weights around any directed cycle give a test independent
of the preferred orientations.

*Written proof* with exact checks of the identities. The unrestricted
conjecture remains open.
[Proof](Applications/QuantumChannels/algorithms/stationary-edges.md)

### <a id="result-100"></a>100. Repeated edge splitting can produce entanglement

On a square, the paired term of an edge split has a fully separable
preparation with one product orbit and none with Pauli axes alone.
Repeated splits can produce an entangled twelve-qubit term that is
PPT on every cut. The initial independent state is fully separable.
The entangled term has correlated noise.

*Written proof* with exact checks of the product formula and spectra.
[Proof and checks](Applications/QuantumChannels/algorithms/paired-parity.md)

### <a id="result-101"></a>101. Shortening paths using only independent noise

On any subgraph-closed family where colour PPT decides full
separability for independent noise, replace edges by arbitrary
collections of parallel odd paths. Both this property and the
local assertion at positive singular passes, when known, survive.
This includes odd subdivisions of every subgraph of $K_{5,n}$.
A smallest failure of either the global or the joint assertion
has no adjacent degree-two sites.

*Written proof* with exact checks of the eleven summands.
[Proof and checks](Applications/QuantumChannels/algorithms/independent-paths.md)

### <a id="result-102"></a>102. Five independent cycles

The colour test for full separability and its local version hold
when each block has cycle rank at most five. In particular this
covers all bipartite subdivisions of cubic graphs on eight vertices.
Every induced subgraph has a squarefree Pauli preparation.

*Written proof and finite verification* on 67 residual graphs
of orders 14, 16 and 18.
[Proof and checks](Applications/QuantumChannels/algorithms/cycle-five.md)

### <a id="result-103"></a>103. Removing a degree-two site between nested neighbourhoods

In a smallest failure of the colour test under independent noise,
a degree-two site cannot join two vertices with nested neighbourhoods
if the smaller degree is at most six or the neighbourhoods agree.
The same restriction holds for the joint global and local assertion.
In any subgraph of $K_{5,n}$ one may add any number of private common
neighbours to each of several disjoint nested pairs on the $n$-site side.

*Written proof* with exact checks of the preparation and a four-leaf
obstruction to extending the interpolation argument.
[Proof and checks](Applications/QuantumChannels/algorithms/independent-split.md)

### <a id="result-104"></a>104. Using polynomial certificates at physical noise levels

In any subgraph of $K_{5,n}$ choose two sites on the $n$-site side.
Suppose one has at most one neighbour missing from the other, and
their symmetric difference occurs as no other neighbourhood on
that side. Add any number of terminals adjacent just to these two sites.
The global and local colour tests hold on all induced subgraphs.
The averaging argument also gives a finite sufficient test for
a bound on the [cost of an oriented edge](#result-99) at any degree.

*Written proof* with exact checks of the averaging and sign identities.
[Proof and checks](Applications/QuantumChannels/algorithms/physical-transfer.md)

### <a id="result-105"></a>105. One representative for a pair

Repeating any degree-two site preserves squarefree Pauli certificates
on every induced subgraph of an arbitrary bipartite graph. If every
subgraph has certificates, an edge or two-edge link can be replaced
by any two-terminal series-parallel network of matching parity.
On five terminals the entire simplex question reduces to 47 sites.

*Written proof* with integer checks of 746,496 two-copy entries and two orbit counts.
[Proof and checks](Applications/QuantumChannels/algorithms/pair-doubling.md)

### <a id="result-106"></a>106. Substitution at a physical threshold

The new terminal in [Result 104](#result-104) can be replaced
by an arbitrary marked expression built by unions and complete
joins on marks. Both endpoints see every final mark. If the
symmetric difference has size at most two it may occur elsewhere.
The global and local conclusions hold throughout. A sufficient
condition for substitution at any site uses a single separable
difference in a preparation at the actual noise threshold.

*Written proof* with exact checks of 275 expressions.
[Proof and checks](Applications/QuantumChannels/algorithms/physical-substitution.md)

### <a id="result-107"></a>107. Keeping formal copies at a fixed noise level

Given a one-copy preparation satisfying the even-part bound, fix
some copies with combined coherence at least $(3-\sqrt5)/2$.
Any number of additional copies can keep their formal variables.
This gives the global and local tests at further sixth-terminal
thresholds where the symmetric difference occurs elsewhere.

*Written proof* with rational series checks through order 16.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-copies.md)

### <a id="result-108"></a>108. A sixth terminal with no restriction on repetitions

Take any subgraph of $K_{5,n}$ and two sites on the $n$-site side.
If one has at most one neighbour missing from the other, add
arbitrarily many terminals adjacent just to these two sites, or
attach any marked expression as in [Result 106](#result-106).
The global and local conclusions hold for all induced subgraphs,
even if the symmetric difference occurs elsewhere at arbitrary
multiplicity and arbitrary noise levels.

*Written proof* with exact checks of the product weights and 16,416 scalar examples.
[Proof and checks](Applications/QuantumChannels/algorithms/physical-twins.md)

### <a id="result-109"></a>109. Adding common neighbours to two of six terminals

On at most six terminals, suppose the global and local results hold
on all induced subgraphs. If one terminal has at most one neighbour
missing from another, attaching any number of sites adjacent just
to the pair preserves both conclusions. Together with
[Result 108](#result-108), this forces each neighbour of any
degree-two site in a smallest six-terminal failure to have at
least two contacts missing from the other, on either side.

*Written proof* with exact checks on 9,330 words and 14,520 scalar choices.
[Proof and checks](Applications/QuantumChannels/algorithms/opposite-twins.md)

### <a id="result-110"></a>110. Restoring repeated sites around an oriented edge

Given Pauli preparations of the [oriented operator](#result-89)
on all restrictions retaining the edge and ordinary preparations
away from its head, any independent set of other sites of degree
at most five can be replaced by arbitrarily many copies at fixed
coherences. Both endpoints remain formal. This gives a sufficient
test on five terminals and 26 distinct neighbourhoods for the
remaining degree-two terminal cases of [Result 108](#result-108).
The oriented preparations on that family remain open.

*Written proof* with 5,518 exact coordinate checks.
[Proof and verifier](Applications/QuantumChannels/algorithms/edge-copy.md)

### <a id="result-111"></a>111. Matching the flips at one end of an edge

On the colour-transpose boundary, prescribing just the Pauli
coefficients that flip one site has an exact test by connected
components. Every [oriented edge](#result-89) through order
twelve passes it. For independent inputs the two orientations
can use different prices on each induced subgraph. An infinite
family admits price one while paying for each difference from
the uniform reserve alone requires an exponentially large price.

*Written proof* with exact checks on 3,035,928 orientations.
[Result 129](#result-129) allows three tilted sites at every order.
The unrestricted price bound remains open.
[Proof and checks](Applications/QuantumChannels/algorithms/flip-components.md)

### <a id="result-112"></a>112. How much can one colour pay?

On any bipartite graph a group of locally compatible stabilizers
has an exact cost at every sign word on the opposite colour.
On complete bipartite graphs this gives a closed test for Pauli
preparations of arbitrary graph-diagonal operators. The squarefree
operator with additional private leaves can pay four times the
exponential charge of [Result 111](#result-111) in that example,
and no more even with arbitrary product axes. A six-cycle already
has competing demands with no simultaneous maximum.

*Written proof* with exact certificates for the six-cycle tradeoff.
The general allocation of coefficients among groups remains open.
[Proof and checks](Applications/QuantumChannels/algorithms/colour-reserve.md)

### <a id="result-113"></a>113. Three sign words can be indispensable at one temperature

A failed [one-colour allocation](#result-112) can be witnessed on
a linearly independent collection of parity vectors. At a uniform
eight-qubit threshold, demanding the same fraction of the available
increase at every word gives an exact optimum of about 0.89543.
Exempting any one of three particular words raises it to 0.89719.
The original state has a Pauli preparation.

*Written proof* with exact certificates at the algebraic threshold.
[Proof and checks](Applications/QuantumChannels/algorithms/thermal-budget.md)

### <a id="result-114"></a>114. Full-separability thresholds multiply at a shared qubit

Joining two operators at one qubit multiplies their exact
full-separability thresholds for the coherence at that site.
Consequently any failure of the unrestricted global conjecture
would imply an exponentially large ratio between the colour-PPT
and full-separability thresholds on two-connected graphs with
bounded pieces after deleting two sites. An independent-noise
instance can also be approximated at one common temperature
by attaching trees without changing any cycle.

*Written proof* with 898 rational checks. The unrestricted implication remains open.
[Proof and algorithm](Applications/QuantumChannels/algorithms/marked-capacity.md)

### <a id="result-115"></a>115. Recovering a thermal threshold from integer tables

Replace each vertex by $k$ copies, form the squarefree operator and
merge each class by computational parity. The unrestricted global
conjecture is equivalent to these normalized tables approaching the
separable face on every fixed graph. Allowing unequal counts in
fixed positive proportions recovers every positive threshold.
Even a failure of relative interior alone would force entangled
squarefree operators. Each positive threshold is exposed in the
convex hull of passing independent inputs, and the merged tables
approach it from outside that hull.

*Written proof* with 426 direct comparisons and an exact check at
1,024 qubits. The unrestricted implication remains open.
[Proof and algorithm](Applications/QuantumChannels/algorithms/merged-copies.md)

### <a id="result-116"></a>116. A finite simplex around each threshold

At any positive threshold on a connected $n$-qubit bipartite graph
with an edge, $2^n-1$ [merged tables](#result-115) suffice to
surround the state in its normalized face. The copy counts differ
from their central values by order $\sqrt k$ at scale $k$.
If relative interior fails at the specified point, at least one
of these tables is entangled at every sufficiently large scale.

*Written proof* with a rational seven-table example. General
separability of the surrounding tables remains open.
[Proof and check](Applications/QuantumChannels/algorithms/threshold-window.md)

### <a id="result-117"></a>117. Two free endpoints and descent on an oriented edge

Leave both endpoints of any edge free. If the product of $1+t_j$
on the remaining sites is at most $\sqrt2$, the colour test decides
full separability under independent dephasing. A strict bound gives
the local conclusion at positive connected thresholds. On every
graph a positive entry in the [component test](#result-111) can
reach a smaller negative entry. For physical paired coefficients
the product bound two suffices for completion with unspecified cost.

*Written proof* with 112,158 rational inequalities and 272,796
descent cases. The unrestricted weight comparison remains open.
[Proof and checks](Applications/QuantumChannels/algorithms/free-edge.md)

### <a id="result-118"></a>118. Pairing two copies of the spectrum

Fix the difference of two graph labels after the colour transpose.
This leaves just two Pauli axes per qubit and preserves PPT across
every cut. The corresponding integer refinement splits $Q_G$ into
nonzero pieces whose colour transpose on a two-connected graph has exactly
the two prescribed zeros, coincident for difference zero.

*Written proof* and 43,448 integer product certificates. Every
piece has a preparation on cycles and blocks through ten sites
by [the partition reduction](#result-147).
Full separability in general remains open.
[Proof and check](Applications/QuantumChannels/algorithms/replica.md)

### <a id="result-119"></a>119. Sharp Bloch caps and a one-qubit reduction

A logical qubit of effective coherence $u$ expands into product
mixtures under every nested union and join exactly for Bloch
vectors with $y^2+z^2\le1-u^2$. The preparation preserves the
corresponding bounds at every leaf. On any connected bipartite
graph at a positive singular threshold, one can remove any site
and test a single operator on the rest. It is separable across
each cut and only the inherited colour transpose is singular.

*Written proof* with numerical checks. A full product preparation
of the reduced operator suffices and remains open in general.
[Proof and checks](Applications/QuantumChannels/algorithms/bloch-caps.md)

### <a id="result-120"></a>120. A lower bound for independent filters

On $K_{2,k}$ at a threshold with fixed total right hyperbolic
angle, preparing independent groups of right controls by the
[Bloch cap construction](#result-119) requires a group of size
linear in $k$. The bound permits arbitrary pure product
preparations of the individual stars.

*Written proof.* This restricts the grouping rule. A single
joint group always succeeds on this family.
[Proof](Applications/QuantumChannels/algorithms/independent-filters.md)

### <a id="result-121"></a>121. Complete bipartite graphs minus a matching

Delete any matching from a complete bipartite graph. Under
independent dephasing, positivity after transposing one colour
decides full separability. Given the missing pairs, the test
and a draw of a product state on acceptance take linear arithmetic
time and space. The whole squarefree simplex has a preparation
in local Pauli bases.

*Written proof* with exact checks on 154 integer decompositions
through thirteen sites and 106 sampler mixtures through nine.
[Proof and checks](Applications/QuantumChannels/algorithms/crowns.md)

### <a id="result-122"></a>122. A rank obstruction to adaptive auxiliary edges

For the fixed-cut preparation with one auxiliary edge per control,
a binary rank test forces a branch with a negative partial transpose
on the remaining qubits even if the edge decompositions are chosen
jointly. At the uniform threshold both orientations fail on crowns
with at least 200 sites per colour and, with probability tending to
one, on balanced random bipartite graphs with fair edges.

*Written proof.* This restricts the construction. [Result 121](#result-121)
prepares the crowns by a different method.
[Proof](Applications/QuantumChannels/algorithms/crowns.md#why-adaptive-auxiliary-edges-can-fail)

### <a id="result-123"></a>123. Full separability on dense graphs of small discrepancy

On a balanced random bipartite graph with independent fair edges
and $n$ sites per colour, with probability tending to one the
colour transpose decides full separability for every uniform
coherence. The threshold is asymptotic to $(\log 2)/n$.
A deterministic discrepancy bound allows unequal coherences and
gives a product sampler in expected polynomial arithmetic time
given the all-minus sum, which is zero at the threshold.

*Written proof* with rational bounds and exact checks of the
inversion and parity estimates on 682 small graphs.
[Proof and checks](Applications/QuantumChannels/algorithms/dense-parity.md)

### <a id="result-124"></a>124. Exceptional sites in a random background

On a balanced random bipartite graph with independent fair edges
and $n$ sites per colour, with high probability the colour test
decides full separability for all coherences above the common
floor $\log(7/4)/n$. For any fixed $c>0$ it also works at
coherence $c/n$ with arbitrary changes at any two sites.
With five exceptions every choice of cuts in the triangular
expansion can fail even on a fully separable input.

*Written proof* with rational bounds and exact checks on 900
pattern sums and 682 small graphs.
[Proof and checks](Applications/QuantumChannels/algorithms/dense-exceptions.md)

### <a id="result-125"></a>125. Eliminating ordinary sites before the exceptions

On a balanced random bipartite graph with independent fair edges,
mark any fixed number of sites on one colour. For fixed
$\beta>0$ take their coherences $p_i\ge\beta$ with
$\prod_i(1-p_i)\le\beta^2/36$. With high probability the colour
test decides full separability for every common coherence on
the remaining sites. This includes the five exceptions defeating
the expansion of [Result 124](#result-124), even at threshold.

*Written proof* with exact checks on 5,037 marked instances
and an independent calculation at the eight-site threshold.
[Proof and checks](Applications/QuantumChannels/algorithms/independent-columns.md)

### <a id="result-126"></a>126. Arbitrary exceptions on one colour

On a balanced random bipartite graph with independent fair edges,
with high probability the colour test decides full separability
for every common background coherence and arbitrary rates at
any fixed number of sites on one colour. This removes both
rate conditions of [Result 125](#result-125). The proof counts
which groups of marked sites survive elimination together.

*Written proof* with 1,341,481 exact projection checks.
[Proof and checks](Applications/QuantumChannels/algorithms/marked-parity.md)

### <a id="result-127"></a>127. When neither colour works as the marked set

A two-connected sixteen-site graph has a fully separable
input for which marking either whole colour fails, even
allowing all split choices together for that colour. Marking
the ten highly coherent sites across the colours gives
strictly positive weights. A product inequality guarantees
success for independent markings on arbitrary bipartite graphs.

*Written proof* with all local splits and 65,536 preparation
weights checked exactly.
[Proof and checks](Applications/QuantumChannels/algorithms/colour-choice.md)

### <a id="result-128"></a>128. A coherence budget independent of the surrounding graph

Fix a connected core at a positive singular colour-PPT threshold
with the local interior property of [Result 96](#result-96).
One neighbourhood of its settings and one positive budget on
total added coherence work for every connected bipartite extension.
There is no bound on the size, degrees or distances of the added
sites. Three free qubits suffice to lift arbitrary top coefficients
when the number of new sites exceeds the binary attachment rank
by at least three. Two can fail. The sharp cost for a signed
unit entry is eight, tending uniformly to one as this excess grows.

*Written proof* with exact checks on three-qubit projections,
linear systems and path cancellations.
[Proof and checks](Applications/QuantumChannels/algorithms/uniform-extension.md)

### <a id="result-129"></a>129. Matching both orientations with three tilted axes

Allow each product to use arbitrary qubit axes at three sites
of its choice and Pauli axes elsewhere. Two positive semidefinite
matrices of order three per block give an exact test for the
resulting graph-diagonal cone. With a connected deletion, two
strict sign inequalities suffice to match the coefficients
flipping the deleted bit. At equality there is an additional
component test. Both orientations of every edge of every
two-connected bipartite graph pass for the squarefree data
of [Result 111](#result-111). An exact dual test decides whether
the moves fit given capacities. Individual moves exceed the
factor-four budget on every even cycle of length at least thirty.
The full program allows larger groups.

*Written proof* with exact checks of 1,252,268 moves and
298,360 paths at a second singular cut.
[Proof and checks](Applications/QuantumChannels/algorithms/tilted-columns.md)

### <a id="result-130"></a>130. The exact price of closing a cycle

On an even cycle of length $n\ge6$ the minimum one-way
Pauli price for the squarefree table of [Result 111](#result-111)
is $2/((n-1)2^{n-2}-3)$. On a square it is one. There is
an exact linear-time test for both prices together, also
at unequal physical coherences. Grouping coefficients by
connected components overcomes the obstruction of
[Result 129](#result-129). With arbitrary axes the paired
physical term alone is fully separable on every even cycle.

*Written proof* with 230 boundary preparations and 6,261
columns checked against the lower bounds.
[Proof and algorithm](Applications/QuantumChannels/algorithms/cycle-price.md)

### <a id="result-131"></a>131. Keeping the price when replacing other edges

The five-table replacement rule of [Result 95](#result-95)
preserves both squarefree prices at any other edge, including
one sharing an endpoint. Thus the bound of [Result 130](#result-130)
survives repeated attachment of pieces through order eight
along other edges and arbitrary deletions retaining the
priced edge. Imposing any number of strict
comparisons on the layers gives a nonnegative combination of
tables on subsets of the sources. Two weak orderings can violate positivity
under partial transpose on four sites.

*Written proof* with 12,288 ordered cases and 104,448
coefficients after attachment checked exactly. The expansion
on sources was checked on 18,496 tables.
[Proof and checks](Applications/QuantumChannels/algorithms/price-replacement.md)

### <a id="result-132"></a>132. Replacing a two-edge path by a graph

In any bipartite graph certified on all subgraphs, replace
an edge or a two-edge path with a degree-two interior by any
bipartite graph of order at most eight respecting the endpoint
colours. This can be repeated and preserves both prices on
any untouched edge. For endpoints of the same colour a single
auxiliary qubit suffices. Its Pauli axis selects one of three
preparations agreeing on the identity sectors. One common
preparation fails even for parallel paths. A smallest
failure of squarefree Pauli preparation on at most fifteen
vertices would have a simple three-connected graph after
suppression of degree-two vertices.

*Written proof* with exact rational certificates for 1,147
branches and for doubling the auxiliary qubit.
[Proof and checks](Applications/QuantumChannels/algorithms/same-colour.md)

### <a id="result-133"></a>133. Forgetting the order at a boundary

For ordinary squarefree replacement, a single table per
partition of the boundary with one extra element suffices.
A three-site rule removes a square with three attachment
sites, including the case of four degree-three vertices.
In a smallest failure of squarefree Pauli preparation,
degree-three twins can have at most one degree-three neighbour.

*Written proof* with 587 rationally weighted columns and
480 exact boundary equations.
[Proof and certificates](Applications/QuantumChannels/algorithms/three-ports.md)

### <a id="result-134"></a>134. Which edges did the selection miss?

On every connected bipartite graph with an edge, Pauli columns
with at most two generators can match all vertex-cover coefficients
of the squarefree operator on the singular face. The same holds for
each replica and for any fixed set of missed edges short of the
whole graph, with changes only on selections missing more edges.
There is an exact test for the remaining coefficients at each
later step. Matching all layers together on even cycles requires
some columns with linearly many generators.

*Written proof* with 90,746 columns checked on 219 graphs and
direct cycle sums through length twelve.
[Proof and algorithm](Applications/QuantumChannels/algorithms/missed-edges.md)

### <a id="result-135"></a>135. What a counterexample must reveal

For every independent input passing the colour test on any
bipartite graph, a fully separable state reproduces every
stabilizer expectation whose selection misses at most one edge
per block, and the all-minus expectation after colour transpose.
The construction preserves the trace and works on the entire
squarefree simplex. In each replica one can match any layer
of missed edges and all its immediate successors together
when the trace is left free on a two-connected graph.

*Written proof* with 517,075 simultaneous coefficient comparisons
through eight vertices and a separate twelve-cycle construction.
[Proof and algorithm](Applications/QuantumChannels/algorithms/next-layer.md)

### <a id="result-136"></a>136. Any number of disjoint missed edges

For every independent input passing the colour test, a single
fully separable state matches the all-minus expectation and all
stabilizer products whose missed edges form a matching in each
block. This holds on the entire squarefree simplex. At minimum
degree two one can supply a coefficient missing disjoint edges
without changing any other such coefficient, using linearly
many Pauli columns with at most two generators each.

*Written proof* with 235,594 individual constructions through
ten vertices, three additional branch checks and a twelve-cycle.
[Proof and algorithm](Applications/QuantumChannels/algorithms/matching-projection.md)

### <a id="result-137"></a>137. When the missed edges share endpoints

On the entire squarefree simplex, a single fully separable
state matches the all-minus evaluation and all stabilizer
expectations for selections that, in each block, miss a
matching or are connected and dominating and miss a star
forest. There is no bound on the number or sizes of the stars.
With free trace one can drop connectedness at minimum degree two.

*Written proof* with computer-assisted trace estimates and
444,453 individual constructions through ten vertices.
[Proof and checks](Applications/QuantumChannels/algorithms/star-projection.md)

### <a id="result-138"></a>138. Long paths on an arbitrary bipartite graph

Replace every edge of a simple bipartite graph of cycle rank
$r$ by an internally disjoint odd path of length at least
$2k+1$, with $4^k\ge6\sqrt r$ by [Result 143](#result-143). On every subgraph of the result the
colour partial transpose decides full separability at every
independent noise level. There is a sharper cycle-space test.
Each pair of extra edges can halve a weight on the original
edge, without requiring separability on the original graph.

*Written proof* with exact checks of 192 contractions, all 203
bipartite blocks of orders four through nine, and the Heawood graph.
[Proof and checks](Applications/QuantumChannels/algorithms/attenuated-paths.md)

### <a id="result-139"></a>139. Keeping a spanning forest intact

In any simple bipartite graph choose a spanning forest.
Replace just the $r$ edges outside it by internally disjoint
odd paths of length at least $2k+1$, with $4^k\ge5r$ by [Result 143](#result-143).
The colour partial transpose decides full separability
on every subgraph at all independent coherences.
A sharper test on individual edge lengths allows paths
of length three throughout the Heawood graph.

*Written proof* with 60,219 exact checks of the rooted inequality
and 52,644 triangular coordinates.
[Proof and checks](Applications/QuantumChannels/algorithms/feedback-paths.md)

### <a id="result-140"></a>140. Changing the simplex on the original graph

The squarefree simplex shrinks monotonically as auxiliary edge
weights decrease. A physical state with positive coherences belongs
to the smaller simplex exactly when deletion of every subset passes
the colour test after dividing each remaining coherence by the
product of the weights to the deleted sites. At a passing input it
suffices that the product at each site $i$ is at least
$(1-t_i)/(1+t_i)$. On the eight-site obstruction a single weight
of $3/4$ repairs the triangular construction for the thermal family.

*Written proof* with exact verification of the eight-site example.
[Proof and checks](Applications/QuantumChannels/algorithms/weighted-simplex.md)

### <a id="result-141"></a>141. When all the weights must return to one

Preparing the positive-mass vertices of one freely chosen weighted
simplex at every uniform colour threshold is equivalent to full
separability of every bipartite squarefree operator. Adding leaves
at a single root forces every weight on the original graph toward
one while keeping the original vertex in use. The first-order
freedom in the weights is a polytope given by shortest path counts.
The equivalence concerns this proof method. The unrestricted
physical conjecture remains open.

*Written proof* with 4,561 exact expansion checks and an eight-site
obstruction to repairing the triangular construction by weights alone.
[Proof and checks](Applications/QuantumChannels/algorithms/rooted-weights.md)

### <a id="result-142"></a>142. How many simplex vertices must be prepared together?

On three-connected bipartite graphs of maximum degree five, a
physical threshold state can have a direct triangular product
preparation while that same rule requires at least $2^{3n/32}$
simplex vertices in one group. This holds for infinitely many
orders $n$, allowing adaptive edge weights and splitting terms
among groups. With arbitrary product preparations, a subexponential
group size bound at every fixed degree, even restricted to these
directly preparable inputs on three-connected graphs, would imply
full separability of every bipartite squarefree operator.

*Written proof* with exact tests of all 262 local columns, 14,704
double deletions, 40,631 distance estimates and four connected thresholds
through eighteen sites.
[Proof and checks](Applications/QuantumChannels/algorithms/simplex-groups.md)

### <a id="result-143"></a>143. The optimal shortcut for a whole path

The five-table Pauli rule replaces a path of odd length $l\ge3$
by an edge of weight $2^{2-l}$. No smaller weight works in
that rule. The exact optimum with unequal edge weights is the
product of the weights divided by the smallest internal singleton
coefficient in the path preparation. At cycle rank 100 this reduces
the sufficient length from eleven to seven on all edges, or from
seventeen to eleven if a spanning forest stays intact.

*Written proof* with 87,820 exact table entries on 401 paths.
[Proof and checks](Applications/QuantumChannels/algorithms/sharp-path.md)

### <a id="result-144"></a>144. Keeping every edge of the core

On any bipartite graph, add one parallel three-edge path to
each edge outside a spanning forest. With new coherences sufficiently
close to $\sqrt2-1$ from below, the colour test decides full
separability for all original coherences. The local equivalence
holds at connected positive singular thresholds. With two added
paths per such edge at coherence $2/5$, coordinating the paths
raises the cycle rank covered by the forest sum test from 59 to 73.

*Written proof* with an exact one-path tradeoff, 2,896 rational
one-path cases and 148 bundle checks.
[Proof and checks](Applications/QuantumChannels/algorithms/physical-paths.md)

### <a id="result-145"></a>145. Comparing two attachments in every exterior

Replacing a piece meeting the rest at two terminals, with fixed
multipliers on the terminal coherences, preserves every passing
input in every exterior exactly when it does so in isolation.
A failed comparison gives a rational witness at rational rates.
The sharp bound forces all edge weights obtained by attaching
and reducing separate pieces back to one near a positive singular
threshold of the original graph.

*Written proof* with 2,401 rational comparisons and 6,912 graph tests.
[Proof and checks](Applications/QuantumChannels/algorithms/terminal-comparison.md)

### <a id="result-146"></a>146. Why a product basis has to adapt

Normalize each triangular column to have coefficient one at
identity and at its full selection. On a 15-qubit graph every
passing input admits such a product basis, but three positive
singular inputs require incompatible choices on one support.
This holds even with arbitrary product axes. With separate
normalization on each of $k$ copies, a list at one support must
have at least $(3/2)^k$ entries.

*Written proof* with exact certificates on 300 connected restrictions
and a 34-term separating functional for a stronger sign condition.
[Proof and checks](Applications/QuantumChannels/algorithms/saturated-columns.md)

### <a id="result-147"></a>147. Two vertices that never meet

Group set partitions by merging and splitting along cuts of even
crossing degrees. The resulting pieces of the squarefree operator
refine the two-copy decomposition. If a pair never occurs in one
part, its class reduces to smaller graphs. Acyclic orientations
handle any class with at most one connected part of positive sign.
Every class has a Pauli preparation for blocks through ten vertices.

*Written proof* with 497,442 exact terms on the 7,543 classes
covering every pair among 5,592,541 classes.
[Proof and checks](Applications/QuantumChannels/algorithms/partition-classes.md)

### <a id="result-148"></a>148. Reconnecting paths after deleting a cycle vertex

On bipartite graphs of maximum degree three, each partition
class has a Pauli product preparation if no block contains two
marks of degree three within that block. Every class on a
complete bipartite graph has one.
In a smallest failure every edge must belong to a connected
part of positive sign occurring in the class.

*Written proof* with exact coefficient checks of the two constructions.
[Proof and checks](Applications/QuantumChannels/algorithms/reconnecting-paths.md)

### <a id="result-149"></a>149. Two marked vertices and a hub of arbitrary degree

On bipartite graphs of maximum degree three, every partition
class with at most three marked cubic vertices has a Pauli
product preparation. One vertex can have arbitrary degree
if all other marked vertices have degree at most two and
all other degrees are at most three.

*Written proof* with exact coefficient checks for 96 graphs
with one hub and 719 choices of two marked vertices.
[Proof and checks](Applications/QuantumChannels/algorithms/hub-bouquets.md)

### <a id="result-150"></a>150. Four marks, two hubs and three families of paths

On bipartite graphs of maximum degree three, a smallest
failure of the partition-class construction needs at least
six marked vertices. Two vertices can have arbitrary degree
and marks if all other degrees are at most three and all
other marked vertices have degree at most two.

*Written proof* with exact integer checks on 1,218 choices
of four marks and 273 graphs with two hubs.
[Proof and checks](Applications/QuantumChannels/algorithms/three-families.md)

### <a id="result-151"></a>151. A fourth index and three hubs

In a bipartite graph three vertices may have arbitrary
degree and marks. If all remaining degrees are at most
three and all remaining marks have degree at most two,
each partition class has a Pauli product preparation.

*Written proof* with integer certificates of 76 and 41
terms and inversion checks on 246 graphs with three hubs.
[Proof and checks](Applications/QuantumChannels/algorithms/three-hubs.md)

### <a id="result-152"></a>152. Removing one-colour terms from the zero pattern

For the zero pattern on a bipartite graph, one can prescribe
the one-colour weights and reduce a Pauli preparation to
a cone of products of characters on two binary kernels.
An alternative construction that joins columns over the
blocks of each selection fails on a 98-vertex graph.

*Written proof* with exact checks of the mixed criterion
through ten vertices and the repeated segment calculation.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-colours.md)

### <a id="result-153"></a>153. Superadditivity of squared eigenvalue gains

For a bipartite graph state passing the colour test,
changing two disjoint sets of signs from all minus raises
the squared eigenvalue by at least the sum of the two
separate gains. Power two is sharp. The proof gives a
coefficientwise inequality on every simple graph.

*Written proof* with integer checks on all labelled graphs
through six vertices.
[Proof and checks](Applications/QuantumChannels/algorithms/spectral-difference.md)

### <a id="result-154"></a>154. Eight qubits that separate across every cut

A graph-diagonal state with correlated phase errors admits
a product mixture across every cut. Six qubits may even
stay separate with either of two disjoint pairs grouped.
Full separability fails. On the relevant face, a bound on
the number of unfixed sites makes the Pauli test necessary
even for arbitrary local axes.

*Written proof* with exact certificates for all 127 cuts.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-face.md)

### <a id="result-155"></a>155. How restoring a vertex pays for a split

Restoring a degree-$d$ site with independent neighbours
multiplies the squarefree reciprocal by at least $1+2d$
and the zero-pattern reciprocal by at least $1+d$.
Both bounds are sharp. A test using these factors constructs
mixed columns for a whole family of coefficient arrays.

*Written proof* with exact checks of the uniform test on
two-connected bipartite graphs through eight vertices.
[Proof and checks](Applications/QuantumChannels/algorithms/degree-growth.md)

### <a id="result-156"></a>156. Independent coins for singleton parts

On an independent set of nonisolated unmarked vertices, first
exclude a random subset. Among the remaining vertices, singleton
parts in the reciprocal partition law are chosen independently
with probability $1/3$ for the squarefree table and $1/2$ for
the marked tables. Both probabilities are sharp. This gives
mixed columns on three terminals with arbitrary multiplicities
of all pair and triple types. Separate degree bounds cannot
guarantee mixed columns even on nine sites.

*Written proof* with 571,448 transform checks and 1,117 Fourier weights.
[Proof and checks](Applications/QuantumChannels/algorithms/singleton-coins.md)

### <a id="result-157"></a>157. Removing odd groups from a parity kernel

On any odd left row of the mixed array, eliminate right sites
missing the left selection, or disjoint odd groups that can
only be toggled as units. Arbitrary parity constraints may
remain on the other sites. The remaining weights exclude
specified singleton events. A Fourier bound allows simultaneous
changes to all eliminated entries.

*Written proof* with 85,384 integer inequalities on 29,790 row choices.
[Proof and checks](Applications/QuantumChannels/algorithms/kernel-row.md)

### <a id="result-158"></a>158. Sharing mixed coefficients on four terminals

Changing to character sums along each row makes a split charge
both children equally. On every two-connected bipartite graph
with four terminals and arbitrary opposite-site multiplicities,
directed splits into disjoint children suffice for the mixed
criterion. On five terminals a ten-site example defeats that
rule. A single overlapping split repairs it.

*Written proof* with exact reconstruction of 117,741 columns
on 1,426 graphs and a five-terminal certificate.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-four.md)

### <a id="result-159"></a>159. A stabilizer retains its bias after distant measurements

In the normalized squarefree and zero-pattern tables, a
degree-$d$ generator has conditional mean between $(1+k)^{-d}$
and $(1+kd)^{-1}$, with $k=2,1$ respectively. The sharp bounds
survive every partial transpose and conditioning outside the
closed neighbourhood. On long even cycles almost all weight in
any mixed preparation needs linearly many individual generators
on both sides simultaneously.

*Written proof* with 74,104 exact marginal tests and 14,968
coefficient comparisons.
[Proof and checks](Applications/QuantumChannels/algorithms/conditional-bias.md)

### <a id="result-160"></a>160. One sign stays biased, several can count solutions

In the zero replica a degree-$d$ generator retains conditional
mean at least $3^{-d}$ after observing any other generators.
For products on even selections a component test decides
strict positivity given an auxiliary binary assignment.
Already on two-connected subcubic graphs, positivity of one
prescribed one-colour weight is NP-complete and exact evaluation
is #P-complete under a single-query reduction. The mixed
preparation exists on all these graphs.

*Written proof* with 19,847,891 exact support checks.
[Proof and checks](Applications/QuantumChannels/algorithms/joint-bias.md)

### <a id="result-161"></a>161. Splitting one generator into two in the zero replica

The mixed criterion holds on arbitrary incidence graphs with
two additional sites of arbitrary neighbourhood on the edge
side. A merge at a degree-two site lifts the two colour spaces
simultaneously. Including all left-only columns in the cost
keeps both active characters nontrivial at the next merge.

*Written proof* with exact reconstruction of 15,961 weighted
columns and 2,680 comparisons.
[Proof and construction](Applications/QuantumChannels/algorithms/mixed-incidence.md)

### <a id="result-162"></a>162. The cost of a common contact

The charged diagonal of a zero-replica preparation has the
same value in every preparation at every right label. It
passes all these split comparisons with factor one. For a
degree-two mark the full diagonal instead needs sharp factor
$11/3$ with one common contact and four with unrestricted
overlap, even allowing mixtures of the two shifts.

*Written proof* with 39,168 exact scalar comparisons and
160 direct charge evaluations.
[Proof and checks](Applications/QuantumChannels/algorithms/mixed-diagonal.md)

### <a id="result-163"></a>163. Changing one connected component at a time

For the squarefree operator or any replica, one spectral test on
each induced support characterizes independent symmetric changes
to the selected component at one site, given Pauli preparations
on its deletion. In the zero replica at maximum degree three,
forbidding singleton selections at designated sites permits any
independent cycle multipliers in $[-1,1]$ there. Degree four
already fails on seven sites.

*Written proof* with 9,407 rooted tests and 229,608 reconstructed tables.
[Proof and checks](Applications/QuantumChannels/algorithms/component-price.md)

### <a id="result-164"></a>164. One worst choice of signs for many components

Give any family of connected stabilizer selections independent
symmetric intervals of multipliers. Multiply over the components
of each selection. Given preparations of the fixed background,
colour PPT at one choice of signs decides full separability for
the entire box, both at numerical coherences and in the squarefree
coefficient test.

*Written proof* with 5,628 exact expansions.
[Proof and checks](Applications/QuantumChannels/algorithms/component-box.md)

### <a id="result-165"></a>165. Packing even cuts before preparing the state

On any simple bipartite graph of cycle rank $r$, the colour test
decides full separability under independent dephasing if each edge
is replaced by an odd path of length at least $2k+1$ with
$4^k\ge3\sqrt r$. Lengthening just the edges off a spanning
forest suffices for $4^k\ge 2r/\log 2$. The sharper graph-specific
test sums the products of shortcut weights over nonempty even
edge sets, with no extra factor for the remaining graph.

*Written proof* with 1,708,890 exact Pauli columns checked.
[Proof and checks](Applications/QuantumChannels/algorithms/cycle-packing.md)

### <a id="result-166"></a>166. Two incompatible ways to split a seven-site selection

On eleven sites no random choice of even cuts can make every
group indexed by a final partition pass the colour transpose.
Two particular groups together can pass every partial transpose,
yet no choice gives their sum a Pauli product preparation.
The full squarefree operator has one.

*Written proof* with an integer witness checked on 1,223 characters.
[Proof and checks](Applications/QuantumChannels/algorithms/split-obstruction.md)

### <a id="result-167"></a>167. Three ways to finish the split

The class containing the two conflicting partitions on eleven
sites has a third finest partition and a Pauli product preparation.
The construction handles arbitrary numbers of parallel stars
and links. Every class with the star centres and their private
left neighbours marked and either both terminals or neither
marked admits a preparation.

*Written proof* with four finite integer certificates.
[Proof and checks](Applications/QuantumChannels/algorithms/branch-packets.md)

### <a id="result-168"></a>168. Two marked twins in an arbitrary graph

For two marked sites with identical neighbourhoods, their replica
reduces to smaller ones at every odd common degree and whenever
four disjoint connected sets cannot each meet the other marks evenly
and the neighbourhood oddly. For the zero replica a sharp factor-two
spectral inequality controls every nonempty even set of sign changes.

*Written proofs* with exact checks of the reduction and 1,507
Pauli certificates for the stronger operator comparison.
[Proof and checks](Applications/QuantumChannels/algorithms/twin-filter.md)

### <a id="result-169"></a>169. One merge for a whole set of sites

With at most one right degree above two, the sharp factor-two
inequality for every nonempty even left set holds in the Pauli
product cone. Adding two right sites with any common neighbourhood
gives a preparation of the replica with precisely the twins marked.
The proof reduces the inequality to signed contributions from
putting several sites in one part.

*Written proof* with 514 joint operators and 232 sharp differences
reconstructed exactly.
[Proof and checks](Applications/QuantumChannels/algorithms/joint-merge.md)

### <a id="result-170"></a>170. Every pattern on an incidence graph with one extra site

With at most one right degree above two, every replica has
a Pauli product preparation. At any chosen left vertex the
same preparation pays for every split of its neighbourhood
with factor one. Summing the bounds gives the full
squarefree comparison exactly. A marked root of degree two
needs only smaller replica preparations at arbitrary neighbour degrees.

*Written proof* with exact checks of the preparations, shifted
costs and summation over patterns.
[Proof and checks](Applications/QuantumChannels/algorithms/replica-merge.md)

### <a id="result-171"></a>171. A sharp sign comparison for every pattern

For every replica on a bipartite graph, a squared sign ratio
pays for the sign reversal on a nonempty independent set and
two or four copies of the original operator in every partial
transpose. The constants are sharp. With at most one right
degree above two, all left sets admit the corresponding
product preparation. This also gives a reduction at an
unmarked root with two marked twin neighbours.

*Written proofs* with exact product and spectral checks.
[Proof and checks](Applications/QuantumChannels/algorithms/marked-joint.md)

### <a id="result-172"></a>172. Charging a parity of sites

On a forest a single Pauli preparation of each replica
controls every parity of sites in one colour under every
sign change in the other. Its price is a difference of
two squared sign ratios. On arbitrary bipartite graphs
the transverse term satisfies the corresponding spectral
bound. The forest inequality gives the simultaneous
comparison at any original vertex of a subdivided forest
with two extra sites sharing an arbitrary neighbourhood.

*Written proofs* with exact product checks.
[Proof and checks](Applications/QuantumChannels/algorithms/parity-cost.md)

### <a id="result-173"></a>173. One preparation for every root

For every replica of a bipartite graph with vertex-disjoint
cycles, one product preparation meets all the single-site
bounds at every root on both sides. The property passes
through bridges. For a specified root the bound holds
whenever deleting it leaves a forest. The two-extra-twin
theorem now allows one cycle per component before subdivision.

*Written proofs* with exact product and parity checks.
[Proof and checks](Applications/QuantumChannels/algorithms/common-roots.md)

### <a id="result-174"></a>174. Preserving the cost at a shared vertex

Allow the shift to lie in either colour. For a specified
root the replica comparison passes through a shared vertex,
reducing this stronger bound to two-connected graphs. It
holds on all bipartite cacti. On cycles sharing one vertex,
a single preparation meets the original comparison at
every root. The twin construction extends to subdivisions
of cactus multigraphs.

*Written proofs* with exact product and projection checks.
[Proof and checks](Applications/QuantumChannels/algorithms/vertex-join.md)

### <a id="result-175"></a>175. One preparation for overlapping cycles

On any bipartite graph of maximum degree three, the
zero replica has a single product preparation meeting the
cost comparison at every root for shifts in either colour.
This extends to all patterns whose positive connected
allowed sets are unmarked cycles, including all patterns
with marks confined to vertices of degree at most two.

*Written proof* with exact column and scalar checks.
[Proof and checks](Applications/QuantumChannels/algorithms/common-cycles.md)

### <a id="result-176"></a>176. From a triangular expansion to all root comparisons

A sign condition turns a component expansion of the zero
replica into simultaneous shifted and projected bounds.
This gives a common preparation for every pattern on complete
bipartite graphs. A separate finite check gives the common
shifted bound on two-connected bipartite graphs through
eight vertices. For a specified root, blocks of both kinds
can be combined arbitrarily with cycles.

*Written proof* of the transfer and *computer-assisted proof*
for small blocks.
[Proof and checks](Applications/QuantumChannels/algorithms/common-blocks.md)

### <a id="result-177"></a>177. Separating two sets of contacts

On chain graphs, where neighbourhoods on each side are
nested, one zero-replica preparation meets the shifted
and projected bounds at every root. Disjoint unions of
chain graphs are exactly the bipartite graphs whose
connected even selections of size at least two keep
positive sign under arbitrary duplication of vertices.

*Written proof* with exact coefficient and column checks.
[Proof and checks](Applications/QuantumChannels/algorithms/chain-contacts.md)

### <a id="result-178"></a>178. Removing tags across arbitrary paths

Assume every nontrivial connected induced set with even
degrees has positive sign. On bipartite graphs with at
most six sites on one side, the zero replica admits one
preparation for every shifted and projected root comparison.
Seven sites suffice if the graph excludes an induced six-cycle
with one vertex duplicated. An example on nine vertices
rules out imposing arbitrary exclusions separately.

*Written proof* with exact coefficient and column checks.
[Proof and checks](Applications/QuantumChannels/algorithms/tag-removal.md)

### <a id="result-179"></a>179. Keeping just one colour whole

On bipartite graphs where every nontrivial connected induced
set of even degrees has positive sign, the zero replica has one
preparation meeting every opposite-colour root comparison,
without size or degree bounds. The same preparation supports
projections and shifts in either colour at every left root
and one chosen right root. This extends to patterns with only
unmarked positive connected allowed sets.

*Written proof* with exact column, charge and projection checks.
[Proof and checks](Applications/QuantumChannels/algorithms/colour-split.md)

### <a id="result-180"></a>180. Splitting a root by its selected neighbours

Each set of selected neighbours has an exact share of the
root diagonal. If toggling the neighbours leaves at most
one mark per component after deleting the root, zero-pattern
merges and smaller preparations suffice for every shift
and every projection on the neighbours. This applies
unconditionally when deleting the root and one neighbour
leaves a forest. A square shows why separate payments can
fail for general patterns.

*Written proof* with exact column and scalar checks.
[Proof and checks](Applications/QuantumChannels/algorithms/neighbour-sectors.md)

### <a id="result-181"></a>181. Positive grouped weights can still require entanglement

Grouping by selected marked neighbours gives nonnegative
totals when all marks lie in a closed neighbourhood. The
associated joint operator for three independent sites on
an eight-cycle is entangled and fixed by every partial
transpose. A sharp product inequality on its kernel face
rules out arbitrary local axes. This disproves the mixed-colour
extension of the joint preparation rule. The obstruction
concerns a summand of the independent-noise construction.

*Written proof* with exact operator and spectrum checks.
[Proof and checks](Applications/QuantumChannels/algorithms/grouped-neighbours.md)

### <a id="result-182"></a>182. A single eigenvalue tests each restriction after splitting

Fix a partition after splitting positive selections into
negative pieces. The operators on all unions of pieces have
Pauli product preparations exactly when one eigenvalue of
the colour transpose per union is nonnegative. A local
parity test suffices for this criterion. Combining partitions
gives a preparation for arbitrary binary constraints checked
independently by centres sharing leaves. On the eight-cycle
two standard two-term columns from the same replica repair
the entangled joint term, with optimal total weight for
Pauli preparations among such additions.

*Written proofs* with exact spectrum and preparation checks.
[Proof and checks](Applications/QuantumChannels/algorithms/piece-log.md)

### <a id="result-183"></a>183. When two centres cancel at an old site

Erasing variables and multiplying by the square of a
denominator ratio preserves enough weight to prepare the
original operator with a preparable remainder. This lets
two new centres cancel at any number of old sites. Starting
from a graph with preparations for all replicas on all
restrictions, add two centres and arbitrarily many marked
sites each joined to both centres and one old vertex.
Every resulting replica with at least one unmarked centre
has a Pauli product preparation, for arbitrary old marks.
One of the new three-neighbour sites can also be unmarked.
With two such exceptions on a cycle with a duplicated vertex,
two negative groups need exactly six units of repair by
standard two-term additions omitting the long cycle words.

*Written proofs* with integer quotient and product column checks.
[Proof and checks](Applications/QuantumChannels/algorithms/paired-centres.md)

### <a id="result-184"></a>184. Which first layers can be prepared separately?

In the alternating expansion of the colour transpose, a first
right set with disjoint neighbourhoods has a Pauli preparation.
Yet on a connected graph every fixed partition into groups
that pass all partial transposes at all positive thermal thresholds
must keep all nonempty sets together. Even if the partition depends
on the noise, generically one group contains every singleton and
every nonempty subset of a left neighbourhood. A five-site path
allows an extra group on an open set of thresholds. On stars a
sharp factor of two controls fractional sharing.

*Written proofs* with integer and rational checks.
[Proof and checks](Applications/QuantumChannels/algorithms/first-layer.md)

### <a id="result-185"></a>185. How much of the first layer can we remove?

Retaining first right sets avoiding a chosen vertex gives a
nonnegative sum of smaller squarefree operators. Subtracting
half this sum from the original always passes every partial
transpose. For $k$ deleted vertices the sharp universal fraction
is $2^{-k}$. Fixed weights preserving the whole simplex cone
on every graph are characterized by
nonnegative upper Möbius coefficients on nonempty sets and a
nonnegative empty weight. A related test keeping even supports
halves the sharp cost of copying the diagonal when both sides
have private contacts. Full separability of the two remainders
in general is open.

*Written proofs* with exact spectral and product checks.
[Proof and checks](Applications/QuantumChannels/algorithms/layer-projection.md)

### <a id="result-186"></a>186. Three exact thresholds on a tree

Half of a single first-set contribution indexed by a right
vertex can be subtracted from the squarefree operator of any
bipartite graph while keeping all partial transposes positive.
On a tree with a central vertex, a leaf and $k$ two-edge arms,
subtract the contribution indexed by the centre. The maximum
fraction is $1/2$ for partial transposes, $1/(k+1)$ for full
separability and $2^{-k}$ for mixtures of Pauli eigenstates.
A phase moment matrix gives the obstruction. At the middle
threshold roots of unity are necessary and sufficient in the
reduced block. The subtraction produces correlated
states outside the independent-noise question.

*Written proofs* with exact spectral and reconstruction checks.
[Proof and checks](Applications/QuantumChannels/algorithms/singleton-budget.md)

### <a id="result-187"></a>187. Three thresholds for isolating a thermal centre

At a positive singular colour pass, raise the coherence of one
site to one, turn off its neighbours and leave the rest unchanged.
How much of that state can be removed? With $H$ the deletion of
the centre and $F$ the deletion of its closed neighbourhood,
measure the amount in units of $Z_H/Z_F$. On any connected
bipartite graph with an edge the limit for separability across
each cut is $(1+t_{\rm centre})/2$. On a tree the exact limits for
full separability and Pauli products are $1/(1+\sum u_i)$ and
$1/\prod(1+u_i)$, where $u_i$ is each neighbour's coherence
relative to its isolated branch threshold. A unique extremal
phase law attains the middle bound. Joining the branches can
hide an obstruction to full separability of the correlated remainder.

*Written proofs* with exact small graph tests and numerical phase checks.
[Proof and checks](Applications/QuantumChannels/algorithms/thermal-reserve.md)

### <a id="result-188"></a>188. When do Pauli axes suffice for a separable graph state?

Subtract a specified second dephased state from a thermal threshold
on a complete bipartite graph. Deciding whether the remainder has
a Pauli product preparation is coNP-complete even with three sites
opposite the centre and a fully separable preparation using a
fixed correction on three qubits. Two tilted sites per product
cannot give that advantage. With at most two opposite vertices
the Pauli test takes linear arithmetic time. At any size the
maximum removable weight admits a polynomial-time additive
approximation.

*Written proof* with exact rational reduction and reconstruction checks.
[Proof and checks](Applications/QuantumChannels/algorithms/pauli-partition.md)

### <a id="result-189"></a>189. Every bipartite graph through thirteen sites

Every bipartite graph of order at most thirteen has a squarefree
Pauli certificate, including all induced subgraphs. On graphs
assembled from these blocks the colour transpose decides full
separability under independent dephasing at arbitrary rates.
With six terminals and up to seven distinct opposite neighbourhoods
of size at least two the independent-noise equivalence also holds
with arbitrary repetitions.

*Computer-assisted proof* with 706,201 integer certificates and independent orbit counts.
[Proof and checks](Applications/QuantumChannels/algorithms/thirteen-sites.md)

### <a id="result-190"></a>190. Keeping both ends of every edge in a matching separate

Take a positive colour transpose under independent dephasing.
Group any set of sites into one party, leaving a matching and
isolates outside it. The transposed state admits a mixture of
products over that party and each remaining qubit. An extension
from a single slice of the spectrum gives the preparation. Its
two-sign formula for an edge fails on a three-site path even
allowing an arbitrary joint law of the signs.

*Written proof* with exact table checks and a nonzero minor for the path.
[Proof and checks](Applications/QuantumChannels/algorithms/matching-controls.md)

### <a id="result-191"></a>191. When does the extension from an arbitrary slice work?

The operator extending arbitrary nonnegative spectral data is
positive under every partial transpose of its parties. For a
bipartite control graph it admits product mixtures at all strict
passes exactly when the graph consists of disjoint edges and
isolates. Three controls on a path at coherence $1/5$ already
give entanglement. Physical data obey an additional bound that
excludes this example.

*Computer-assisted proof* with a witness verified by two positive definite integer matrices.
[Proof and certificate](Applications/QuantumChannels/algorithms/path-transfer.md)

### <a id="result-192"></a>192. Compressing a joint party and separating three arbitrary sites

For a bipartite graph under independent phase noise, a positive
colour transpose is separable over any three chosen qubits and
the rest jointly. A disjoint matching and isolates can also stay
separate. For any fixed induced graph on $m$ chosen sites, a
single signed graph with $2^m-1$ auxiliary sites suffices to test
the assertion in arbitrary surroundings. The signed graph can
have triangles even when the original graph is bipartite.

*Computer-assisted proof* with 29 exact tables on at most seven sites and an explicit tilted product.
[Proof and certificates](Applications/QuantumChannels/algorithms/three-controls.md)

### <a id="result-193"></a>193. Compressing the joint party to one qubit per control

Select $m$ qubits of any graph-diagonal state and group the rest.
Separability over these parties is equivalent to independent
Bell-diagonal tests on $m$ pairs, even for correlated inputs.
For independent phase noise, one polynomial of degree at most $m$
describes each admissible ray in a test for all surroundings.
This test is exact for the signed extension to arbitrary graphs
and sufficient for the physical bipartite problem.

*Written proof* with 512 attachment matrices and 32,768 rational spectral comparisons.
[Reduction and checks](Applications/QuantumChannels/algorithms/bell-compression.md)

### <a id="result-194"></a>194. Four individual qubits and one joint party

On a bipartite graph of any size under independent dephasing,
a positive colour transpose is separable over any four selected
qubits individually and the rest jointly. A disjoint matching
and isolates may also remain separate. The mixture can depend
on the selected sites.

*Computer-assisted proof* on 2,120 graphs with 92 stored certificates
and 12,696 Bell tables checked by integer correction.
[Theorem and verifier](Applications/QuantumChannels/algorithms/four-controls.md)

### <a id="result-195"></a>195. Which auxiliary neighbourhoods can convex mixing remove?

At fixed control graph and noise, every admissible Bell table is
a mixture in which no term needs two disjoint neighbourhoods
with no edge between them together with their union. A sign test
removes further triples. Some signed tables on $m$ controls require
all $m^2/4+m$ active neighbourhoods. This limits the reduction method
and leaves the full separability question open.

*Written proof* with rational checks of all eight triple sign patterns,
1,536 mixed increments and 88 Fourier coefficients.
[Reduction and exposed examples](Applications/QuantumChannels/algorithms/bell-extremes.md)

### <a id="result-196"></a>196. One neighbourhood forces the entire Bell table

At a positive threshold, set aside one qubit leaving a connected
control graph. The compressed Bell table is extreme even among
mixtures allowing arbitrary control noise, signed environments,
Bell label translations and limits on the same control graph.
Thus convex mixing of other admissible tests cannot solve this case.

*Written proof* with 1,728 rational checks.
[Theorem and checks](Applications/QuantumChannels/algorithms/bell-rigidity.md)

### <a id="result-197"></a>197. How many copies can detect a failure of full separability?

One product preparation and a family of geometric interpolation
inequalities characterize separability under every splitting of
a vertex. If the original is separable, any split has a
preparation with entanglement confined to a parity projection
on the neighbours. For $m$ left sites, replace each right neighbourhood
by $k$ equal copies preserving its total hyperbolic angle. If the
original state passes the colour test and the replacement is
fully separable, the original is within $m/(3e^2 k^2)$ of full
separability in trace distance, uniformly in degree and noise.

*Written proof* with numerical checks of the matrix blocks, phase
construction, interpolation and simultaneous replacements.
[Theorem and checks](Applications/QuantumChannels/algorithms/twin-interpolation.md)

### <a id="result-198"></a>198. Which local Bloch magnitudes can stay fixed?

At a positive threshold the kernel forces three weighted local
moments. On a forest the corresponding magnitudes can be fixed
on any independent set. On $K_{2,n}$ with equal left coherences
a transportation test decides whether the right magnitudes can
all be fixed. This works at all rates exactly through $n=4$.
For common right coherence a single inequality decides every size.

*Written proof* with numerical checks of nine states, 888 conditional
operators and 3,423 feasible assignments.
[Theorem and checks](Applications/QuantumChannels/algorithms/axis-coupling.md)

### <a id="result-199"></a>199. Relative accuracy for full separability at fixed binary rank

At binary colour rank at most $r$, one graph on $2k(2^r-1)$
sites suffices to approximate the worst retained fraction of
effective coherence guaranteeing full separability on a colour
pass. The relative factor is $\sqrt{1-1/k^2}$ uniformly over
all sizes and noise levels. With $m$ left sites the earlier
trace distance estimate improves to $m/(4e^2 k^2)$.

*Written proof* with 5,000 numerical interpolation checks,
85 phase ensembles and 17 two-sided projections.
[Theorem and checks](Applications/QuantumChannels/algorithms/copy-accuracy.md)

### <a id="result-200"></a>200. Full separability at binary rank three and beyond

When the matrix between the colours has binary rank at most
three, the colour transpose decides full separability under
independent phase noise. The same holds after changing any one
edge. More generally, the binary dot product graph on two sides
of seven sites allows two arbitrary extra vertices followed by
simultaneous substitutions at every site.

*Computer-assisted proof* with 5,533 integer certificates for the
larger family. The rank-three case alone uses existing certificates.
[Theorem and verifier](Applications/QuantumChannels/algorithms/dot-extension.md)

### <a id="result-201"></a>201. Simultaneous substitution with overlapping neighbourhoods

In a bipartite core with induced squarefree Pauli certificates,
sites of degree eight through ten also allow simultaneous substitution
if each other site sharing a neighbour misses at most four of their
neighbours. This includes every site of the eleven-by-eleven crown.
For the binary dot product graph on two sets of fifteen sites the
overlap is exactly sufficient. Thus the full-separability conjecture
at binary rank four reduces to a finite squarefree certificate search.

*Written proof* with 93 exact rational weights and 32,768 local sign checks.
[Proof and checks](Applications/QuantumChannels/algorithms/double-contacts.md)

### <a id="result-202"></a>202. Full separability through binary rank four

For bipartite graphs whose matrix between the colours has rank
at most four over $\mathbb F_2$, positivity after transposing one
colour decides full separability at arbitrary independent noise
levels. In particular any rectangle of edges may be toggled
in a rank-three graph. Neither the number of qubits nor the
number of changed edges is bounded.

*Computer-assisted proof* with 22,653 induced graphs and
5,090,388,777 exact orbit totals on the thirty-site core and its
restrictions. [Theorem and verifier](Applications/QuantumChannels/algorithms/dot-four.md)

### <a id="result-203"></a>203. After averaging, all interpolation remainders pass every partial transpose

For an independently dephased bipartite graph state with any
product preparation, averaging over the stabilizers makes every
copy interpolation remainder positive under every partial transpose.
One preparation works for all sites and split ratios in this
relaxation. Without averaging, three sites suffice for failure.
At the midpoint the averaged remainder is separable across
each cut of binary rank at most one. Two linear tests extend
this to some rank-two cuts at all ratios.

*Written proof* with 458,752 graph-label checks, 1,792 scalar
tests and 14,336 checks of both rank formulas.
[Proof and checks](Applications/QuantumChannels/algorithms/twirled-interpolation.md)

### <a id="result-204"></a>204. A bad preparation of a good state

Two averaged Pauli preparations of the same six-qubit state
give opposite answers to the midpoint test for copying a vertex.
One works for every split. For the other, every remainder is
separable across each cut, yet the midpoint remainder fails full
separability. The same holds at a connected singular threshold
on eight qubits.

*Written proof* with integer matrix identities and exact threshold checks.
[Proof and checks](Applications/QuantumChannels/algorithms/parity-remainder.md)

### <a id="result-205"></a>205. Copying a vertex of unbounded degree

Suppose every induced subgraph has a squarefree Pauli certificate.
One vertex may be replaced by arbitrarily many copies, or a marked
expression, if every other vertex sharing a neighbour misses at most
four of its neighbours. No degree bound is needed. Without any
overlap condition the same construction works if the maximum
passing coherence at that vertex is at least 0.088. At all rates
a single preparation excludes midpoint witnesses whose Pauli words
use X or Y on at most five neighbours each.

*Written proof* with rational polynomial checks and 1,030 graph examples.
[Theorem and checks](Applications/QuantumChannels/algorithms/contact-moments.md)

### <a id="result-206"></a>206. Incidence graphs with repeated exceptional neighbourhoods

Subdivide every edge of a loopless multigraph. Add two sites with
arbitrary neighbourhoods among the original vertices and as many
sites as desired with their symmetric difference. Alternatively
add four sites, three of whose neighbourhoods sum to zero modulo
two. Every induced subgraph has a squarefree Pauli certificate.
The colour partial transpose decides full separability under
independent dephasing.

*Written proof* with checks on 4,760 binary matrices and 120,849
triples of projected masks.
[Classification and proof](Applications/QuantumChannels/algorithms/incidence-masks.md)

### <a id="result-207"></a>207. Copying both ends of an edge

In either family of Result 206 one original terminal may also be
replaced by arbitrarily many copies, even if joined to the repeated
sites. The colour test still decides full separability for independent
noise. Separately, replacing every vertex of a tree by an independent
set and every edge by a complete join preserves squarefree Pauli
certificates on all induced subgraphs.

*Written proof* with 65,536 scalar coefficients and 11,520 Pauli
matrix entries checked.
[Proof and checks](Applications/QuantumChannels/algorithms/copy-branches.md)

### <a id="result-208"></a>208. Five neighbour types suffice for copying

In a bipartite graph with induced squarefree certificates one may
simultaneously substitute marked expressions at vertices whose
neighbours fall into at most five classes of identical neighbourhoods.
Each class may be arbitrarily large. For the stronger squarefree
problem, keeping two copies of any such vertex suffices.

*Written proof* with seven rational identities, 64,000 reciprocal
products and 32,768 Pauli phase checks.
[Proof and checks](Applications/QuantumChannels/algorithms/neighbour-types.md)

### <a id="result-209"></a>209. The squarefree simplex through binary rank three

If the matrix between the colours has binary rank at most three,
every induced subgraph has a squarefree Pauli certificate. The whole
simplex of correlated phase errors specified by these certificates
is fully separable. Two copies of each nonzero binary triple per
colour give a single 28-site test.

*Computer-assisted proof* with exact verification on 11,511 graph
representatives and 226,294,168 orbits of stabilizer words.
[Theorem and verifier](Applications/QuantumChannels/algorithms/double-triples.md)

### <a id="result-210"></a>210. Copying with six neighbour types or local rank four

Given induced squarefree certificates, we can simultaneously copy
vertices seeing at most six types of neighbours or whose neighbours'
columns have binary rank at most four. For the squarefree simplex,
two copies of each such vertex suffice. This reduces the rank-four
correlated-noise question to all induced subgraphs of one 60-site
graph. That verification remains open.

*Written proof* with 138 rational weights checked on 6,463 labelled
partition identities and 17,920 additional scalar coefficients.
[Proof and checker](Applications/QuantumChannels/algorithms/type-payments.md)

### <a id="result-211"></a>211. Correlated errors after copying both ends of an edge

In either incidence family of [Result 206](#result-206), replace
any original terminal by arbitrarily many copies. Every induced
subgraph still has a squarefree Pauli certificate, even if the
terminal meets the repeated exceptional sites. This gives full
separability on the whole squarefree simplex of correlated phase
errors at unbounded binary rank.

*Written proof* with 677,312 coefficient checks.
[Proof and checker](Applications/QuantumChannels/algorithms/terminal-reserve.md)

### <a id="result-212"></a>212. Can a distant graph change a separability threshold?

The unrestricted conjecture is equivalent to uniform left continuity
of a probe’s full-separability threshold as all other coherences
vary together, given a fixed margin in the colour test. A failure
would allow exponentially small changes to shift this threshold
by almost one. At a single common coherence it would also give
arbitrarily long graphs on which every proper induced subgraph
is fully separable and the whole graph is entangled.

*Written proof* with 5,280 rational path checks. The construction
is conditional on a counterexample.
[Proof and checks](Applications/QuantumChannels/algorithms/remote-threshold.md)

### <a id="result-213"></a>213. What five stabilizer generators can see

For any state in a bipartite graph’s squarefree simplex, a single Pauli
mixture matches all products of any five stabilizers. A test
using all products of $r$ stabilizers reduces to graphs on at
most $\max(2,\binom r2)$ vertices for Pauli preparations.
Any detecting graph-diagonal witness needs at least seven
nonidentity terms and nineteen locally incompatible pairs.
One colour suffices to reproduce lists of any size when it
retains a local conflict for every incompatible pair after
suitable edge deletions.

*Written proof* with 66,536 binary checks.
[Proof and checks](Applications/QuantumChannels/algorithms/wedge.md)

### <a id="result-214"></a>214. Full separability under repetition with several shared qubits

Repeat a fixed background whose state is interior to the fully
separable cone, retaining a fixed set of shared qubits. The
closure of the exponential dephasing rates giving full separability
is described by one inequality per nonempty subset of shared
qubits. Each cost uses one copy, arbitrary product axes and a
probability law on complementary pairs of binary words.

*Written proof* with 21,844 phase checks, 672 star laws and
66,066 paths. Membership at limiting rates remains open in general.
[Proof and checks](Applications/QuantumChannels/algorithms/hubcost.md)

### <a id="result-215"></a>215. Three sign changes allow thermal mixtures and four can fail

At a strict positive colour pass, the normalized difference
obtained by subtracting a sign reversal at the sharp multiplier
is a mixture of passing independent inputs for up to three
independent sites. For each larger number of changes there are
uniform stars where this fails even allowing all signed
coherences to vary. The differences still have Pauli preparations.

*Written proof* with 1,186 signed boundary checks and exact examples.
[Proof and checks](Applications/QuantumChannels/algorithms/star-gap.md)

### <a id="result-216"></a>216. Exponentially many local settings on a noisy tree

At a single common coherence there are entangled trees of maximum
degree three on $n+O(1)$ qubits whose exact outcome distributions
in any $2^{\lfloor(n+1)/6\rfloor-1}$ local product bases agree
with one fully separable state. For Pauli bases the bound improves
to $2^{\lceil n/2\rceil-1}$. The comparison state may depend on
the list of bases. The trees fail the colour test. Certification
here makes no promise about the state being measured. See the
stronger [Pauli](#result-218) and [arbitrary-axis](#result-219)
bounds on the same trees.

*Written proof* with 10,200 path weights, 7,478 forced labels and
69,904 Pauli matrix entries checked.
[Proof and checks](Applications/QuantumChannels/algorithms/probe-witness.md)

### <a id="result-217"></a>217. Cancellation among the contacts of shared qubits

In the repeated-background problem, when the selected contact masks
sum to zero over the binary field, the cost at every repetition
is a power of a single separable-order comparison. With induced
squarefree certificates the colour bound suffices whenever every
selected mask is in the span of the others. A separate bound uses
only the induced independent-noise implication when at most one
contact per background component survives the sum.

*Written proof* with 625 local rotations and 43,904 scalar checks.
[Proof and checks](Applications/QuantumChannels/algorithms/hubxor.md)

### <a id="result-218"></a>218. Dominating sets count Pauli settings on forests

On a forest the fewest local Pauli bases covering every graph
stabilizer equals the number of dominating sets. This is also
the exact entanglement certification cost for graph-diagonal
states sufficiently close to a positive singular threshold
on a tree. On the fixed-temperature family of [Result 216](#result-216)
the cost is $\Theta(\rho^n)$, where $\rho=1.839286\ldots$ solves
$\rho^3=\rho^2+\rho+1$.

*Written proof* with exact checks on 3,271 forests, 760 graphs
with cycles and 129 path lengths.
[Proof and checks](Applications/QuantumChannels/algorithms/dominating-settings.md)

### <a id="result-219"></a>219. Arbitrary local bases on a noisy path

On the degree-three trees of [Result 216](#result-216),
any list of fewer than $c\,3^{n/2}$ local product bases gives
exactly the same joint outcome probabilities as a single fully
separable state, for an absolute $c>0$. This allows arbitrary
axes. For local measurements whose effects span at most three
real dimensions the corresponding lower bound is $\Omega((3/2)^{n/2})$.

*Written proof* with 86,870 nonstabilizer words and 61,760 mixed
intervals checked.
[Proof and checks](Applications/QuantumChannels/algorithms/axis-blocks.md)

### <a id="result-220"></a>220. A connected zero-sum test for shared qubits

With an interior background and separable induced squarefree
operators, a test on connected sets of contact labels suffices
for a selected flip to satisfy the colour bound on its cost.
One can delete the support of a dependent mask and repeat.
Upon success at positive coherences, equality holds exactly
when each background component meets the selected hubs in at
most one edge.

*Written proof* with 5,084 direct successes and 116 additional
successes after deletions checked exactly.
[Proof and checks](Applications/QuantumChannels/algorithms/hubsyndrome.md)

### <a id="result-221"></a>221. Testing exclusive contacts by components

Under the hypotheses of [Result 220](#result-220), for each
selected hub delete the contacts of the other selected hubs.
If its remaining contacts lie in different components, for
every hub, the colour bound holds for the joint flip.
This strictly extends the connected zero-sum test and is
necessary for the new scalar estimate to work at all rates.
Failure of the estimate can occur on an even cycle.

*Written proof* with exact checks of 85,184 mask triples on
labelled subgraphs of $K_{2,3}$, including 3,996 new successes.
[Proof and checks](Applications/QuantumChannels/algorithms/hubcontacts.md)

### <a id="result-222"></a>222. Leading constants for repeated backgrounds

Take nonadjacent hubs sharing repeated copies of a fixed interior
background at positive coherences. Join two hubs if they meet a
common component. Assume the singleton colour thresholds are
attained and connected joint flips have strictly smaller exponential
costs than the product bound. In units of the singleton thresholds,
the colour and full-separability regions converge to Shearer’s
region of this graph with exponentially small relative error.
For a connected background touched by every hub the limiting
normalized coherences sum to at most one.

*Written proof* with 8,337 polynomial comparisons and 66,544
inclusion probabilities checked on all four-hub graphs.
[Proof and checks](Applications/QuantumChannels/algorithms/hub-limit.md)

### <a id="result-223"></a>223. Exactness after finitely many repetitions

Share two opposite-colour ends among repeated branches.
A strict one-copy bound on the cost of the joint flip in both
one-end preparations, with finite signed correction cost, makes
the colour test exact after finitely many repetitions. One fixed
extra branch needs only the two separate one-end interior tests
on a connected strictly passing background touching both ends.
Three-edge paths suffice whenever the product of their explicit
costs is sufficiently small.

*Written proof* with five rational certificates of nonzero
signed corrections and sufficient repetition counts, plus 218
checks of the path construction.
[Proof and checks](Applications/QuantumChannels/algorithms/branch-slack.md)

### <a id="result-224"></a>224. A coherent common neighbour

Fix a connected strictly passing background at positive coherences.
Two same-colour ends touch it and have interior one-end thresholds.
Adding one sufficiently coherent private common neighbour makes the
colour test exact for every choice of end coherences. Repeated
common neighbours suffice when the product of their noise ratios
is small enough.

*Written proof* with checks of 4,096 rational parameter pairs and
the two parity embeddings.
[Proof and checks](Applications/QuantumChannels/algorithms/strong-neighbour.md)

### <a id="result-225"></a>225. A nearly noiseless site of arbitrary degree

**Remove one nonisolated site and its neighbours.** Fix a connected strictly
passing remainder at positive coherences. Assume each neighbour
touches it and has an interior one-site threshold there. At
sufficiently high coherence of the removed site, colour PPT
decides full separability for all neighbour coherences, with
local equivalence at positive singular passes. The site may be
replaced by sufficiently many copies at fixed positive coherence.

*Written proof* with exact checks of 8,190 Pauli selections and
the even Fourier restrictions through degree twelve.
[Proof and checks](Applications/QuantumChannels/algorithms/coherent-site.md)

### <a id="result-226"></a>226. Full equatorial correlations at zero fidelity

**Every sufficiently small vector of full $X/Y$ correlations**
on at least three qubits has a fully separable realization of zero
fidelity with any prescribed nonproduct pure state of full
computational support. A classification covers sparse supports
and arbitrary operator coefficients on the remaining qubits.
For a connected graph state three or more measured sites always
suffice. Two fail precisely when they form a bridge.

*Written proof* with exact checks on 65,808 supports and
19,363 connected graph and measured-set pairs.
[Proof and checks](Applications/QuantumChannels/algorithms/equatorial-faces.md)

### <a id="result-227"></a>227. A certified ball of correlations

For $n\ge3$ and a forbidden vector with a nonsingular two-site
amplitude face with at least three nonzero entries, $2^{n+1}$
explicit product projectors orthogonal to that vector suffice.
Their mixtures contain a computable ball about zero in the
$2^n$ full equatorial correlations.

*Written proof* with rational verification of 128 normalized
products, every correlation and all signed radius points.
[Proof and checks](Applications/QuantumChannels/algorithms/equatorial-construction.md)

### <a id="result-228"></a>228. The sharp equatorial radius for graph states

For any connected graph state on at least three sites, every
full $X/Y$ correlation vector of $\ell_1$ norm at most $1/8$
is attained by a fully separable density matrix orthogonal to it.
The three-site path attains this bound.

*Written proof* with exact checks on 23,936 words across
770 connected labelled graphs through five sites.
[Proof and checks](Applications/QuantumChannels/algorithms/equatorial-graph.md)

### <a id="result-229"></a>229. Zero fidelity and spanning-tree parity

Let $G$ be connected on $n\ge2$ sites with binary Laplacian
nullity $r$. Among fully separable states matching all full
equatorial correlations of its ideal graph state, the possible
fidelities are exactly $[0,2^{r-n}]$ for an even number of
spanning trees and the singleton $\{2^{1-n}\}$ for an odd number.
A single product suffices for zero in the even case.

*Written proof* with independent spanning-tree enumeration on
770 connected labelled graphs.
[Proof and checks](Applications/QuantumChannels/algorithms/equatorial-graph.md#the-ideal-signal-and-spanning-trees)
