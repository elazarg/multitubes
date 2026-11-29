# Results map

What the theory of transports on chains establishes, which algorithms rest on it, where each result
applies across the application packages, and where it stops. Novelty claims and their closest
known results are tracked in [PRIOR_ART.md](../PRIOR_ART.md) ("Candidate new results").

Status: **Lean** — kernel-checked; **proof + check** — written proof and an independent exact or
exhaustive checker in the repository; **check** — checker only; **lead** — an external claim whose
proof is not verified here (reproduced computationally where the row says so).

## The complexity line

Least (or unique) fixed points of networks in which every vertex takes the maximum (or, for a
second player, the minimum) of maps of single predecessors.

| Class | Status | Where |
| --- | --- | --- |
| One player, unary edges, monotone continuous subhomogeneous maps (concave with `f(0) ≥ 0` included) | Strongly polynomial number of oracle operations (residual oracle + parametric search) | [strongly polynomial networks](RiccatiFiltering/algorithms/strongly-polynomial-networks.md) |
| — affine edges | Rational, strongly polynomial (monotone TVPI, known) | same, case `c = 0` |
| — nonnegative Möbius, clamped Möbius, minima of Möbius maps, piecewise Möbius with rational knots | Strongly polynomial on numbers `p + q√r`, `O(nL)` bits, no nested radicals | same; [families](RiccatiFiltering/algorithms/piecewise-linear-networks.md) |
| — concave piecewise linear (spill, leak, several clamps) | Rational, strongly polynomial with explicit bit bounds | [families](RiccatiFiltering/algorithms/piecewise-linear-networks.md) |
| — monomials `c·y^p` | Doubly exponential values (`2^{2^L}`): not polynomial in the bit model | same |
| — logarithms, saturating exponentials | Transcendental fixed points: oracle model only | same |
| — concave rational maps of degree 2 | Algebraic degree exactly `2^k` on a cycle of `k` edges, for every `k`, already with two fixed maps; irreducible for generic coefficients (Proposition Q′): writing `x*` exactly takes `2^k + 1` coefficients | same; Lean ([`QuadraticFixedPointDegree`](../Maths/Recursion/QuadraticFixedPointDegree.lean)) |
| Two players, minimizing vertices with one source inside their component | Strongly polynomial (single-input minima are concave piecewise-linear edges) | same |
| Two players, a minimizing vertex with two sources | Finiteness polynomial-time equivalent to mean-payoff games on positive data; if the 2026 strongly polynomial games claim holds (lead), finiteness is polynomial, and the fixed point is strongly polynomial when every slope is below `1` or a contractive gauge exists (deterministic discounted games); with gain products of at least `1` or Möbius edges: exact recovery from approximate fixed points and a certificate by substitution (Lean for recovery from a tight strategy, the support of the least solution, the certificate and the residual bound; proof + check for the rest), and polynomial in the bit model if the preprint's fixed-point theorem holds (lead); strongly polynomial, zero and infinite values included and with no cycle condition, given any polynomial algorithm for integer mean-payoff games, which the games claim would supply, and conversely strongly polynomial finiteness would give one (a written proof, checked computationally with three steps argued too briefly; conditional) | [min-max networks](RiccatiFiltering/algorithms/min-max-networks.md) §4; [two-player recovery](RiccatiFiltering/algorithms/minmax-recovery.md); [strong polynomiality](RiccatiFiltering/algorithms/minmax-strong-polynomiality.md); Lean with the positional value in place of the game value ([`MeanPayoffEncoding`](../Maths/Multitubes/MeanPayoffEncoding.lean), [`MeanPayoffGate`](../Maths/Multitubes/MeanPayoffGate.lean)); recovery in [`MinMaxRecovery`](../Maths/Multitubes/MinMaxRecovery.lean) |
| Constraints with several inputs (sums, AND) | No residual oracle exists. Affine right-hand sides are linear programs, strongly polynomial if the 2026 strongly polynomial LP claim holds (lead); nonlinear: open | strongly polynomial networks, obstruction P11 |
| Maps that are not subhomogeneous (negative shifts on expanding loops) | The oracle fails | same, counterexample N1 |
| Strategy (policy) iteration on these networks | Exponential worst case: the CCGMQ two-case rule on a gated family for every d ≥ 2 (the two-case lower bound, Lean, with its corollaries); Howard's lexicographic rule on the same family (the lexicographic lower bound, written proof + check; Zhong–Ye claim it on theirs, lead, reproduced); the library's Möbius solver from its all-floor start, `6·2^d + 4` improvements on discounted affine and on strictly concave Riccati networks with `209d` vertices and zero floors, and the nested two-player solver, `6·2^d + 5` outer evaluations under (K) (the strategy-iteration lower bound, written proof + check, no reliance on Zhong–Ye); the one-player problems are strongly polynomial, and the two-player ones are claimed so by other means (2026 LP and games preprint, lead) | [Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md) |
| First-order germs of two-player equilibria | Equivalent to deterministic discounted games (Proposition H and the gauge rescaling); mean-payoff hard, and strongly polynomial given the equilibrium if the 2026 games claim holds (lead) | [min-max sensitivity](RiccatiFiltering/algorithms/minmax-sensitivity.md); discounted games as first-order systems: Lean ([`MinMaxStrategyGerm`](../Maths/Multitubes/MinMaxStrategyGerm.lean)); the Zwick–Paterson rounding from mean-payoff games: proof |

The separating fact: in a one-player network of unary monotone maps the map from floors to the
least fixed point preserves joins, and a binary minimum does not (Lean:
[`Multitubes/MobiusFixedLevels`](../Maths/Multitubes/MobiusFixedLevels.lean),
[`Multitubes/MinMaxBellman`](../Maths/Multitubes/MinMaxBellman.lean)).

## Theory layer

| Result | Content | Status |
| --- | --- | --- |
| Holonomy generation | Every fixed point on chain fibers is generated by lower data and its values on tight closed walks; joins of fixed points are fixed points | Lean ([`HolonomyGeneration`](../Maths/Multitubes/HolonomyGeneration.lean)) |
| Filtered closure | Weight-filtered path closure, graded Bellman equation, generator criterion, acceptance bounds | Lean ([`FilteredClosure`](../Maths/Multitubes/FilteredClosure.lean), [`CheapestWitness`](../Maths/Multitubes/CheapestWitness.lean), [`WeightedSeeds`](../Maths/Multitubes/WeightedSeeds.lean)) |
| Single crossing | Running composites cross at most once: concave maps, and monotone 1-Lipschitz maps (two-sided clamps with slope at most one) | Lean ([`ConcaveCrossing`](../Maths/Recursion/ConcaveCrossing.lean), [`ConcaveWindow`](../Maths/Recursion/ConcaveWindow.lean), [`NonexpansiveCrossing`](../Maths/Recursion/NonexpansiveCrossing.lean)) |
| Concave uniqueness | Finite fixed points of max-coupled and min-max concave networks are unique under cyclewise hypotheses; saddle point, dual generation | Lean ([`ConcaveBellman`](../Maths/Multitubes/ConcaveBellman.lean), [`MinMaxBellman`](../Maths/Multitubes/MinMaxBellman.lean), [`MinMaxDuality`](../Maths/Multitubes/MinMaxDuality.lean)) |
| Lasso formula | A finite fixed point is the greatest lasso value (a floor or a simple cycle's fixed point carried along a walk), under positivity at 0 or contraction on simple cycles | Lean ([`LassoFormula`](../Maths/Multitubes/LassoFormula.lean)) |
| Strategy iteration | Evaluation above the current iterate; monotone, bounded by the least fixed point, stops exactly there; terminates under uniqueness | Lean ([`StrategyIteration`](../Maths/Recursion/StrategyIteration.lean), [`MaxStrategyIteration`](../Maths/Multitubes/MaxStrategyIteration.lean)); structural bounds for Howard's two-case rule, and Howard on discounted problems as strategy iteration: Lean ([`HowardIteration`](../Maths/Multitubes/MaxAffine/HowardIteration.lean), [`HowardBounds`](../Maths/Multitubes/MaxAffine/HowardBounds.lean), [`DiscountedStrategyIteration`](../Maths/Multitubes/DiscountedStrategyIteration.lean)); exponential from the all-floor start, one-player and nested: proof + check ([Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md), the strategy-iteration lower bound) |
| Fixed-point lattice | Raised majorants are join-prime and generate; fixed points are order-isomorphic to downsets of generators | Lean ([`MobiusFixedLevels`](../Maths/Multitubes/MobiusFixedLevels.lean), [`MobiusFixedLattice`](../Maths/Multitubes/MobiusFixedLattice.lean)) |
| Selection | A finite fixed point without activating closed walks in its zero set is the greatest finite fixed point; the multiplier at a positive concave fixed point is at most `1 − h(0)/p`, with equality `1` only for the identity | Lean ([`ConcaveSelection`](../Maths/Multitubes/ConcaveSelection.lean), [`ConcaveMultiplier`](../Maths/Recursion/ConcaveMultiplier.lean), [`MobiusSelection`](../Maths/Multitubes/MobiusSelection.lean)); stability, exponential stability and global attraction: Lean ([`ConcaveDynamics`](../Maths/Multitubes/ConcaveDynamics.lean), [`Linearization`](../Maths/Multitubes/Linearization.lean), [`ConcaveLinearization`](../Maths/Multitubes/ConcaveLinearization.lean)); with top values, selection of the activated fixed point: Lean ([`MobiusTopValues`](../Maths/Multitubes/MobiusTopValues.lean), [`MobiusActivated`](../Maths/Multitubes/MobiusActivated.lean)), stability of top values: proof + check |
| One-sided germs | Lexicographic jets decide one-sided order; the germ of a finite maximum; chain rule to order `k`; graph-level germs | Lean ([`OneSidedGerm`](../Maths/Recursion/OneSidedGerm.lean), [`GermComposition`](../Maths/Recursion/GermComposition.lean), [`ParametricGerm`](../Maths/Multitubes/ParametricGerm.lean)) |
| Germs of equilibria | Order-by-order contracting systems on tight options (max-only and two-player) | Lean ([`MinMaxGerm`](../Maths/Multitubes/MinMaxGerm.lean), [`MinMaxGermHigher`](../Maths/Multitubes/MinMaxGermHigher.lean), [`MinMaxLeastFixedPoint`](../Maths/Multitubes/MinMaxLeastFixedPoint.lean), [`MinMaxStrategyGerm`](../Maths/Multitubes/MinMaxStrategyGerm.lean)); fields of the coefficients and the rounding from mean-payoff games: proof + check |
| Strongly polynomial algorithm | Residual oracle and parametric search; families; the structural line | Lean for the mathematics (threshold, decision theorem, positivity reduction, single-cycle values); proof + check for the operation and bit counts |

## Algorithms by result

| Result | Algorithms |
| --- | --- |
| Holonomy generation, lattice | [all fixed points of Möbius networks](RiccatiFiltering/algorithms/mobius-fixed-levels.md), [operating points at a level](AffineOperatingPoints/algorithms/counting-operating-points.md), [trust states](WebOfTrust/algorithms/trust-states.md), [least radius certificates](SwitchedHybridControl/algorithms/least-radius.md) |
| Concave uniqueness, strategy iteration | [max-coupled Möbius networks](RiccatiFiltering/algorithms/max-coupled-networks.md), [min-max networks](RiccatiFiltering/algorithms/min-max-networks.md), [design against switching](SwitchedHybridControl/algorithms/design-switching.md) |
| Strongly polynomial | [strongly polynomial networks](RiccatiFiltering/algorithms/strongly-polynomial-networks.md), [families](RiccatiFiltering/algorithms/piecewise-linear-networks.md), [exact intervals](ProgramSemantics/algorithms/exact-intervals.md), [least radius](SwitchedHybridControl/algorithms/least-radius.md) |
| Selection | [stable equilibrium](RiccatiFiltering/algorithms/stable-equilibrium.md), [concave selection](RiccatiFiltering/algorithms/concave-selection.md), [trust states](WebOfTrust/algorithms/trust-states.md) |
| Germs | [parametric germs](SwitchedHybridControl/algorithms/parametric-germs.md), [equilibrium sensitivity](RiccatiFiltering/algorithms/equilibrium-sensitivity.md), [min-max sensitivity](RiccatiFiltering/algorithms/minmax-sensitivity.md), [radius germs](SwitchedHybridControl/algorithms/radius-germs.md), [trust states](WebOfTrust/algorithms/trust-states.md) |
| Filtered closure | [cheapest distinguishing words](CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md), [quantum report sensitivity](QuantumChannels/algorithms/README.md), cheapest exciting switching sequence ([switched control](SwitchedHybridControl/algorithms/README.md)) |
| Single crossing | [concave windows](RiccatiFiltering/algorithms/concave-windows.md), [storage windows](ObstacleProblems/algorithms/storage-windows.md), [scalar filter deadlines](RiccatiFiltering/algorithms/README.md) |
| Calendars and envelopes | [max-affine calendars](DiscreteEventSystems/algorithms/max-affine-calendars.md), [outage budgets](RiccatiFiltering/algorithms/outage-budgets.md) |
| Lower bounds | [Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md), [mean-payoff encoding](RiccatiFiltering/algorithms/min-max-networks.md) |

## Transfer across the application packages

R1 generation and lattice · R2 lasso formula and germs · R3 selection · R4 strongly polynomial ·
R5 two players · R6 strategy-iteration lower bound · R7 filtered closure · R8 parametric germs ·
R9 single-crossing windows · R10 calendars. **A** applied (an algorithm in the package uses it),
**T** transfers (applies, not yet implemented), **C** transfers with a caveat, **—** does not apply.

| Package | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 |
|---|---|---|---|---|---|---|---|---|---|---|
| AffineOperatingPoints | A | C | — | C | — | — | — | C | — | — |
| CellularSheaves | — | — | — | — | — | — | — | C | — | — |
| CoalgebraicRefinement | — | — | — | — | — | — | A | — | — | — |
| ConicFinance | — | — | — | — | — | — | — | — | — | — |
| DataMigration | — | — | — | — | — | — | C | — | — | — |
| DiscreteEventSystems | A | C | — | C | C | A | — | T | C | A |
| FormalConceptAnalysis | — | — | — | — | — | — | C | — | — | — |
| GamesModelChecking | C | C | — | — | T | C | C | — | — | — |
| MathematicalMorphology | — | — | — | C | — | — | C | — | — | — |
| MonotoneCoDesign | C | C | — | C | C | — | C | C | — | — |
| ObstacleProblems | — | C | — | C | C | — | — | C | A | C |
| PersistenceModules | — | — | — | — | — | — | T | — | — | — |
| ProgramSemantics | C | C | — | A | C | T | T | C | — | — |
| QuantitativeRelations | — | — | — | C | — | — | C | T | — | — |
| QuantumChannels | — | — | — | — | — | — | A | — | — | — |
| ResourceTheories | — | — | — | — | — | — | C | — | — | — |
| RiccatiFiltering | A | A | A | A | A | A | — | A | A | A |
| StochasticProcesses | — | — | — | — | — | C | T | — | — | — |
| SwitchedHybridControl | A | A | — | A | A | C | A | A | C | C |
| WebOfTrust | A | A | A | C | C | — | T | T | — | C |

Why a cell is **—**, in almost every case: fibers that are not chains (sets, vector spaces, the
Löwner order, relations); inputs that combine by sums (expectations, Minkowski sums, co-design
resource sums, reservoir inflows), which no residual oracle handles; maps that are not
subhomogeneous (negative shifts on expanding loops, withdrawal floors `max(0, x − d)`); or the
absence of a second player.

## Corrections found while transferring

- With top values (bounded coordinates) the stable state is the least fixed point joined with every
  activation generator, possibly at the top; it is the greatest finite fixed point only when no
  activation reaches the top ([trust states](WebOfTrust/algorithms/trust-states.md)).
- A closed walk of gain exactly one in the zero set is stable, with decay like `1/t`, not
  degenerate; exponential stability for gains below one needs maps Hölder at 0, and global
  attraction needs a positive start on every activation component
  ([concave selection](RiccatiFiltering/algorithms/concave-selection.md)).
- Germs of two-player equilibria need tight cycles to contract; the uniqueness hypothesis alone
  admits a degenerate cycle where the equilibrium is `|θ|`
  ([min-max sensitivity](RiccatiFiltering/algorithms/minmax-sensitivity.md)).
- Interval guards as edge clamps are sound but not exact; liveness rounds restore the least fixed
  point ([exact intervals](ProgramSemantics/algorithms/exact-intervals.md)).
- Single crossing for storage logs needs slope at most one, not concavity; additive cap profiles
  always work, ratio profiles need an extra condition
  ([storage windows](ObstacleProblems/algorithms/storage-windows.md)).
