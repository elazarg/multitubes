# Quantum channels and measurements

The quantum client labels graph edges with positive maps and propagates observable inequalities
along walks in the Löwner order. [Kraus](QuantumTransport/Kraus.lean) treats heterogeneous matrix
spaces. [Discard](QuantumTransport/Discard.lean) proves that trace discard has neither a lower
nor an upper order adjoint in nontrivial finite dimension. Exact sections identify compatible
operators and one-sided sections certify upper or lower bounds. Noncommuting observables can
lack binary joins or meets. Passing to scalar evaluation functions gives pointwise lattice
operations, at the cost of representation by a single observable.

[Instruments](QuantumTransport/Instruments.lean) treats a finite measurement as a family of
completely positive branches whose effects sum to the unit. Sequential composition records the
outcomes in chronological order. Summing the joint effects over the second outcome recovers the
first outcome effect. [InstrumentChannel](QuantumTransport/InstrumentChannel.lean) proves the
finite-outcome C*-algebra version of Theorem 7.6. An instrument is equivalent to one unital
completely positive map on outcome-indexed observables. Testing a tuple supported on one
outcome recovers its branch. The Heisenberg pullback along a forward process walk applies
its observable maps in reverse order. The measurable counterpart of instrument composition is Proposition 7.7
of [Loregian and Lorenzin](https://arxiv.org/abs/2611.32363).

[Detection](QuantumTransport/Detection.lean) studies a repeated measurement with hit branch
`S` and continuation branch `C`. Starting from zero, iterate `H ↦ S(1) + C(H)` to get the
effect `Hₙ` for detection by round `n`. Its increment is the first-hit effect after exactly
`n` continuations. For a normalized instrument, `Hₙ + Cⁿ(1) = 1`. Any positive `B` with
`S(1) + C(B) ≤ B` bounds all horizons. Increasing sequential suprema of effects and their
preservation by `C` suffice for the eventual effect to exist and be the least such bound.
Its complement is the greatest effect `D` satisfying `D ≤ C(D)`, and continuation fixes it.

[QubitDetector](QuantumTransport/QubitDetector.lean) uses the Kraus operators
`diag(3/5, 0)` and `diag(4/5, 1)`. For an initial density matrix `ρ`, the probability of a hit
in the first `n` trials is `(1 − (16/25)ⁿ) ρ₀₀`. It tends to the initial bright population
`ρ₀₀`. The second basis state stays dark, and the bright projection is the least upper
certificate in the full matrix order.

## Faithful states and channel inequalities

Give each vertex a state and let each edge channel carry its source state to its target
state. If the states are faithful, an observable inequality in a lax section becomes equality
on every edge with a return walk. Indeed, the positive slack has zero expectation there:
expectations telescope around a closed walk. If the only observables fixed by every return
at a base are scalars, a lax section has one scalar value throughout its strongly connected
component, assuming unital channels. An exact section propagates the scalar to every vertex
that can reach the base. [Faithful sections](QuantumTransport/FaithfulSections.lean)

Positive-definite, trace-one density matrices supply compatible states by ordinary Kraus
pushforward. For a qubit, forgetting the outcome of either an X or a Z measurement fixes
a nonscalar observable. Bounding both pullbacks forces the observable to be scalar.
[Density matrices](QuantumTransport/DensityState.lean) · [Qubit dephasing](QuantumTransport/QubitDephasing.lean)

Run `lake build` from this directory to check the client.

## Which measurement reports affect detection?

Suppose the apparatus still executes a measurement when its report is suppressed. For each
time, find the minimum cost of suppressing other reports that makes the chosen report change
the probability of a logged hit by the deadline. Two passes through the Kraus operators
compute all the costs and retain witnesses. Even commuting projective measurements give an
NP-hard problem when the change must reach a prescribed positive magnitude.
[Derivation and executable checks](algorithms/README.md) · [Lean formalization](algorithms/README.md#formalization) · [Result 16](../../RESULTS.md#result-16)

## Which states stay entangled under local dephasing?

For a forest of pair factors across a cut, a calculation from the leaves
decides separability. It also bounds what display probabilities alone
allow when phases are unknown. See [Result 34](../../RESULTS.md#result-34)
and the [derivation and dense checks](algorithms/forest-dephasing.md).

For controlled-Z interactions the test extends to even rings and
bipartite cacti. A separate algorithm tests partial-transpose positivity
on arbitrary crossing graphs. See [Result 35](../../RESULTS.md#result-35)
and the [ring proof](algorithms/ring-dephasing.md).

Two squares can also share an edge. The [domino proof](algorithms/domino-dephasing.md)
establishes [Result 38](../../RESULTS.md#result-38). Joining these blocks to
complex pair interactions uses [Result 40](../../RESULTS.md#result-40).

[Result 41](../../RESULTS.md#result-41) covers any number of even rings
sharing a common edge. The [proof](algorithms/fused-rings.md) gives both
a product decomposition and a linear decision procedure.
[Result 43](../../RESULTS.md#result-43) gives an exact
[partial-transpose profile](algorithms/ppt-boundary.md) for an arbitrary
set of terminals and constructs distinguishing experiments.

Two families have linear-time product-state samplers on the fully
separable side of their thresholds. See [parallel paths](../../RESULTS.md#result-44)
and [complete bipartite graphs](../../RESULTS.md#result-45).
The [signed logarithm](../../RESULTS.md#result-46) explains why
[small terminal experiments](../../RESULTS.md#result-47) can suffice.
For dense crossing graphs, [Result 48](../../RESULTS.md#result-48)
uses a supplied rank decomposition.

[Result 49](../../RESULTS.md#result-49) gives one noise-independent
[integer certificate](algorithms/squarefree.md) per induced graph,
covering all bipartite graphs through twelve vertices per block.
[Result 50](../../RESULTS.md#result-50) determines the worst-case
[precision cost](algorithms/parity-precision.md) of learning a
rational terminal profile under adversarial errors.

At a positive threshold, [Result 51](../../RESULTS.md#result-51)
extends the separability test to a [neighborhood](algorithms/local-separability.md)
in the full state space. [Result 52](../../RESULTS.md#result-52)
computes how the threshold responds to [coherent gate errors](algorithms/phase-response.md).

## Compressing the rest of a graph

To study selected qubits individually with the rest as one party,
start with [Bell compression](../../RESULTS.md#result-193).
The [four-qubit application](../../RESULTS.md#result-194) and
the [obstruction for arbitrary weights](../../RESULTS.md#result-191)
explain where independent noise enters. For the full-separability
question see the [thirteen-site theorem](../../RESULTS.md#result-189).

## Related open problems

[Quantum information questions from Left to Solve](algorithms/quantum-open-problems.md)
compares the graph-state results with three targets. It gives a finite test for
the stabilizer purity conjecture, a classical entropy model for graph-diagonal
states, and the scope of the existing certificates for white-noise robustness.
