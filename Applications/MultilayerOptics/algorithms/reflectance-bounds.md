# Supremum reflectance over permitted stacks

A manufacturer starts with one specified backing. Each edge of a finite directed multigraph
adds a sheet on the exposed side of the stack and updates the manufacturing state. The empty
stack is allowed at the start state. Every vertex receives the supremum reflectance over all
finite walks from that start to the vertex. An unreachable state has an empty set of stacks.

## Optical model

Fix a wavelength and the scalar incoherent adding model. Each sheet has the same reflectance
$r$ and transmittance $t$ from either side, with $r,t\geq0$ and $r+t\leq1$. Interface effects
must already be represented by these coefficients or by the choice of edges. Phase interference
and angular redistribution require additional state beyond this scalar model. For a backing of
reflectance $R$, the sheet's direct reflection and the successive internal reflections give

$$
F(R)=r+\frac{t^2 R}{1-rR}.
$$

For an opaque sheet $t=0$ use $F(R)=r$ at every backing, including a perfect mirror on a
perfect backing. The input coefficients and backing are rational. The calculation keeps exact
rationals and quadratic surds. See the historical derivation by [Stokes][stokes] and the
symmetric-layer equation (9) in [Hecht][hecht].

## From optical stacks to a max-network

Writing $z=R/(1-R)$, with perfect reflectance represented by infinite odds, gives the sheet map

$$
z\longmapsto
\frac{[r(1-r)+t^2]z+r}{[(1-r)^2-t^2]z+1-r}.
$$

The entries are nonnegative by passivity, the determinant is $t^2$, and $1-r>0$ whenever
$r<1$. This is a nondecreasing Möbius map on the extended nonnegative half-line. Since the
sheet maps are continuous and nondecreasing, the supremum at a reachable state is the maximum
of its initial backing, if present, and the images of its predecessors' suprema. Induction on
walk length bounds all stacks by any feasible majorant. Conversely the suprema of the stacks
form such a majorant, giving the least solution.

The preprocessing keeps the start condition exact, even for perfectly black or reflective
materials. A breadth-first search records an actual stack for each reachable pair of a vertex
and one of the three classes $R=0$, $0<R<1$, $R=1$. The output class depends only on the input
class and the sheet. With $t>0$ the map is strictly increasing and sends every interior input
to the interior. With $t=0$ the map is constant. At the endpoints evaluate it directly.

A vertex admitting a finite stack of reflectance one has known maximum one. A reachable vertex
admitting only zero has known maximum zero. Remove these vertices and all unreachable vertices.
Seed each remaining vertex with a witnessed interior value, including the initial backing at
the start when applicable. Each transition from a removed reachable vertex contributes its
attained output to the target's floor by taking the larger of the existing and new values.
Thus all floors are attainable on walks from the actual backing. Any walk entering the
remaining graph from a removed vertex is dominated by that entry floor and the subsequent
walk from it. The residual graph has finite positive odds floors. A perfect-mirror transition
always ends in a removed vertex.

The [forward solver][forward] supplies a floor or a simple cycle threshold followed by a path
to each target. Prepending the physical walk to the floor or cycle base gives a certificate
consisting of three lists of edge indices. Take the prefix once, the cycle $k$ times, and the
tail once. An empty cycle describes a single finite stack. With a selected positive cycle
threshold, iterating from the positive entry value converges to that threshold. A cycle containing
an opaque sheet is constant. For a cycle of transmitting sheets, reflectance created at any step
remains positive throughout subsequent steps. Thus a cycle mapping zero to zero has $r=0$
on all its sheets and can only attenuate the backing. A cycle with a positive threshold
has a positive constant term in odds, giving a unique positive finite fixed point or
divergence to infinite odds. In the latter case the
physical limit is one. Continuity carries the cycle limit through the tail.

## Example and reproduction

Let $A$ have $(r,t)=(1/4,1/2)$ and $B$ have $(r,t)=(1/2,1/2)$. Either sheet can be first on
a black backing, and two consecutive B sheets are forbidden. The supremum with last sheet A
is $1-\sqrt5/4$. With last sheet B the supremum is $(16-4\sqrt5)/11$. Starting with B and
then repeating the block A, B approaches the latter value. All finite stacks have rational
reflectance, so no finite stack attains this irrational bound.

The example and its checker run from the repository root with Python 3.10 or later.

```sh
python3 Applications/MultilayerOptics/algorithms/stack_reflectance.py
python3 Applications/MultilayerOptics/algorithms/stack_reflectance_check.py
```

The first command also accepts a JSON filename. This model allows repeated additions of one
nonabsorbing sheet to a black backing.

```json
{"states":["stack"],"start":"stack","backing":0,"layers":[["stack","stack","1/2","1/2"]]}
```

Each layer row gives the source, target, reflectance and transmittance. Use string state names
and integer literals or rational strings for coefficients. Sheet indices start at zero and
distinguish parallel transitions.
For each reachable value the output stores `exact` as three rational strings $[p,q,d]$ for
$p+q\sqrt d$ and `decimal` rounded to twelve places. An unreachable state has value `null`.

Save the example JSON above as `model.json` and check the actual output with these commands.

```sh
optics=Applications/MultilayerOptics/algorithms
python3 "$optics/stack_reflectance.py" model.json > certificate.json
python3 "$optics/stack_reflectance_check.py" model.json certificate.json
```

The verifier prints `valid` and exits successfully for a valid certificate. Malformed input,
an incorrect bound or a mismatched walk produces `invalid` and exit status 1.

The [independent checker][checker] verifies the original physical equations in reflectance
coordinates. Substitution of the reported vector proves every graph inequality and the start
bound, giving an upper bound. For the lower bound it checks prefix, cycle and tail as typed
walks and solves the physical cycle's fixed-point quadratic. From a given entry value,
monotonicity and continuity select the nearest fixed point in the direction of iteration.
Together the two checks prove that every claimed supremum is sharp. The examples include a
finite perfect mirror, a stack that approaches perfect reflectance, an absorbing exit sheet,
an unreachable component, and 200 generated graphs.

## Formalization

[MultilayerOptics.lean](../MultilayerOptics.lean) proves that the odds matrix of a passive
sheet with reflectance below one has determinant equal to the square of its transmittance
and satisfies the nonnegative Möbius conditions. Changing coordinates commutes with adding
a sheet and with every walk of such additions from a finite-odds backing. A separate theorem
proves the perfect-mirror identity. Run `lake build` in the dossier to check the proofs.

The core [worst-case execution theorem][execution] proves soundness and completeness of generic
network certificates. [Result 2][result] describes the rational Möbius solver. The reduction
of endpoint states, the construction of rooted physical stack certificates and their independent
verification are justified above and implemented in Python.

[stokes]: https://doi.org/10.1098/rspl.1860.0119
[hecht]: https://nvlpubs.nist.gov/nistpubs/jres/80A/jresv80An4p567_A1b.pdf#page=4
[forward]: ../../Networks/algorithms/lasso_selection.py
[execution]: ../../../Maths/Networks/WorstCaseExecution.lean
[result]: ../../../RESULTS.md#result-2
[checker]: stack_reflectance_check.py
