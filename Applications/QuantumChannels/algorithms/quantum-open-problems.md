# Quantum information questions from Left to Solve

This research note compares the [physics collection](https://lefttosolve.com/physics)
and the [mathematics catalogue](https://lefttosolve.com/#problems) with the
graph-state results, as of 13 December 2026. The three questions below remain
open in their stated generality in this survey. The strongest deduction here
concerns entropy. A single classical model works for all subsystems of a
graph-diagonal state, even with correlated errors.

## 1. Can a three-qubit state of purity at most 2/15 have magic?

The [stabilizer purity problem](https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold)
asks whether every such state is a mixture of pure stabilizer states.
This is the three-qubit case of a [conjecture of Liu et al.](https://arxiv.org/abs/2512.16777).
It is a natural target for the signed Pauli tables of
[Result 49](../../../RESULTS.md#result-49). Here we must allow all commuting
Pauli subgroups. Requiring commutation separately at each site would exclude
entangled stabilizer states.

**An equivalent finite inequality.** Index coordinates by the 63 nonidentity
strings in $\{I,X,Y,Z\}^{\otimes 3}$. For each maximal commuting set $W$
including the identity, take the eight joint eigenvalue assignments $s$.
Use the actual Pauli multiplication signs, so $PQ=-R$ imposes
$s_Ps_Q=-s_R$. The question becomes whether every real vector $y$ satisfying

$$
  1+\sum_{P\in W\setminus\{I\}}s_P y_P\ge 0
  \quad\text{for every }(W,s)
  \qquad\text{satisfies}\qquad
  \sum_{P\ne I}y_P^2\le 15 .
$$

To see this, write $\rho=(I+\sum_{P\ne I}x_PP)/8$. Orthogonality gives
$\operatorname{tr}(\rho^2)=(1+\|x\|^2)/8$. The target is therefore the
Euclidean ball $\|x\|\le1/\sqrt{15}$, or Hilbert–Schmidt radius
$1/\sqrt{120}$ about $I/8$. Every point of the ball is physical. Any
trace-one Hermitian matrix with a nonpositive eigenvalue has purity at
least $1/7$ by Cauchy–Schwarz on its other seven eigenvalues.

Each stabilizer vertex has coordinates $s_P$ on its seven nonidentity
strings and zero elsewhere. Their hull contains zero in its interior since
the states $(I\pm P)/8$ are mixtures of joint eigenstates. Thus all supporting
half-spaces can be written as $1+y\cdot x\ge0$. They contain every vertex
exactly under the displayed constraints, and contain the ball exactly when
$\|y\|\le\sqrt{15}$. This proves the equivalence.

There are $63\cdot30\cdot12$ ordered independent commuting triples of binary
Pauli labels. After the first and second choices their symplectic orthogonal
spaces have sizes 32 and 16, from which we remove the spans of sizes two
and four. Dividing by $7\cdot6\cdot4$ ordered bases per subgroup gives
135 subgroups and 1,080 inequalities. A useful first experiment is to
classify tight constraints up to Clifford symmetry. An exact feasible $y$
with squared norm above 15 would already disprove the conjecture.

## 2. Which quantum states obey Zhang–Yeung?

The [four-party question](https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy)
asks if von Neumann entropy always satisfies

$$
  2I(C:D)\le I(A:B)+I(A:CD)+3I(C:D\mid A)+I(C:D\mid B).
$$

**Restricted result.** Every graph-diagonal qubit state obeys every
balanced classical linear entropy inequality, including this one. The
graph may be any simple graph and its sites may be grouped into parties.
No separability or partial-transpose assumption is needed.

Let $M$ be the binary adjacency matrix and $|G\rangle$ the graph state.
Draw $E$ from any distribution on binary strings and mix the states
$Z^E|G\rangle$ with those probabilities to obtain $\rho$. Draw $X$ uniformly
and independently on the same binary space. Give site $i$ the classical pair

$$
 Y_i=(X_i,(MX)_i\oplus E_i).
$$

Then simultaneously for every subset $S$, in bits,

$$
 H(Y_S)=|S|+S_{\rm vN}(\rho_S).
$$

**Proof.** Write $m=|S|$, $B=M_{S,\bar S}$ and $r=\operatorname{rank}_2 B$.
Let $L$ have rows a basis of $\ker B^{\mathsf T}$. Conditional on $X_S$,
we can subtract $M_{S,S}X_S$ from the second coordinates. What remains is
$E_S$ plus an independent uniform element of $\operatorname{im} B$.
The coset is identified by $LE_S$, and each coset has $2^r$ elements.
Hence $H(Y_S)=m+r+H(LE_S)$.

On the quantum side a product of graph generators indexed by a binary
vector $a$ on $S$ survives the partial trace precisely when
$B^{\mathsf T}a=0$. The $m-r$ independent surviving generators have
joint eigenvalue signs given by the bits of $LE_S$. For each fixed $E$
the reduced state is the normalized projector onto that joint eigenspace,
as follows by expanding the graph-state projector in stabilizers and
tracing out $\bar S$. Each eigenspace has dimension $2^r$ and different
syndromes give orthogonal spaces. Thus $S_{\rm vN}(\rho_S)=r+H(LE_S)$.
This proves the identity.

In a balanced inequality the coefficients of all terms containing any
one party sum to zero. The correction $|S|$ therefore cancels even when
parties contain different numbers of qubits. The same random vector $Y$
works for every term, so the classical inequality applies.

The binary cut matrix also drives [Result 48](../../../RESULTS.md#result-48).
[Gross and Walter](https://arxiv.org/abs/1302.6990) proved the balanced
inequality principle for stabilizer states. The derivation above allows
arbitrary weights in one graph basis. Its novelty needs a literature check.
Recent [violations with separable states](https://arxiv.org/abs/2612.06097)
involve conditioning on an additional quantum memory. The four-party
question above has no such memory.

**Search implication.** Varying even correlated graph-basis weights
cannot find a violation. One can instead start at an equality case and
use the controlled-phase perturbations of [Result 52](../../../RESULTS.md#result-52).
The entropy variation must be computed separately from the PPT response.

## 3. How much white noise destroys rank-four PPT entanglement?

The [three-qubit question](https://lefttosolve.com/physics/p/rank-four-ppt-white-noise)
asks whether every rank-four state $\rho$ positive under partial transpose
(PPT) on all three cuts becomes fully separable in the mixture

$$
 \rho/\sqrt2+(1-1/\sqrt2)I/8 .
$$

[Qian and Zhang](https://arxiv.org/abs/2611.24473) give a GHZ-diagonal
example attaining this threshold. For independently dephased bipartite
graph states on three qubits, [Result 49](../../../RESULTS.md#result-49)
already gives full separability at zero added noise whenever the color
test passes. The correlated example shows why extending the certificate
to arbitrary inputs matters.

One target is a convex set of certified product mixtures containing the
white-noise contractions of all admissible states. A separating witness
for the full product-state hull would give a counterexample. Failure of
a search restricted to Pauli products would be inconclusive. The local
argument in [Result 51](../../../RESULTS.md#result-51) relies on a simple
transposed kernel at an independent-noise threshold, a hypothesis the
rank-four question does not supply.

## Further connections

* [Schmidt number three for a PPT state on two ququarts](https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts).
  Group four independently dephased graph qubits into two pairs. Removing
  gates within pairs preserves PPT and Schmidt number for this partition.
  The crossing graph is bipartite, so [Result 49](../../../RESULTS.md#result-49)
  forces Schmidt number one whenever PPT holds. This excludes that family.
* [Absolute PPT versus absolute separability for two qutrits](https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable).
  Both properties quantify over every global unitary. Our certificates
  exploit a specific graph basis and do not provide such a spectral test.
* [Stabilizer Rényi entropy at Schmidt rank seven](https://lefttosolve.com/physics/p/stabilizer-renyi-entropy-schmidt-rank-seven).
  Pauli enumeration is relevant, though optimizing fourth moments over
  local unitaries is a different problem from convex membership.
* [Hard-core uniqueness on the square lattice](https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold).
  Setting edge weights to zero in [the signed logarithm](signed-log.md)
  gives the independence polynomial at negative activities. Moving to
  positive activities and proving infinite-volume uniqueness are additional
  steps beyond the finite zero-free criterion.

Other catalogue families include mutually unbiased bases, SIC-POVMs,
absolutely maximally entangled states and monochromatic quantum graphs.
Of these, maximal entanglement has a direct cut-rank test for pure graph
states by the entropy formula above with $E=0$. The capacity questions
for [qubit depolarization](https://lefttosolve.com/p/aist-depolarizing-qubit-quantum-capacity-threshold)
and [additive Gaussian noise](https://lefttosolve.com/p/quadratic-two-way-capacity-additive-gaussian-noise)
require coding arguments beyond the separability tests here.

## Formalization

The finite reformulation and entropy identity are written arguments.
Neither has been checked in Lean. This note records research directions
and makes no priority claim or claim to solve the general problems.
