# When one partial transpose works beyond the graph-diagonal family

At the threshold on a connected dephased graph we know which
partial-transpose eigenvalue first reaches zero. There is a stronger
question. If an arbitrary error now changes the state, does the same
test still decide **full** separability?

We prove a local equivalence, give the nearest separable state in
Hilbert–Schmidt distance, and compute how the threshold moves under
coherent gate errors. A weak interaction between previously unconnected
sites can let the state retain **more** coherence while staying separable.

## Statement

Start with a connected bipartite controlled-Z graph on $n\ge2$ qubits,
with colors $L,R$. Write $d=2^n$ and $\Gamma$ for partial transposition
on $L$ in the computational basis. Let
$$
 \rho_0=d^{-1}\prod_i(I+t_iK_i),\qquad K_i=X_i\prod_{j\sim i}Z_j ,
$$
with independent Z dephasing and every $t_i>0$. Assume
$A=\rho_0^\Gamma$ is positive semidefinite and singular.
Allow any combination of the following blocks joined at single vertices.

* Blocks of order at most ten, including bridges.
* Arbitrarily many internally disjoint paths of common length parity
  between two vertices, including even rings and rings sharing an edge.
* Complete bipartite graphs of any order.

**Theorem.** In an open neighborhood of $\rho_0$ in the trace-one
Hermitian matrices, full separability is equivalent to
$\sigma^\Gamma\succeq0$. The perturbation $\sigma-\rho_0$ can have
off-diagonal entries in the graph basis, and need not arise from a
known noise channel. For the neighborhood one can take a ball in
any norm. We give no practical lower bound on its radius.

There is a unique supporting witness up to scale. For all sufficiently
close states the Hilbert–Schmidt distance to full separability is
$$
 \operatorname{dist}_2(\sigma,\mathrm{Sep})=
 \sqrt{\frac{d}{d-1}}\,\max(0,-\lambda_{\min}(\sigma^\Gamma)).
                                                               \tag{1}
$$
The distance is to normalized states.

This conclusion is local at a positive-coherence threshold. In
particular, it makes no general equivalence claim for graph-diagonal
states, or even for all controlled phase angles on a ring.

## Moving a hyperplane of product vectors

The geometric step works for any finite multipartite system. Denote
by $F_H$ the convex hull of normalized product projectors with vectors
in a hyperplane $H=\psi^\perp$ of the tensor product. Write $D_H$ for
the trace-one Hermitian affine space supported on $H$.

**Lemma.** Suppose a trace-one positive matrix $A$ has kernel exactly
$\mathbb C\psi$. The following are equivalent.

1. All positive semidefinite trace-one matrices sufficiently near $A$
   are fully separable.
2. $A$ is an interior point of $F_H$ in $D_H$.
3. $A$ is in the relative interior of $F_H$ and $\psi$ is entangled
   across every nontrivial bipartition.

For 1 implies 2, $A$ is positive definite on $H$. Every separable
state supported on $H$ decomposes using only products there, by
nonnegativity of the individual expectations on $\psi$.
For 2 equivalent to 3 use
[Chen and Đoković, Corollary 7](https://arxiv.org/pdf/1501.00745#page=6).
The affine dimension of $F_H$ equals $\dim D_H=(d-1)^2-1$ exactly
for such a normal $\psi$.

Here is the remaining implication, 2 implies 1. Take a finite set
of product projectors in $F_H$ whose convex hull contains a ball
of radius $r>0$ about $A$ in $D_H$. For instance, decompose the
vertices of a small cross-polytope about $A$.

For each of these finitely many product vectors $z=\bigotimes_i z_i$
choose a product $w=\bigotimes_i w_i$ with $\langle\psi,w\rangle\ne0$.
For $\eta$ tending to $\psi$, consider the complex polynomial
$$
             f_\eta(s)=\left\langle\eta,
                         \bigotimes_i(z_i+s w_i)\right\rangle .
$$
Its leading coefficient stays nonzero and $f_\psi(0)=0$. Continuity
of the root multiset gives a root tending to zero, even if the limiting
root is multiple. Thus for every nearby normal there are product
projectors on $\eta^\perp$ arbitrarily close to the chosen ones as
$\eta\to\psi$. No smooth choice of roots is required.

Identify the two hyperplanes by a unitary tending to identity. This
identification compares distances and need not preserve product
vectors. The moved polytope, transported back for this comparison,
contains the ball of radius $r/2$ about $A$ for all sufficiently
nearby normals. Indeed a displacement of each vertex by less than
$r/2$ changes the maximum of any unit linear functional by less than
$r/2$, and support inequalities characterize the convex hull.

For a positive trace-one $B$ near $A$, its least eigenvalue $m$ is
simple and its normalized eigenvector $\eta$ can be chosen close to
$\psi$. The matrix
$$
                 C=\frac{B-mI}{1-dm}
$$
is supported on $\eta^\perp$ and tends to $A$. Hence it lies in the
moved polytope and is separable. Mixing it with $I/d$ recovers $B$.
This proves the lemma.

## Getting an interior point from a diagonal calculation

The [strict deletion argument](ring-dephasing.md#the-signed-partition-sum)
gives $\ker A=\mathbb C\psi$ where $K_i\psi=-\psi$ for every $i$.
Indeed all proper induced signed sums are strictly positive and
every sign change away from all minus strictly raises the eigenvalue.
In particular $t_i<1$ by the singleton tests. The vector $\psi$
is genuinely entangled. Across each nontrivial cut choose a crossing
edge. Fixing all other bits to zero exhibits a two-by-two minor
proportional up to local signs to the Hadamard matrix.

It suffices to exhibit a neighborhood of $A$ in the **graph-diagonal**
trace-one space supported on $H$ consisting of separable states.
To see this, pick affinely spanning product projectors in $F_H$ using
the dimension theorem. Average them with positive weights and twirl
the average by the graph stabilizer group. This preserves $H$, acts
by local unitaries and projects onto the diagonal space, since
distinct graph basis vectors have distinct stabilizer characters.
Write $D$ for the twirled state. For small $\epsilon>0$,
$(A-\epsilon D)/(1-\epsilon)$ lies in the given diagonal neighborhood.
In a decomposition of $A$, the identity term of the twirl therefore
puts positive weight on every chosen projector. This places $A$ in
the interior of $F_H$ in $D_H$. Apply the lemma and use that partial
transpose preserves full separability in both directions.

For the [squarefree certificates](squarefree.md), all coefficients in
equation (2) there except the empty-set weight are strictly positive
by strict deletion. The $d-1$ transposed, normalized columns with
these weights belong to $F_H$ by positivity and are affinely independent
by triangularity. This proves the diagonal neighborhood assertion.

### Unbounded blocks

The same argument applies to any unit triangular separable expansion
in the stabilizers with strictly positive coefficients on **all**
nonempty supports at the threshold. Here are the strictness details
for the other blocks in the theorem.

* In the [second proof for $K_{m,n}$](complete-bipartite.md#a-second-proof-by-splitting-supports)
  every mixed coefficient is a positive monomial. Each negative
  correction on a single color costs at most half its positive baseline.
* For [rings sharing one edge](fused-rings.md#why-the-corrections-fit),
  retain that note's notation. Strict deletion gives $U_0,V_0<1$.
  With just one endpoint selected the correction costs at most $U_0$
  or $V_0$ against one. With neither selected and both in the remainder,
  the baseline is at least $\Delta U+\Delta V$, with $\Delta U=U_0-U$
  and likewise for $V$. The cost is at most $V\Delta U+U\Delta V$.
  If both increments vanish the cost is zero and the original baseline
  is strictly positive. With one endpoint still present use
  $U(V_0-V)<1-V$ or its reflection. In all other cases there is no
  correction.
* For [parallel paths without a direct edge](theta-dephasing.md#bounding-the-corrections)
  again $U_0,V_0<1$. If neither endpoint is selected and both remain,
  the baseline exceeds the bound $\Delta U\Delta V$ by at least
  $(1-V_0)\Delta U+(1-U_0)\Delta V$. Zero increments again leave
  the original positive baseline. With just one or neither remaining
  the bounds $U_0(V_0-V)$ and $U_0V_0$ are strict against $1-V$ and
  one, respectively. With only one selected use $V_0-V<1-V$ or
  $V_0<1$, interchanging the ends if necessary. With both selected,
  every eligible path in a nontrivial correction has a nonempty
  unselected gap, since wholly selected paths exclude corrections.
  Its cost is strictly below one by strict deletion on the extended
  run, or $t_i<1$ on a single lost vertex. Thus $|z_i|<1$ in the
  final even-subset formula. Both products there are positive.

In each case strict positivity of the original baseline for nonempty
supports follows from strict deletion and positive coherences.

### Joining at one site

The diagonal neighborhood property also survives a join at one site $v$.
At a positive threshold the [capacities](../../Networks/algorithms/separator-budget.md)
of the two pieces multiply to $t_v$. The join passes and cannot be
increased at $v$, since the all-minus sum has strictly negative slope.
Use the two capacities as local coherences. Both are positive, and
both pieces are at threshold by the vanishing of the minimum eigenvalue
at capacity. We may assume each piece contains an edge incident to $v$.

For clarity work before transposition with unnormalized coefficients.
Separate the coordinates on each piece according to absence or presence
of $v$ in the stabilizer mask. Multiply each coordinate by its partition
sign $h_S=(-1)^{|S|+e(S)}$ and negate the entire presence sector.
The equation for the all-minus witness to vanish now reads
$\sum x_0=\sum x_1$ in these two sectors. Under the local joining map
of [the squarefree proof](squarefree.md#what-holds-at-every-size),
coefficients combine as
$$
                 (x_0\otimes y_0,\ x_1\otimes y_1).
$$
Indeed in the presence sector the joined partition sign has one extra
minus from counting $v$ twice, precisely offset by the convention.

These products span the joined witness hyperplane. Within sector
zero one obtains any zero-sum vector tensored with an arbitrary
vector by taking $x_1=0$, and likewise with factors reversed.
Such tensors span the zero-total subspace on pairs of indices
by taking differences of basis vectors one index at a time.
The same holds in sector one. A product with total one in both
sectors supplies the last dimension.

Each piece has a finite spanning family of separable diagonal columns
entering its state with positive coefficients. Fuse all pairs of
columns. Their span is the whole hyperplane by bilinearity and the
preceding argument. They are separable and enter the joined state
with positive coefficients, up to overall normalization. Removing
any zero columns and normalizing gives the required relative interior.
Induction proves the claim for a tree of blocks.

## The nearest separable state

The simple eigenvalue gives the unique supporting witness
$(|\psi\rangle\langle\psi|)^\Gamma$ up to positive scale. Indeed the
local set is defined by one smooth inequality whose differential
on a perturbation $E$ is $\langle\psi|E^\Gamma|\psi\rangle$.
For $B=\sigma^\Gamma$ with least eigenvalue $m<0$ close to zero and
$\sigma$ near $\rho_0$, let $P$ be the least eigenprojector. Then
$$
        \Pi_{\mathrm{Sep}}(\sigma)
        =\left(B-mP+\frac{m}{d-1}(I-P)\right)^\Gamma .
$$
The other eigenvalues stay strictly positive after the adjustment.
In the eigenbasis of $B$ dropping off-diagonal entries only reduces
the squared distance to $B$. For eigenvalues of total one and
nonnegative entries the closest choice raises $m$ to zero and
distributes the loss equally among all others, by Cauchy–Schwarz.
The resulting state on the transposed side stays in the neighborhood
of the lemma. Partial transpose is a Hilbert–Schmidt isometry, and
every separable competitor transposes to a state. This proves optimality
and (1). The argument uses the Hilbert–Schmidt metric specifically.

## Formalization

These are written proofs by Codex without Lean verification. The
face dimension input is [Chen and Đoković](https://arxiv.org/abs/1501.00745).
The bound of ten in one block family uses the exhaustive integer
verification in [the squarefree proof](squarefree.md). The
[phase calculation](phase-response.md) gives a testable consequence.
