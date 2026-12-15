# When one partial transpose works beyond the graph-diagonal family

At the threshold on a connected dephased graph we know which
partial-transpose eigenvalue first reaches zero. There is a stronger
question. If an arbitrary error now changes the state, does the same
test still decide **full** separability?

We prove a local equivalence, give the nearest separable state in
Hilbert–Schmidt distance, and compute how the threshold moves under
coherent gate errors. A weak interaction between previously unconnected
sites can let the state retain **more** coherence while staying separable.

For a [family of correlated errors](uniform-reserve.md) the same
local conclusions hold even at an extreme point of the squarefree
simplex, with an explicit radius from the full coefficient alone.

The [extension theorem](weak-extension.md) starts at any of
these singular thresholds. Attach an arbitrary bipartite
exterior. The colour test stays exact near the old settings
when all new sites retain sufficiently little coherence.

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

* Blocks of order at most twelve, including bridges.
* Blocks that [become outerplanar on deleting one vertex](outerplanar.md),
  including those with [one vertex on every cycle](hub-reduction.md).
* Blocks of [cycle rank at most five](cycle-five.md), of arbitrary order.
* [Up to three terminals](squarefree-bundles.md) with internally disjoint
  paths between pairs and any number of additional common neighbours
  of all three, including every subgraph of $K_{3,n}$.
* [All subgraphs of $K_{4,n}$](squarefree-four.md), with arbitrary $n$.
* [All subgraphs of $K_{5,n}$](squarefree-flow.md), with arbitrary $n$,
  including their [odd subdivisions and parallel odd paths](independent-paths.md).
* [Subgraphs of $K_{5,n}$ with private common neighbours](independent-split.md)
  added to disjoint pairs with nested neighbourhoods on the $n$-site side.
* [A sixth terminal or a marked expression](physical-twins.md)
  joining two sites when one has at most one private contact.
* [Adding common neighbours to two of six terminals](opposite-twins.md)
  under the same contact condition, assuming the result before attachment.
* [Incidence graphs with up to three extra sites](three-extra.md) of arbitrary order.
* [Complete bipartite graphs minus any matching](crowns.md).
* [Parallel three-edge paths](physical-paths.md) on arbitrary cores
  at the stated internal coherences and core weights.
* [Dense graphs of small discrepancy](dense-parity.md) at positive
  singular inputs in the stated box.

**Theorem.** In an open neighborhood of $\rho_0$ in the trace-one
Hermitian matrices, full separability is equivalent to
$\sigma^\Gamma\succeq0$. The perturbation $\sigma-\rho_0$ can have
off-diagonal entries in the graph basis, and need not arise from a
known noise channel. For the neighborhood one can take a ball in
any norm. The [explicit bound](#an-explicit-radius) certifies
$10^{-260}$ in Hilbert–Schmidt norm on the uniform open three-by-three grid.
The bound is too conservative for a practical tolerance.

There is a unique supporting witness up to scale. For all sufficiently
close states the Hilbert–Schmidt distance to full separability is
$$
 \operatorname{dist}_2(\sigma,\mathrm{Sep})=
 \sqrt{\frac{d}{d-1}}\,\max(0,-\lambda_{\min}(\sigma^\Gamma)).
                                                               \tag{1}
$$
The distance is to normalized states.

**A cut in an arbitrary graph.** The
[fixed-cut proof](cut-preparation.md#arbitrary-perturbations-of-a-singular-threshold)
removes the block hypothesis for cut separability. The following
argument also yields a fully separable nearest state after removing internal
gates under the block hypothesis. Suppose the graph of crossing edges
is connected on all sites and satisfies the block hypothesis above.
This includes any such cut with at most five sites on one side.
At a positive-coherence singular PPT threshold for that cut, the same
neighborhood test and (1) apply to **separability across the cut**.
Indeed, remove the gates within each side by conjugating the entire
perturbed state. This is an isometry for Hilbert–Schmidt distance
and preserves the partial-transpose spectrum by unitary similarity.
For the crossing graph the nearest PPT state is fully separable
by the projection argument below. Restoring the gates makes it
separable across the cut, attaining the PPT lower bound on the
distance. Within a side the restored gates can create entanglement.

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
For five terminals with arbitrary repetitions use the
[span after splitting](squarefree-split.md#the-span-after-splitting)
to obtain the same diagonal neighborhood. Joining is treated below.

### Unbounded blocks

The squarefree proof now covers all these blocks. An independent
argument applies to any unit triangular separable expansion
in the stabilizers with strictly positive coefficients on **all**
nonempty supports at the threshold. Here are the strictness details
for several unbounded families.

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

## An explicit radius

For graphs with [certificates on all induced subgraphs](squarefree.md)
the qualitative proof admits the following quantitative version. Set
$$
 \gamma=\frac2d\min_i Z_{V-i}(t),\quad
 \alpha=\min_{T\ne\varnothing}2^{|T|-n}t_T Z_{V-T}(t),\quad
 r=\frac{4\alpha}{d^4 10^{n-1}},\quad
 \varepsilon=\frac{\gamma}{4\sqrt d}(r/(8n))^n.
$$
Both the equivalence and (1) hold within Hilbert–Schmidt distance
$\varepsilon$. The gap of $A$ is $\gamma$, since a single sign flip
gives the next eigenvalue and averaging with zero deletes that site.

**A reserve for any product.** Twirl any normalized product projector
$P$ supported on $H$. For the partial transpose of the resulting
diagonal state the empty simplex coordinate is zero by orthogonality
to $\psi$. Each other coordinate $w_T$ has modulus at most
$2^{n-|T|}$ by the Pauli expectation bound. Thus subtracting $\alpha$
times that twirl from $A$ leaves a nonnegative combination of transposed
simplex vertices. Keeping the identity summand of the twirl shows
$A-(\alpha/d)P$ is separable, without normalization.

**Reserve after splitting.** Without a full simplex certificate replace
$\alpha$ above by $\delta/(d-1)$, using the largest $0\le\delta\le1$
such that for every nonempty $B$ and both signs
$$
          \rho_0\pm\delta(K_B-h_B I)/d
$$
lies in the cone generated by products of one-qubit Pauli
eigenprojectors. This is a finite linear programme. The spanning
mixtures after splitting and joining lie in this cone and the
directions preserve the all-minus zero, so $\delta>0$. Expand
the partial transpose of the twirl in $(K_B-h_B I)/d$. The
coefficients are the nonidentity Pauli expectations, of modulus
at most one. Convexity gives the same reserve.

**A product parametrization.** Fix site $p$. Write $s(x)=\sqrt d\,\psi(x)
=(-1)^{|x|+e(x)}$. For the remaining sites take a product $z$ of
unit pairs $(u_i,v_i)$. Contract $\sqrt d\,\psi$ against $z$ to obtain
$a,b$ at $p$, using the linear functional on $z$ given by the real
signs. Then
$$
  g=z\otimes(b,-a)=\sum_k c_k\prod_{i\ne p} u_i^{2-k_i}v_i^{k_i}
$$
lies in $H$ and has squared norm at most $d$. For $D$ consisting
of $p$ and the positions with $k_i=1$, the coefficient $c_k$ is
supported at $x_i=k_i/2$ off $D$. There its entry is
$(-1)^{x_p}s(x\oplus\mathbf1_D)$ by multiplication. Multiplying
by $s(x)$ leaves the character of $p$ plus the odd-degree sites
of $G[D]$ modulo two, up to a constant sign on the face.

For any nonempty $Y$ choose a shortest path from $p$ to $Y$ as $D$.
This is induced and meets $Y$ only at the final site. The resulting
character agrees with that of $Y$ up to sign on each face, including
the case of a singleton path. Thus each graph vector $Z_Y\psi$ is
a signed sum of at most $d/2$ of the $c_k$ divided by $\sqrt d$.

**Coefficient extraction.** To recover $c_k c_j^\dagger$ from
$gg^\dagger$ use one-site evaluations at $(1,0),(0,1)$ and at
$(1,\rho e^{i\theta})/\sqrt{1+\rho^2}$ for $\rho=1,2$ and five
equally spaced phases. A Fourier average extracts terms of fixed
exponent difference. Multiplying by $(1+\rho^2)^2$ gives weights
$\rho^{k_i+j_i}$. The diagonal costs at most $4+2$ in absolute
coefficients by subtracting the two corners, difference two costs
four and difference one uses the matrix with rows $(1,1),(2,8)$
at costs four and 25. Inversion costs at most $(32+25)/6<10$.
Tensoring costs at most $10^{n-1}$. Normalizing each product costs
at most $d$, omitting zeros.

Consequently each matrix unit in the graph basis of $H$ costs at
most $d^2 10^{n-1}/4$. The sum of absolute entries of a Hermitian
perturbation $E$ on $H$ is at most $d\|E\|_2$. Taking Hermitian
parts gives real coefficients. For $\|E\|_2\le r$ the total negative
mass is at most $\alpha/d$, absorbed by convexity using the reserve
above. This proves the radius $r$ on the fixed trace-one support.

**Motion.** In the moving-hyperplane proof let $e=\|B-A\|_2\le
\varepsilon$. Then $m\le e$, and $\delta=\|\eta-\psi\|\le3e/\gamma$
after aligning phases since $\|A\eta\|\le2e$. Choose a computational
product $w$ of overlap at least $1/\sqrt d$ with $\eta$. The constant
term of the polynomial is at most $\delta$ in modulus, so the product
of its roots gives one of modulus at most
$u=(\sqrt d\,\delta)^{1/n}\le r/(8n)$. Each local projector moves by
at most $\sqrt2 u/(1-u)\le3u$ by the sine of the angle. Telescoping
bounds product motion by $3nu$. A rotation of operator distance
$\delta$ from identity aligning the hyperplanes costs at most
$2\delta$ more. The total is less than $r/2$. The rotated $C$ is
within $(1+2d)e+2\delta<r/2$ of $A$ since mixing back costs at most
$2dm$ and $\gamma\le1/(d-1)$. The same radius works in (1) since
projection onto states cannot increase the distance to $A$.

For the uniform open $3\times3$ grid, the first zero lies between
$147690871623/2^{40}$ and $147690871624/2^{40}$. All proper sums are
positive there, $\gamma>2\cdot10^{-4}$ and $\alpha>10^{-8}$.
The [exact check](separability_radius_check.py) bounds each monomial
separately at the endpoints and verifies all 511 graph directions.
The certified radius $10^{-260}$ is far below experimental scales.


## Formalization

These are written proofs by Codex without Lean verification. The
face dimension input is [Chen and Đoković](https://arxiv.org/abs/1501.00745).
The bound of ten in one block family uses the exhaustive integer
verification in [the squarefree proof](squarefree.md). The
[phase calculation](phase-response.md) gives a testable consequence.
