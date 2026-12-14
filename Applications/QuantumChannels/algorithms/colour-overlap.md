# How close is the colour test to full separability?

On **any** bipartite graph with independent phase flips, consider
a positive partial transpose (PPT) on one colour. Two arguments
control what it costs to obtain full separability. Neither needs
a bound on degree, size, number of cycles or binary rank.

* If the coherences on the right are at least $u$, multiplying
  the left coherences by $2u/(1+u)$ suffices. At $u=0.99$ the
  possible relative gap is at most $1/199$.
* Leave any one site $v$ free. If $\prod_{i\ne v}(1+t_i)\le\sqrt2$,
  no extra dephasing is needed. At a positive singular input with
  strict product bound and a connected graph on at least two sites,
  the test stays exact even for arbitrary small perturbations.

The [two-endpoint theorem](free-edge.md) now allows both ends
of any one edge to be free in the second estimate.

The first estimate concerns **relative** error as a whole colour
approaches perfect coherence. The admissible coherences on the
other side can then be extremely small. The second gives an exact
piece of the boundary even when the graph has many short cycles.
A [third argument](overlap-frame.md) closes the relative gap
altogether when each overlapping pair has a sufficiently small
product of noise ratios over its common neighbours. The bound depends
on the number of pairwise disjoint left stars. This can happen
even if every individual right coherence is small.
The unrestricted implication remains open.

## One graph of shared neighbours

Discard zero-coherence sites as classical bits controlling Z flips.
At a passing input a coherence of one forces all neighbours to zero
by the edge test. Discard isolates. Write $L,R$ for the two colours.
Put an edge in $H$ on $L$ whenever two sites share a right neighbour.
For every present right neighbourhood $D$ put
$$
 q_D=\prod_{j:N(j)=D}\frac{1-t_j}{1+t_j},\quad
 \lambda_i=t_i\prod_{D\ni i}q_D^{-1},\quad
 b_i=\max_{D\ni i,\ |D|\ge2} q_D
$$
with empty maximum zero. Write $k_D=|S\cap D|$ and let $c(S)$
count components of $H[S]$. Compare the polynomials
$$
\begin{aligned}
 P(z)&=\sum_S(-1)^{|S|}z_S\prod_D q_D^{2\lfloor k_D/2\rfloor},\\
 I(z)&=\sum_{S\text{ independent in }H}(-1)^{|S|}z_S,\\
 M(z)&=\sum_S(-1)^{c(S)}z_S\prod_D q_D^{(k_D-1)_+}.
\end{aligned}
$$
A pass means nonnegativity after setting any subset of variables to zero.
Summing over right selections in the [signed sum](signed-log.md)
gives $P(\lambda)\prod_{j\in R}(1-t_j)$. A PPT input passes $P$
by sign averaging. Conversely interpolate the left variables from
zero. The all-minus sum stays strictly positive up to the endpoint
by multiaffinity. At the first singularity this sum would have to
be a minimum by the single-sign increment, so the endpoint passes.

**Comparison.** A pass of $P$ at $\lambda$ implies a pass of $I$
at $(1-b^2)\lambda$, which implies a pass of $M$ at $(1-b)\lambda$.
All multipliers act site by site. Since $b_i\le (1-u)/(1+u)$, the
product construction below and local dephasing give the stated bound.
When the shared $q_D$ tend to zero for fixed $H$, the limiting
threshold in the rescaled variables along any ray is the threshold
of $I$. Indeed $I$ passing at $(1+b)z$ already suffices for $M$
at $z$. This is the negative-activity independence polynomial in
[Shearer's region](https://arxiv.org/abs/cond-mat/0309352).

## Turning a pass of M into a product preparation

For left coherences $x$ with activities $z_i=x_i\prod_{D\ni i}q_D^{-1}$
and each connected set $C$ of $H$, put
$$
 r_C=\prod_{D:\,D\cap C\ne\varnothing}q_D^{-1},\qquad
 w_C=x_C r_C .
$$
Choose compatible connected sets, meaning disjoint sets with no
edge between them. Prescribe inclusion probability $\prod_{C\in A}w_C$
for any compatible collection $A$ and zero otherwise. Components
of the union $S$ recover the collection. By inclusion-exclusion the
probability of exactly this collection is
$$
    \left(\prod_{C\in A}w_C\right) M_{L\setminus N_H[S]}(z)
$$
using the closed neighbourhood. Thus these are probabilities if
$M$ passes. The [implementation](colour_overlap.py) returns them
in left mask order and uses exact rational arithmetic.

With $F_J=\prod_{j\in J}(I+t_jK_j)$ the mean of
$F_R\prod_{C\in A}(I+K_C/r_C)$ is the desired scaled state by
inclusion probabilities. Each factor has a product preparation
when grouped with the right generators on $J=N_G(C)$. Put
$m=\prod_{j\in J}(1-t_j)$. Then
$$
 F_J(I+K_C/r_C)=F_J-mI+\sum_{B\subseteq J}\frac{t_B}{r_C}(I+K_{C\cup B}).
$$
The difference is positive in the right generators' common local
axes. Each other term is positive in its own product basis.
The right neighbourhoods of sampled components are disjoint. All
other left sites carry only identity or Z, so multiplying the
factors preserves the product preparation.

## Why the comparison holds

For any nonconstant monomial make labelled copies according to
its multiplicities and replace each variable by the sum of its
copy variables. Taking the full squarefree coefficient multiplies
each original coefficient by the same product of factorials.
Identical copies form cliques, with at most one per original in
a term. Write $p,h,a$ for these coefficients of $-\log P,-\log I,
-\log M$ respectively. Inherit $b_i$ from the original vertex.
For any chosen root copy $r$,
$$
     p\ge h\prod_{i\ne r}(1-b_i^2),\qquad
     0\le a\le h\prod_{i\ne r}(1+b_i).
$$

**Lower bound.** Start with just the copy cliques and add right
types one at a time. A private type can be omitted. Mark the $d$
copies in a new type with parameter $q$, put $t=(1-q)/(1+q)$
and denote the earlier polynomial with marked variables scaled
by $s$ by $P_0(s)$. The new polynomial is
$(P_0(q)-tP_0(-q))/(1-t)$. The coefficient is unchanged for $d<2$.
For $d\ge2$ the new coefficient is
$$
 q^d p_0(V)+q^d\sum_\pi 2^{|\pi|}
 \left(\sum_{k\ge1} k^{|\pi|-1}t^k\right)\prod_{B\in\pi}p_0(B)
$$
over partitions of the copies with an odd number of marks in
every block. Expand the logarithm in powers of $t$ and use that
$\log(P_0(-q)/P_0(q))$ keeps twice the odd part. All terms are
nonnegative. At $q=0$ the new type simply adds a clique. Only
partitions with $d$ blocks survive and the multiplier is $(d-1)!$.
At positive $q$ their multiplier is at least
$(d-1)!(1-q^2)^{d/2}$ by pairing symmetric powers in
$A_d=(1-t)^d\sum_{k\ge1} k^{d-1}t^k$. The recursion
$A_{d+1}=t((1-t)A'_d+d A_d)$ from $A_2=t$ proves symmetry
about $d/2$, nonnegativity and the value at one. Root the block
of $r$ there and the others at their marks. Induct inside blocks.
The multiplier supplies the remaining $d-1$ factors since
$d/2\le d-1$ and each such mark has $b_i\ge q$.

**Upper bound.** For any graph $F$ the full coefficient $h(F)$
counts spanning trees for which every omitted edge has a smaller
edge on its tree path in a fixed total order. Expand edge exclusions
as $1-1$. The logarithm keeps connected graphs, with sign
$(-1)^{|V|-1+|E'|}$ for chosen edges $E'$. Toggle the largest edge
whose ends are joined by larger selected edges. This preserves
connectivity and cancels all but the indicated trees.

Since $M$ is the independence polynomial on connected sets with
incompatibility edges, $a$ sums over partitions into connected blocks
with no repeated original within a block. Each summand is $h(H/\pi)$
times the product of the block factors $\prod_D q_D^{(k_D-1)_+}$.
Inside each block use a fixed minimum spanning tree and mark its
edges. Lift a counted quotient tree using the smallest representative
of each edge, ordered by those representatives. This gives a counted
tree of $H$. An omitted internal edge has a smaller edge on its
internal path. For an external edge either its smaller parallel
representative is on the path or a smaller edge comes from the
quotient path. The marked components recover the partition, giving
an injection. Orient away from $r$. Each marked edge can use one
shared type to witness adjacency. At most $k_D-1$ edges in a block
can use a present type meeting it, by acyclicity. Thus each block
weight is bounded above by the product of $b_i$ over children of
its marked edges. Summing over all markings proves the upper bound.

For a passing input the logarithm converges at every smaller common
scale. Indeed the polynomial stays positive by interpolation, and
a nonnegative series of finite radius would be singular at the
positive endpoint. Otherwise expand at that endpoint using monotone
convergence of all derivatives and the binomial theorem to extend
the radius. Including the root factor weakens both estimates, giving
the claimed comparisons of convergent logs. Exponentiate and take
limits on each restriction.

## A free site and the first paths

A [vector version](weak-extension.md) of the following
cancellation works near a threshold on a connected induced
subgraph of arbitrary size. It uses general product states.
Here one free vertex gives an explicit estimate with Pauli
products.

Use the [triangular columns](threshold-hardness.md#a-vertex-with-adjustable-coherence)
that multiply across components, use one string for a negative
connected support and split along one even cut for a positive
connected support. Write $K_T=\sum_{S\subseteq T} f(T,S) P_S$.
Then $f(T,T)=1$, $f(T,\varnothing)=h_T$, $|f(T,S)|\le1$ and the
coefficient vanishes if a retained site sees an odd number of
discarded sites. These statements follow by substituting the
two sides of the split and inducting on support.

Take a connected graph with positive coherences and
$\prod_{i\ne v}(1+t_i)<\sqrt2$. Write $U=V-v$, $A=Z_U$ and
$B=Z_U$ with signs on neighbours of $v$ reversed. All signed sums
on $U$ are positive by the bound on the absolute nonconstant terms.
The maximum passing $t_v$ is $A/B$, by the first zero criterion.
Prepare this state, then use further local noise. At this value
the empty coefficient vanishes. For $S$ containing $v$ the
coefficient divided by $t_S$ is at least $2-\prod_{i\in U}(1+t_i)$.

For a nonempty $S$ missing $v$ put
$$
 F_0=\sum_{J\subseteq U-S}f(S\cup J,S)t_J,\quad
 F_1=\sum_{J\subseteq U-S}f(S\cup J\cup\{v\},S)t_J.
$$
The normalized coefficient is $F_0+(A/B)F_1$. Let $P$ run over
inclusion-minimal sets of intermediate vertices connecting $v$ to
$S$. Then
$$
 B F_0 + A F_1 \ge
 \left(2-\prod_{i\in U}(1+t_i)^2\right)\sum_P 2^{|P|}t_P .
$$

* Every monomial must cover some $P$. Otherwise set unused
  variables to zero. In the component of $v$ disjoint from $S$
  the factors of $A,B$ are the two deletion sums and the factors
  of $F_0,F_1$ are the first sum and the negative of the second.
  The products cancel.
* Restricted to a minimal $P$ the expression is exactly
  $2^{|P|}t_P$. For empty $P$ use parity. Otherwise the sites
  form an induced path after $v$. The final site cannot occur in
  either $F$ by parity at a neighbouring mark. Thus the expression
  is the determinant $B_k A_{k-1}-A_k B_{k-1}$ of the two deletion
  sums on successive prefixes. It starts at $2t_1$ and multiplies
  by $2t_i$ for each new site, by the recurrence
  $D_i=(1+t_i)D_{i-1}-2t_iD_{i-2}$.
* To bound all monomials covering $P$, allow placement in both
  factors or either alone. A path site costs at most $2t_i(1+t_i)$.
  At the last site this includes the choice of product. If its
  exponent is one, parity at a neighbour in $S$ forces its placement
  for each choice elsewhere. For exponent two allow both products.
  When $P$ is empty the placement of $v$ is forced by parity.
  Off the path allow $(1+t_i)^2$. This bounds the absolute sum by
  $2^{|P|}t_P\prod_{i\in U}(1+t_i)^2$. Subtract the exact leading
  term from the error budget. Summing over $P$ can only overcount
  errors and gives the claim.

All nonempty columns have strictly positive weight. Triangularity
and [the moving hyperplane](local-separability.md) therefore give the
local assertion. For global sufficiency take limits for zero sites
and equality, and work componentwise with one free site per component.

## Testing possible obstructions

The [doubled triangle](squarefree.md#a-limitation-at-arbitrarily-large-girth)
also defeats the simple triangular rule **on physical noise inputs**.
Give the five right sites coherence $u=9/10$. For $S$ all three
terminals, the normalized coefficient is $1+2u^2-4u^3=-37/125$
by exactly the same parity count. Take all left coherences $10^{-6}$.
Then $\prod_i(1+\lambda_i)<2$ so $M$ passes by the absolute sum
bound. The negative coefficient persists on raising the first left
coherence to the PPT threshold. The eight-site theorem applies there.

The sufficient condition using $M$ has its own loss. For two left
sites with one common neighbour the quadratic terms in $P$ and $M$
are $q^2 z_1z_2$ and $-qz_1z_2$ respectively. Thus even a tree can
fail that sufficient test at a separable boundary point.

## Formalization

Written proofs and rational tests, without Lean formalization.
Run in this directory with assertions enabled.

```bash
python3 -B colour_overlap_check.py
python3 -B first_path_check.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=signed-integer-overflow \
  -fno-sanitize-recover=all squarefree_blocks.cpp -o /tmp/overlap-blocks
python3 -B overlap_examples_check.py /tmp/overlap-blocks
```

The [overlap check](colour_overlap_check.py) computes ordinary
logarithm coefficients by differentiation, checking 27,648 rooted
bounds. It compares 2,048 PPT answers with direct elimination,
tests 562 boundary inputs and reconstructs 18,632 left coefficients
from the random set law. The [path check](first_path_check.py) uses
direct triangular elimination for 47,292 lower bounds on 214 graphs
and checks the two eight-site inputs.

The [separate search](overlap_examples_check.py) checks every
seven-by-seven binary circulant crossing matrix and the four-dimensional
cube with a vertex deleted. For their induced graphs with both colours
of size at least six and total size at least thirteen, all 1,737
distinct labelled encodings pass the integer verifier. Fourteen
require additional columns in this search. All other induced graphs
follow from [Result 49](../../../RESULTS.md#result-49).
