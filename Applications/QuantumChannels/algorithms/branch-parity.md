# How many Pauli coefficients must vanish?

Take an edge $av$ and add $k\ge2$ internally disjoint paths
$a,x_i,b_i,v$ of length three. Mark $v$. The [six-qubit
example](odd-parity.md#one-additional-product-restores-separability)
is the case $k=2$. Write $C_k$ for the full coefficient of
$\mathcal C$ in that note.

**Theorem.** There are $2^{k-1}-1$ stabilizer coefficients of $C_k$
which must vanish in any mixture of Pauli products satisfying the
same zero eigenvalue constraints. All are positive in $C_k$.
In any fully separable preparation of normalized $C_k$, products
using axes outside the Pauli axes on at least three qubits must
have total probability at least
$$
 \frac{(4^k+2^k)/2-3^k}{14^k+6^k}.
$$
Even allowing arbitrary axes at every site requires at least
$2^{k-1}-1$ distinct product orbits under the stabilizer group.

The count grows exponentially while the probability bound tends
to zero. These are obstructions to a restricted preparation of an
intermediate operator. The graphs themselves have squarefree Pauli
certificates by the [incidence theorem](incidence-split.md).
The [matching construction](branch-routing.md) attains the bound
on the number of orbits outside the Pauli axes for the entire
operator, at every size.

## The four products

Write $P=K_v$, $A=K_a$, $U_i=K_{b_i}$ and $W_i=K_{x_i}$.
The expression for the operator is
$$
\begin{aligned}
 C_k={}&\prod_i(14+2W_i)+\prod_i(6+2W_i)\\
 &+P\prod_i(9+3U_i+W_i+U_i W_i)
 +PA\prod_i(3+U_i+W_i+U_i W_i).
\end{aligned}
$$
To see this, delete $a,v$, leaving a matching $L$. Write
$B=\{b_i\}$ and $X=\{x_i\}$, and write $r_T=Z_L(-_T z)/Z_L(z)$.
Deletion of $a$ in $H=G-v$ gives
$$
 [z_a]R=r_B r_X+r_{B\cup X},\qquad
 [z_a]F=(r_X+A)\prod_{j\in L}(I+z_j K_j)/Z_L.
$$
The restriction $F_0$ uses only the $x_i$ variables.
On a single edge with variables $u,w$ for $b_i,x_i$ the three
ratios are $1+2u+4uw$, $1+2w+4uw$ and $1+2u+2w+4uw$.
The reciprocal is $1+u+w+3uw$. Extracting $uw$ on each edge
in $([z_a]R)F_0+P[z_a]F$ gives the formula.

## Vanishing eigenvalues and isolated masks

For a subset $T$ of the branches, start with the colour transpose
on $\{a\}\cup B$ and switch the side of both internal vertices
on each branch of $T$. Evaluate on the graph basis vector with
minus signs everywhere except at $b_i$ for $i\in T$. Call this
linear functional $L_T$. It is nonnegative on every product.
On $K_S$ the usual colour sign $h_S$ is multiplied by
$$
 (-1)^{\sum_{i\in T}(b_i+a x_i+b_i v)}
$$
using membership bits in the exponent. Indeed the crossing edges
lost on a switched branch are $ax_i,b_iv$. The four products in
the display for $C_k$ contribute $12^k,4^k,-12^k,-4^k$ respectively.
In the last product the local signs after removing the common
minus are $(+,+,+,-)$ or $(+,+,-,+)$ in the order $1,U,W,UW$.
Thus $L_T(C_k)=0$ for every $T$.

For each nonempty even set $D$ of branches take the mask
$$
 S_D=\{a,v\}\cup\bigcup_{i\in D}\{b_i,x_i\}.
$$
The local axes of $K_{S_D}$ are $Y$ at both ends, $X$ on the
selected branches and $Z$ on the others. The only stabilizers
commuting with it at every site are itself and identity. Indeed
the unselected branches cannot be used. On a selected branch
the local $X$ axes force $b_i=a$ and $x_i=v$ for the bits of
any compatible mask. Evenness then makes the endpoint $Y$ axes
force $a=v$.

On this stabilizer $L_T$ has sign $-(-1)^{|D\cap T|}$.
A pure Pauli product with nonzero expectation on this stabilizer
has no other nonconstant stabilizer expectation by isolation.
Its value on one of the functionals is strictly positive, since
the signs take both values. Here one may twirl first, because
each functional depends only on stabilizer expectations.
Consequently no such product occurs in a mixture on the common
zero set. But the coefficient of $K_{S_D}$ is $3^{k-|D|}$.

## Counting arbitrary axes

The same conclusion holds for products with at most two arbitrary
axes. In fact their stabilizer twirls can always be simulated with
Pauli products. Keep the axes on the other qubits fixed and
restrict to stabilizers compatible with them. Their restrictions
to the two remaining qubits commute. If the restrictions commute
at each site too, dephase along those local axes. Otherwise two
strings anticommute at both sites, and the only two-site words
commuting with both, up to signs, are identity, those two and
their product. The three expectations are products of matched
Bloch coordinates, so their absolute sum is at most one by
Cauchy--Schwarz. Mix the three corresponding Pauli correlations
with those absolute weights and fill the remaining weight by
the maximally mixed state. This preserves every stabilizer
expectation.

For an arbitrary pure product, write $X_j,Z_j$ for its Bloch
coordinates. The sum of absolute expectations over all the
displayed masks is at most
$$
 \prod_i\big(|X_{b_i} X_{x_i}|+|Z_{b_i} Z_{x_i}|\big)\le1 .
$$
Every product in a preparation satisfies all the zero constraints,
by nonnegativity. Thus only products with at least three arbitrary
axes can contribute. Sum $3^{k-|D|}$ over the nonempty even sets,
and divide by the identity coefficient to obtain the probability
bound.

## Why even arbitrary product orbits cannot be reused

A single product satisfying all the zero constraints can contribute
to **at most one** of the masks $S_D$. The point is that each
constraint is a squared overlap. Taking its square root gives a
tensor identity with only four terms, one per assignment of the
endpoint bits.

Suppose a pure product contributes to two different masks.
On every branch of their union both internal qubits must have
nonzero $X$ coordinates. On a branch of their symmetric difference
both must also have nonzero $Z$ coordinates. There are at least
three branches in the union. The endpoints have nonzero $Y$
coordinates.

We may take the first amplitude of every qubit nonzero. Apply
the stabilizer generator of any site where it vanishes. This
flips the local bit, changes at most signs elsewhere and preserves
all stabilizer expectations. Conjugate the local vectors on the
initial transpose set $\{a\}\cup B$. On each site use minus the
ratio of the second amplitude to the first. Write $b,x$ for
these ratios within a branch. Switching that branch replaces
them by $-\bar b,\bar x$, including the change of graph label.

Let $r,s$ be the signs $(-1)^{a},(-1)^{v}$ of the computational
endpoint bits. Summing over the two internal bits gives
$$
 f_{rs}=1+rx+sb(1-rx),\qquad
 u_{rs}=(f_{rs},\overline{f_{r,-s}}).
$$
The two entries correspond to leaving or switching this branch.
The graph amplitudes have the edge sign $(-1)^{b_i x_i}$
on its middle edge. This gives the minus on the last term of
$f_{rs}$. Since all overlaps vanish, after dividing each by its
common first-amplitude factors,
$$
 \sum_{r,s=\pm1} c_{rs}\bigotimes_i u^{(i)}_{rs}=0.
$$
Here $c_{rs}$ is the product of the endpoint ratios raised to the
respective bits times the edge sign $(-1)^{av}$. All four
coefficients are nonzero. No branch vector is zero, since that
would require $1+rx=0$ and $b=0$, incompatible with either
$X$ on both sites or $Z$ on both.

On any branch of the union, the two vectors with $r=+1$ are
each independent of either vector with $r=-1$. Indeed
$$
\begin{aligned}
 \Re\det(u_{+,s},u_{-,s})&=-8s\Re b\Re x,\\
 \Re\det(u_{+,s},u_{-,-s})&=4s\Re b(1+|x|^2).
\end{aligned}
$$
Both real parts are nonzero. On a branch of the symmetric
difference we also have
$$
 \sum_{r=\pm1}\det(u_{r,+},u_{r,-})
     =8\Re b(1-|x|^2)\ne0,
$$
by the nonzero $Z$ coordinate at the $x$ site. Choose $r$ with
nonzero determinant. On this branch apply a linear functional
killing $u_{r,-}$ and retaining $u_{r,+}$. On two other branches
of the union kill $u_{-r,+}$ and $u_{-r,-}$ respectively, each
time retaining $u_{r,+}$. This leaves just one nonzero simple
tensor, a contradiction.

The argument extends to mixed product factors. Each mixed qubit
can include with positive weight a pure state with all three
coordinates nonzero. A pure product in this refinement retains
both nonzero expectations and must still satisfy all the zeros.
Stabilizer conjugations preserve the expectations, so each orbit
can supply at most one of the required coefficients.

## Supplying all the required coefficients

For each nonempty even $D$, choose two of its branches. Use the
[tilted product](odd-parity.md#one-additional-product-restores-separability)
on those two branches and the endpoints. Put both sites of every
remaining branch of $D$ in the $+X$ state, and both sites outside
$D$ in the $+Z$ state. Twirl and scale to identity coefficient
$12\cdot3^{k-|D|}$.

This term satisfies all the specified zeros. Indeed on the original
two branches the tilted product satisfies them by the six-qubit
decomposition and positivity. In the four-term tensor identity,
the two summands for each fixed $r$ already cancel. To isolate
one pair, on the two original branches kill respectively the
two vectors with the other endpoint sign $-r$. Both vectors
with sign $r$ survive on either branch by the determinant formulas.
More explicitly, the two vectors at fixed $r$ on each original
branch are proportional, since $\Re(b(1-rx)\overline{(1+rx)})=0$
there ($b$ real and $|x|=1$). Thus this projection is injective
on the line of their tensor products. A new $+Z$ branch gives
$(1,1)$. A new $+X$ branch has $b=x=-1$ and gives $(2,2)$ at
$r=-1$ and $(-2s,2s)$ at $r=+1$. An even number of these branches
therefore multiplies each cancelling pair by the same tensor
within the pair.

The coefficient at $S_D$ is exactly $3^{k-|D|}$. The unsigned
local axes acquire positive overall sign since the selection
has $1+3|D|$ edges and two $Y$ factors. The original product
has expectation $1/12$ there and the added factors have expectation
one. All other required coefficients vanish on this orbit.
This attains the orbit bound for these coordinates and zeros
alone. The [general proof](branch-routing.md) covers the rest
by Pauli products with any fixed choice of the pairs. Here is
an independent finite verification using their average.

**Finite theorem.** For $2\le k\le6$, $C_k$ is fully separable.
In the construction above, average uniformly over the choice of
the two special branches for each $D$. The remainder has a Pauli
product preparation in all five cases.

Here is the finite verification. Sum coefficients within each
orbit of masks under branch permutations. These sums determine
the invariant operator. Record the two endpoint bits and the
multiset of the $k$ internal bit pairs, giving $4\binom{k+3}3$
coordinates. For each positive even size $d$, subtract the sums
for one padded product of size $d$ times $\binom{k}{d}$. This
implements the indicated average because every choice at fixed
size is in one permutation orbit.

For the remainder, take local Pauli axes, keeping $v$ transverse.
Collect the stabilizers compatible with the axes. For each binary
character of this subgroup use the signed sum of its elements as
a column. It is a multiple of a joint eigenprojector diagonal in
a product basis. Retain columns with zero colour evaluation and
average over permutations by the same orbit sums. The numbers
of distinct columns are $79,242,577,1261,2451$ respectively.
The finite check finds a nonnegative combination in each case
and verifies every orbit sum exactly. This averaged
construction can use more tilted orbits than the optimum.

## Formalization

Written proof without Lean formalization. The
[integer check](branch_parity_check.py) compares the four products
to direct squarefree division on 21,840 coefficients for one
through six branches. It evaluates all 126 specified eigenvalues
from crossing masks, enumerates locally compatible stabilizers for
all 57 isolated masks and checks the sums in the bound. It also tests the
three determinant formulas on 625 pairs of Gaussian integers. Run
`python3 -B branch_parity_check.py` with assertions enabled.

Run `python3 -B branch_products_check.py` with SciPy for the
[finite product certificates](branch_products_check.py).
The solver only proposes a support. Rational elimination gives
the weights, and a separate comparison checks nonnegativity and
all 820 orbit sums. The tilted entries are checked by their signs
and exact squared magnitudes.
