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
If at most $r\ge1$ branches per product use such axes at $b_i$
or $x_i$, at least $(2^{k-1}-1)/2^{r-1}$ distinct product orbits
under the stabilizer group are required.

The count grows exponentially while the probability bound tends
to zero. These are obstructions to a restricted preparation of an
intermediate operator. The graphs themselves have squarefree Pauli
certificates by the [incidence theorem](incidence-split.md).
Full separability of $C_k$ for general $k$ remains open.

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
bound. Finally each branch with both axes Pauli fixes membership
in $D$ whenever the expectation is nonzero. The remaining $r$
bits with prescribed parity allow at most $2^{r-1}$ masks per
orbit. This proves the count.

## Formalization

Written proof without Lean formalization. The
[integer check](branch_parity_check.py) compares the four products
to direct squarefree division on 21,840 coefficients for one
through six branches. It evaluates all 126 specified eigenvalues
from crossing masks, enumerates locally compatible stabilizers for
all 57 isolated masks and checks the sums in the bound. Run
`python3 -B branch_parity_check.py` with assertions enabled.
