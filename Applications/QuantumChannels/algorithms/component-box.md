# One worst choice of signs for many components

The [one-site test](component-price.md) lets us change any
of several components containing a common vertex. At most
one can occur in a selection. We can remove this restriction.
Components can now occur together, overlap or exclude one
another by adjacency. The same identity gives a test directly
at physical noise levels.

Take a bipartite graph with generators $K_i$, and use either
all selections or the allowed selections of a fixed replica
pattern. Put $h_S=(-1)^{|S|+e(S)}$ and let $H$ be the sum
of $h_S z_S$ over allowed selections. In either case a
selection is allowed exactly when all its connected components
are allowed. Choose any family of connected allowed sets to
be free. All other connected allowed sets are fixed.
For each free set $C$ prescribe a radius $w_C\ge0$.
Use the numerator
$$
 M(t)=\sum_{S\ {\rm allowed}} z_S K_S
              \prod_{C\ {\rm free\ component\ of}\ S} t_C,
                  \qquad |t_C|\le w_C .
$$
The coefficients multiply only over actual components of the
induced graph on $S$. Let $M_0,H_0$ in this section denote
the numerator and signed polynomial using only selections
without free components. This subscript denotes setting all
free multipliers to zero, regardless of the replica pattern.
Let $J$ be the scalar polynomial obtained from $H$ by replacing
the factor $h_C$ by $-w_C$ on every free component. Thus $J$
is the all-minus evaluation after colour transpose of $M(t)$
at the single choice $t_C=-h_C w_C$.

## The simultaneous test

**Theorem.** Assume the squarefree coefficients of $M_0/H_0$
have Pauli product preparations. Then both equivalences hold.

* Every squarefree coefficient of $M(t)/H$ has a Pauli product
  preparation throughout the box if and only if $J/H$ is
  coefficientwise nonnegative in squarefree variables.
* Fix $z_i\ge0$. Every $M(t)$ evaluated at these numbers has
  a Pauli product preparation throughout the box if and only
  if $J$ is nonnegative on every restriction obtained by
  setting any subset of the $z_i$ to zero.

In either equivalence one can replace the demand for preparations
by positivity under the colour transpose throughout the box.
In the second, it suffices to check the colour transpose of the
single worst choice on the full graph. All the restrictions
then follow by averaging the generator signs on omitted sites.

## The expansion

**Proof.** Necessity follows from the worst choice and the
all-minus evaluation. For sufficiency let $Q_T^0$ be the
coefficient of $z_T$ in $M_0/H_0$. For a family $A$ of
pairwise disjoint, nonadjacent free sets let $U_A$ denote
their union and $B_A=G-N[U_A]$. Write $J_B$ for restriction
to $B$, and put $e(C,T)=1$ if $N[C]$ misses $T$ and zero
otherwise. We claim the following identity modulo squares.
$$
 M(t)=\sum_{T,A} z_T Q_T^0\,z_{U_A} J_{B_A}
         \prod_{C\in A}\big(w_C I+e(C,T)t_C K_C\big).         \tag{1}
$$
Terms with $T\cap U_A\ne\varnothing$ vanish.

To see the cancellation, expand $J_{B_A}$ by its own free
components. Hold fixed $T$ and the combined family $D$ of
free components from both places. The fixed scalar factor
left in $J_{B_A}$ is $H_0$ restricted to $B_D$. Each member
of $D$ contributes either the parenthesis in (1) or $-w_C I$.
Summing the two choices leaves $e(C,T)t_C K_C$. Thus $T$
must be contained in $B_D$. The sum over such $T$ multiplied
by the remaining scalar gives exactly $M_0$ restricted to
$B_D$. This recovers each selection in $M(t)$ once.

For the squarefree version divide (1) by $H$. The scalar
$J_{B_A}/H$ is coefficientwise nonnegative. Its first factor
$J_{B_A}/H_{B_A}$ is a restriction of the assumed nonnegative
series, and the logarithm of the remaining $H_{B_A}/H$
keeps just the terms of $-\log H$ reaching outside $B_A$.
For the physical version evaluate the squarefree identity
by taking the unique multilinear representative first.
In a summand with $T$ disjoint from $U_A$, the surviving
scalar is exactly
$$
                  z_T z_{U_A} J_{B_A-T}(z) .
$$
This is nonnegative by the restriction tests. No convergence
or division at the physical point is required.

In both cases each factor containing $K_C$ is positive in
its own product basis. The sets $C$ are disjoint and
nonadjacent, so only computational letters can overlap.
When the factor is nonscalar its closed neighbourhood misses
$T$. Hence the dressed preparation of $Q_T^0$ uses only
identity on $C$, and computational letters suffice on the
neighbours of $C$. Conditioning on those computational bits
gives a common product preparation. This proves both claims.

## When the background is automatic

The hypothesis is automatic when every connected set is free.
It also holds whenever every fixed component has $h_C=-1$,
as follows by applying the all-free case to the fixed family
alone with unit radii, when $J/H$ for that family is one.
The proof uses only the component rule and nonnegativity of
the negative logarithm of the denominator for the squarefree
test. For the fixed family alone the latter follows from
the [signed independence polynomial](reconnecting-paths.md)
on fixed sets, with conflicts for intersection or adjacency.

For another useful choice, free all components meeting
a designated set of sites. The background hypothesis then
asks only for the original preparations on the deletion of
those sites. For a single site the coefficient test reduces
to the one-site inequality by separating its component.

## What the test costs on a square

In the full family setting all multipliers to one recovers
the independently dephased state up to normalization. Let
$0\le z_i\le1$ be a passing input on a four-cycle. The only
connected set of positive sign is the full cycle. All proper
restrictions therefore retain the ordinary signed polynomial
even if every connected set is free with unit radius.
The exact additional condition for the entire box is
$$
                       Z_G(z)\ge2\prod_i z_i .
$$
At a positive singular pass this fails, although the original
state is fully separable. Thus even on a square a proof of
the unrestricted conjecture must respect some relations among
the coefficients. The simultaneous test quantifies what is
lost by releasing them.

## Formalization

Written proof without Lean formalization. Run
`python3 -B component_box_check.py` with assertions enabled.
The [checker](component_box_check.py) verifies (1) in 5,628
expansions with 633,566 entries before cancellation, using
all replica patterns and the full family on two-connected
bipartite representatives through order seven. It tests four
choices of free sets and includes interior multipliers and
zero radii. These are checks of the identity, independent
of the background preparation hypothesis.
