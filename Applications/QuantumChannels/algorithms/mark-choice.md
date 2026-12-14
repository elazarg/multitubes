# Choosing a mark with just two singular transposes

The [eight-qubit obstruction](shared-branches.md) uses 36 vanishing
expectations from different partial transposes. Can an induction
avoid this phenomenon by choosing where to start?

**Reduction.** For the unrestricted bipartite conjecture it suffices
to prove full separability of the [marked coefficient](odd-parity.md)
$C$ on two-connected bipartite graphs with a mark $v$ satisfying
either condition below.

1. Deleting $v$ leaves a two-connected graph.
2. The mark has degree two, with neighbours $i,i'$, and deleting
   $v,j$ leaves a connected graph for every other common neighbour
   $j$ of $i,i'$.

**Spectrum.** At any such mark exactly two cuts, up to complementation,
give singular partial transposes of $C$. Each has a simple kernel.
They are the colour cut and the cut obtained by moving $v$ alone.
The latter follows from the former by conjugation by $X_v$, since
$C$ has no $Z$ letter there.

Thus the zero constraints used to disprove the arbitrary-mark
test can be excluded from the remaining problem. This is a
sufficient reduction. Full separability at the specified marks
remains open.

## Finding a mark

Every two-connected bipartite graph has such a mark or has two
adjacent vertices of degree two. Suppose neither conclusion holds.

Call a component left by deleting a separating pair a fragment.
If some separating pair is adjacent, choose a smallest fragment
$U$ among such pairs. Otherwise take $U=V$. For any $z\in U$,
deleting $z$ and one other vertex leaves the surviving exterior
of $U$ connected within the exterior, when nonempty. Indeed the
two boundary vertices are joined by an edge and every surviving
exterior vertex reaches a surviving boundary vertex before entering
$U$, by two-connectivity.

Every vertex lies in a separating pair by failure of the first
condition. Thus some fragment lies inside $U$, counting equality.
Choose a smallest such fragment $S$ over all separating pairs,
and denote its boundary by $p,q$. We claim $S$ is a singleton.
Otherwise take $z\in S$ and a partner $w$ separating the graph
with $z$. If $w\in S$ then the exterior of $S$ stays connected
through another component of the deletion of $p,q$. This gives
a smaller fragment inside $S$. If $w$ is exterior, every
component of $S-z$ touches at least one of $p,q$ by connectivity
after deleting $z$. If one touches just one, deleting that boundary
vertex and $z$ exhibits a smaller fragment. If all touch both,
then the survivors of $p,q$ and all of $S-z$ are connected.
All other surviving vertices reach a surviving boundary vertex
by connectivity after deleting $w$. This contradicts separation.

The singleton is a degree-two vertex $z\in U$. Failure of the
second condition gives a common neighbour $j$ of its two neighbours
such that deleting $z,j$ disconnects the graph. Each component
contains a neighbour of $z$, so there are exactly two. One lies
inside $U$ by exterior connectivity. Its neighbour $i$ of $z$
has degree at least three by assumption. Besides $z,j$ it has a
neighbour in that component. Deleting $i,j$ separates that neighbour
from $z$ and gives a strictly smaller fragment inside $U$ for an
adjacent pair. This contradiction proves the claim.

## Induction with arbitrary axes

Take a smallest bipartite graph whose full squarefree coefficient
is not fully separable. Joining at a vertex preserves full product
preparations, so it must be two-connected. At a mark satisfying
either condition, use the hypothesis on $C$ and the identity
$$
 [z_v]F_G=\mathcal C+R(F-F_0).
$$
All coefficients needed in the remainder have product preparations
by minimality and the scalar coefficients of $R$ are nonnegative.

In the other case use the [path reduction](path-reduction.md).
Its argument works with arbitrary product axes in the two smaller
graphs. The only step requiring a check is the lift from a logical
qubit to two separate ones. Its value on the all-ones two by two
matrix is separable by the $X$ case. Its value on the projector
of $(u,w)$ is obtained by filtering the second output qubit with
$\operatorname{diag}(u,w)$, since that bit indexes the input
matrix on both parity sectors. Hence arbitrary projectors lift
to separable operators too. A square on its own already has a
certificate. This completes the reduction by the simplex expansion.

## Excluding additional singular cuts

Use the [signed comparison](odd-parity.md#a-comparison-with-an-independent-set)
with $H=G-v$, $N=N_G(v)$, $B=H-N$, $D$ the crossing graph on $H$
and $D_B=D[B]$. At a given graph label write
$$
 R=Z_H(-_N z)/Z_H,\quad q=Z_D(\sigma z)/Z_H,\quad
 q_0=q|_{z_N=0},\quad b=Z_B/Z_H.
$$
The eigenvalue is the full coefficient of $Rq_0\pm q$. The signs
$\sigma$ include the changes at crossing neighbours of $v$.
For a fixed cut they run over all sign words independently of
the final choice of plus or minus. The plus case is strictly
positive since $H$ is connected and $N$ nonempty.

We use the following positivity facts. The sign ratio for a mask
on a graph has positive full coefficient exactly when every
component meets the mask. In the exponential of its logarithm
one may use a spanning forest rooted at the mask vertices,
each tree containing just one such vertex. Likewise
a coefficient of $b$ is positive whenever every component of
its support meets $N$, since its logarithm keeps all connected
terms meeting $N$. These follow from the [strict logarithm](signed-log.md).

The comparison bounds $q$ first by
$$
 q_0 b\, Z_D(-_N z)/Z_{D_B}
$$
and then by $q_0 R$. Holding $q_0$ fixed, the intermediate bound increases
coefficientwise on restoring edges of either kind, in any order. For edges inside
$B$ this follows by expanding in the $N$ variables. The coefficient
at $T\subseteq N$ in $Z_D(-_N z)/Z_{D_B}$ is the sign ratio on
$D_B$ at the odd neighbourhood of $T$ in $D$. For edges from $N$
to $B$ use the single-edge difference in the comparison. Thus
for strictness we can restore all but one missing edge.

### A missing edge inside B

Let $e$ be this edge. Take a shortest path from $N$ to its
farther endpoint going through $e$. The distances to $N$ at its
ends differ by one by bipartiteness. Let $i$ be the initial site
and $P$ the rest of the path. In the expansion above take
$T=\{i\}$. We need a positive full contribution from
$$
 z_i b\left(R_A^B-R_A^{B-e}\right),\qquad A=N_H(i),
$$
where $R_A^L=Z_L(-_A z)/Z_L$. We use the constant of $q_0$.

The path $P$ meets $A$ just once. Add to $P$ every component
of $B-P$ without contacts in $N$. Each attaches to $P$ and
adds no vertices of $A$. On this enlarged connected set the
logarithm of the sign ratio strictly increases on restoring $e$.
Indeed the increase in $-\log Z_B$ on any connected support
containing $e$ is positive by the edge-deletion formula. Each
remaining component after deleting the ends touches an endpoint
and no vertex touches both. Odd intersection with $A$ doubles
this increase in the log ratio.

In the exponential expansion use this strict term. Assign each
remaining component touching $i$ to the first sign ratio, using
its positive full coefficient. Assign the others and $N-i$ to
$b$. This gives a strictly positive difference, since all log
terms are nondecreasing.

### A missing edge from N

Let the only missing edge be $ij$, $i\in N$. After removing the
factor $q_0$, the increase in the intermediate bound is
$$
 2z_i z_j R_M^{H-\{i,j\}},\quad
 M=\big((N-i)\triangle N_H(i)\triangle N_H(j)\big)-\{i,j\}.
$$
This follows by retaining selections containing both endpoints.
Every component touching $i$ has a vertex in $M$, since its
neighbours are in the opposite colour to $N$. If $H-j$ is
connected, this suffices. Otherwise under condition 2 the other
neighbour $i'$ of $v$ is not adjacent to $j$. Any component
missing contacts to $i$ contains $i'$ by connectivity of $G-j$.
Thus every component meets $M$, giving strictness again.

### All edges of H cross

Write $S\subseteq B$ for the negative signs of $\sigma$ on $B$.
Now $q_0=R_S^B$. In $q_0R-q$ the singleton selection $i\in N$
in the numerator expansion contributes
$$
 z_i b q_0\left(R_A^B(z)+\sigma_i R_A^B(\sigma z)\right),
 \qquad A=N_H(i).
$$
All selections have nonnegative contributions. If $\sigma_i=+1$
use the constant two in parentheses and assign all remaining
vertices to $b$. Every component of $H-i$ meets $N-i$ by
connectivity of $G-i$. Thus all signs in $N$ must be negative
at equality.

If $S$ is nonempty take a shortest path from $N$ to $S$, starting
at $i$. Its part inside $B$ meets $A$ and contains just one
vertex of $S$. As before add the components of the remainder
in $B$ touching neither $N$ nor $S$, without changing the odd
intersection with $S$. Give this connected set to the parenthesis,
where its positive coefficient is doubled. Give all remaining
components meeting $S$ to $q_0$, those touching $i$ but missing
$S$ to the parenthesis, and the rest with $N-i$ to $b$. The
whole support in the parenthesis still meets $S$ oddly and each
of its components meets $A$. Hence equality requires $S$ empty.

Only $\sigma=-_N$ remains, which gives equality directly. Since
$H$ is connected, having all its edges cross fixes the cut on
$H$ up to complementation. There are two choices for $v$ and
one null label for each. This proves the spectral assertion.

## Formalization

Written proof without Lean formalization. With SciPy installed, run
`python3 -B mark_choice_check.py` with assertions enabled. The
[checker](mark_choice_check.py) tests the choice of mark on all
1,159 two-connected bipartite graphs of orders four through ten.
Through order eight it checks 11,533,312 cut eigenvalues at 431
marks. For all 253 marks satisfying the hypotheses it verifies
the two exact kernel labels and certifies a Pauli product
preparation. A numerical linear program proposes a support.
Rational elimination finds the weights and an independent check
tests nonnegativity, local commutation, subgroup signs and the
complete coefficient sum. The finite check does not settle the
separability question at larger orders.
