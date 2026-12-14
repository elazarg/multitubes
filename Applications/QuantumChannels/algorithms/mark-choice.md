# Choosing a mark with just two singular transposes

The [eight-qubit obstruction](shared-branches.md) uses 36 vanishing
expectations from different partial transposes. Can an induction
avoid this phenomenon by choosing where to start?

**Reduction.** For the unrestricted bipartite conjecture consider
two-connected bipartite graphs without
adjacent vertices of degree two. In each, it suffices to prepare
the [marked coefficient](odd-parity.md) $C$ at **one** vertex $v$
whose deletion leaves a two-connected graph. Such vertices exist
even outside any prescribed nonspanning two-connected subgraph.
At every such vertex just two cuts up to complementation give
singular transposes, each with a simple kernel. They differ by
moving $v$ alone. The two transposes are related by conjugation
by $X_v$, since $C$ has no $Z$ letter there.

This excludes the extra zeros used in the obstruction. The
[chain construction](chain-limit.md) gives entangled examples
even at marks of this kind. Whether some such mark always works
remains open.

## Finding a mark

A two-connected graph other than a cycle contains a cycle missing
at least one vertex. Indeed a chord of a spanning cycle gives a
shorter cycle. Start with such a cycle, or the prescribed nonspanning
two-connected subgraph. Enlarge it to a maximal proper induced
two-connected subgraph $L$.

If just one vertex remains, we have the mark. Otherwise there is
a path with distinct ends in $L$ and nonempty interior outside it,
since each exterior component has at least two attachments.
Choose a shortest such path. Adding it preserves two-connectivity,
so its interior exhausts the exterior. No chord between internal
vertices is possible. Nor can an internal vertex have any further
neighbour in $L$, since going from that neighbour to a suitable
end would shorten the path. Thus there are adjacent vertices of
degree two. This is the removable ear argument of
[Borse and Waphare, Theorem 1.4](https://doi.org/10.1080/09728600.2010.12088913).
A cycle itself already has the degree-two pair.

## Induction with arbitrary axes

Take a smallest bipartite graph whose full squarefree coefficient
is not fully separable. Joining at a vertex preserves full product
preparations, so it must be two-connected. In the absence of adjacent
degree-two vertices use the hypothesized preparation and
$$
 [z_v]F_G=\mathcal C+R(F-F_0).
$$
All coefficients needed in the remainder have product preparations
by minimality, since they use only $F$ on subsets of $G-v$,
and the scalar coefficients of $R$ are nonnegative.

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

## Exactly which transposes are singular?

Take **any** mark $v$ in a two-connected bipartite graph $G$.
Write $H=G-v$, $N=N_G(v)$ and $B=H-N$. Represent each cut by
keeping $v$ untransposed and switching a set $W$ of vertices of
$H$ from their sides in the colour cut. Call an edge of $H$ lost
if just one endpoint switches.

For each cut vertex $j$ of $H$ outside $N$, count the components
$U$ of $H-j$ satisfying
$$
                  U\cap N=U\cap N_H(j).
$$
Write $m_j$ for this count, taking it to be zero at all other
vertices. Each side of the equality is nonempty
since $G-j$ is connected. Call these the matching components at $j$.

**Spectrum.** The partial transpose of $C$ is singular exactly when
both rules hold.

1. Only edges $ij$ with $i\in N$ and $m_j>0$ may be lost.
2. At each $j$ with $m_j>0$ at least one matching component keeps
   all its edges to $j$.

Every singular transpose has a one-dimensional kernel. Its graph
label is minus everywhere except on $W\cap N$. Delete all edges
allowed to be lost by rule 1, and let $r$ count the components
apart from the matching components. The exact number of singular
cuts up to complementation is
$$
                   2^r\prod_{j:m_j>0}(2^{m_j}-1).
$$
Thus the count takes polynomial time even if exponentially many
cuts are singular.

For two-connected $H$ the count is two. It is also two when
$N=\{i,i'\}$ and $H-j$ is connected for every common neighbour
$j$ in $H$ of $i,i'$. Indeed at a cut vertex with a matching
component the two contacts must lie in different components and
only one can be adjacent to $j$ under this hypothesis. Losing
that edge violates rule 2. In the eight-qubit example each of
two cut vertices has two matching singletons and $r=3$, giving
72 singular cuts. The entanglement proof uses 36 of them.

### Counting the cuts

Every component of $H-x$ meets $N$ for every $x$, by connectivity
of $G-x$. No matching component $U$ at $j$ contains a cut vertex
$x$ of $H$. Indeed all surviving contacts inside $U$ reach $j$
directly and those outside still reach it through the other
components of $H-j$. Hence $H-x$ is connected. In particular the
matching components are pairwise disjoint. An intersection for
different cut vertices would put each connected set inside the
other, which is impossible since their unique exterior neighbours
differ.

After the deletions of rule 1 each matching component is therefore
a whole connected component. Switching is constant on each
surviving component. Choose the $r$ other switches freely. At
each $j$ exactly one assignment to its $m_j$ components switches
them all oppositely to $j$. Excluding it proves the count.

### Comparing the eigenvalues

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
to prove strictness we can first restore any subset of the lost edges.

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

### Edges from N

We may now assume $D_B=B$. Suppose $j$ has lost some edges to $N$.
Restore all losses except those at $j$, then restore one missing
edge $ij$ there. With $q_0$ factored out, the increase is
$$
 2z_i z_j R_M^{H-\{i,j\}},\qquad
 M=\big(N\triangle N_H(i)\triangle N_D(j)\big)-\{i,j\},
$$
where $D$ here denotes the graph just before this last restoration.
Indeed only selections containing both endpoints change sign,
and the factor $z_i z_j$ deletes both sites in the denominator.
Every component touching $i$ meets $M$, since its neighbours are
in the opposite colour to $N$. A component missing $i$ is an
entire component $U$ of $H-j$ away from $i$. It misses $M$ exactly
when $U\cap N=U\cap N_D(j)$.

Equality forces every
contact in $U$ to retain its edge to $j$. Every neighbour of $j$
in $U$ outside $N$ also retains its edge. Thus equality says
precisely that $U$ is a matching component with all edges to $j$
retained. If none exists, the increase has positive full coefficient
even using only the constant of $q_0$. This proves necessity of
both rules.

Conversely suppose the rules hold. At the signs negative exactly
on $N$ we have $q_0=1$. Restore the missing edges in any order.
For each $ij$ restored, the same difference formula, with $D$ the current graph, has numerator
on $D-\{i,j\}$ with mask
$(N\triangle N_D(i)\triangle N_D(j))-\{i,j\}$ and denominator on
$H-\{i,j\}$. A retained matching component at $j$ is disjoint
from $i$ and unchanged internally by rule 1, since it contains
no cut vertex. Its mask is empty and it cancels completely from
the quotient. The increase therefore has zero full coefficient.
After restoration the quotient is $R$, giving equality.

### The unique null label

Under the two rules every component of $B$ has a surviving edge
to $N$. Indeed it originally had one, and a loss at $j$ requires
a retained contact there. Write $S\subseteq B$ for the negative
signs of $\sigma$ on $B$, so $q_0=R_S^B$. In the first comparison
the singleton selection $i\in N$ contributes to the difference
$$
 z_i b q_0\left(R_A^B(z)+\sigma_i R_A^B(\sigma z)\right),
 \qquad A=N_D(i).
$$
All selections have nonnegative contributions. If $\sigma_i=+1$
use the constant two in parentheses and assign the remaining
vertices to $b$. Every component of $H-i$ meets $N-i$. Thus all
signs in $N$ must be negative at equality.

If $S$ is nonempty take a shortest path in $D$ from $N$ to $S$,
starting at $i$. Its part in $B$ meets $A$ and contains just one
vertex of $S$. Add every component of the remainder in $B$ which
misses $S$ and has no edge in $H$ to $N-i$. Each attaches to
the path since every component of $H-i$ meets $N-i$. Give this
connected set to the parenthesis, where its positive coefficient
is doubled by odd intersection with $S$. Give the remaining
components meeting $S$ to $q_0$ and the rest with $N-i$ to $b$.
This proves strictness.

Hence only signs negative precisely on $N$ and the minus choice
in $Rq_0\pm q$ give zero. Undoing the sign flips from the edges
crossing at $v$ gives the claimed graph label.

## Formalization

Written proof without Lean formalization. With SciPy installed, run
`python3 -B mark_choice_check.py` with assertions enabled. The
[checker](mark_choice_check.py) tests the graph alternative on
1,159 blocks through order ten, including 90,908 choices of a
prescribed core in blocks without adjacent degree-two sites.
Through order eight it checks 11,533,312 eigenvalues at 431 marks
and recovers all 2,112 null labels. All 318 marks with just two
singular cuts, including the 215 whose deletion preserves
two-connectivity, have Pauli product preparations. A numerical
linear program proposes a support. Rational elimination finds
the weights and an independent check tests nonnegativity, local
commutation, subgroup signs and the complete coefficient sum.
The finite check does not settle separability at larger orders.
