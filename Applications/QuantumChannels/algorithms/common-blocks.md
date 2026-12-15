# From a triangular expansion to all root comparisons

The [overlapping cycle proof](common-cycles.md) used the
degree bound twice. It provided a nonnegative expansion
and ensured that a connected even selection through the
root was either a singleton or a cycle. The second use can
be replaced by a sign condition. This gives a way to lift
an existing expansion to all the shifted inequalities.

**Transfer theorem.** Suppose a bipartite graph satisfies
the following assumptions.
* Every connected induced set with even internal degrees
and at least two vertices has sign $h_C=+1$.
* On every induced subgraph the zero replica has a
nonnegative expansion in the component basis using
$I+K_i$ for isolates and $D(X)D(Y)$ for each other
component with colour classes $X,Y$. Here
$D(A)=I-(-1)^{|A|}K_A$.

Take any mark pattern for which every positive connected
allowed set avoids the marks. One preparation meets
the shifted comparison at all roots for shifts contained
in either colour. It also meets the projected comparison
of the [vertex join](vertex-join.md) for every avoided set
contained in the root colour.

Indeed a connected even set $C$ has an even number of
edges by summing degrees in one colour. Hence a positive
one has even size. Each colour sees the other evenly
at every selected site. Thus the two whole colours give
compatible words and the expansion (2) of the overlapping
cycle proof holds unchanged. Restore negative marked
components by the same insertion formula. The charge
calculation (3) uses only that expansion. The bound on
the singleton coefficient in (4) uses only the sign
hypothesis and insertion. Finally, with $L=G-x$, $N=N(x)$
and $J_C=G-N[C]$, the unmarked extraction is
$$
 H_N^L=H_0^{L-N}-\sum_C z_{C-x} H_0^{J_C}.
$$
The sum now runs over all connected even nonsingletons
through $x$. This gives exactly (7) of that proof.
The sign bounds (5) and (6) are unchanged, proving the
unprojected comparison.

## Why projection costs nothing extra

Avoid a set $E$ in the root colour omitting $x$. Write
$\mathcal C_x(G)$ for the series of costs on supports
containing $x$, stripping $z_x$. Project the basis columns
before charging, using the same linear map on each numerator
word as in the cost calculation. Then
$$
 \mathcal C_{x|E}(G)=
       \frac{H_{L-E}}{H_L}\mathcal C_x(G-E).
$$
To see this, any component away from $x$ expands back
to its original word and is projected in the ordinary
way. A negative component at $x$ meeting $E$ loses its
only word selecting $x$. For a positive component meeting
$E$, the intact column loses all such words because they
use the entire root colour of the component. In the
signed sum on that colour, pair subsets differing at one
avoided vertex. Their projections are identical and the
coefficients cancel. Consequently the numerator survives
exactly as in the calculation on $G-E$, with the original
denominator on $L$. This proves the identity. The scalar
ratio is nonnegative by the replica logarithm. Multiplying
the unprojected bound on $G-E$ gives the projected bound.

In particular this also strengthens the preceding theorem
on overlapping cycles. A nontrivial connected even set at
maximum degree three is a cycle, so both hypotheses hold.

## Complete bipartite graphs and parallel edges

**Corollary.** Every complete bipartite graph has a common
preparation for all roots, both shift colours and projections
on the root colour, for every pattern.

Indeed a connected nonsingleton meeting the sides in $p,q$
vertices has sign $(-1)^{p+q+pq}$. It is positive exactly
when both sizes are even, which is precisely the even-degree
condition. The [complete bipartite expansion](reconnecting-paths.md)
is in the required basis. Thus the transfer applies even
when the degrees on both sides are unbounded.

By the projected vertex join, graphs built from complete
bipartite graphs and cycles by joining at left sites have
a common preparation for all left roots. For example take
a simple cactus, allow each bridge to have any positive
multiplicity, and subdivide each edge once. Each parallel
bundle becomes a complete bipartite block with two
original vertices. The common comparison for opposite
shifts holds on every induced subgraph at all original
vertices. Indeed after removing bridges all cuts in each
remaining component are at original vertices. Restore
bridges by the [bridge theorem](common-roots.md).

Consequently the [parity transfer](parity-cost.md) and
the two-extra-twin construction apply to these subdivisions.
Merging any original sites leaves the subdivision degrees
at most two. For the twin induction, contracting a bundle
leaves its other subdivision sites isolated under binary
merging. Contracting a cycle edge shortens that cycle,
with a triangle becoming a double edge. Deletions also
preserve the family up to the allowed leaves and isolates.

## A finite test with arbitrary marks

**Block theorem.** On each two-connected bipartite graph
through eight vertices, one preparation per pattern works
at every root for shifts in either colour. For a specified
root the comparison therefore holds on every bipartite
graph whose blocks are cycles, complete bipartite graphs
or blocks on at most eight vertices, in any combination.

Here the small-block assertion uses a finite certificate
calculation. We give the checks explicitly because finding
one decomposition of a replica would leave all of its
shifted costs to be proved.

For a block $G$ fix an even mark set $m$. Write $c(U)$
for the coefficient on $U$ of $1/H_m$. Construct a sum of
character columns with coefficient $c(G-S)$ at each allowed
word $S$ and zero elsewhere. Use this same sum throughout
the following loop. For each root $x$ keep the columns
having some word selecting $x$ and write $d(S)$ for their
total coefficient at $S\subseteq L$. For each shift $T$
construct a further sum of columns on $L$ with coefficients
at allowed $S\subseteq L$ equal to
$$
 \sum_{W\subseteq L-S}
    [z_W](r_T^L r_{T+N}^L)c(L-S-W)
          -(-1)^{|S\cap T|}d(S).
$$
This is precisely the required difference. Shifts differing
by $N$ give the same difference since charged columns act
trivially at $x$ in words omitting $x$. The search may
choose the latter decompositions independently.

The [exact checker](common_blocks_check.py) uses triangular
elimination and character repairs. For the zero pattern
it uses the two whole colours of a positive connected
even selection. Each returned sum is checked by generating
every character from its generators, testing local axes,
positive integer weights and all coefficients. Scalar
ratios use direct squarefree division. The block enumeration
is the one used for the original squarefree test. In order
from four through eight vertices there are $1,1,5,8,42$
blocks. This gives 6,072 graph and even-pattern pairs
and 1,138,896 comparisons counting symmetry partners.

The specified-root conclusion follows by induction on
the order using the vertex join. Odd total parity gives
zero on the left and requires only the smaller preparations
on the right. Every smaller block lies in an original
block. A proper induced subgraph of a cycle is a forest
and a restriction of a complete bipartite graph remains
complete bipartite or edgeless. Edges and isolated sites
use the elementary preparations of the vertex join.

The [contact comparison](chain-contacts.md) verifies the
transfer hypotheses on all chain graphs and characterizes
when the sign hypothesis survives arbitrary duplication.

## Formalization

Written transfer and corollary, with a computer-assisted
proof of the block theorem. No Lean formalization.
Run `python3 -B common_blocks_check.py` with assertions enabled.
