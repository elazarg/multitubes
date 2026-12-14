# Separating the components of the missing pairs

Suppose two missing pairs share a terminal. In the
[four-cycle proof](matching-pairs.md), two singleton sources
could then ask for more than their joint weight. We can instead
reserve a complete smaller operator before starting any of
the pair preparations. The size of that operator is determined
by the missing pairs.

Write $J$ for the graph of designated pairs on the terminals
$L$ and $M$ for its complement. Call a component of $M$ a part,
including singleton components. Every pair between parts is
designated. For each part $T$ take the induced graph on $T$
and the following right sites. Keep the designated sites internal
to $T$ and all extra sites meeting $T$. Omit the designated sites
crossing from $T$ to another part.

**Theorem.** Suppose $M$ is triangle-free and every such induced
graph has squarefree Pauli certificates on all its induced subgraphs.
Then every coefficient in (1) has a Pauli product preparation.
In particular $Q_G$ does. The local hypothesis is automatic
if all parts have at most four terminals.

This allows arbitrary extra sites and arbitrarily many parts.
For example, one can remove two pairs sharing a terminal, or
the four pairs around a square, independently in each part.
The automatic case uses the [four-terminal theorem](squarefree-four.md).
For $Q_G$ alone it suffices to certify the local graphs on
subsets of at least three terminals in one part, keeping all their
internal designated sites and any subset of their extra sites.

On six terminals this gives $976\cdot 2^{42}$ labelled choices.
There are 76 matchings. A single three-vertex path and a matching
on the remaining vertices give $20\cdot3\cdot4=240$ further patterns,
and two three-vertex paths give $10\cdot3^2=90$. On four vertices
the connected possibilities are four stars, twelve paths and
three cycles, giving another $15\cdot19\cdot2=570$ patterns.

In particular, on either side of a smallest counterexample to
squarefree Pauli certification, the missing pairs are connected
or contain a triangle. Take a dedicated site whenever one exists.
If there were two or more parts, each local graph would have fewer
vertices. This is a restriction on the stronger squarefree question.
The [clique reduction](universal-terminals.md) also excludes
a single triangle of missing pairs.
The thermal implication still needs certificates after deletions.

## Local powers

Continuing the notation through (15), we first record a fact that
applies to any bipartite graph with induced certificates. In (1)
choose any right sites as extras. Every coefficient in their
ordinary powers has a Pauli preparation.

Indeed after clearing the denominator $1+x_e$ for an extra site
$e$, the numerator is affine in $x_e$ and the denominator is
$Z_0(1-x_e R)$, where $Z_0$ omits $e$ and
$R=Z_0^*/Z_0-1$. The star reverses the signs on its neighbours.
The logarithm argument before (2) gives $R\ge0$ coefficientwise.
Indeed the ratio before subtracting one is the exponential of
twice the odd part of $-\log Z_0$ under this reversal. The other
right variables can already be in transformed coordinates, since
their cleared scalar factors cancel in the ratio.
For each exponent above one the coefficient is $R$ times the
preceding coefficient. Induct on total degree, retaining all
squarefree subsets of the other variables. The base with all
powers at most one is exactly an induced squarefree operator,
embedded by conditioning on the other computational bits.
The same conditioning embeds the local preparations below.

## Reserving an initial set

Fix a row of (2) with selected terminals $A$, remaining terminals
$F=L-A$ and designated sites $m$ internal to $F$. Expand $B(F,m)$
by (9). Thus we have independent blocks of $J[F]-m$ and an
acyclic orientation of their contraction.

For a part $T$ containing $A$, call $U$ admissible if
$A\subseteq U\subseteq T$, no edge of $m$ crosses $U$, and
$U-A$ is a union of blocks with no incoming edge from outside.
There is a largest such $U$, since unions preserve these conditions.
For $A=\varnothing$ at most one part admits a nonempty $U$.
Two such sets in different parts would have a designated edge
between them, outside $m$, forced in both directions.
Reserve the row's orientation whenever $|U|\ge3$. The decision
is independent of $Y$ and of all the crossing selections in (2).

To see what this reserves, fix $T,U$ and write $O=L-U$.
Write $m_U,m_O$ for the two restrictions of $m$. The weight
with precisely this largest set factors as
$$
          B(U-A,m_U)\ C_T(O,m_O).                              \tag{16}
$$
Here $C_T$ counts orientations on $O$ with no nonempty initial
union of blocks in $T-U$ closed under $m_O$. Indeed all edges
between the two collections of blocks are directed out of the
first. Any larger admissible set would extend $U$ by just such
a union, and conversely. No block crosses the division. The
weights $g_B$ in (9) depend only on the contacts with $B$, so
the two factors use the original extra variables, even for
sites touching both sides.

Now sum over all $A\subseteq U$. Fix $m_O$ and the portion
$Y_O$ of $Y$ missing $U$. Carry along the common positive factor
$$
     4^{d(O)-|m_O|} C_T(O,m_O) x_{Y_O} D_{m_O} D_{Y_O}.
$$
For each designated edge $p=ij$ from $i\in U$ to $j\in O$,
take either weight three and no change or weight one and replace
$K_i$ by $K_i K_p$. Apply all replacements multiplicatively.
For $i\in A$ these are exactly the crossing choices in (2).
Otherwise the two weights sum to four, as required for an
unmarked edge inside $F$. All remaining terms give (1) on $U$
with its internal designated sites and all extras touching $U$.
This proves the reservation identity, including when an extra
site has contacts on both sides.

The replacements preserve product preparations. Condition on
the computational bits in $O$. At each crossing site $p$ only
one generator acts, through a single Pauli letter. Condition
on that letter as well. The resulting generator at $i$ differs
from the local one by a sign and a rotation of X to X or Y,
leaving Z fixed. These are local Clifford changes. The exterior
right factors act only on exterior sites and the conditioned
bits. This proves separability of the reserved sum by the local
hypothesis and the power observation. For squarefree extraction,
the local extra powers are at most one, proving the stated
weaker hypothesis for $Q_G$.

## What remains available

Every selection of at least three terminals within one part
has been reserved. Every selection meeting several parts is
untouched. Such a selection contains a triangle meeting several
parts unless it meets exactly two parts in independent sets.
Indeed three parts already supply a triangle. As $M$ is
triangle-free each independent set has size at most two.
Thus the only remaining selections of size at least three
without such a triangle are a path on three vertices and a
four-cycle. Use (10), (11) and (14) on them. Whenever there is
a triangle, use one meeting several parts.

On selections of size at most two replace $B$ by the weight of
unreserved orientations. The pair preparations are unchanged
because this weight is independent of extra-site selections.
The following consistency check is essential. If $j$ is an
eligible singleton source at a singleton row $i$, deleting
that source identifies its weight with $a_j$ times the weight
at the pair $ij$. This remains true after removing reservations.
When $i,j$ are in the same part, the largest admissible set
contains the source and is unchanged on moving it into $A$.
When they are in different parts, no set of size at least three
in the part of $i$ can be initial, since $j$ sees all its other
vertices. Eligibility means here that $j$ is missed by $m,Y$.

The same argument applies on the right-only row to any prescribed
independent union of eligible source blocks. It lies in one part.
Its union with any admissible set in that part is admissible,
and a nonempty initial set in another part is impossible.
Hence the inclusion-exclusion (9) still holds on unreserved
orientations, using the corresponding unreserved weights after
each deletion. In particular the singleton costs and the missing
pair savings leave exactly the unreserved orientations with no
source block contained in the eligible vertices.

## Charges to nonempty selections

Call a distinct nonneighbour of $i$ in $J$ a mate of $i$. All mates
of any one vertex are mutually adjacent. Among eligible vertices
they are therefore mutually exclusive as singleton sources.
We give the details of how to sum (12) and (15) when mates
need not be unique. Prescribing vertices first means adjoining
singleton blocks and directing edges to all later blocks outwards.

* A triple receiving a four-cycle charge meets two parts. The
  fourth vertex is a mate of the isolated vertex of the missing-pair
  graph on the triple. Prescribe it first. The choices are disjoint,
  so the fraction is still at most $8/9$.
* A pair receiving a charge from a path or a four-cycle is
  designated and crosses parts. The possible third vertices
  for paths are mates of either endpoint. They form a clique,
  so (10) uses at most a third in total. For four-cycles prescribe
  first a mate of the first endpoint, then a mate of the second.
  At each step the choice is unique in a given orientation.
  This costs at most $8/(4\cdot9)$ more. The pair fraction is
  at most $5/9$.
* At a singleton $i$ count eligible singleton sources. There
  are at most two. If a source is in the part of $i$, there
  cannot be another. It would have to be in the same part,
  so the two sources together with $i$ would have been reserved.
  Only the corresponding pair charges this orientation.
* A sole source $k$ in another part pays at most a third for
  the pair. The path through $k$ with $i$ and a mate of $i$
  costs at most $2/12$ by (12), prescribing that mate next.
  There is at most one such choice. This event excludes a second
  initial source, since such a source would be in the part of
  $k$ and adjacent to the mate of $i$.
* Two sources $k,l$ in another part pay at most $2/3$ for
  pairs and $2/9$ for the path centred at $i$. Prescribe them
  together and then a mate of $i$ for the four-cycle charges.
  There is at most one such mate after deleting $k,l$. The
  charge is at most $8/(4^2\cdot3^2)$ by (15), giving a total
  at most $17/18$.

The orientations prescribed for the last two cases are unreserved,
since an outside source sees every other vertex of the part of $i$.
Thus all the charges use available weights.

## Charges to the right-only row

As before let $p$ be the added edge of $m$ and let the charging
set $A$ contain its ends and $r\ge1$ other eligible vertices.
Extend the orientation by putting the ends first, then the
third vertex of the chosen triangle or path, then any further
vertices of $A$, then the exterior. For the four-cycle use either
order on the two further vertices. All edges between these
layers point forward. Exactly the two ends are sources.
Indeed the triangle meets several parts, and for a path or a
four-cycle each vertex after the ends has an earlier neighbour
inside that selection. Every exterior vertex sees a vertex of
$A$ in another part.

The orientation has not been reserved. An initial set in one
part cannot omit a source in another part unless all edges from
that source into the set are removed, which is impossible for
a set of size at least three since $p$ is isolated in $m$.
If both ends belong to one part, the charge comes from a
triangle whose third vertex is in another part. That vertex
precedes and sees every further vertex of the ends' part.

It remains to count possible charges to a fixed orientation.
Its sources determine $p$. The $r$ further vertices form an
initial set in the order of reachability among eligible singleton
blocks. Three incomparable vertices would form a triangle of
missing pairs. By the two-chain case of Dilworth's theorem there
are at most $r+1$ such sets, since they take prefixes from two
chains.

For $r=1$ the two prices total at most $1/2$. For $r=2$ each
price is at most $1/8$ as in the four-cycle proof. If there
are three possible sets, two of them are disjoint, taking both
vertices from opposite chains. There can be no edge between
these two sets, since each is initial. Thus all four vertices
are in one part and each of the two sets is an edge, by
triangle-freeness of $M$. Neither set can supply a mixed
four-cycle. For a triangle charge each gives at least five
edges in $A$. Indeed if both ends of $p$ are outside that
part there are four cross edges. If exactly one is outside,
the triangle containing $p$ requires a further edge inside the
part in addition to the edge of the set. Both ends inside are
excluded. Thus two prices are at most $1/16$, and the total
at $r=2$ is at most $1/4$.

For $r\ge3$ there are at least six edges when $|A|=5$.
There are at least four cross edges, and a split of four
vertices and one requires at least two edges among the four
since $M$ is triangle-free. For a uniform bound, the number of missing pairs on $n=r+2$ vertices split
among several parts is at most $\lfloor(n-1)^2/4\rfloor$,
by the triangle-free edge bound within each part and convexity.
Thus $d(A)\ge\binom{n}{2}-\lfloor(n-1)^2/4\rfloor$, whose
increments from $n=5$ on are at least three. By (13) the
total fraction used is at most
$$
 \frac12+\frac14+\sum_{r\ge3}(r+1)2^{-5-3(r-3)}<1.
$$
This proves the theorem.

## Formalization


Written proof without Lean formalization. Run
`python3 -B initial_block_check.py` with assertions enabled.
The [checker](initial_block_check.py) computes the exterior factor
by subtracting every possible nonempty largest initial set in the
remaining part. It reconstructs the reserved operator in the original
stabilizer basis, subtracts it independently in the basis of (2)
and verifies local squarefree columns for the full projected graphs.
The [four-cycle checker](missing_pair_check.py) handles the remainder.
The sum must agree with the direct reciprocal calculation.

The check covers 474 graphs and 1,615,616 coefficients. On four
terminals remove two intersecting pairs and take all multisets of
up to three extra neighbourhoods of size at least two. On five
terminals take a three-vertex path and a disjoint edge, or a
four-vertex star, path or cycle, with up to one such extra site.
On six terminals take two three-vertex paths or a four-cycle and
a disjoint edge. Another 65,536 coefficients test 64 choices of
extra sites and powers on four terminals.
