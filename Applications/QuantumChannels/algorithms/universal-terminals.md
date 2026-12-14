# A triangle of missing pairs

Let $J$ be the graph of designated pairs. A universal terminal
is adjacent in $J$ to every other terminal. Three missing pairs
on the same three terminals are the first case outside the
[component argument](initial-blocks.md). At a fourth terminal
the three corners can be simultaneous sources. Their ordinary
pair costs already add up to one. How can we pay for the paths
and the star on these four terminals?

**Theorem.** If all missing pairs lie among three terminals,
every coefficient of (1) has a Pauli product preparation,
including $Q_G$. There is no restriction on the other right
sites or on the number of terminals.

We will reserve a local operator on the three corners together
with one universal terminal. We can do this for every choice of
the fourth terminal, since two competing choices would require
opposite directions on the edge between them. No path or star
then remains to be paid for separately.

The proof gives a more general reduction. For $U\subseteq L$
let the local graph keep $U$, its internal designated sites and
every extra site touching $U$, restricting all contacts to $U$.
Call $U$ certified if this graph has squarefree Pauli certificates
on all induced subgraphs.

## A clique reduction

Partition $L=R\sqcup T$ with $R$ a clique in $J$. Fix $k\ge1$.
Suppose every set $U$ of the following form is certified.
$$
     |U|\ge3,\qquad U\cap T\ne\varnothing,\qquad
     |U\cap R|\le k.                                           \tag{17}
$$
It suffices to test inclusion-maximal such sets by deletion.
For the squarefree conclusion alone, on each $U$ in (17) one
may just certify the operator with all internal designated sites
and any subset of the local extras.

**Theorem.** Every coefficient of (1) has a Pauli product
preparation under any of the following conditions, with the
local hypothesis above.

* $k=1$, every vertex of $R$ is universal and $|T|\le3$.
* $k=2$, every vertex of $R$ is universal and $|T|\le11$.
* $k\ge3$, at most $k$ vertices of $R$ are nonuniversal,
  and the bound below holds.

Write $c_q=2^{1-\binom q2}$ and $d_S(i)=|N_J(i)\cap S|$.
The bound in the third case is
$$
 \sum_{q=3}^{|R|} c_q B_q\le1,\qquad
 B_q=\begin{cases}
  1 & q\le k,\\
  \displaystyle\max_{S\subseteq R,\ |S|=q}
       \prod_{i\in T}(1+2^{-d_S(i)}) & q> k .
 \end{cases}                                                    \tag{18}
$$
The first theorem follows by taking $T$ to be the three corners.
Every set in (17) then has at most four vertices on the terminal
side, so the [four-terminal theorem](squarefree-four.md) applies.

As one consequence, a smallest squarefree counterexample cannot
have three universal terminals on a side of size at most fourteen.
Take those three as $R$ in the second case. Every required local
graph is smaller. Another consequence uses a clique of size $h\ge4$
containing just one known universal terminal. Set $k=h-1$.
Since $\sum_{q\ge3}c_q<3/10$, a sufficient bound for the same
exclusion is
$$
                2^{1-\binom h2}(3/2)^{|T|}\le7/10 .
$$
For example a four-clique with one universal terminal suffices
when there are at most seven terminals outside the clique.

## Which local operators to reserve

As in (16), in a row with selected terminals $A$ take an
orientation contributing to $B(L-A,m)$. Call $U$ available if
it satisfies (17), contains $A$, has no edge of $m$ crossing
it, and $U-A$ is an initial union of blocks. Reserve an orientation
if there is an available set, using the largest one.

To verify that the largest exists, consider two available sets.
No edge of $J$ joins their opposite differences. Such an edge
could not belong to $m$ and would have to point both ways.
Thus the intersections with the clique are nested. The union
still satisfies (17) and is available. This proves the claim.

The factorization (16) now applies with a modified exterior
factor. On $L-U$ count orientations for which no nonempty
initial union of blocks closed under the exterior marks can
be added to $U$ while preserving (17). This condition depends
only on $U$ and the exterior. All edges across the division
are directed out of the internal blocks, so any larger available
set is detected by this test. As before, the crossing designated
sites have weights three and one, summing to four at an omitted
terminal. Summing over $A\subseteq U$ gives the local operator
times the exterior factor, with the same local Clifford changes
as in (16). This proves the required preparation of the reserved
terms.

## Only pairs and triangles remain

On rows with $|A|\le2$ retain just the unreserved weights.
Moving an eligible singleton source $j$ into a singleton
selection $i$ preserves reservation in both directions.
Indeed any available set can be enlarged by $j$.
If $j\in R$ and is outside the set, no other vertex of $R$
besides $i$ can already be in it, since $j$ sees all of them.
Thus the enlarged set still qualifies for $k\ge2$. For $k=1$
the universal $j$ sees every other vertex, so the situation
cannot arise. The converse follows by restoring $j$ as a source.

Likewise on the right-only row an independent union of eligible
source blocks can be moved into the selection. It contains at
most one vertex of $R$, and if that vertex is outside an available
set there is no other vertex of $R$ inside the set. Thus the
restricted inclusion-exclusion (9) still holds. Three or more
eligible vertices in such a union would already give an available
set. Consequently only the singleton costs and the missing-pair
savings occur, leaving precisely the unreserved weight with no
source block contained in the eligible vertices.

At a singleton there is now at most one eligible singleton
source. Two would be nonadjacent, and the three vertices
together with the selected terminal would satisfy (17) for
$k\ge2$. For $k=1$ the two sources must both lie in $T$, so
the same conclusion holds. Thus (3) and (8) can be paid for
as in (12). No other operation will use singleton terms.

A remaining selection $A$ of size at least three is either
entirely in $R$ or contains more than $k$ vertices of $R$.
Choose a triangle inside $S=A\cap R$ if possible. For $k\ge3$
and $|S|>k$, keep one universal vertex of $S$ out of the
triangle. For $k=1$ and $|S|=2$ use the two universal vertices
and any third vertex of $A$. These are all cases. Apply the
triangle construction before (6), with price (13).
In that estimate use just the unreserved exterior weight in
place of $B(L-A,m-\{p\})$. This is valid because the decision
to reserve is independent of the exterior site selections and
of the choice of internal edges in the matching.

## Where the charges land

For an added edge $p$ first put its ends as singleton sources,
then the third vertex of the triangle. Put the remaining vertices
of $S$ next, with the universal vertex kept aside last if one
was specified. Then put the remaining vertices of $A$ and
finally the old exterior orientation. Direct edges forward
across this order. Choose a fixed order wherever unspecified.

We check that the new orientation is unreserved and has no
source block contained in the eligible vertices.

* If $|S|>k$, the ordering puts a universal vertex after the
  ends and after at least $k$ vertices of $R$, except when
  $k=1$ and the third vertex is in $T$. When $|S|\ge3$,
  every vertex of $T$ has this universal predecessor, which
  itself has all the earlier clique vertices as predecessors.
  An initial set meeting $T$ therefore contains more than $k$
  clique vertices. In the exception both ends are universal
  if $p$ lies in $R$, so every other vertex sees both.
  Otherwise one end and the third vertex are universal.
  An available set has size at least three, so contains a vertex
  besides the two ends. This vertex is either the third vertex
  or has it as a predecessor. The third vertex in turn sees
  the universal end. This again forces two clique vertices when
  only one is allowed. In all these cases only the ends of $p$
  are sources.
* If $|S|\le k$, then $A=S$ is a pure clique selection.
  Suppose an available set existed. It would meet $T$ and hence
  include exterior blocks. Enlarge it by all of $A$. If it
  already contained an exterior vertex of $R$, all of $A$
  would already be present, since the clique vertices in $A$
  precede it. Otherwise the enlargement has at most $k$ clique
  vertices. This would reserve the original term. Similarly
  any new source block consisting of eligible vertices outside
  $A$ must lie in $T$, and adjoining it to $A$ would reserve
  the original term. Every vertex of $A$ after the ends sees
  both ends.

For fixed $A,p$ the extension is injective and preserves the
product weight in (13). If $p$ lies in $R$, the only singleton
sources in $R$ are its ends. In the exceptional mixed case the
two sources again identify $p$. Hence different edges do not
compete. For $p$ inside $R$ and fixed $q=|S|$, the set $S$
is determined. Its vertices other than the ends form the first
$q-2$ eligible singleton vertices in the oriented clique, since
every later such vertex sees them. This also works when $q=2$.

## Summing the prices

For $k\ge2$, every charge has $q\ge3$ and price at most
$$
               c_q\prod_{i\in A\cap T} 2^{-d_S(i)} .
$$
For $q\le k$ only the empty subset of $T$ occurs. Summing
over subsets for $q>k$ proves (18). For $k=2$ the same bound
is at most
$$
 \sum_{q\ge3} c_q (1+2^{-q})^{11}<0.98.
$$
Indeed retain the first two terms and bound the tail from
$q=5$ by $32/31$ times its first term, since
$c_{q+1}/c_q=2^{-q}$.

For $k=1$ a mixed $p$ requires $q=2$. The second universal
vertex is fixed as the first eligible singleton of $R$.
There are at most two optional vertices of $T$ besides the
end of $p$. The sum is at most $(1+1/4)^2/4$.

Finally take $p$ in $R$ with $k=1$. Let $b$ count the eligible
singleton vertices in $T$ preceding the first further eligible
singleton of $R$, counting all of them if there is no such
clique vertex. At $q=2$ the nonempty subset of $T$ must lie
among these $b$ vertices. At $q\ge3$ it must contain them all.
The total fraction is at most
$$
 (5/4)^b-1 + 8^{-b}(9/8)^{3-b}\sum_{q\ge3} c_q < 1
                    \qquad(0\le b\le3).
$$
The last inequality follows by substitution using
$\sum_{q\ge3}c_q<3/10$. This proves the reduction.

## Formalization

Written proof without Lean formalization. Run
`python3 -B universal_terminals_check.py` with assertions enabled.
The [checker](universal_terminals_check.py) verifies the numerical
bounds with rational arithmetic. It uses the [initial set calculation](initial_block_check.py)
to evaluate the reserved terms and the [reconstruction](missing_pair_check.py)
to compare the sum with the original reciprocal operator.

The triangle test on five terminals uses all multisets of at most
two nontrivial extra neighbourhoods. On six terminals the bare
triangle of missing pairs is checked with both $k=1$ and $k=2$.
For $k=3$ take the clique on the first four terminals and remove
one, two or three pairs incident to the fifth, testing four
choices of extra sites in each case. The power test uses four
pairs of extra neighbourhoods on five terminals, with exponents
from zero through two. The 392 squarefree reconstructions compare
6,692,864 stabilizer coefficients. The 36 choices of neighbourhoods
and powers compare another 589,824.
