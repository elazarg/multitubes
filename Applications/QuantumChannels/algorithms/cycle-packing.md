# Packing even cuts before preparing the state

Long paths can make the colour test exact on any bipartite
graph. We give a shorter sufficient length. The proof groups
terms according to the pieces left after all the cuts. Two
different sets may split into some of the same pieces.
We choose at random which sets to reconstruct, using
each piece at most once. The construction preserves every joint
coefficient that enters the operator.

Use the [weighted squarefree table](attenuated-paths.md)
on a simple bipartite graph $G$. Give edge $e$ weight
$p_e\in[0,1]$. Write $p(F)$ for the product on an edge set
and $p(S)$ for the product on edges induced by a vertex set.
With $h_S=(-1)^{|S|+e(S)}$, and $K_S$ a product of graph
stabilizers, the table is
$$
 Q_G(p)=[z_V]\frac{\sum_S p(S) K_S z_S}{\sum_S h_S p(S) z_S}.
$$

**Theorem.** The table and all its subgraph versions have
Pauli product preparations if
$$
           \sum_{F\ne\varnothing\ {\rm even}}p(F)\le1.       \tag{1}
$$
Even means that every vertex has even degree in $F$.
For independent dephasing replace edge $e$ by an odd path of
length $2k_e+1$ with disjoint interiors. Use
$p_e=\min(1,2/4^{k_e})$. Under (1) the colour partial
transpose decides full separability on every subgraph of
the resulting graph. For cycle rank $r\ge1$ either of these
uniform rules suffices.

* Use $k_e\ge k$ everywhere with $4^k\ge3\sqrt r$.
* Keep any spanning forest intact and use $k_e\ge k$ off
  the forest with $4^k\ge 2r/\log 2$.

Thus the sufficient constants in the earlier uniform and
[spanning forest bounds](feedback-paths.md) decrease from
six and five to three and $2/\log 2$, respectively. The
[optimal shortcut](sharp-path.md) gives the passage from
the weighted assertion to paths, since deleting edges cannot
increase the sum in (1). The squarefree certificates also give
the local conclusion at connected positive singular passes.

## Splitting into negative pieces

Call a connected set positive or negative according to $h$.
For every connected positive $C$ choose a binary splitting
tree ending in connected negative pieces. Each split has all
crossing degrees even. We can separate disconnected sets
freely. For a connected positive set the binary cycle space
has odd dimension and the edge dot product on it is alternating
by bipartiteness. A nonzero element of the radical is an even
edge set and a cut, giving the required split.

Put $D(S)=I-h_S K_S$. At a split $S=X\sqcup Y$ we have
$$
             D(X)+D(Y)-D(S)=D(X)D(Y).
$$
Indeed $h_S=h_X h_Y$ and the two strings commute at every
site by the even crossing degrees. Thus the difference
between the sum of $D$ over the leaves and $D(C)$ has a
Pauli product preparation by telescoping.

Consider a partition $\pi$ of the vertices into connected
negative pieces. Make a graph $L$ on the pieces, joining
two when an original edge runs between them. A request
$b\subseteq V(L)$ occurs when the pieces of $b$ are
exactly the chosen leaves of a connected positive set $C_b$.
Write $F_b$ for all original edges between distinct pieces
of $b$ and put $a_b=p(F_b)$. The graph $L[b]$ is connected
with at least two vertices. Each edge of $F_b$ crosses
exactly one split, so $F_b$ is even. Its endpoints recover
$b$ since every piece there meets another. Thus within
this partition the requests use distinct nonempty even
edge sets.

## The table for one partition

Give the pieces squarefree variables $y_i$. On $L$ allow
selections whose connected components are singletons or
requests. Form a numerator and denominator by multiplying
the following factors over the components and summing over
selections, including the empty one. Here $i$ denotes both
a vertex of $L$ and its original piece.
$$
\begin{array}{c|cc}
 &\text{numerator}&\text{denominator}\\ \hline
 i&y_i K_i&-y_i\\
 b&a_b y_b K_{C_b}&a_b y_b .
\end{array}
$$
In the singleton row $K_i$ is the product over the piece.
Let $P_\pi(a)$ be the full coefficient of the quotient.
Then
$$
              Q_G(p)=\sum_\pi\Big(\prod_{i\in\pi}p(i)\Big)
                                        P_\pi(a).             \tag{2}
$$
To prove this, expand the original reciprocal as a geometric
series. Each contribution assigns the vertices to a numerator
selection and an ordered list of nonempty denominator selections.
In each selection take connected components and split every
positive component by its chosen tree. The resulting pieces
partition $V$. The list descends to exactly the allowed list
on $L$, and expanding its requests recovers the original list.
The edge weights within pieces give the prefactor in (2).
The remaining edge weights are exactly the factors $a_b$.
Signs and the length of the ordered list agree. This proves
(2), including at zero weights. It also shows that
$P_\pi(a)$ involves only products on disjoint requests, each
variable occurring at most once.

## How much one request can carry

For a connected graph $L[b]$ let $u_b$ be the number of
acyclic orientations with a specified unique sink. It is
positive and independent of the specified vertex. Here is
a proof in the notation of the table.

With only singleton components allowed, the denominator
$H$ is the signed independence polynomial. The full
coefficient of the quotient is the sum over acyclic
orientations of the product of $D(i)$ at the sinks.
Indeed $[y_S]1/H$ counts acyclic orientations on $S$ by
inclusion-exclusion on the nonempty sink set, just the
reciprocal recurrence. Forcing a given independent set
to be sinks leaves arbitrary acyclic orientations on its
complement. Expanding the sink products proves the formula.

On $b$, inclusion-exclusion over additional sinks at fixed
sink $i$ gives
$$
                  u_b=[y_b]\frac{-y_i\partial_i H}{H}
                      =[y_b](-\log H),
$$
which is
independent of $i$ and positive by ordering towards $i$
along a spanning tree.

Now allow the full request $b$ at weight $u_b$ on that
graph. All proper coefficients stay the same. The full
coefficient changes by $-u_b D(C_b)$ since the new term
already contains every variable. The unique-sink orientations
supply $u_b\sum_{i\in b}D(i)$. Telescoping along the chosen
splitting tree pays the difference. This proves the
preparation at weight $u_b$. The weight is maximal even
for positivity under the colour transpose, since a larger
one makes the full negative-log coefficient negative.

## Combining disjoint requests

We may use full weight on any collection of disjoint requests,
even when there are edges between them. Set all other request
weights to zero. Treat the chosen requests and remaining
singleton pieces as groups.

Induct on the number of pieces, dropping any request that
loses a piece. If there are no edges between groups, multiply
the preparations just obtained. Different groups then use
only computational letters on any shared exterior sites.
Otherwise choose an edge $ij$ between groups. No selection
can use both ends. Write $H$ for the denominator and $P$
for the quotient series, using subscripts $*,i,j,ij$ for
the terms containing neither, only $i$, only $j$ or both.
Since $HP$ has no joint term,
$$
                 P_{ij}=(-H_i/H_*)P_j+(-H_j/H_*)P_i .
$$
This is the [forbidden edge identity](reconnecting-paths.md).
The scalar $-H_i/H_*$ is the part containing $i$ of the
negative logarithm on the deletion of $j$. It is nonnegative
coefficientwise. Indeed on that deletion, after the colour
transpose, reverse one generator sign inside piece $i$
from the all-minus label. The evaluated quotient is
$1-2y_i\partial_i\log(H_*+H_i)$, since every selection
uses whole pieces. Its coefficients are nonnegative by
induction. This also proves the maximality assertion above.
The other scalar works identically and $P_i,P_j$ use only
smaller preparations. This proves the induction.

## Choosing requests together

Give request $b$ probability $q_b=a_b/u_b$. It suffices
to choose a random disjoint family such that the probability
of including any disjoint list is the product of its $q_b$.
Use full weights on the chosen family. Taking expectations
then recovers $P_\pi(a)$ exactly by the disjoint monomial
property following (2).

For $U\subseteq V(L)$ define
$$
 I(U)=\sum_{A\ {\rm disjoint\ in}\ U}\prod_{b\in A}(-q_b).
$$
The probability of exactly $A$ must be
$$
                \Big(\prod_{b\in A}q_b\Big)
                    I\Big(V(L)-\bigcup_{b\in A}b\Big).        \tag{3}
$$
Indeed inclusion-exclusion gives these numbers and conversely
summing over supersets gives the required probabilities,
including total mass one. Thus nonnegativity in (3) for
each partition is itself a sufficient test. As an example,
on $K_{2,3}$ the three squares on singleton pieces each have
$u_b=3$, and one is chosen uniformly at unit edge weights.
On $K_{2,4}$ the six squares already demand total probability
two at their common vertices. This packing rule can fail
even though the original state is separable at its threshold.

Under (1) we have $\sum_b q_b\le\sum_b a_b\le1$ by
injectivity. Then $1-\sum_{b\subseteq U}q_b\le I(U)\le1$
by induction. At any $i\in U$ subtract
$\sum_{i\in b\subseteq U}q_b I(U-b)$ from $I(U-i)$ to
obtain $I(U)$. This proves (3) is nonnegative and finishes
the weighted assertion.

An [eleven-site example](split-obstruction.md) shows that
even allowing arbitrary preparations within each partition
and randomizing all the splitting trees cannot suffice in
general at unit weights.

## Bounds depending only on the cycle rank

An even edge set is determined by its edges outside a
spanning forest, since no nonempty forest is even. Thus
one plus the left side of (1) is at most the product of
$1+p_e$ off that forest. Bounding this by the exponential
of the sum proves the spanning forest assertion.

For the uniform rule work separately on two-connected
blocks, using the weighted join at a shared vertex. Bridges
are immediate. At rank one the only nonempty even set is
the cycle itself. At ranks two through eight the hypothesis
forces $k\ge2$, so the sum is at most $(2^8-1)/8^4<1$.

Suppose now $r\ge9$, writing $r$ for the block rank.
For counting only, shorten chains of degree-two vertices
as in the uniform path bound. There are $v\le2r-2$
branch vertices by the degree sum and $r+v-1$ chains.
Keep each even chain at length two, and for odd chains
with the same endpoints keep one at length one and the
rest at length three. There are no loops by two-connectivity.
The result is simple and bipartite. At least $v-1$ chains
have length at most two, giving $m\le7r-6$ edges. The rank
is unchanged and even sets use entire chains. Thus it
suffices to count here at common weight $q=2/4^k$.

Put $x_i=\deg(i)-2$. Then $\sum_i x_i=2r-2$ and
$x_i\le r-1$, since deleting a vertex leaves a connected
graph. From a directed edge ending at $i$ the number
of two-step continuations without immediate reversal is
at most
$$
          (\deg(i)-1)+\sum_{j\sim i}x_j\le2r-1 .
$$
For the first two steps after choosing the starting edge,
the total number of directed three-edge walks without
immediate reversal is exactly
$$
 2\sum_{ij\in E}(1+x_i)(1+x_j)\le 2(3r^2+5r-7).
$$
Indeed the constant contributes $m$ before doubling, the
linear terms give $\sum_i(x_i^2+2x_i)\le 2(r-1)^2+4(r-1)$,
and the quadratic terms are at most the product of the
sums of $x_i$ on the two colours, at most $(r-1)^2$.

A simple cycle of length $2j$ can be read in $4j$ ways.
After the first three edges take $j-2$ pairs of steps,
then the closing edge is forced. With $y=(2r-1)q^2\le8/9$,
the sum of the weights of all simple cycles is therefore
at most
$$
 \frac{3r^2+5r-7}{2(2r-1)^2}
       \sum_{j\ge2}\frac{y^j}{j}
 \le \tfrac12(\log 9-8/9)<\log 2 .
$$
The prefactor is at most one half for $r\ge9$.
Each even set decomposes into edge-disjoint simple cycles.
Summing over all subsets of simple cycles and bounding
the product by the exponential now gives (1) on the block.
This proves the uniform rule.

## An eighty-qubit example

Take ten vertices on each side indexed modulo ten, and
join $i$ on the left to $i,i+1,i+3$ on the right.
Replace every edge by a path of length three. At weight
one half the sum in (1) is $691513/1048576$. The earlier
spanning forest calculation with the selection consisting
only of left vertex zero gives $1131149/1048576$, already
above one. The new test certifies every subgraph.

For fixed trees a [scalar criterion](piece-log.md) accounts for
all overlaps. On every union of pieces it tests just one
eigenvalue of the colour transpose.

## Formalization

Written proof without Lean formalization. The
[algorithm](cycle_packing.py) generates weighted Pauli
columns by exact rational arithmetic. Run
`python3 -B cycle_packing_check.py` with assertions enabled.
The [checker](cycle_packing_check.py) reconstructs the
tables independently by direct division. It verifies
1,708,890 columns across 31,916 partitions on the 57
two-connected bipartite representatives through order
eight at weight $1/3$, plus three unit-weight examples.
The latter are $K_{2,3}$ and two squares with and without
a joining edge. It checks the packing failure on $K_{2,4}$
and both fractions for the eighty-qubit example.
