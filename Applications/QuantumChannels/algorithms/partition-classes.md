# Two vertices that never meet

How much of the squarefree operator can be prepared by induction alone?
Expand the reciprocal of the signed polynomial using set partitions.
We can group the partitions much more finely than in the
[replica decomposition](replica.md). In most groups through order ten two sites never
appear in the same part. Those groups have an exact reduction to
smaller graphs, with no extra terms to pay for.

Write $h_S=(-1)^{|S|+e(S)}$ and $W_S=h_SK_S$ as usual. On a nonempty graph, for partitions
of the vertices allow merging two parts if every vertex on each side
sees the other side evenly. Allow the reverse split too. Use the
connected components under these moves as classes. For a partition
$\pi$ with $k$ parts and a class $C$ put
$$
 c(\pi)=(k-1)!\prod_{S\in\pi}(-h_S),\qquad
 g_C=\sum_{\pi\in C}c(\pi),\qquad
 P_C=\sum_{\pi\in C}c(\pi)\sum_{S\in\pi}(I-W_S).
$$
Call a class covering if for every pair of distinct vertices some
partition in the class puts them in the same part. Different pairs
may use different partitions. For instance, in $K_{2,3}$ the class
of singletons covers every pair. It contains each of the three
squares as a part, yet never the whole graph. A square can be built
from its two colours by an even cut. A vertex of odd degree in the
whole graph prevents merging everything starting from singletons.

**Theorem.** The operators $P_C$ sum to $Q_G$. To prove that all
of them have product preparations on every bipartite graph, it
suffices to treat covering classes on two-connected graphs.
One can restrict the test further to classes with at least two
distinct connected sets of positive sign
$h_S=1$ occurring as parts in the class. These
reductions work for Pauli products and for arbitrary axes.

Every class has a Pauli preparation if each block has order at
most ten. Among the 5,592,541 classes on two-connected bipartite
graphs of orders four to ten, only 7,543 cover every pair.

The [path construction](reconnecting-paths.md) handles
the singleton class on graphs of maximum degree three and
every class on complete bipartite graphs. It also shows that
a smallest failure needs a connected positive part on every edge.

Handling all remaining covering classes would settle the
unrestricted physical conjecture. Failure for one
class would still leave open separability of their sum.

## What the partition labels retain

Expanding $1/Z_G$ by a geometric series, a partition with $k$
parts contributes $k c(\pi)$ to the identity coefficient.
Taking a specified part $S$ from the numerator leaves $(k-1)!$
orders of the rest and contributes $-h_S c(\pi)$ to the coefficient
of $K_S$. This proves the sum formula. Every piece has zero
all-minus value after colour transpose. At the label reversing
just the sign of vertex $i$ the eigenvalue is $2g_C$, because
exactly one part contains $i$. Thus a product preparation implies
$g_C\ge0$.

An even merge preserves the parity of the degree of every
vertex inside its own part. Let $a$ be this pattern. Summing
$P_C$ at fixed $a$ gives precisely $R_a$. Indeed in the geometric
series this retains exactly partitions into allowed parts,
including the numerator part. The refinement is strict already
on a square. For the pattern of four odd degrees each of the two
perfect matchings is alone in its class.

## A pair that never meets

Suppose $i,j$ never lie in one part in $C$. Split the vertex set
as $U\sqcup T$ with $i\in U$ and $j\in T$. Take classes $A,B$
on the two induced graphs such that the union of a partition
from each belongs to $C$. Checking one pair of representatives
suffices, since the moves within either side are unchanged.
With operators dressed by the ambient generators we have
$$
 g_C=\sum_{U,T,A,B} g_Ag_B,\qquad
 P_C=\sum_{U,T,A,B}(g_A P_B+g_B P_A).
$$
Indeed a partition with $k$ parts can put $r$ on the first side
in $\binom{k-2}{r-1}$ ways. The signs multiply and
$$
 \sum_{r=1}^{k-1}\binom{k-2}{r-1}(r-1)!(k-r-1)!=(k-1)! .
$$
Each summand in the operator identity counts the marked part
on exactly one side. This proves both formulas. Dressing preserves
product preparations by conditioning on the omitted computational
bits. The smaller preparations supply nonnegative scalars by the
single-sign eigenvalue. This step uses no geometric or degree
condition on the pair.

## Joining at a vertex

For disjoint graphs the classes correspond bijectively to pairs
of classes by restriction, since parts meeting both graphs can
be split freely. The operators multiply. At a shared vertex $v$
the correspondence still holds, and the operators join by the
usual map keeping equal computational bits at $v$.

Here are details. A merge restricts to a legal merge on each
side, ignoring empty parts. At $v$ this follows because every
other crossing degree on that side is even, hence so is the
last. Conversely split all parts not containing $v$ by side.
The parts containing $v$ on the two sides must be joined into
a single part. Any move on one side now lifts while keeping
the other side fixed, including a split where the part retaining
$v$ takes the entire contribution from the other side.

To check coefficients, use squarefree variables and label each
monomial by a class on its support. Multiply labels on disjoint
supports by union of representatives, a well-defined associative
operation. In $Z$ and in the numerator label each nonempty
selection by its one-part partition. The quotient produces
exactly the operators above. In the two side variables write the
signed polynomials as $A_i-B_i$, with $B_i$ including the variable
at $v$. Under restriction of labels the joined polynomial is
$A_1A_2-B_1B_2$, since the sign at $v$ is counted twice in
the product. Its inverse is
$$
 A_1^{-1}A_2^{-1}+(B_1/A_1^2)(B_2/A_2^2).
$$
These are precisely the two products of the side inverses with
matching presence of $v$. The numerator also keeps matching
selections at $v$. Thus for the full coefficient the two selected
bits must match and the coefficients multiply, as claimed.
The join sends Pauli products to Pauli products up to scale,
or to zero. Isolates give $I+K_i$, and on an edge the two
classes give $I+K_iK_j$ and $2I+K_i+K_j$. This proves the
reduction to blocks.

## Cancelling a positive part

There is also a direct construction within a class. Split every
part into its connected components, obtaining a partition $p$.
Make a graph $D_p$ on its parts by drawing an edge whenever there
is at least one edge between them. Put
$$
 L(p)=\sum_{\omega}\prod_{S\text{ a sink of }\omega}(I-W_S),
 \qquad \epsilon(p)=\prod_{S\in p}(-h_S)
$$
with the sum over acyclic orientations of $D_p$. Then
$$
                   P_C=\sum_{p\in C\text{ with connected parts}}
                            \epsilon(p)L(p).
$$
Each $L(p)$ has a Pauli preparation since sinks are pairwise
nonadjacent. To prove the identity, group the original partitions
by $p$. They are precisely the ways of grouping its parts into
independent sets in $D_p$. In the reciprocal, an ordered list of
nonempty independent sets partitioning a graph has weight
$(-1)^{m-r}$ after removing the common signs, where $m$ is the
number of vertices and $r$ the length of the list. Their sum is
the number of acyclic orientations. Indeed grouping by the last
set gives the recurrence with weight $(-1)^{|S|-1}$ for deleting
a nonempty independent set $S$. This is inclusion-exclusion on
the nonempty sink set, starting at one on the empty graph.
For a specified independent set taken in the numerator the
remaining count is the number of orientations with at least
those sinks, by directing their incident edges inwards. Its
operator factor after removing the common signs is the product
of $-W_S$ on the chosen parts. Summing over these choices gives
the displayed identity.

Suppose only one connected set $B$ of positive sign occurs as
a part. Every negative term has $B$ as a part. Split $B=X\sqcup Y$
by a nontrivial even cut, available by the binary cycle-space
argument for bipartite graphs. Split $X,Y$ into their connected
components. Every new part has negative sign by hypothesis.
Thus the resulting partition $q$ has positive weight, and
different $p$ containing $B$ give different $q$ by recombination.

We show that $L(q)-L(p)$ has a Pauli preparation. Fix an
orientation downstairs on $D_p$. Orient all exterior edges
upstairs on $D_q$ accordingly, including all edges touching the
parts of $B$ from outside. The graph on the new parts is
connected, and any acyclic orientation inside it works. The
result is acyclic by contraction, and different downstairs
orientations use disjoint lists. Exterior sinks stay the same.

If $B$ is not a sink, choose an internal orientation with
unique sink at a part having an outgoing exterior edge. Order
by decreasing distance to this part, breaking ties arbitrarily.
This gives the identical sink product. If $B$ is a sink, take
one internal orientation for each possible unique sink. Suppress
the common exterior factors. We have to prepare
$$
 \sum_{J\text{ new}}(I-W_J)-(I-W_B).
$$
On the components of $X$ alone the corresponding sum dominates
$I-W_X$ in the Pauli product cone. In their common product basis
the difference is twice the number of negative signs minus twice
its parity. The same holds on $Y$. The remaining difference is
$(I-W_X)(I-W_Y)$ since the cut is even. Exterior sinks have no
edges to $B$, so all the products can be restored. Unused
orientations contribute positive columns. With no positive part
there is nothing to cancel. This proves the last reduction.

There is a useful quantitative version. For any $p$ with
$\epsilon(p)=-1$, split any one part $B$ by an even cut and
then into connected pieces. If the number of pieces is even
the resulting $q$ has positive weight, because the signs
multiply across the cut. Let $u$ be the minimum over the new
pieces of the number of acyclic internal orientations with
that piece as unique sink. The proof gives a preparation of
$L(q)/u-L(p)$. Indeed use $u$ distinct choices for each
prescribed sink, and average the $u$ copies of the argument.
Thus each negative partition can distribute a unit of demand
over its splits, charging a fraction $w$ at cost $w/u$ to
the receiving partition. It suffices that every positive
partition receives total cost at most one.

For example, in the singleton class of $K_{2,3}$ the negative
partitions with connected parts are the three squares with the
remaining vertex single. Each has to use the same partition
into singletons. A square has three acyclic orientations for
each prescribed unique sink, so the total cost is exactly one.
Indeed the source can be any of the other three sites, with
both arcs directed to the sink. For $K_{2,4}$ the six squares
alone cost two at that partition. The finite check still gives
a preparation of the class as a whole.

## Formalization

Written proof and exact integer verification, without Lean formalization.
Compile the [partition enumeration](partition_classes.cpp) with C++17
and run the [checker](partition_classes_check.py) with assertions enabled.

    g++ -std=c++17 -O3 partition_classes.cpp -o /tmp/pclass
    python3 -B partition_classes_check.py /tmp/pclass

For each order the enumeration precomputes the merges of set
partitions. For each graph it keeps the legal merges, finds
components by union and find, and accumulates a bit for each
pair occurring in one part. Only classes with all bits set need
direct certificates. Every row entry has absolute value at most
$115975\cdot9!$, within signed 64-bit arithmetic. The checker
tests the signed subgroup, local commutation and the full
coefficient sum of each preparation. Through eight vertices a
second enumeration builds partitions by inserting one vertex
at a time, traverses the explicit move graph and checks the
classes against all replicas by reciprocal convolution.
Through seven vertices it also verifies the sink formula by
orienting the edges in every linear order and removing duplicates.

| Order | Blocks | Classes | Covering | Verified terms |
|---:|---:|---:|---:|---:|
| 4 | 1 | 11 | 1 | 7 |
| 5 | 1 | 28 | 2 | 23 |
| 6 | 5 | 375 | 9 | 127 |
| 7 | 8 | 1,783 | 16 | 410 |
| 8 | 42 | 25,699 | 136 | 4,483 |
| 9 | 146 | 266,679 | 627 | 30,833 |
| 10 | 956 | 5,297,966 | 6,752 | 461,559 |
