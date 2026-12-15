# Replacing an edge by a graph

Take a cube and glue another cube to it along an edge. Keep
going, each time choosing any edge of the graph already built.
Finally delete any edges and vertices. The colour partial
transpose decides full separability on every graph obtained
this way under independent phase flips. The cubes can even be replaced by
arbitrary bipartite graphs on eight vertices.

The reason is a local rule with two possible smaller graphs.
In one, the two attachment vertices are adjacent. In the other,
they are not. The rule keeps track of the terms selecting
both vertices, which is essential when the graph on the far
side of the attachment is unknown.

**Theorem.** Let $f,g$ have opposite colours in a bipartite
graph $G$. Let $B$ be a component of $G-\{f,g\}$ of order at
most six. Suppose every induced subgraph of $G-B$, with either
choice of the edge $fg$, has a squarefree Pauli preparation.
Then every induced subgraph of $G$ has one.

In particular start with any bipartite graph all of whose
subgraphs have such preparations, for example any bipartite
graph on at most twelve vertices. Repeatedly attach a bipartite
graph of order at most eight along an existing edge, identifying
only the ends and the edge. Every subgraph of the result has
a preparation. Indeed handle the last attachment first, removing
its surviving components one at a time. The old graph admits
either edge choice since the edge was present before attachment.
A missing endpoint leaves at most a one-vertex join.
The [simplex expansion](squarefree.md) and [local theorem](local-separability.md)
give the global and local equivalences for independent phase flips.

## Five tables for a branch

Let $A,D$ be the neighbours in $B$ of $f,g$ respectively. Put
$r=R_A$, $s=R_D$ and $c=R_{A\triangle D}$ on $B$. In the notation
of the [two-vertex rate](two-hub-rate.md), form five tables
$$
 (M,C,X,Y,Z)=[z_B](rs,c,s,r,1)F_B .
$$
Each table lists stabilizer coefficients indexed by subsets of $B$.
Use primes for the same tables on $L=G-(B\cup\{f,g\})$.
No connectivity is needed for this calculation. Write $e$ for
the bit of the edge $fg$. The four tables for $Q_G$ in order
of endpoint selections $00,10,01,11$ are
$$
 (2M\otimes M'-(-1)^e C\otimes C',\quad
    X\otimes X',\quad Y\otimes Y',\quad Z\otimes Z').
$$
Indeed the signed polynomial divided by $Z_B Z_L$ is
$1-z_f rr'-z_g ss'+(-1)^e z_f z_g cc'$,
where the primed ratios are on $L$. Invert modulo squares
and extract both endpoint variables. Tensor products here
concern coefficients. The generators still carry all the
neighbouring Pauli $Z$ factors.

## A sufficient test of any order

A Pauli column is a character on a subgroup of stabilizer labels
that commute site by site, extended by zero. Its coefficient at
the empty selection is one. Write it as $(m,x,y,z)$ in the four
endpoint sectors on the graph with internal vertices $B$.
Use either of the following contributions to the five tables.

* Choose a bit $b$. From any Pauli column with edge bit $b$
  take $(m,(-1)^b m,x,y,z)$.
* Take $(m,0,x,y,0)$ whenever both $(m,x,0,0)$ and
  $(m,0,y,0)$ are nonnegative sums of Pauli columns.
  They must have exactly the same diagonal table $m$.
  In each sum restrict every column to labels omitting the
  unused endpoint. This keeps the sum unchanged, since the
  discarded sectors already sum to zero. The edge bit is now
  immaterial in either sum.

A nonnegative sum giving all five tables proves the replacement
rule at full degree. This is a linear program, since in the second
case we may simply match two sums on their first tables.

**Proof of the test.** For the first contribution take a
preparation on $L$ with endpoints and edge bit $e\oplus b$.
Pair the local column with each column there, keeping exactly
the pairs of labels whose two endpoint bits agree. Multiply
the character values. The result is again a character on a
subgroup. The map from matching pairs to global labels is
injective.

To see local commutation, the $X$ bit of a stabilizer at a
vertex is its selection bit. The $Z$ bit is the parity of its
selected neighbours. The internal sites are unchanged. At
either endpoint the $X$ bits agree and the $Z$ bits add
modulo two, since the two local edge bits add to $e$.
Consequently the local commutator exponents add as well.
This proves that the paired column is valid on $G$. The
first table is now $m\otimes(2M'-(-1)^{e\oplus b}C')$,
exactly as required, and the three other tables match separately.

For the second contribution use the two preparations on $B$
separately. Pair the first with $(M',X',0,0)$ and the second
with $(M',0,Y',0)$ on the other side. Both are available.
Indeed the first is the full coefficient on $L$ of
$$
                   s'(r'+K_f)F_L
$$
with the generators dressed at the endpoints. Apart from
$s'$ this is the coefficient of $z_f$ after deleting $g$.
The scalar $s'$ is nonnegative coefficientwise, so only
induced preparations with $g$ absent are needed. Dressing
at omitted vertices preserves the Pauli columns, since those
vertices use only the computational axis. Interchange the
ends for the other preparation. The two pairings give
$2m\otimes M'$ on the diagonal and exactly the two required
single selections. This proves the test.

## Why two preparations can be necessary

Even the path $f,u,v,g$ needs the second kind of contribution.
In internal order $\varnothing,u,v,uv$ the tables are
$$
\begin{aligned}
 M&=(19,3,3,1),& C&=(11,3,3,1),\\
 X&=(9,3,1,1),& Y&=(9,1,3,1),& Z&=(3,1,1,1).
\end{aligned}
$$
Every contribution of the first kind satisfies
$$
 m_\varnothing-m_u-m_{uv}-x_\varnothing-x_u
                   -y_v-y_{uv}+z_v-z_{uv}\ge0 .
$$
Indeed the eight nonconstant terms have labels
$u,uv,f,fu,gv,guv,fgv,fguv$. For either edge bit the
only pairs that can commute site by site are within
$\{f,gv,fgv\}$, and even those require bit zero.
This follows by comparing the selection and neighbour
parity bits at each vertex. A subgroup containing two
of the three contains all three. Their contribution
including the constant is then $(1-x_\varnothing)(1-y_v)$.
With at most one nonconstant term the bound is immediate.
The displayed tables give $-1$.

## Parallel composition

If two branches pass, their disjoint union with the same
endpoints passes. Each of the five new tables is the tensor
product of the two corresponding old tables. Two contributions of the first
kind pair with edge bit the sum of their bits. If either is
of the second kind the product has $C=Z=0$. To supply the
first of its two preparations, restrict both columns or sums
to labels omitting $g$ and pair them. To supply the other,
omit $f$ instead. The common diagonal is the product of the
two diagonal tables. This proves the assertion even when
the number of branches is unbounded.

## The finite step

If one contact set is empty, glue at the other endpoint or
take a disjoint product. The small piece has at most seven
vertices. Otherwise the test passes for every connected
branch through six vertices. The counts by branch order
$2,3,4,5,6$ are $1,4,19,104,639$, respectively.

Use the same enumeration of connected graphs with two ordered
nonempty contact sets as in the [two-vertex rate](two-hub-rate.md),
retaining opposite colours. For each branch search over signed
subgroups. In the second contribution record the difference
of the two diagonal tables as a sixth table with target zero,
counting only the first diagonal in $M$. The checker recovers
rational weights, checks every used subgroup and character
against the adjacency matrix with the indicated edge bit,
and sums all six tables exactly. It also recomputes $Q$ by
reciprocal convolution with both edge choices.

Applying the test on each surviving component proves the
induced assertion by induction on the number of surviving
internal vertices. When a component is removed, either edge
choice is allowed by the same induction hypothesis.

## The unrestricted question

A smallest failure of squarefree Pauli preparation cannot
have an opposite-colour pair whose deletion leaves a component
of order at most six. More generally, in such a failure the
five-table test must fail on every component left by deleting
any opposite-colour pair. For a component meeting just one
endpoint use the block rule instead. Thus a positive answer
to the following question suffices. In every two-connected
bipartite graph of order at least thirteen, is there some
opposite-colour pair and some component for which the test
passes? A negative answer would still leave other product
preparations available.

The [ordered partition argument](price-replacement.md)
extends this rule to the priced tables of any other edge.

The [same-colour replacement rule](same-colour.md)
allows any bipartite piece of order at most eight in place
of a two-edge path with an internal site of degree two.

## Formalization

Written proof with a computer-assisted finite step. No Lean
formalization. Run the [checker](edge_replacement_check.py) with
SciPy installed and assertions enabled.

```sh
python3 -B Applications/QuantumChannels/algorithms/edge_replacement_check.py
```

The run verified 767 cases, with 16, 144, 1,357, 15,541
and 195,123 active columns respectively over the five orders.
The candidate search need not enumerate every subgroup. Only
the nonnegative rational sums it produces enter the proof.
