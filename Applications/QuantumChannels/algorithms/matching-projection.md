# Any number of disjoint missed edges

On a twelve-cycle, 322 selections meet every edge and 660 miss
exactly one. Allowing any number of misses, provided no two
share an endpoint, brings the total to 1,499. All these
expectations can be reproduced by the same fully separable
state, even on graphs of arbitrary size.

**Theorem.** Take any point of the squarefree simplex on any
bipartite graph. There is a fully separable graph-diagonal
state with the same all-minus evaluation after colour transpose
and the same expectation of every $K_S$ for which the edges
missed by $S$ form a matching within each block.
In particular this holds for independent noise passing
the colour test.

Thus any witness of hidden entanglement in this family must
use information beyond these data. Within the stabilizer
coordinates it would have to probe selections missing two
incident edges in a single block, even after allowing an
arbitrary multiple of the all-minus functional.

The new ingredient is that we can supply each requested
coefficient in isolation. The other coefficients changed by
this operation are confined to smaller selections. We work
directly with the squarefree operator, allowing the transverse
axes to vary between columns.

The [star construction](star-projection.md) preserves all these
expectations and also handles overlapping missed edges when they
form stars and the selection is connected and dominating.

## One coefficient at a time

Assume first that the minimum degree is at least two. Call
$S$ requested if $G[V-S]$ has maximum degree at most one.
In particular the empty selection is outside the request.
This definition uses the whole graph until the final joining
step. Write $h_S=(-1)^{|S|+e(S)}$, $W_S=h_SK_S$ and use
addition for symmetric difference.

**Lemma.** For each requested $S$, at most
$$
             f(|S|),\qquad f(m)=\max\{1,3(\lfloor m/2\rfloor-1)\}
$$
unit Pauli columns suffice to give coefficient one on $K_S$
and zero on every other request. Each has zero all-minus
evaluation, uses at most two generators and selects only
subsets of $S$. The algorithm takes $O(n^4)$ bit operations
on an $n$-vertex graph with its adjacency matrix given.

**Proof.** If $h_S=-1$ use $I-W_S$. For $h_S=1$ we must
supply $+W_S$. Whenever $P=A+B$ for two distinct nonempty
locally commuting selections, use
$$
                  (I+W_P)(I-W_A)=I+W_P-W_A-W_B .
$$
This costs one column and leaves us to supply $+W_A$ or
$+W_B$ only for sides that are requested. A column here is
positive in a product basis, and its identity coefficient is
one. Local commutation makes the signs multiplicative.

Two observations will be used repeatedly.

* A selection inducing a matching and isolates, with at
  least two components, can be supplied with a plus sign
  in the $W$ basis at cost at most one. Split off one
  component. Both sides are outside the request. Indeed the
  complement of either side contains a whole component of the
  selection together with all its exterior neighbours. A
  singleton has at least two such neighbours, and each endpoint
  of an edge has at least one.
* Suppose $S=T\sqcup D$ is an even cut, meaning that every
  vertex has even crossing degree, and $T$ is requested. Then
  $D$ induces a matching and isolates. Every vertex of $D$
  has at most one neighbour outside $T$, hence at least two
  neighbours in $T$ by parity and minimum degree. Every
  neighbour in $T$ of a vertex of $D$ must see another vertex
  of $D$ in the same colour. In particular $|T|,|D|\ge2$,
  and $D$ cannot be just a single edge. These observations
  apply to an even cut of any subset of $V$.

Take a nontrivial even cut of $S$, which exists by the
alternating form on the cycle space for positive sign.
If neither side is requested, one column suffices. If both
are requested each can be supplied by the first observation.
Otherwise let $T$ be the requested side. If $h_T=1$, recurse
on $T$. This leaves the case
$$
                      h_T=h_D=-1 .
$$
Here $D$ has an odd number of components, at least three.
Also $|T|\ge3$ since two vertices of opposite colours could
not supply the two neighbours, and two of the same colour
would have positive sign.

## When a second cut is available

Suppose $T$ itself has an even cut $F\sqcup E$. If neither
side is requested, supply $+W_T$ by this cut. Otherwise take
$F$ requested. The graph induced on $E\cup D$ has maximum
degree at most one. Each vertex of $E$ sees $D$ evenly by the
original cut, so there are no edges between $E$ and $D$.

If $h_F=1$, apply both cuts, supply $+W_E$ if needed by the
first observation and recurse on $F$. Otherwise $h_E=1$.
Use the even cut of $S$ into $E$ and $F\cup D$ instead.
Its sides have positive sign. Supply $+W_E$ as before and
recurse on $F\cup D$ if requested. In either case there is
at most one recursive call, dropping at least two sites.

## Two overlapping ways to split

Suppose now that $T$ has no nontrivial even cut. Its binary
Laplacian $L_T$ has only the constant vectors in its kernel,
so its image is the even words. Write $M$ for adjacency
from $D$ into $T$. Split $D=Z\sqcup Z'$ into two nonempty
unions of components. We can solve
$$
                   L_T x=M{\bf1}_Z=M{\bf1}_{Z'} .
$$
Indeed the two right sides agree by evenness at $T$, and
each column of $M$ has even weight. Write $X$ for the
support of $x$.

For either $J=Z,Z'$ the two selections
$$
                       X\cup J,\qquad (T-X)\cup J
$$
add to $T$ and commute locally. To see this, check the first
against $T$. On $T$ the local commutation condition is the
displayed Laplacian equation. Outside $T$ it is even incidence
from $J$ into $T$ at each site of $J$.

Each pair has one positive and one negative sign since
$h_T=-1$. Switching $J$ reverses both signs. Indeed
$h_{X\cup Z}h_{X\cup Z'}=h_D$ since no edge joins $Z$ to
$Z'$ and $X$ sees $D$ evenly. Consequently the two negative
sides, one from each pair, partition $S$. If either is outside
the request, use its pair. Otherwise each negative side
induces a matching and isolates, being contained in the
complement of the other. At least one has size at least
three and can be supplied by the first observation.
Use that pair.

This supplies $+W_T$ with at most one further recursive
call, on the positive side of the chosen pair. If $X$ is
nonempty and proper, this side omits at least one site of
$T$ and one of $D$. Otherwise both $Z$ and $Z'$ meet $T$
evenly at every vertex of $T$. Neither can be a singleton
by the neighbour condition on $D$. Thus again at least two
sites are lost.

Each step costs at most three columns before recursion. Below
four sites one column suffices. At four or five sites at most
three suffice, since the two-negative-sign case needs at least
six sites. This proves the bound. Even cuts are found as
nonconstant vectors in binary Laplacian kernels. A constant
number of eliminations and tests of induced degrees per step
gives the stated complexity.
$\square$

## The price in trace

For a two-connected graph on $n$ sites, each requested term
of $Q_G$ has coefficient $3^{e(V-S)}$ by multiplicativity of
the reciprocal over the omitted edges and isolates. Use the
lemma with these weights. We check that the total identity
coefficient is at most $b(V)$, so the remaining amount can be
filled by $I-W_i$ at any singleton. A singleton is outside
the request, since another site of its colour retains all its
neighbours.

Here is a uniform estimate. For any bipartite graph $H$ let
$$
       F(H)=\sum_{U:\ \Delta(H[U])\le1}3^{e(U)},\qquad r=\sqrt6 .
$$
Then $F(H)\le r^{|H|}$, improving to
$F(H)\le(2/3)r^{|H|}$ at minimum degree at least two.
Indeed isolates and isolated edges give factors two and six.
Otherwise take a vertex $v$ of minimum degree $d$ and use
closed neighbourhoods. Counting omission, isolated inclusion
and inclusion with just one neighbour gives
$$
 F(H)=F(H-v)+F(H-N[v])+3\sum_{w\sim v}F(H-(N[v]\cup N[w])) .
$$
For a leaf the neighbour has degree at least two, so the
normalized induction bound is $r^{-1}+r^{-2}+3r^{-3}<1$.
For $d\ge2$ use bipartiteness to get
$r^{-1}+r^{-d-1}+3d\,r^{-2d}\le r^{-1}+r^{-3}+6r^{-4}<2/3$.

Take a cycle of length $l$ and extend it to a spanning
unicyclic subgraph. Edge monotonicity and the cycle formula
give
$$
        b(V)\ge (3^l-2^{l+1})3^{n-l}\ge49\cdot3^{n-4}.
$$
For $n\ge10$ the cost is bounded above by
$$
 \frac23 f(n-4)r^n+
          6\left(1+n+3\binom n2+3\binom n3\right)
             \le 49\cdot3^{n-4}.
$$
Indeed only omissions of at most three sites need an increase
over $f(n-4)$, at most six per unit of weight. Check the last
inequality at ten and eleven. Both summands grow by a factor
at most nine on adding two sites, since $f(n-4)\ge6$.
For orders four through nine the exact check below verifies
the trace directly.

Finally join the preparations at articulation sites, using
the full tables at bridges and isolates. A requested selection
restricts to a request on each block since it misses only
disjoint edges there. Use the simplex expansion on induced
graphs as in the [one-edge construction](next-layer.md).
Every induced block is contained in an original block.
The trace and the all-minus evaluation are preserved, proving
the theorem.

## Formalization

Written proof without Lean verification. The
[checker](matching_projection_check.py) expands each column
of the [algorithm](matching_projection.py) and checks the
other requested entries vanish separately for each input term.
It verifies 235,594 requests on all 1,159 two-connected bipartite
graphs through ten sites, as well as the total weights and
the all-minus evaluations. Three additional labellings exercise
the two choices of overlap and the alternative second cuts.
On the twelve-cycle it checks 1,499 requests using 1,501
columns before multiplicities and trace padding.

Run `python3 -B matching_projection_check.py` in this directory.
