# Two marked vertices and a hub of arbitrary degree

A cycle with a path attached has positive sign and a vertex
of odd degree on the cycle. The [reconnection rule](reconnecting-paths.md)
for cycles leaves this case open. We will treat the attached
path as a single unit. The same construction works when many
cycles meet at one vertex.

As before a partition class marks the vertices of odd degree
inside their parts. A preparation is a nonnegative sum of
operators diagonal in Pauli product bases.

**Theorem.** Each partition class has a preparation under
either of the following hypotheses on a bipartite graph.

1. Every degree is at most three and at most three vertices
   of degree three are marked.
2. Outside one vertex every degree is at most three and
   every marked vertex has degree at most two.

The conclusion holds also for the sum $R_a$ over all classes
of each indicated pattern. In particular a smallest failing
class among graphs of maximum degree three would need at
least four marked vertices, all of degree three.

The [three-family comparison](three-families.md) allows
four marks of degree three and treats two exceptional
vertices of arbitrary degree.

## Comparing two sets of ends

Work on a graph of maximum degree three in squarefree variables.
Use $H=H_0$ for the signed polynomial of selections with even
internal degrees and $H_A$ for the polynomial requiring odd
degree precisely at selected sites in $A$. Let $P,T$ be two
sets of possible ends, all of degree at most two, with sites
in both of degree at most one. Fix permitted pairs within
each set. Write $L_P,L_T$ for the respective path restrictions
of $H_P,H_T$ as in the reconnection rule.

Put $M=P\triangle T$. In $H_M$ impose both lists on paths
whose ends come from the same set, permitting every path
between $P-T$ and $T-P$. Call the result $L_M$.
The sites in $P\cap T$ can appear only as isolates.
Then coefficientwise
$$
 0\le \frac{L_M((-1)^T z)}{H}
    \le \frac{L_P}{H}\frac{L_T}{H}.                         \tag{1}
$$
The first inequality survives even if we retain only specified
families of mixed paths, counting an isolate in $P\cap T$
as a mixed path of one vertex. The choice may depend on the
whole mixed family. Discarding families decreases the quotient.

Indeed after reversing signs on $T$ each mixed path has
positive weight. Fix the whole family and remove its closed
neighbourhood. Forbid all remaining mixed paths and delete
unused sites of $P\cap T$. What remains is an ordinary path
restriction on an induced subgraph. Its ratio to $H$ is
nonnegative by the restricted logarithm comparison. This proves
the first inequality and the assertion about discarding families.

For the upper bound start without pair restrictions. Then
$$
 H_M((-1)^T z)H=H_P H_T
$$
by $H_A=Z(z/2)Z_A(z/2)$. Now remove forbidden paths one
at a time, on the corresponding side and in $L_M$ whenever
applicable. Induct on the number removed, simultaneously on
all induced subgraphs. Suppose we remove a path $Q$ on the
$T$ side. Writing $J$ for the complement of its closed
neighbourhood, the increase in $L_T$ is $z_Q L_T|_J$.
If the path is present in $L_M$, it also has negative sign
after reversal, since it has two ends in $T$ and no internal
site in $T$. The increase on the left of (1) is therefore
$$
 z_Q\frac{H|_J}{H}\,
       \frac{L_M((-1)^T z)|_J}{H|_J}
 \le z_Q\frac{H|_J}{H}\,
       \frac{L_T|_J}{H|_J}\frac{L_P|_J}{H|_J}.
$$
The last factor is bounded by $L_P/H$ since restriction
drops terms of a nonnegative series. The right side of (1)
thus increases by at least as much. If the path is absent
on the left there is nothing to pay. The same proof removes
a path on the $P$ side, with zero sites in $T$ whenever
it is present on the left. Here one uses the degree bound
on $P\cap T$ to exclude such a site from the interior.
For clarity one may forbid individual induced paths throughout
this argument. The restricted logarithm proof deletes individual
path vertices of the auxiliary graph, so applies verbatim.

## Cycles meeting a connected set

Let $B$ be a connected induced set of sign $h_B=-1$, with
all vertices outside $B$ of degree at most three in the
whole bipartite graph. Recall that $h_B=(-1)^{|B|+e(B)}$
and $K_S$ denotes a product of graph stabilizer generators.
Put $U=V-B$. For each exterior site with
exactly one neighbour in $B$, use that neighbour as its
label if it belongs to a prescribed set of attachment sites
in $B$. Delete all other sites touching $B$ from the following
polynomial. On the remaining graph form $L_P$ with labelled
sites as ends $P$ and only equal labels permitted to pair.
All unlabelled remaining sites are ordinary. A path with two
equal labels completes a cycle through that site of $B$.

Count two kinds of selections. Without $B$ take any even
selection on $U$. With $B$ take all of $B$ together with
a selection counted by $L_P$. Thus the signed denominator is
$$
                            H_U-z_B L_P ,
$$
where $H_U=H_0(G[U])$. In fact an attached path contributes
its own negative sign since it adds two edges to $B$.
Use the same selections with coefficients $K_S$ for the
numerator. We claim that the full coefficient of this quotient
has a preparation.

Use the previous columns for ordinary cycles and isolates.
For the component containing $B$, let $\mathcal A$ be the
family of attached paths. Write $D_i=I+K_i$ and
$E_A=\sum_{i\in A}D_i$. Use the column
$$
 C_{\mathcal A}=\prod_{A\in\mathcal A}E_A
                     +K_B\prod_{A\in\mathcal A}(I+K_A).
$$
In particular $C_\varnothing=I+K_B$. To see positivity
join the cycle columns to $I+K_B$ at their attachment sites
by the equal-bit map. On a cycle with attachment $v$ its
column is $E_A+K_v(I+K_A)$ using the cycle generators.
Only terms with matching flips survive at $v$. Taking no
flips gives the first product and taking the flips of $K_B$
gives the second. This argument also works for repeated joins
at one site. The preparations dress on omitted computational
bits as usual.

The inverse formula is
$$
 K_B\prod_{A\in\mathcal A} K_A
 =\sum_{\mathcal D\subseteq\mathcal A}
      (-1)^{|\mathcal A|-|\mathcal D|}C_{\mathcal D}
    -\prod_{A\in\mathcal A}(E_A-I).                         \tag{2}
$$
It follows by expanding the two products. It remains to
check nonnegativity of the resulting column weights.

## When the output keeps the connected set

Use the first term of (2). The output retains some attached
paths in full. Every other attached path disappears with a
minus sign. On the complement of the output keep ordinary
sites with no output neighbour. A site with exactly one
output neighbour is also usable if that neighbour is an
attachment site of $B$ or an ordinary output isolate. Tag
it by that neighbour. Delete the rest. The numerator for
this column weight counts precisely the restricted paths
with matching tags, ordinary cycles and ordinary isolates.
A tag in $B$ may be used several times. An ordinary isolate
can be used only once by the degree bound. The denominator
on the complement is just its even polynomial, so the
restricted logarithm comparison proves the claim.

## When the output omits the connected set

Let $S\subseteq U$ be the output and $W=U-S$. For input
omitting $B$, ordinary reconnection gives $L_T$, where
$T$ consists of the sites tagged by isolates in $S$.
Use the original deletion rule, ignoring neighbours in $B$.
Write $H_W=H_0(G[W])$ and $L_P|_W$ for the restriction of
the attachment polynomial. To take $z_B$ from the reciprocal
we use $(H_U-z_B L_P)^{-1}=1/H_U+z_B L_P/H_U^2$.
The positive contribution is therefore the full coefficient
on $W$ of
$$
                 \frac{L_T}{H_W}\frac{L_P|_W}{H_W}.         \tag{3}
$$

For input containing $B$ we must use the last product in
(2). Each attached path can leave at most one isolate.
No output cycle may touch $B$. Each output isolate
touching $B$ must have exactly one neighbour there, a
permitted attachment site. If either condition fails this
contribution is zero. Otherwise restrict $W$ to the
sites $J$ surviving both deletion rules. A site tagged on
both sides has remaining degree at most one. Use (1) there
with the restricted tags $P,T$.

To describe the numerator, keep the ordinary components
and the paths with both ends on the same side. The latter
restore either an ordinary cycle through an output isolate
or a discarded cycle attached to $B$. Each mixed path joins
a labelled attachment site to an output isolate. A site
with both tags gives a connection of length two. Include
also the direct edges between $B$ and the output isolates.
At each isolate require either no connections or exactly
two to the same attachment site. This rule depends only
on the mixed family and the fixed direct edges.

Indeed two such connections restore an attached cycle
leaving that isolate in (2). Degree at most three prevents
the isolate from also supporting a path with two ends tagged
by it. All other possible contacts were excluded by deletion
or by the component rule. Conversely deleting the retained
isolate from each such attached path gives precisely these
connections. This is a bijection.

Apart from the leading minus in (2), a discarded attached
path contributes a minus and one leaving an isolate contributes
a plus. These are exactly the signs after reversing $T$ in
$L_M$. A path with two ends of the same type keeps its
negative sign. Every mixed path now contributes positively,
including one-vertex paths, and direct edges need no factor.
Thus the term to subtract, divided by $H_W$, is bounded
coefficientwise by
$$
 \frac{H_J}{H_W}\frac{L_T|_J}{H_J}\frac{L_P|_J}{H_J}
 \le \frac{L_T}{H_W}\frac{L_P|_W}{H_W}.
$$
For the last inequality compare logarithms. On $J$ they
agree. For each support meeting $W-J$, at least one of
the two deletion rules excludes a vertex of that support.
The corresponding logarithm on the right contributes the
full coefficient of $-\log H_W$ and the other contributes
a nonnegative coefficient. This pays for $H_J/H_W$.
Thus (3) covers the subtracted term.

## Applying the construction

For a single hub of arbitrary degree take $B$ to consist
of the hub and allow attachments there. Any even selection
containing the hub consists of precisely the indicated
components. Indeed removing the hub leaves its selected
neighbours of degree one and all other selected vertices
of degree zero or two. This proves the zero-pattern claim.

Now suppose all degrees are at most three with just two
marks $x,y$. In every contributing partition they lie in
the same connected component of one part, by parity.
In that component each other vertex has degree two.
Following the chains of degree-two vertices gives either
a unique path between the marks, with at most one cycle
attached at each end, or three internally disjoint paths
between the marks. Indeed the only possible branching
vertices are $x,y$, both of odd degree at most three.

In the first case use the unique path as $B$ and allow
attachments only at its two ends. In the second take the
whole three-path component as $B$ and allow no attachments.
In each case $B$ is induced and has negative sign, since
its number of independent cycles is zero or two. Each
choice gives precisely the quotient above. To check this,
expand in partitions. Exactly one selection contains $B$
and all others are even. The possible selections containing
$B$ are exactly those with the specified path or three-path
component after deleting the attached cycles. In the latter
case there are no cycles to delete.

All partitions for one choice belong to the same class.
Split disconnected parts freely. Each attached cycle can
be removed by an even cut, keeping the attachment site and
the rest of $B$ together and splitting off the opposite
colour of the cycle. Its remaining vertices outside $B$
then split freely. This leaves the partition into $B$ and
singletons. Different choices may give the same class.
Summing their preparations proves the claim class by class.

Finally take a smallest failure under either hypothesis.
A split at a cut vertex can change the mark there. If its
degree was at most three it now has degree at most two on
each side. If it was larger it can remain the exceptional
vertex. The missing-pair reduction restricts the pattern and
cannot increase degrees. Thus every mark in a smallest
failure has degree at least three by the degree-two argument.
In the first case there are at most three marks, hence zero
or two by parity. In the second case at most one vertex
can be marked, hence none. These are the cases just proved.

## Formalization

Written proof, without Lean formalization. Run the
[integer checks](hub_bouquets_check.py) with assertions enabled.

    python3 -B hub_bouquets_check.py

On all 96 two-connected bipartite graphs through ten vertices
with exactly one degree above three the check reconstructs
the zero pattern from 10,280 column weights, evaluating the
mixed family condition by parity at each output isolate.
It also tests 719 choices of two cubic marks on representatives
of blocks of maximum degree three through ten vertices.
It separates 2,000 path contributions and 334 three-path
contributions, inverts the joined columns with integers,
and compares the sum with direct replica inversion.
