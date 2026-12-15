# Four marks, two hubs and three families of paths

Two pairs of marked vertices may share a cycle. To prepare
a column that omits both pairs we have to pay for three
interactions at once. The third participant is the set of
vertices retained in the column. The three subtractions can
exceed the two positive terms available. The calculation below
identifies exactly what the joint selection gives back.

As in the [partition expansion](partition-classes.md), a mark
means odd degree inside a vertex's own part. We work on
bipartite graphs, with $K_S$ the product of the graph
stabilizers on $S$ and $h_S=(-1)^{|S|+e(S)}$. A preparation
is a nonnegative sum of operators diagonal in Pauli product
bases.

**Theorem.** Every partition class has a preparation under
either hypothesis.

1. All degrees are at most three and at most five vertices
   of degree three are marked.
2. Outside two exceptional vertices all degrees are at most
   three and all marked vertices have degree at most two.

Consequently the corresponding replicas $R_a$ have preparations.
A smallest failing class among graphs of maximum degree three
would require at least six marks. For the zero pattern alone
one needs at least three vertices of degree above three.

The [four-index comparison](three-hubs.md) extends the
second assertion to three exceptional vertices.

## The three families

Use squarefree variables. On an exterior graph of maximum
degree three write $H=H_0$ for the signed polynomial of even
selections, and $H_A$ for selections with odd degree precisely
at selected vertices in $A$. Recall
$$
 -\log H_A=\sum_{X\ne\varnothing,\ |X\cap A|\ {\rm even}}
                  g(X)z_X,\qquad g(X)\ge0 .
$$
Take three sets of ends $P_1,P_2,P_3$. A site belonging to
$r$ sets has degree at most $3-r$. We may also delete sites
separately for each index. When using several indices, apply
all their deletions. Denominators always use the original $H$.

For a subset of indices use $H_A$ on the surviving sites
with $A$ the symmetric difference of their sets. A selected
site carrying one index is a path end, one carrying two
indices can only be an isolate, and one carrying three cannot
occur. Call a path with ends of the same index pure and
allow any list of pure paths at each index. A path with ends
of different indices is a link. An isolate carrying two
indices is also a link between them. All remaining components
are ordinary isolates and ordinary cycles.

For each pair $ij$ include a fixed number of direct links
with no exterior vertices. Call the links between two indices,
including direct links, their family. Allow any specified
list of even families for each pair, where even refers to
the total number of links. The empty family may be excluded.
All these choices are fixed independently of the pure paths.

Use the following ratios, always dividing by $H$.

* $p_i$ counts selections for $i$ alone with their original signs.
* $D_{ij}$ counts selections for $i,j$ with an allowed family.
  Give every link positive sign. All other components retain
  their signs.
* $E$ uses all three indices. Count every selection in which
  all three families are allowed, and subtract every selection
  in which all three families have odd size. Give the links
  positive sign before this subtraction. Other selections
  contribute zero.

The two-set comparison gives $0\le D_{ij}\le p_i p_j$.
It applies with separate deletions by the logarithm comparison
in the [hub construction](hub-bouquets.md). We claim
$$
  2p_1p_2p_3-D_{12}p_3-D_{13}p_2-D_{23}p_1+E\ \ge\ 0         \tag{1}
$$
coefficientwise. Any subset of the subtracted odd families
in $E$ may be omitted. Indeed for fixed link families the
remaining pure paths and ordinary components have a nonnegative
ratio to $H$ by the restricted logarithm comparison. Remove
the closed neighbourhood of the chosen paths and forbid all
further links, deleting unused double contacts.

## Adding auxiliary vertices

First allow every even family. The argument for this step
works for any number of indices. Add one auxiliary vertex
$i$ per index with variable $y_i$, adjacent to the sites
of $P_i$. Join two auxiliary vertices precisely when their
number of direct links is odd. Let $\Phi$ be the signed
polynomial of even selections on this enlarged graph.
Initially allow all pure paths and make no deletions.
The graph need not be bipartite. The identity
$\Phi=Z(z/2,y/2)^2$ in squarefree variables follows by
the same sign cancellation on any graph. Thus $-\log\Phi$
has nonnegative coefficients by the signed logarithm.

Fix the selected auxiliary vertices. An exterior vertex
must have odd exterior degree just when it sees an odd
number of them. Each pure path adds two incidences to
one auxiliary vertex, while each link adds one to each
of its ends. Hence the link degree must be even at each
selected auxiliary vertex. Each link contributes a minus,
including a direct link. Indeed an exterior path has
negative sign and its two edges to the auxiliary vertices
do not change that sign.

We can now impose arbitrary pure path restrictions. Suppose
a path $Q$ of index $i$ is to be forbidden. Let $J$ omit
the closed exterior neighbourhood of $Q$ and all auxiliary
vertices other than $i$ adjacent to $Q$. The index $i$
has exactly two neighbours on $Q$. The terms to remove
are exactly
$$
              -z_Q\big(\Phi|_J-\Phi|_{J-\{i\}}\big).
$$
This identity continues to hold after earlier restrictions
since $Q$ is a whole exterior component. As $z_Q^2=0$,
the increase in the negative logarithm is
$$
 z_Q\frac{\Phi|_J}{\Phi}
       \left(\frac{\Phi|_{J-\{i\}}}{\Phi|_J}-1\right)\ge0 .
$$
Both ratios have nonnegative logarithms by restriction.

Deleting an exterior site for one index forbids the joint
selection of two vertices. This also preserves nonnegativity
of the negative logarithm. Write the truncated polynomial
as $C+uD+vF$ in those variables. The mixed coefficient of
its negative logarithm is $(-D/C)(-F/C)$, a product of
two coefficients from the unchanged single-variable
restrictions. This proves the assertion with all deletions.

Return to three indices. The only simple graphs on three
vertices with every degree even are the empty graph and
the triangle. Thus either all three link counts are even
or all three are odd. Including the signs of the auxiliary
vertices themselves gives
$$
 \Phi/H=1-\sum_i y_i p_i+\sum_{i<j} y_i y_j D_{ij}
                   -y_1y_2y_3 E .
$$
The coefficient of $y_1y_2y_3$ in $-\log\Phi$ is exactly
the left side of (1).

## Excluding even families

Exclude an even family $F$ between 1 and 2. The
loss in the positive part of $E$ is at most the loss in
$D_{12}$ times $p_3$. Here are details of the comparison.
Fix all exterior links of $F$, removing their closed
neighbourhoods and factoring out their monomial. If they
are incompatible with index 3 there is no loss in $E$.
Otherwise the remaining problem for $D_{12}$ has one set
of ends $P_1\triangle P_2$, with only the original pure
paths allowed. Sites in both sets are deleted since they
would give another link. For $E$ they can also be deleted,
since a triple contact cannot be selected. Apply the
two-set comparison to this combined set and $P_3$, allowing
all link families between them for an upper bound. After
restoring the common factor, including the restricted
denominator divided by $H$, this bounds the loss by the
stated product since $p_3$ dominates its restriction.
The odd contribution does not change. Repeating proves (1).

## A preparation with two connected sets

Fix disjoint connected induced sets $A,B$ of negative sign
in the bipartite graph. All vertices outside them have degree
at most three. Treat each set as a unit. When selected it is
taken in full. Specify attachment sites in each unit. In the
exterior a site touching the unit is usable with it only
when it touches exactly one of its vertices, a permitted
attachment site. Tag that exterior site by the vertex it
touches. Permit pure paths only between equal tags, completing
a cycle through the attachment site.

When both units occur use the rules for two indices, counting
all edges between units as direct links. Permit a specified
list of families between the units, subject to the following
conditions.

* At each vertex of either unit the number of incident links
  is even. Each family therefore has even size.
* For the subgraph consisting of the units and their links,
  the one-part partition splits by even cuts into the units
  and the individual exterior vertices of the links. Here
  an even cut means that all crossing degrees are even.

The empty family satisfies the second condition when there
are no direct edges. The list can be empty. With neither
unit present use all even selections in the exterior.

Form the signed polynomial of these selections and the
numerator using $K_S$ for the same selections. We claim
that the full coefficient of their quotient has a preparation.
In fact, if the exterior has even polynomial $H$, the
denominator is
$$
             H(1-z_A p_1-z_B p_2+z_Az_B D_{12}).
$$
Every exterior link has negative sign before accounting for
direct edges, and the total number is even. Contacts to a
unit along a pure path contribute two edges. These facts
give the displayed signs.

For an ordinary isolate use $D_i=I+K_i$ and for an ordinary
cycle use the previous cycle column. For each selected unit
$A$, write $\mathcal A$ for its attached pure paths and put
$$
 E_A=\prod_{Q\in\mathcal A}\sum_{i\in Q}D_i,\qquad
 X_A=K_A\prod_{Q\in\mathcal A}(I+K_Q),\qquad C_A=E_A+X_A .
$$
Use $C_A$ if only $A$ occurs, and similarly for $B$.
For both units let $W$ consist of the exterior vertices
on their links. Use
$$
 C_{AB}=(I+\sum_{i\in W}D_i)E_AE_B+X_AE_B+E_AX_B+X_AX_B K_W .
                                                               \tag{2}
$$
Multiply by the ordinary columns in all cases.

Without attached pure paths, (2) is the sum of $I-h_SK_S$
on the final parts in the even splitting, minus $I-h_SK_S$
on the original set. This difference telescopes. Each split
$S=U\sqcup V$ contributes $(I-h_UK_U)(I-h_VK_V)$, positive
in a product basis by the even cut. Joining the ordinary
cycle columns for the attachments gives (2) by keeping
matching flips at each attachment site, just as for a
single unit. Thus all columns admit preparations.

Write $\Delta_A$ for the alternating subset sum on the
attached paths of $A$, with a minus for each dropped path,
and put
$$
 F_A=\prod_{Q\in\mathcal A}\left(\sum_{i\in Q}D_i-I\right).
$$
For a single unit the inverse expansion is $\Delta_A C_A-F_A$.
For both units the string on the entire configuration of
units, links and attached paths expands as
$$
 \Delta_A\Delta_B C_{AB}
 -(\Delta_A C_A)F_B-F_A(\Delta_B C_B)
 +(I-\sum_{i\in W}D_i)F_AF_B .                             \tag{3}
$$
Indeed $\Delta_A E_A=F_A$ and $\Delta_A X_A$ retains just
the full string on $A$ and its attached paths. Substitution
proves (3).

## The column weights

Fix an output column. All ratios below are formed on the
exterior left after removing the ordinary output sites and
any retained attachments and links. Take the full coefficient
there. Ordinary output cycles must stay intact. An ordinary
output isolate can be retained from a cycle by reconnecting
a path between two neighbours tagged by that isolate.
As in the [path construction](reconnecting-paths.md), delete
sites with forbidden contacts, including contacts with a
retained cycle or with two ordinary output sites. When a
unit is retained, a path dropped by $\Delta$ can also be
reconstructed using its attachment tags. Each retained
unit and all ordinary output sites together allow only
one contact per usable remaining site. This gives one
set of ends with an equal-tag rule.

If both units are retained, (3) keeps exactly their links.
The weight is the single restricted ratio just described,
hence nonnegative. If only $A$ is retained, let $p$ be
that ratio and $q$ the ratio for $B$ alone. The input
without $B$ contributes $pq$ by the reciprocal. The input
with $B$ subtracts a two-set ratio. Indeed the links to
$A$ must be an allowed family, and the connections to each
ordinary output isolate must be absent or form a pair to
one attachment site of $B$, by $F_B$. Direct edges to the
output are included in these counts. A contact with a
retained cycle or attached path, or an inadmissible direct
contact, makes the corresponding joint selection impossible.
These tests depend only on the mixed family. Its contribution
is bounded by $pq$ by the two-set comparison. The argument
is symmetric when retaining only $B$.

Suppose neither unit is retained. Use the two units as
indices 1 and 2 and the ordinary output as index 3, with
its own deletion and equal-tag rules. For either unit and
the output, require at each output isolate zero connections
or two to the same permitted attachment site. Include
direct edges as above and exclude every family if an
unusable contact is forced. All pair rules require even
families. The remaining exterior graph has degree at most
$3-r$ at a site with $r$ tags.

Expanding the reciprocal, input with neither unit contributes
$(2p_1p_2-D_{12})p_3$. Input with just one unit contributes
$-D_{13}p_2-D_{23}p_1$ by the single-unit inverse. For input
with both units, the last term of (3) applies. The identity
in its parentheses gives exactly all three even families
admitted in (1). In fact a pair of connections from an
output isolate to a unit restores an attached pure path
leaving that isolate. The isolate cannot be used twice
since it has degree at most three. A discarded attached
path contributes a minus, while one leaving an isolate
contributes a plus. Discarded links between units have
positive total sign.

The remaining possibility in (3) leaves one isolate on
a link between units, with a minus sign. Cutting that
link at the isolate changes the parity of all three
families, including any direct edges. This gives only a
subset of the odd contribution to (1). Reconstruction is
unique since exactly one isolate now has one connection
to each unit. In these correspondences a common neighbour
of two indices with no further selected neighbour counts
as a one-vertex link. Any site meeting all three indices
would have odd degree three in the input despite being an
ordinary exterior site, so cannot occur. Thus (1) proves
nonnegativity of the last weights.

## Two exceptional vertices

First take the zero pattern. Use the two exceptional vertices
as singleton units. Allow all even families of links. They
split by an even cut along the bipartition of their union
with the units, then into singletons. This accounts for every
even selection, since deleting the selected units leaves just
ordinary cycles, isolates and paths with the prescribed ends.

If just the two exceptional vertices are marked, they occur
in the same connected component of one part. Following the
chains of degree-two vertices there gives an odd number of
paths between the marks and any number of cycles returning
to an individual mark. Take the union of all paths between
marks as a single unit with attachments at both marks.
Its sign is negative since its cycle rank is even. The
single-unit theorem applies. Each choice belongs to one
partition class by splitting off the returning cycles.
The union of paths is determined by the component, so
summing the contributions counts every partition once.

## Four marks

Assume maximum degree three, with exactly four marks. In
each part of a contributing partition separate its connected
components. Every component contains an even number of marks.
In components with marks, suppress the chains of unmarked
degree-two vertices, retaining parallel edges. Set aside
loops at a mark as attached cycles. The remaining multigraph
has degrees one and three. A vertex of degree three in this
multigraph will be called a fork. All choices of units below
include the interiors of the chains used to form them.

If the marks occur in two components we have two units,
each a path or three paths as in the two-mark proof.
In forming the quotient for a pair of disjoint units,
permit the empty link family when there is no direct edge.
Permit also the nonempty families specified below. Pure
attachments are allowed at the degree-one marks.

Suppose all marks occur in one component. With $f$ forks
the multigraph has $2+f$ edges and cycle rank $f-1$.
For one or three forks use the whole remaining component
as a single negative unit, again permitting attachments at
the degree-one marks. With two forks there are two parallel
chains between them and one tail from each to another mark.
Use the two tails including the forks as units. The parallel
chains give two links of the same length parity, so we can
alternate sides along both, keeping each unit intact. This
is an even cut. After the cut the internal vertices of the
links split freely from the units.

With four forks the loopless cubic multigraph on four
vertices is either simple or has two opposite double edges
and two single edges. Indeed a double edge leaves only one
unused incidence at each end, and a triple edge would
disconnect the graph.

* In the double-edge case take the two single chains as
  units. The two double edges give four links. If the two
  pairs have the same length parity, alternate along all
  four links as above. Otherwise first alternate along
  the two even-length links, keeping everything else on
  the side of both units. Their interior vertices can
  now be split off. Alternate along the two remaining
  links to finish.
* In the simple case the multigraph is $K_4$. If the
  colours of its four marks admit a matching within
  colours, choose one deterministically and take these
  chains as units. All four other chains have the same
  length parity. Again the alternating cut works.
* In the remaining case three marks have one colour
  and the fourth the other. Take the star from the
  exceptional mark to the other three as a single unit.
  The three remaining chains form a triangle on its
  leaves after suppression. We prove the required
  extension of the single-unit construction below.

The units are induced. In particular an unused chain
whose endpoints lie in one chosen star has even length,
so cannot be a direct edge. For a pair of units accept
a nonempty link family exactly when the connected
configuration with those links yields the chosen pair
by the rules above, before restoring any attached cycles.
This test uses only the links and the fixed units.
A pure attachment needs two free incidences at its mark.
Thus it cannot change the assignment after loops are
set aside.

To check the grouping, expand the original quotient by
partitions with the given pattern. Each partition has a
unique assignment to one unit or an unordered pair.
For a fixed assignment, the selections just described
generate exactly these partitions. In particular the
two units may be taken in different parts without any
test on edges between parts. Within one part the test
on their links is mandatory. Expanding the reciprocal
keeps the original number of orders and signs. Every
group lies in one partition class since even cuts remove
the attached cycles and split the links as specified,
leaving the units and singletons. Different groups may
lie in that same class.

## Completing the star

Let $B$ be the star just chosen, with leaves $a,b,c$.
In addition to ordinary attachments allow a triangle
consisting of one exterior chain between each pair of
leaves. There are just two available incidences at each
leaf, so a triangle uses them all. Write $W$ for the
union of its exterior vertices. All three chains have
even length including their edges to $B$. The full
configuration has positive sign. Alternating along each
chain while keeping $B$ intact gives an even cut, after
which all exterior vertices split freely. Thus the
column
$$
             \sum_{i\in W}D_i+K_B(I+K_W)
$$
has a preparation by telescoping, precisely as for (2).
Its inverse rule is
$$
 K_B K_W=\left(\sum_{i\in W}D_i+K_B(I+K_W)\right)
                -(I+K_B)+I-\sum_{i\in W}D_i.              \tag{4}
$$
It remains to fund both the dropped triangle and the
possibility of retaining one of its vertices.

Here is a useful way to impose the triangle rule. Tag a
site adjacent to one leaf by that leaf. Delete sites touching
the rest of $B$ or three leaves. A site touching two leaves
has remaining degree at most one. Keep it as an ordinary
site, so it can occur only as an isolate, interpreted as
a chain between these two leaves. Use the path polynomial
allowing every pair of leaf tags. Call a chain between
different leaves a cross path, including the one-vertex
case. Cross paths have negative sign.

Expand by choosing a family $F$ of disjoint, mutually
nonadjacent cross paths with positive weight $z_{\cup F}$.
Remove their closed neighbourhood, and on the remainder
use the same polynomial with all cross paths still allowed
with their original negative signs. Sum over $F$ except
for triangles. The resulting polynomial is exactly the
one permitting no cross paths or a full triangle. Indeed
a final family $R$ of cross paths has multiplier
$$
                 \sum_{F\subseteq R,\ F\ {\rm not\ a\ triangle}}
                                  (-1)^{|R|-|F|}.
$$
This is one for the empty family, minus one for a triangle
and zero otherwise. No triangle can have a strict extension.
This expansion proves nonnegativity after division by the
even polynomial, term by term in $F$.

For an output retaining $B$ without the triangle the same
expansion works with additional tags from ordinary output
isolates. Allow equal pairs for those tags and no pairing
between them and the leaf tags. The negative sign for
dropping a triangle in (4) is just the sign in the expansion.
If the output retains the triangle itself, only the usual
ordinary reconnection remains.

For an output omitting $B$, denote its ordinary tags by $T$.
As in the single-unit proof, the contribution from input
omitting $B$ is the product of the attachment ratio and
the ordinary output ratio. Expand the first factor by $F$.
For each $F$ we describe the part to subtract using the
two-set comparison on the remaining sites. Keep the ordinary
rules for direct contacts, with the exception below that an
output isolate can now have two direct edges to different
leaves. If a chosen path in $F$ touches the ordinary output,
the term to subtract for this $F$ is zero.

Allow two alternatives for the mixed connections, including
direct edges.

* Every output isolate has no connections or two to the
  same leaf.
* Exactly one isolate has two connections to different
  leaves. Together with the paths of $F$ this chain must
  complete a triangle. There are no other mixed connections.

All cross paths outside $F$ still have their original
negative signs. In the first alternative summing over $F$
therefore repeats the subset cancellation, giving precisely
the ordinary contributions and the discarded triangle.
In the second alternative the two paths of $F$ and the
chain through the isolate use all six incidences. No
other cross path is possible. This is exactly the term
retaining one isolate in (4), with the required minus
sign after subtraction. Both alternatives are tests only
on the mixed family for fixed $F$. A double contact to
$B$ on a remaining site causes no ambiguity. If also
tagged by $T$ it has remaining degree zero, hence cannot
occur as a selected path end. Otherwise it is the ordinary
isolate representing a cross path.

For precision let $H$ be the even polynomial on the
exterior left after the ordinary output is removed,
$J$ the complement there of the closed neighbourhood
of $F$, and $p_F$ the unrestricted leaf ratio on $J$
with the stated site deletions. The positive summand is
$$
 z_{\cup F}\frac{H|_J}{H}\,p_F\,p_T .
$$
The two-set comparison bounds the amount to subtract
by this expression with $p_T$ restricted to $J$.
Restriction only decreases $p_T$. This finishes the star
and hence the four-mark construction.

## Passing to the stated hypotheses

In a smallest failure under either hypothesis a split
at a cut vertex cannot be needed. The only mark that
can change there is at the cut vertex itself, whose
degree drops to at most two unless it was exceptional.
The missing-pair reduction also preserves either hypothesis
by restriction. Thus all marks have degree at least three
by the degree-two argument. Under the first hypothesis
there are zero, two or four marks by parity. Under the
second there are zero or two, confined to the exceptional
vertices. These cases have all been prepared.

## Formalization

Written proof, without Lean formalization. Run the
[integer check](three_families_check.py) with assertions enabled.

    python3 -B three_families_check.py

On representatives of two-connected bipartite graphs through
ten vertices the check tests all 273 graphs with exactly
two degrees above three. On graphs of maximum degree three
it tests 1,218 choices of four degree-three marks, including
44 choices admitting the star with a triangle. It inverts
the columns directly for 8,124 groups in the four-mark test
and compares their sum with independent reciprocal inversion.
