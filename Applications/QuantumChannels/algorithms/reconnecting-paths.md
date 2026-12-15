# Reconnecting paths after deleting a cycle vertex

In the [partition expansion](partition-classes.md) a square
can be split into singletons. Several squares can demand
the same singletons, so paying for their splits separately can
cost too much. Here is a way to pay for all the cycles at once.

Use $h_S=(-1)^{|S|+e(S)}$, $W_S=h_SK_S$ and $D(S)=I-W_S$.
Mark the vertices of odd degree inside their own part.
The set $a$ of marks is constant on a partition class.
A positive part means a connected part with $h_S=+1$.
A preparation means a nonnegative sum of operators diagonal
in Pauli product bases.

**Theorem.** On a bipartite graph of maximum degree at most
three, a class has a preparation if no block contains two
marked vertices of degree three in that block.
This includes the entire [replica](replica.md) $R_a$ for
each such pattern. On complete bipartite graphs every class
has a preparation, without restrictions on the marks.

In a smallest counterexample to preparation of a class, every
edge belongs to a positive part occurring in some partition
of the class. The part may depend on the edge. Every mark in such a
counterexample has degree at least three.

The two statements concern a refinement of the squarefree
certificate. The complete bipartite case was already known
for the sum. A failure for a class would leave open the
physical question about independent noise.

The [two-set comparison](hub-bouquets.md) extends this
construction to two marked vertices of degree three and
to the zero pattern with one vertex of arbitrary degree.

The [component cost formula](component-price.md) permits
independent changes to the cycle coefficients after removing
specified singleton selections.

## The class of singletons

This class is exactly the zero pattern. Indeed, each part
of a partition with no marks can be split along the two
colours and then into singletons, using only even cuts.
In squarefree variables $z_i^2=0$ we must prepare
$$
 R_0=[z_V]\frac{\sum_{S\ {\rm even}} K_S z_S}{H_0},
 \qquad H_0=\sum_{S\ {\rm even}}h_S z_S .
$$
Here even means that every degree in the induced graph is even.
Write $H_a$ for the same denominator when selected vertices
must have odd degree precisely on $a$. We use the replica identity
$$
 -\log H_a=\sum_{\varnothing\ne T,\ |T\cap a|\ {\rm even}} g(T)z_T,
 \qquad g(T)=[z_T](-\log H_0)\ge0 .
$$
Restrictions set all unwanted variables to zero.

## Restricting the two ends of a path

On a graph of maximum degree three distinguish a set $M$
of vertices of degree at most two. In a selection counted by
$H_M$ each distinguished vertex has degree one. Consequently
the components are isolated ordinary vertices, cycles of
ordinary vertices, and paths with two distinguished ends
and ordinary interior. Their respective signs are $-,+,-$.

Prescribe any list of permitted pairs of ends. Let $L$ count
the same selections with their signs, requiring that every
path use a permitted pair. Then coefficientwise
$$
                   0\le -\log L\le -\log H_M\le -\log H_0 .
$$
The last comparison follows from the replica identity.
For the first two make an auxiliary graph with a vertex of
weight $z_P$ for every permitted induced path $P$.
Two paths conflict if they intersect or an edge joins them.
Also add mutually nonadjacent vertices of weights $g(T)z_T$
for all nonempty sets $T$ of ordinary sites. Join each to
every path meeting or adjacent to $T$.

The signed independence polynomial of this graph, giving each
chosen vertex minus its weight, is exactly $L$. Fix the
chosen paths. On ordinary sites remaining outside their closed
neighbourhoods the other vertices give the product of
$1-g(T)z_T$ over all remaining $T$. This is the exponential
of $-\sum_T g(T)z_T$ by squarefreeness, hence the required
restriction of $H_0$. The negative logarithm of the signed
independence polynomial has nonnegative coefficients in the
individual weights by the [signed logarithm](signed-log.md)
with edge interactions zero. Indeed, deleting a vertex
now sets its neighbours' weights to zero in the contracted
term, so the logarithm of the deletion ratio retains the
nonnegative terms meeting those neighbours.
Deleting path vertices sets
weights to zero, which can only decrease those coefficients.
The substitution of the nonnegative monomials preserves this
comparison. With all paths available the polynomial is $H_M$.

The degree bound on the ends matters. Take ordinary vertices
$b,x,y,u,v$ and distinguish $a,c$. Use the four neighbourhoods
$N(x)=N(y)=\{a,b\}$, $N(u)=\{a,c\}$, $N(v)=\{b,c\}$
and no other edges. Allow the pair $a,c$ but still count only
paths, ordinary cycles and ordinary isolates. The full coefficients
of $-\log L$ and $-\log H_0$ are respectively $9$ and $8$.
Here $a$ has degree three and $H_M$ also permits a branching
selection. The comparison with $H_0$ already fails for the
path restriction. The numbers follow by the recurrence
$[z_V](-\log H)=-[z_V]\big((z_a\partial_a H)/H\big)$.

## Reconnecting the paths

Assume maximum degree three. An even selection consists of
isolates and induced cycles. Use a column $A_S$ which is the
product over its components of $D(i)=I+K_i$ for isolates and
$$
 B_C=\sum_{i\in C}D(i)-D(C)
     =(|C|-1)I+\sum_{i\in C}K_i+K_C
$$
for cycles. For the two colours $X,Y$ of the cycle,
$$
 B_C=D(X)D(Y)+
 \sum_{T\in\{X,Y\}}\left(\sum_{i\in T}D(i)-D(T)\right).
$$
The first product uses locally commuting strings by evenness.
Within each colour the difference in parentheses has diagonal
entries twice the number of negative $W_i$ signs minus twice
its parity. Different components have no edges between them.
Outside the selected sites only the computational basis is used.
These observations give preparations of all columns.

Fix an output $S$ and put $U=V-S$. On $U$ keep sites with
no neighbours in $S$ as ordinary sites. Keep a site as
distinguished if it has exactly one neighbour in $S$ and
that neighbour is an isolate $i$ of $G[S]$. Tag it by $i$.
Delete all other sites of $U$ from the numerator below.
On the remaining induced graph use $L$ with precisely the
pairs having the same tag. Then the weight of $A_S$ is
$$
                         [z_U]\frac{L}{H_0|_U}.
$$

Indeed expand each input using $K_i=D(i)-I$ and
$K_C=B_C+I-\sum_{i\in C}D(i)$. Every output cycle must
survive intact. An output isolate either survives as an
isolate or is the one vertex retained from a cycle, with
coefficient $-1$. The rest of that cycle is a path with
both ends tagged by the retained vertex. Conversely adjoining
the tag to the path restores the induced cycle. Two paths
cannot use the same tag, which would require four neighbours.
Input components discarded entirely contribute their signs
and consist of ordinary sites. This accounts bijectively for
the numerator. Distinguished sites have lost a neighbour,
so their remaining degrees are at most two. The preceding
comparison and restriction to the undeleted sites show that
$\log(L/(H_0|_U))$ has nonnegative coefficients. Exponentiating
proves the required nonnegativity.

## Complete bipartite graphs

Write the sides as $A,B$. An even selection is either contained
in one side or meets both in positive even sizes. Use columns
$\prod_{i\in S}(I+K_i)$ in the first case and
$(I-K_X)(I-K_Y)$ for $X\subseteq A,Y\subseteq B$ in the
second. The latter strings use only Pauli $X$ because the
sizes are even. The mixed column has weight
$[z_{V-(X\cup Y)}]1/H_0\ge0$ by the replica identity.

For any $U$ write $F_U=\prod_{i\in U}(1-z_i)$ and let
$E_U,O_U$ be the unsigned sums of even and odd size monomials.
Write $H(U,B)$ for $H_0$ on the two indicated sides. Thus
$$
 H(U,B)=F_U+F_B-1+(E_U-1)(E_B-1).
$$
Fix nonempty $S\subseteq A$ and let $U=A-S$.
Expanding $K_i=(I+K_i)-I$ gives the weight
$$
 [z_{U\cup B}]\frac{F_U+(-1)^{|S|}T_U(E_B-1)}{H(U,B)},
 \qquad T_U=\begin{cases}
 E_U & |S|\text{ even},\\
 O_U & |S|\text{ odd}.
 \end{cases}
$$
Indeed after taking a mixed column we must add back
$K_X+K_Y-I$. The sets $X$ containing $S$ have
$|X-S|$ of the same parity as $|S|$, giving the second term.
For even $|S|$, the ratio $F_U/H(U,B)$ is nonnegative
coefficientwise by restriction in the negative logarithm.
The other term is nonnegative too. For odd $|S|$ choose
$i\in S$. The numerator is $-[z_i]H(U\cup\{i\},B)$,
so the quotient is $[z_i](-\log H(U\cup\{i\},B))$.
The other side works identically. The empty column has weight
zero on a nonempty graph by evaluating at the all-minus
label after colour transpose. All nonempty columns and the
target vanish there.

## Restoring negative parts

Use the squarefree class labels from the partition expansion.
The label of $S$ is the one-part class $[S]$ on its support,
and labels multiply on disjoint supports by union of partitions.
Write $u_S=[S]z_S$ with $u_\varnothing=1$.
Choose any family of allowed connected sets and include a
selection precisely when all its components belong to the family.
Form
$$
 H=\sum_S h_S u_S,\qquad N=\sum_S K_S u_S,\qquad F=N/H
$$
over these selections. The coefficients on each support and
each class are operators dressed by the ambient generators.
Dressing preserves preparations by conditioning on the omitted
computational bits. Conversely we can recover the undressed
operator by fixing these bits to zero.

Suppose all coefficients of $F$ have preparations. Then
$-\log H$ is nonnegative coefficientwise. Indeed the eigenvalue
series after colour transpose at the label reversing just $i$
from all minus is
$$
             H(z_1,\ldots,-z_i,\ldots)/H
                    =1-2z_i\partial_i\log H .
$$
Every nonconstant coefficient can be tested at a site in its
support. In particular $H_J/H$ is nonnegative for every
restriction $J$, by exponentiating the terms of $-\log H$
meeting the complement of $J$.

Adjoin a missing connected set $B$ with $h_B=-1$. Write $J$
for the vertices outside its closed neighbourhood. Since
disconnected parts split freely, the new denominator and
numerator are $H-u_B H_J$ and $N+u_B K_B N_J$. Using
$u_B^2=0$ the new quotient is
$$
             F+u_B\frac{H_J}{H}
                   \big((F-F_J)+(I+K_B)F_J\big).
$$
The difference simply drops terms. The last product has a
preparation since $B$ has no edges to $J$. Condition on the
omitted bits outside $B\cup J$, then take the two preparations
on disjoint sites. Thus adding any number of connected sets
of negative sign preserves the assertion for all coefficients.

For maximum degree three start with just the connected even
sets. On every support we have exactly the singleton class
prepared above. Restore all negative sets. A class whose marks
all have degree at most two is now complete. Indeed a connected
part containing a mark has maximum internal degree at most two
and a vertex of degree one. It is a path and has negative sign.
On a complete bipartite graph any connected part meeting
both sides in sizes $p,q$ has sign $(-1)^{p+q+pq}$, positive
only for $p,q$ both even. The same procedure therefore gives
every class.

## A mark with only two neighbours

A mark of degree two belongs to the same part as exactly
one of its two neighbours. That choice is fixed throughout
the class. A merge could add at most one further neighbour
and must add an even number. The reverse move has the same
invariance. Hence the mark and the other neighbour form a
pair that never meets. By the partition reduction a smallest
failure is two-connected, so all its marks have degree at
least three.

To see the block assertion, take a smallest failure under
its hypotheses. They pass to the smaller classes used in
the missing-pair formula. Indeed each smaller graph is
induced, every smaller block lies within an original block,
and the pattern restricts because the two partitions together
belong to the given class. At a split at a
cut vertex only the bit there can change. Its degree drops
to at most two on each side. Thus we may again assume the
graph is two-connected with every mark of degree three.
There is at most one such mark. The number of marks is
even by the degree sum in each part, so there are none.
The path construction applies.

Equivalently one can first split any graph into blocks
and apply the theorem to the patterns obtained in each
block. At a cut vertex the bit for a piece is determined
by evenness of its pattern. This version allows arbitrary
degrees at cut vertices in the original graph.

## Which edges need positive parts?

Forbid simultaneous selection of the ends $i,j$ of an edge.
This removes exactly the connected sets containing both ends
and all selections using them. Split the resulting $H$ into
$H_*$, $H_i$, $H_j$ according as a term contains neither,
only $i$ or only $j$. Split $F$ in the same way, now also
allowing $F_{ij}$. Since $HF=N$ has no joint term,
$$
                 F_{ij}=(-H_i/H_*)F_j+(-H_j/H_*)F_i .
$$
The first scalar is the part containing $i$ of $-\log H$
at $z_j=0$, and likewise for the other scalar. Hence preparations
on the two vertex deletions suffice for the whole quotient.

In a smallest failing graph this gives preparations after
forbidding the edge. Restore all removed negative sets. If
the edge lies in no positive part of the target class,
the target is now unchanged from the unrestricted quotient.
Indeed any missing selection in a contributing partition
would split freely into components, exhibiting just such a
positive part in the class. This proves the edge assertion.

More generally, keep in a spanning subgraph $D$ only the
edges lying in some positive part of the target class.
It suffices to prepare all classes on induced subgraphs of
$G$ whose edges all lie in $D$. Forbid every other edge
simultaneously and apply the two-deletion formula recursively
until no forbidden edge remains, then restore the negative
sets. In particular it suffices that each block of $D$ be
complete bipartite or have at most ten vertices, by the
[block theorem](partition-classes.md). An induced subgraph
of a complete bipartite block is still complete bipartite
or edgeless.

If all positive parts of the class are even, one can start
the same recursion with only connected even sets avoiding
the forbidden edges. Now just the singleton class is needed
on each terminal induced subgraph. In particular maximum
degree three in $D$ suffices in this case, regardless of
the degrees in $G$.

## Formalization

Written proof, without Lean formalization. Run the
[integer checks](reconnecting_paths_check.py) with assertions enabled.

    python3 -B reconnecting_paths_check.py

The check reconstructs every stabilizer coefficient of $R_0$
and tests the restricted logarithm bounds for every output
on all 65 two-connected bipartite graphs of maximum degree
three through ten vertices and on the hexagonal prism.
It checks the complete bipartite formula for all 36 unordered
pairs of positive side sizes totalling at most twelve and
reproduces the seven-site failure of the unrestricted path bound.
