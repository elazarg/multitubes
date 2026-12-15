# Replacing a two-edge path by a graph

Suppose two pieces of a bipartite graph meet in two sites of
the same colour. There is no edge between these sites to switch
on and off in the [edge rule](edge-replacement.md). Instead
keep one auxiliary qubit joined to both sites. The local
preparation can depend on which Pauli axis the exterior
preparation uses on that qubit. Three preparations have to
agree only on the part with identity at the auxiliary qubit.

**Theorem.** Let $u,v$ have the same colour. Let $B$ be a
component of $G-\{u,v\}$ with at most six sites. Replace
$B$ by one site adjacent just to $u,v$. If every induced
subgraph of the resulting graph has a squarefree Pauli
preparation, so does every induced subgraph of $G$.
The assertion also preserves any pair of prices on an edge
outside $B$, with the [ordinary and priced hypotheses](price-replacement.md)
on the smaller graph.

For example, put a single new vertex on every edge of an
arbitrary loopless multigraph. At each link one may now use
any bipartite graph on at most eight sites, identifying its
two distinguished sites of the same colour with the ends of
the link. Different links can use different graphs. Every
subgraph has a squarefree Pauli preparation. The starting
point is the [incidence theorem](incidence-split.md).

Both replacement operations can be iterated. In a graph
certified on all subgraphs, take an edge or a path of length
two with its interior vertex of degree two. Replace it by
any bipartite graph on at most eight vertices respecting
the endpoint colours. This preserves certification on all
subgraphs. For a price bound keep the priced edge untouched.
By the simplex and local theorems the colour transpose decides
full separability under independent noise throughout the
resulting family, with the local conclusion at connected
positive singular passes.

## How to use one auxiliary qubit

The following test works at any order, including for disconnected
$B$. Let $A,D$ be the neighbours in $B$ of $u,v$. On $B$ write
$r=R_A$, $s=R_D$, $c=R_{A\triangle D}$ and form
$$
                  (M,C,X,Y,Z)=[z_B] (rs,c,s,r,1)F_B .          \tag{1}
$$
Use $Z$ here for the fifth table. By the [layer expansion](price-replacement.md)
these are the factors for distinct positive layers of $u,v$,
the same positive layer, just $u$ in the numerator, just $v$
there, and both there. The letters in a table record only
selections on $B$.

As before there are two simple contributions. A Pauli
preparation $(p,x,y,z)$ in sectors $00,10,01,11$ on the
local graph with the two endpoints gives $(p,p,x,y,z)$.
Two preparations $(q,l,0,0)$ and $(q,0,h,0)$ give
$(q,0,l,h,0)$. Use the exterior with the auxiliary site
deleted for the first. For the second use its two strict
orders separately. The [strict comparison lemma](price-replacement.md)
supplies both, also with the price on any exterior edge.

For a third contribution add an auxiliary site $w$ locally
at $u,v$. Its Pauli letter is fixed by the endpoint selection
bits $a,b$ and its own selection bit $t$. The binary $X,Z$
coordinates of the letter are $t,a\oplus b$. The following
array lists the required local preparations on this enlarged
graph. Columns are indexed by $abt$. Blank entries are zero.
$$
 \begin{array}{c|cc|cc|cc|cc}
    &000&110&100&010&001&111&101&011\\ \hline
 Z_w&m&z_0&x_0&y_0&&&&\\
 X_w&m&z_0&&&m_1&z_1&&\\
 Y_w&m&z_0&&&&&x_1&y_1
 \end{array}                                                   \tag{2}
$$
Each row must be a sum of Pauli columns. Within each row
restrict the columns to the indicated sectors. This keeps
their sum and ensures every column uses the indicated axis
at $w$, since the permitted letters form a subgroup.
The repeated entries $m,z_0$ must agree as entire tables.

**Rule.** The three rows of (2) together supply
$$
       (5m+m_1,\ m+m_1,\ 3x_0+x_1,\ 3y_0+y_1,\ z_0+z_1).       \tag{3}
$$
A sum of the three types giving (1) proves the replacement
at full degree.

To prove the rule, take the exterior with $w$ joined to
$u,v$. For each Pauli column choose the local row for the
axis it uses at $w$. If only identity occurs there any row
will do. Keep pairs of labels agreeing on $u,v,w$ and
multiply their character values. The matched pairs form a
subgroup. At each shared site the selection bits agree and
the neighbour parities add. Thus the local commutator
exponents add and vanish. Both auxiliary edges cancel,
leaving $w$ isolated. Forget its bit by summing over $t$.
This gives a nonnegative multiple of a Pauli column or
zero. Indeed the sum of a character over each fibre of a
group homomorphism is zero for a character nontrivial on
the kernel. Otherwise it is the kernel size times the
induced character.

It remains to see why the dependence on the exterior column
disappears. At each fixed $abt$ with nonidentity letter at
$w$, only one exterior axis can contribute. With identity
there, all three rows agree. Thus the matching can be
computed directly on the exterior table, multiplying each
sector by its entry in (2) and summing over $t$.

On the single site $w$ the two contact ratios are both
$1+2z_w$ and the joint ratio is one. Thus the five exterior
factors contributed by $w$ have coefficients
$$
  \begin{array}{c|rrrrr}
     &M&C&X&Y&Z\\ \hline
 t=0 &5&1&3&3&1\\
 t=1 &1&1&1&1&1
  \end{array}
$$
by (1). Multiplication gives exactly (3). In particular the
empty endpoint sector has two different multipliers, five
and one, even though the endpoints cannot be adjacent.
This proves the rule.

## Why the axis matters

Could one use a single local preparation on the enlarged
graph, restricting it to each of the three rows as needed?
Even doubling would fail. In fact this fails for any positive
number $n$ of isolated internal sites each joined to both
endpoints, allowing both simple contributions as well.

Write $L(\pm)$ for evaluation of a table $L$ on $B$ with
every generator set to the indicated sign. Here $C=Z$ has
every coefficient one. Also
$$
                   M(-)=X(+)=4^n,\qquad C(-)=0,
$$
since the factors per site are $5+K_j$ in $M$, $3+K_j$
in $X$, and $1+K_j$ in $C$.

In each plain column the contribution to $C$ is its
restriction to internal sites. In a common auxiliary column
one also sums over the auxiliary bit. In either case this
is a nonnegative multiple of a character column, by the
fibre argument above. Since the target coefficient at every
singleton equals the constant, every nonzero contribution
must attain equality at every singleton.

Consider a column with some endpoint selected. In the
auxiliary case it cannot contain the label selecting $w$
alone, by local commutation at the selected endpoint. Thus
its contribution to $C$ has constant one before weighting.
For each $j\in B$ it must contain $\{j\}$ or $\{j,w\}$.
The former is impossible by the same endpoint test. This
rules out the plain case altogether. In the auxiliary case
$\{j,w\}$ then excludes a single selected endpoint by local
commutation at $j$.

Consequently only the strict comparisons supply $X$, so
$l=X$. In the preparation $(q,l,0,0)$ we have
$q(-)\ge l(+)$. Indeed any column selecting $u$ has identity
at every internal site on all labels omitting $u$, since a
label selecting just internal sites acts by $X$ there and
the $u$ sector has a nonzero $Z$ bit everywhere on $B$.
Thus its diagonal is just identity and its single selection
is one signed label. Other columns contribute nonnegatively
to $q(-)$ by character summation.

But then $M(-)-C(-)=q(-)+4m(-)$ forces $m(-)=0$.
Every auxiliary column selecting both endpoints contributes
strictly positively to $m(-)$. Indeed every internal label
in it omitting $w$ has even size by commutation at $u$ and
positive sign by the singleton equalities, multiplying the
labels $\{j,w\}$ in pairs. All other columns contribute
nonnegatively by character summation. This leaves no source
for the required table $Z$, a contradiction.

## More than two attachment sites

The same argument gives a test at an arbitrary boundary
$S$. We describe it to separate what uses two sites from
what uses only locality. Assume ordinary preparations on
all induced subgraphs of the exterior templates below.

A boundary pattern consists of the numerator selection
$J\subseteq S$ and an ordered partition $\pi$ of $S-J$
into nonempty positive layers. A piece with interior $B$
contributes the table
$$
       [z_B]F_B\prod_{T\in\pi} R^B_{N_{\rm odd}(T)},            \tag{4}
$$
where $N_{\rm odd}(T)$ records which sites in $B$ have an
odd number of neighbours in $T$. This follows by summing the
internal layers between successive exterior layers, exactly
as for two endpoints.

Use any collection of smaller templates. A template adds
auxiliary sites $W$ with edges inside $W$ and to $S$, and
toggles a graph $D$ on $S$, respecting the colours. One
may also impose strict comparisons on $S$. On the local
side take $B$ with its attachments to $S$ and add the same
auxiliary edges and $D$. Leave the original edges within
$S$ on the exterior side. For every assignment of Pauli
axes on $W$, find a local sum of Pauli columns using those
axes. Two sums must agree at any label allowed by both
assignments. The label includes selections on $S,B,W$.
Its letters on $W$ depend only on selections on $S,W$.

For each boundary pattern obeying the comparisons take
(4) on the template interior $W$. Multiply each entry at
selection $U\subseteq W$ by the local table at selections
$J,U$, keeping the selection on $B$ free. Use any allowed
axis assignment for that label. Sum over $U$ and multiply
by $(-1)^{\sum_{T\in\pi}e_D(T)}$. Set the contribution to
zero if a comparison fails. If the sum over templates gives
(4) on $B$ for every pattern, there is a Pauli preparation.

Indeed use the strict comparison lemma on each template.
For each exterior column read off its axes on $W$, filling
unused axes arbitrarily. Join on $S\cup W$ and forget $W$
as above. Every edge at $W$ cancels, as do both toggles
on $S$. The sign compensates for the change of denominator
layers in the template. Agreement on common labels makes
the result independent of all choices of axes. This also
works with prices on any retained exterior edge untouched
by the toggles, under the corresponding priced hypotheses.

For the ordinary squarefree operator one can [average over
the orders](three-ports.md) of the positive layers. This
gives a three-site replacement rule.

## Induction and the finite step

One extra instance of the test matters. Take two isolated
internal sites, each adjacent to both endpoints. A direct
certificate of (1) for this pair allows the auxiliary site
to be doubled with the same prices. Repeated doubling gives
any positive number of copies. When a restriction loses an
endpoint only a one-site join or disjoint product remains.

The test passes on every connected branch of order at most
six with both contacts nonempty. The numbers in increasing
order are $1,1,6,28,155,956$. Use the enumeration for the
[two shared sites](two-hub-rate.md), retaining just the
same-colour cases. The linear program matches five target
tables, two copies of the two agreement equations in (2),
and one agreement equation for $q$. The verifier checks
each active character and local commutator, the agreements
and all five target sums over the rationals.

To prove the induced assertion, first consider restrictions
retaining both endpoints. For each surviving component
meeting both, provide a separate auxiliary copy. Replace
these copies one at a time, using the verified rule. More
formally, induct on the sum of the orders of the components
of size at least two meeting both endpoints. The base uses
only copies. Replacing one such component by a copy decreases
the sum even when other components are further restricted. A
component meeting only one endpoint attaches by a one-site
join and needs an ordinary preparation through seven sites.
Use a disjoint product if there are no contacts. The latter
two arguments also treat restrictions missing an endpoint.
This proves the theorem. The subgraph version follows by
the same argument after arbitrary edge deletions in the
piece. For a direct edge use the opposite-colour rule.

## A restriction on a smallest failure

Take a smallest failure of squarefree Pauli preparation.
After deletion of any two same-colour vertices no component
can have size two through six. At most one component can
be a singleton, by doubling. For opposite colours the
[edge rule](edge-replacement.md) excludes all six sizes.

Consequently on at most fifteen vertices, suppressing
degree-two sites in such a failure gives a simple
three-connected graph. Indeed there are no adjacent
degree-two sites by path shortening. The surviving graph
has at least eight sites by the [three-site theorem](three-extra.md).
There are no parallel links since a same-colour pair has
at most one common degree-two neighbour, and links between
opposite colours are direct. If deletion of two surviving
vertices disconnects this graph, two components of the
original deletion contain surviving vertices. Each has
size at least two since a surviving vertex had degree at
least three in the original simple graph. The smaller has size at most
six, a contradiction. Suppression preserves connectivity
after any single deletion by two-connectivity.

## Formalization

Written proof with a finite computer-assisted step, without
Lean verification. The [checker](same_colour_check.py)
requires SciPy and assertions enabled.

The run verified 442,416 active columns across 1,147 branches
and another 17 for doubling. Run `python3 -B same_colour_check.py`
in this directory.
