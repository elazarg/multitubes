# Removing tags across arbitrary paths

A forbidden connection between two tags can run through
many untagged vertices. Two reductions handle such connections
without bounding their length. One removes a tag from
the problem. The other counts the possible ways for its
colour to meet the rest of the graph.

**Theorem.** Let $G$ be bipartite. Suppose every connected
induced set of size at least two with even internal degrees
has positive sign. If one colour has at most six vertices,
the zero replica has the nonnegative component expansion
of the [transfer theorem](common-blocks.md). Seven vertices
are allowed if $G$ has no induced six-cycle with one vertex
duplicated.

Thus one preparation works at every root for shifts in
either colour and projections on the root colour. As in
the transfer theorem these bounds extend to mark patterns
for which all positive connected allowed sets are unmarked.
The other colour has no size bound.

## The residual problem

Use the [contact notation](chain-contacts.md). The tags
$A,B$ form an independent set, with $A$ on the left and
$B$ on the right. Write $U$ for all remaining sites,
$P=N(A)\cap U$ and $Q=N(B)\cap U$. For $T\subseteq U$
use $h_T=(-1)^{|T|+e(T)}$ and squarefree variables $z$.
Put
$$
 Z_U=\sum_T h_T(z/2)_T,\qquad H_U=Z_U^2,\qquad
 R(A,B;U)=\frac{1}{H_U}\sum_T h_T z_T .
$$
In the last sum $A\cup B\cup T$ must induce even degrees,
with no component meeting both $A$ and $B$. The coefficient
on any support is the full coefficient on that restriction.
By the component expansion it suffices to prove $R\ge0$
coefficientwise on all induced subgraphs. With tags of
one colour only this follows from the sign average in the
contact argument, with no condition on their neighbourhoods.

In an allowed completion, a nontrivial component $C$
meeting $k$ tags contributes sign $(-1)^k$ on its exterior
sites. Indeed the sign of $C$ is positive and deleting
the tags removes an even number of edges. Call these
components attachments. All remaining components, apart
from isolated tags, are ordinary even selections.

## Removing one tag

Fix $a\in A$ and put $N=N(a)\cap U$, $V=U-N$.
Suppose the smaller problems after removing $a$ have
nonnegative coefficients. Suppose also that no attachment
through $a$ in a completion contains an odd number of tags
greater than one. Then
$$
 R(A,B;U)\ \ge\ r_N^U R(A-\{a\},B;V),\qquad
 r_N^U=Z_U((-1)^N z)/Z_U .                                  \tag{1}
$$
The sign ratio is nonnegative by the signed logarithm.

If $a$ is isolated its contribution is
$(H_V/H_U)R(A-\{a\},B;V)$. Otherwise fix its attachment
$C$. Write $E=C\cap A$, $T=C\cap U$ and
$V_C=U-N[C]\subseteq V$. The contribution is
$$
 (-1)^{|E|} z_T\frac{H_{V_C}}{H_U}
                        R(A-E,B;V_C).
$$
The scalar ratio has nonnegative logarithm. Drop all
terms with $|E|$ even. In the remaining negative terms
$E=\{a\}$, so the last factor is a restriction of
$R(A-\{a\},B;V)$. Replacing it by that entire series
can only decrease the expression.

We can further subtract the same payments for every
nontrivial connected even selection through $a$ on
$U\cup\{a\}$ that was excluded by the other tags.
The resulting scalar multiplier is exactly
$$
             \frac{H_V-\sum_C z_{C-\{a\}}H_{V_C}}{H_U}
                         = r_N^U .
$$
Indeed the numerator is minus the coefficient of $z_a$
in $H_{U\cup\{a\}}$, by separating the root component.
Expanding the square of the signed polynomial gives the
right side after division. This proves (1).

In particular the conclusion holds with at most two
tags on either side and any number on the other. More
generally a minimal failure needs every tag to occur in
an attachment with at least three tags of its own colour,
odd in number.

## Summing over the opposite colour

For $D\subseteq U$ let $L(A;U,D)$ be the one-colour
quotient $R(A,\emptyset;U)$ with one extra rule in the
numerator. Attachments must avoid $D$. Ordinary components
can still use $D$. Then
$$
 R(A,B;U)=\sum_{X\subseteq U-P}z_X
  [z_X]R(\emptyset,B;U-P)\,
            L(A;U,Q\cup N[X]).                              \tag{2}
$$
Here and below neighbourhoods in forbidden sets are
intersected with $U$.

To prove (2), fix the whole family of attachments on
the $A$ side. Let $T$ be its exterior union. All such
attachments must avoid $Q$. The remaining exterior sites
available to the other side and to ordinary selections
are $V_T=U-(P\cup N[T])$. The contribution is
$$
 h_T z_T\frac{H_{V_T}}{H_U}R(\emptyset,B;V_T).
$$
Expand the last series by supports $X$. Its coefficient
is obtained on $U-P$, with the sole extra requirement
$T\cap N[X]=\emptyset$. Summing the families again gives
the stated identity.

For each $i\in P$ write $v_i=N(i)\cap A$ as a nonzero
binary vector. Consider the nonempty sets $I\subseteq P$
satisfying
$$
                       \sum_{i\in I}v_i=0                    \tag{3}
$$
over the binary field. If all such sets have the same
parity of $|\bigcup_{i\in I}v_i|$, then $L(A;U,D)\ge0$
for every $D$. Indeed the selected contacts in a
nonempty attachment family satisfy (3) by evenness at
the tags. Their union of neighbourhoods is precisely
the set of nonisolated tags. After summing ordinary
components the family contributes $h_T z_T H_{V_T}/H_U$,
with $h_T$ determined by that parity. If all signs are
positive the assertion follows immediately, including
the empty family. If all are negative, excluding families
only increases the unrestricted one-colour quotient.
This also covers the case of no dependencies.

For $|P|\le3$ the condition always holds. A dependent
pair consists of equal vectors. If several pairs occur
all three vectors coincide. A dependent triple precludes
any dependent pair since the vectors are nonzero.
Thus either contact set having size at most three suffices
in (2), without a bound on the number of tags.

## Counting the sites of a smallest failure

Suppose a full coefficient is negative and choose a
smallest such configuration inside the given graph.
Both tag sets are nonempty. The reductions give
$|A|,|B|\ge3$ and $|P|,|Q|\ge4$. The left side contains
$A$ and $Q$ disjointly, and the right contains $B$ and
$P$ disjointly. This proves the six-site assertion.

If the left side has seven sites it is exactly $A\cup Q$,
with $|A|=3$. Every $p\in P$ must occur in some completion.
Otherwise deleting it in the numerator leaves the smaller
quotient multiplied by the nonnegative ratio $H_{U-p}/H_U$.
An attachment through $p$ cannot contain a site of $Q$
since it would then meet a tag in $B$. Thus $p$ sees an
even nonzero number of sites of $A$, necessarily two.

There are just three possible pair vectors. By (1) some
attachment uses all three tags of $A$. Its only left sites
are those tags, and its size is even by the sign hypothesis.
Hence it uses an odd number of pair vectors. Condition (3)
forces the multiplicities of all three pairs to have the
same parity, so each pair occurs. As $|P|\ge4$ one pair
is repeated. The three tags and these four representatives
induce a six-cycle with one vertex duplicated. This proves
the last assertion.

## A limit to the forbidden-set argument

Arbitrary exclusions in (2) can produce negative terms
even under the sign hypothesis. Use four left vertices
$1,2,3,4$. On the right take three tags with respective
neighbourhoods $123,124,34$ and two ordinary vertices
$u,v$ each seeing $12$. Let $D=\{u,v\}$.
Every nontrivial connected induced even set is a square,
a six-cycle or a complete bipartite graph with sides of
sizes two and four, as one can check by listing the
left subsets.

For $U=\{1,2,3,4,u,v\}$ the full coefficient of
$R(A,\emptyset;U)$, naming the tags $A$ after exchanging
the sides, is zero. The contributions for exterior
selections $\emptyset,u,v,uv,12,134,234,12uv$ are
respectively $13,-4,-4,1,1,-4,-4,1$. Only the last
selection violates the exclusion. Thus the full
coefficient of $L(A;U,D)$ is $-1$. This rules out
proving (2) term by term for general contact sets.
The example has just one colour of tags and satisfies
the desired component expansion.

The [one-colour split](colour-split.md) changes the
basis to allow only one surviving right tag per component.
This removes the size bound for all opposite-colour comparisons
and for projected comparisons at all left roots.

## Formalization

Written proof without Lean formalization. Run
`python3 -B tag_removal_check.py` with assertions enabled.
The [checker](tag_removal_check.py) tests the 575 two-connected
bipartite graphs on four through ten vertices satisfying
the sign hypothesis. It reconstructs the component expansion
and root costs, checks 30,775 applications of (1) and
22,534 identities (2), and verifies 3,211,072 exclusions
under the parity condition. It also checks both coefficients
of the nine-site example.
