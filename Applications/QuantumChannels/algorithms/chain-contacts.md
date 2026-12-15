# Separating two sets of contacts

An independent set of vertices can survive a triangular
expansion even when its members came from much larger
connected components. Two survivors on opposite sides
must come from different components. We show how to pay
for this restriction when their contacts form a complete
bipartite graph. The key comparison temporarily sets
the interaction between the two contact sets to zero.

A chain graph is a bipartite graph in which the neighbourhoods
on each side are nested by inclusion. Equivalently one can
order the vertices so that a left vertex sees exactly the
right vertices after it. Indeed sort the left vertices by
decreasing neighbourhood and insert each right vertex just
after the prefix that sees it.

**Theorem.** On every chain graph the zero replica has
a nonnegative expansion in the component basis of the
[transfer theorem](common-blocks.md). Consequently a single
preparation satisfies every root comparison, including
shifts in either colour and projections on the root colour.
The comparisons extend to any mark pattern for which every
positive connected allowed set is unmarked.

A bipartite graph retains the sign hypothesis of the transfer
theorem under arbitrary independent duplications of its
vertices if and only if each connected component is a chain
graph. All these enlargements therefore have the zero-pattern
conclusion.

## The sign and its obstruction

In a connected induced set with at least two vertices the
first vertex in the order is left and the last is right.
Each sees the entire opposite side. If all degrees are even,
both sides have even size. The edge count is even as well,
so the sign is positive. Duplicating a vertex just repeats
its letter in the order.

Conversely if two neighbourhoods are incomparable, picking
a private neighbour of each gives an induced pair of disjoint
edges. In a connected component join the two edges by a
shortest path between their endpoint sets. Its length is
at least two. Appending the other endpoint of each edge
gives an induced path by minimality and bipartiteness.
Take five consecutive vertices and duplicate the second
and fourth once each. The induced graph on the resulting
seven sites is two squares sharing a vertex. It has even
degrees and negative sign. This obstruction concerns the
sign hypothesis alone.

## The coefficient that has to be positive

Use squarefree variables, $h_T=(-1)^{|T|+e(T)}$,
$Z_U=\sum_{T\subseteq U}h_T(z/2)_T$ and $H_U=Z_U^2$,
so $H_U$ counts induced even sets with sign $h_T$ at
$z_T$. In this section subscripts on these polynomials
denote restrictions. Put $r_P^U=Z_U((-1)^P z)/Z_U(z)$.
Here $P$ specifies the variables to negate.

Assume for now just the sign hypothesis. In the component
basis use $I+K_i$ at an isolate and $D(X)D(Y)$ at a
nontrivial connected even component with colours $X,Y$,
where $D(X)=I-(-1)^{|X|}K_X$. In the expansion
$$
 K_{X\cup Y}=D(X)D(Y)+I-D(X)-D(Y)
$$
the last two terms can retain any nonempty subset of
one colour as isolates, with sign given by its size.
This follows by expanding $-D(X)=\prod_{i\in X}(1-D(\{i\}))-I$.

Fix the output. Its nontrivial components must survive
intact. Remove all output sites and call the remaining
graph $U$. In the numerator also exclude every neighbour
of an intact component. For now suppose there are no such
exclusions. Write $A,B$ for the output isolates on the two
sides, called tags. They are independent together.
The weight of this output is the full coefficient of
$J/H_U$, where
$$
 J=\sum_T h_T z_T .
$$
Sum over $T\subseteq U$ such that $A\cup B\cup T$ is
even and no component meets both $A$ and $B$. Indeed,
a nontrivial component retaining $k$ tags has sign $+1$
before removing them. Its remaining sign is $(-1)^k$
since each removed degree is even and the tags are
independent. A discarded component supplies its original
sign. This gives exactly the displayed weight. If some
sites are excluded, first restrict to the smaller exterior
$U'$ and then multiply by $H_{U'}/H_U$, which has
nonnegative logarithm.

## A bound for one set of tags

Let $P=N(A)\cap U$. Suppose some subset of $A$ has odd
neighbourhood in $U$ exactly $P$. In particular one tag
seeing all of $P$ suffices. For completions of $A$ alone
write $J_A$. We claim
$$
                    J_A/H_U\ \ge\ r_P^U .                       \tag{1}
$$
All inequalities between series are coefficientwise.
Let $g(C)=[z_C](-\log H_U)\ge0$ for nonempty $C$. Put
$M=\partial A\cap U$ and $M_D=\partial D\cap U$.
A uniformly random subset $D$ of $A$ enforces evenness
at the tags by averaging the sign on $M_D$. On $U$ the
selected vertices must have odd degree precisely where
they lie in $M$. Thus the replica identity gives
$$
 \frac{J_A}{H_U}=\mathbb E_D\exp\!\left(
 \sum_{C\ne\emptyset}g(C) z_C
   (1-\mathbf1_{|M\cap C|\ {\rm even}}(-1)^{|M_D\cap C|})
                                           \right).
$$
Compare with $r_P^U$, whose logarithm keeps just the
terms meeting $P$ oddly. For a partition into such parts,
each part meeting $M$ oddly already has multiplier one.
Each of the other $k$ parts gives twice the indicator of
one binary linear equation on $D$. The equations are
consistent by the hypothesis on $P$. They hold together
with probability at least $2^{-k}$. This proves (1).
For mere nonnegativity the average works without that
hypothesis.

We also need a bound on the difference. With
$b=Z_{U-P}/Z_U$ and $r=r_P^U$ we have
$$
                   0\le b^2-r\le (b-1)^2 .                   \tag{2}
$$
Indeed $\log b^2$ keeps every part meeting $P$, so
$b^2\ge r$. For the upper bound, $1+r-2b$ is twice
the contribution of positive even numbers of selected
sites of $P$ in $Z_U/Z_U$, selecting in the numerator.
Since $P$ is independent, for each such subset $L$
the contribution is $(z/2)_L$ times the sign ratio
on $U-P$ at $\partial L$, times $b$. Both factors are
nonnegative by the signed logarithm.

## A complete join between the contacts

Put $Q=N(B)\cap U$. Suppose the hypothesis of (1)
holds on both sides and every member of $P$ sees every
member of $Q$. This part of the proof allows an arbitrary
graph on the other exterior sites. Write $W=U-(P\cup Q)$.
A completion cannot meet both contact sets, since this
would connect two opposite tags. Inclusion-exclusion gives
$$
 J=J_A|_{U-Q}+J_B|_{U-P}-H_W .
$$
Use $b_P=Z_W/Z_{U-Q}$, $r_P=r_P^{U-Q}$ and the analogous
quantities with the roles interchanged. Set $a=b_P-1$,
$b=b_Q-1$ and $F=Z_{U-Q}Z_{U-P}/(Z_W Z_U)$.
By (1) and (2),
$$
 \begin{aligned}
 J/H_U &\ge F^2(r_P b_Q^2+r_Q b_P^2-b_P^2 b_Q^2)\\
       &=F^2\big(r_Pr_Q-(b_P^2-r_P)(b_Q^2-r_Q)\big)\\
       &\ge F^2(1-a^2 b^2).
 \end{aligned}                                                   \tag{3}
$$
Here $F$ has nonnegative logarithm, keeping just the
terms of $-\log Z_U$ that meet both contact sets.

Set the interaction on all edges between $P$ and $Q$
from $-1$ to zero. This kills every monomial meeting
both sets, giving
$$
 Z_* = Z_{U-P}+Z_{U-Q}-Z_W,\qquad
                 Z_*/Z_U=F(1-ab).
$$
The ratio $Z_*/Z_U$ has nonnegative logarithm. Indeed
for edge weights $w_{ij}\in[-1,1]$ in the signed polynomial
the derivative of its logarithm with respect to $w_{ij}$
is
$$
 \frac{z_i z_j}{4}\,
 \frac{Z_{U-\{i,j\}}((w_{ik}w_{jk}z_k)_k)}
      {Z_{U-\{i,j\}}(z)} .
$$
The prefactor kills both endpoint variables in the denominator.
The ratio has nonnegative logarithm by the signed interaction
formula, since the multipliers have absolute value at most
one. Integrate from $-1$ to zero one edge at a time.
Consequently the last expression in (3) factors into
two nonnegative series,
$$
                     (Z_*/Z_U) F(1+ab).
$$

On a chain graph each nonempty tag set has a member
seeing its entire contact set. If both colours are present,
all left tags follow all right tags in the order, since the
tags are independent. Each site of $Q$ is before some
right tag and each site of $P$ is after some left tag.
Thus $Q$ sees all of $P$. This proves every required
weight nonnegative, including on induced subgraphs.
Apply the transfer theorem and take products across
connected components to conclude.

The [tag removal argument](tag-removal.md) handles arbitrary
connecting paths for small sets of tags or contacts on one
side and identifies a limit of the exclusion method.

## Formalization

Written proof without Lean formalization. Run
`python3 -B chain_contacts_check.py` with assertions enabled.
The [checker](chain_contacts_check.py) generates all 254
orders beginning on the left and ending on the right on
two through nine vertices. It checks the component expansion,
the root cost formula and the sign hypothesis. For 4,083
independent tag sets meeting both colours it tests the
completion formula against the weights of the columns.
Across 224,100 exterior restrictions it checks the two
one-sided estimates, the ratio with simultaneous contacts
excluded and the nonnegativity of the completion sum.
