# Matching the flips at one end of an edge

The [oriented edge](oriented-edge.md) asks for a product preparation
with no stabilizer selecting the head alone. There are two questions.
Can we reproduce all coefficients selecting the head? What must we
spend on the other coefficients to do it? The first question has an
exact answer by connected components. A family of overlapping squares
will show why the second question requires more care.

## Which coefficients can we reproduce?

Write $K_S$ for a stabilizer product on a bipartite graph,
$h_S=(-1)^{|S|+e(S)}$ and $W_S=h_SK_S$. In these coordinates the
all-minus expectation after colour transposition is the sum of the
coefficients. Call its zero hyperplane the face hyperplane. Work
with graph-diagonal sums of one-qubit Pauli products.

Fix a site $i$. Form a graph on the sets $S$ containing $i$.
Join distinct $S,T$ if $K_S,K_T$ commute at each individual site,
equivalently
$$
                S\cap\partial T=T\cap\partial S,               \tag{1}
$$
where $\partial$ records the sites with odd neighbour count.
For such a pair $W_S W_T=W_{S\triangle T}$, since local commutation
makes partial transposition multiplicative on the two strings.

**Theorem.** Prescribe the coefficients $a_S$ of $W_S$ for
$S\ni i$, leaving all other coefficients free. A Pauli product
preparation in the face hyperplane realizes them exactly when
$$
                \sum_{S\in C} a_S\le0                          \tag{2}
$$
on every connected component $C$ of (1).

**Proof.** Twirl the products by the stabilizers. Up to a positive
scalar each resulting column is a character on a locally commuting
subgroup, extended by zero. Indeed the surviving labels are exactly
those matching the local axes, and signs multiply also in the $W$
coordinates. Every column used has zero all-minus value, since
each has nonnegative value. Its character is therefore nontrivial.

If the subgroup meets the prescribed labels, they form one coset
of its subgroup omitting $i$. The coset is a clique in (1).
The character sums to zero on it unless trivial on the smaller
subgroup, in which case the coset has only minus signs. This
proves necessity.

For sufficiency send positive mass to negative mass along paths
in each component. For one unit from $S$ to $T$ on an edge use
$$
       (I+W_S)(I-W_T)=I-W_{S\triangle T}+W_S-W_T .             \tag{3}
$$
These columns are positive and diagonal in a product basis.
Contributions at internal vertices
cancel. For each remaining negative unit at $S$ use $I-W_S$.
All columns have zero all-minus value. This proves the claim.
$\square$

In particular the unpaid part of this construction is completely
explicit. If $m=-\sum_{S\ni i}a_S$, it is
$$
                  m I+\sum_D p_D(I-W_D),                    \tag{4}
$$
where $p_D$ is the total amount sent along edges of difference
$D$, counting both directions positively. These charges can be
optimized by a linear program with flow conservation and one
capacity per difference. Larger commuting subgroups are allowed
in the theorem even though the construction only uses two generators.

## The price of an oriented edge

Orient $f$ towards $i$. Use $B=G-\{f,i\}$, and let $A,D$ be the
neighbours in $B$ of $f,i$ respectively. Use the sign ratios
$r=R_A$, $s=R_D$, $c=R_{A\cup D}$ on $B$. Write
$P=K_f$, $U=K_i$, $F=\prod_{j\in B}(I+z_j K_j)/Z_B$, dressing
the generators in $G$. Put $M_f=(r+P)F$, $M_i=(s+U)F$.
With the variables squarefree define
$$
       E(\lambda)=[z_B]\big((c+PU)F+\lambda sM_f\big).
                                                                    \tag{5}
$$
The original oriented operator is $E(1)$. Every $E(\lambda)$
has zero all-minus value, as the evaluation of $F$ is one,
that of $PF$ is $-r$ and that of $PUF$ is $-c$.

**Corollary.** Suppose $G-i$ is connected and its full $Q$ has
the [uniform reserve](uniform-reserve.md), meaning that all
$I-W_J$ for nonempty $J\subseteq G-i$ can be subtracted once
simultaneously with a Pauli preparation left over. Suppose also
that its proper induced operators have Pauli preparations.
Then $E(\lambda)$ has a Pauli preparation for some finite
$\lambda\ge0$ exactly when (2) holds for
$$
 a_S=\begin{cases}
     h_S b(V-S)& f\in S,\\
     0&f\notin S,
 \end{cases}
 \qquad S\ni i,\qquad b(T)=[z_T]1/Z_G .                     \tag{6}
$$

These are precisely the prescribed coefficients of (5), so necessity
is immediate even without the hypotheses. For sufficiency,
$m=[z_B]c$ by the all-minus value of the joint selection.
Consequently $[z_B]cF-mI$ is already a nonnegative sum of
dressed $Q$ operators, by expanding the product. Also
$$
 [z_B]sM_f=\sum_{T\subseteq B}([z_{B-T}]s)\widehat Q_{T\cup\{f\}} .
$$
The full term has weight one and pays every remaining charge
in (4) if $\lambda\ge\max_J p_J$, with maximum zero for no
charges. The other terms have preparations by hypothesis.
This proves the corollary.

There is a useful refinement. Whenever a connected induced
operator in either sum has the uniform reserve, we may credit
its weight once to every nonempty difference contained in its
support, simultaneously. This gives a sufficient test at a
specified price. The example below quantifies its limitation.

On all $73{,}723$ bipartite blocks of orders four through twelve,
(2) holds in all $3{,}035{,}928$ orientations. Of $72{,}316{,}712$
component sums, $22{,}242{,}280$ vanish. In $375{,}300$ of those
zeros there are nonzero summands of both signs. One cannot
simply discard the zero entries of (6) before forming the graph.
On a square the positive entry at the full set has a single
neighbour, of weight zero.

The [descent lemma](free-edge.md#descent-for-the-oriented-edge)
gives every positive entry a path to a smaller negative entry
at all orders. It also proves completion for physical paired
coefficients under a product bound on the background.

The uniform reserve theorem now gives finite prices through order
twelve. These are prices for the squarefree coefficient with Pauli axes.
The [stationary test](stationary-edges.md) concerns the physical
table and allows arbitrary axes. Price one on all these blocks remains open.

Allowing [three tilted sites](tilted-columns.md) solves
matching for (6) at every order in both orientations. At
a second singular cut the entire class with zero sum can
be matched with Pauli moves alone.

## How much can an independent input pay?

The prices need not be uniform over induced subgraphs. In fact
one can use both orientations with different weights on every
support. At a positive singular pass on a connected graph with
the edge $fi$, keep all background variables formal. For each
$T\subseteq B$ suppose there are nonnegative $l_T,m_T$ giving a
product preparation of
$$
 C_T=[z_T]\big((c+PU)F+l_T s M_f +m_T r M_i\big).            \tag{7}
$$
For example use (5), reverse it, or take a convex combination.
Assume also preparations for every coefficient of $F,M_f,M_i$.
Arbitrary product axes suffice here.

**Test.** For every $J\subseteq B$ require
$$
 \begin{aligned}
 t_i\sum_{T\supseteq J} t_{T-J} Z_{B-T}(t) l_T [z_{T-J}]s
       &\le Z_{B-J}(t),\\
 t_f\sum_{T\supseteq J} t_{T-J} Z_{B-T}(t) m_T [z_{T-J}]r
       &\le Z_{B-J}(t).
 \end{aligned}                                                \tag{8}
$$
Then the independent input is fully separable. Strict inequalities
give the local result for arbitrary perturbations. With a common
one-way price $l_T=\lambda$, $m_T=0$, it suffices that
$t_i s(t)\lambda\le1$, by deletion monotonicity of sign ratios.

To prove the test use the [averaging map](physical-transfer.md)
$\mathcal E$ on $B$, with weights $w_J=t_J Z_{B-J}(t)>0$.
Let $V_B$ denote the dressed physical numerator. For any sign
ratio $d$ on $B$,
$$
 d(t)V_B-\mathcal E(d F)
 =\sum_J w_J\big(d(t)-d_{B-J}(t)\big)\widehat Q_J\ge0 ,
$$
where $d_{B-J}$ uses the restricted mask and the order is
separable. Thus the three tables
$$
 (r(t)+P)V_B,\qquad (s(t)+U)V_B,\qquad (c(t)+PU)V_B
$$
dominate $\mathcal E(M_f),\mathcal E(M_i),\mathcal E((c+PU)F)$,
respectively. With multipliers $t_f,t_i,t_ft_i$ the three
physical tables sum to the required state in unnormalized units
by $1=t_f r(t)+t_i s(t)+t_f t_i c(t)$.
Use $t_ft_i\sum_T w_T C_T$ for the joint term, paying the
two extra sums from the first two averages. At $[z_J]M_f$ and
$[z_J]M_i$ the amounts available are exactly those in (8) after
dividing by $t_f t_J$ and $t_i t_J$, respectively. This proves
the global conclusion. For a common one-way price, the sum
in the first line without $t_i\lambda$ is
$Z_{B-J}(-_D t)$ by convolution. This gives the stated
simplification.

For strict inequalities every single-end coefficient remains
with positive weight. So does every $\widehat Q_J$ for nonempty
$J\subseteq B$ in the difference for $c$. Indeed each component
of $B$ meets $A\cup D$. A shortest path from a deleted site to
this mask contributes strictly to the logarithm of the ratio
and disappears on deletion. These background operators, the two
single-end families and all $C_T$ span the face hyperplane.
They have distinct leading labels $J$, $J\cup\{f\}$,
$J\cup\{i\}$ and $T\cup\{f,i\}$ with coefficient one in the
$K$ basis and all other labels are proper subsets. Only the
background family omits the empty index. The
[local argument](local-separability.md) gives the claim.

## Prices survive substitution

The [three-row construction](edge-copy.md) also preserves prices.
Fix a common pair $l,m\ge0$ in
(7) on every restriction. Assume Pauli preparations of the
coefficients of $F,M_f,M_i$ and (7). Then Pauli preparations still
exist after replacing an independent set of other vertices of
degree at most five by arbitrary numbers of copies at fixed
coherences in $(0,1)$. All remaining variables stay squarefree.
When $m=0$ one may omit the hypothesis and conclusion for $M_i$.

Here is the extension of the matrix calculation. Take rows
$F,z_f M_f,z_i M_i$ and the series in (7) tagged by $z_f z_i$.
Use $x=z_f r$, $y=z_i s$, $d=z_f z_i c$. The denominator matrix
and numerator column are
$$
 Z_B\begin{pmatrix}
 1&0&0&0\\
 -x&1&0&0\\
 -y&0&1&0\\
 -d&-l y&-m x&1
 \end{pmatrix},\qquad
 \begin{pmatrix}1\\ z_f P\\ z_i U\\ z_f z_i PU\end{pmatrix}
 \prod_{j\in B}(I+z_j K_j).
$$
For $m=0$ simply drop the third row and its matrix column.
Deletion and the contact sign average use exactly the same
tag rule. In the matrices $W,C$ of the three-row proof the
bottom left entry is the sum of the direct contribution
and the two contributions through an intermediate row,
with weights $1,l,m$. Each is nonnegative by the same sign
ratio and deletion inequalities.

The only new reserve inequality is also in the bottom left
entry. In every product of triangular matrices a path from
the first row to the last either goes directly or passes
through exactly one intermediate row. Inversion preserves
this description by expansion in the strictly lower part.
Thus the entry in the reserve inequality is affine in $l,m$.
Its constant is the old calculation with the step $21$
suppressed in the three-row denominator, numbering from zero.
Its coefficient of $l$ is the old calculation with the direct
step $20$ suppressed instead. Exchange the endpoints for $m$.
The same [partition check](edge_copy_check.py) certifies the
two polynomials separately through degree five, on $3{,}524$
and $3{,}522$ orbit coordinates respectively. This proves
the extension including the bound $W P_X\ge E$.

## Keeping formal copies of other vertices

Under the same hypotheses one may replace the chosen sites
by odd numbers of copies, now retaining the squarefree
coefficient on all copies. For general counts, certification
on every restriction with at most two representatives
of each chosen type implies certification on every restriction
with arbitrary multiplicities. For an even number leave one site
alone and replace the other by an odd number.

Here are details of the one-site step. Use $W,E,O,T$ and $P_X$
from the three-row proof, so the identity part of the linear
coefficient is $WE$ and $WP_X\ge E$. The $X,Y,Z$ signals
are $TE,-\mathrm i TO,WO$. With $h=\sum x_j$ for the new
variables set
$$
             L=(I\cosh h-W\sinh h)^{-1}.
$$
The new column is
$$
 L\prod_j(I+x_j X_j T)\big(E+Z_{\rm copies}O\big).
$$
Indeed summing the two parities gives the old denominator
matrix times $I\cosh h-W\sinh h$. All matrix factors in the
[odd-copy calculation](squarefree-twins.md) are now functions
of the same $W$ and act from the left on rows. For clarity,
$L$ has nonnegative coefficients by expansion in $W-I$ and
the odd part of $W^{-1}L$ equals
$$
         \sinh h\big(I-(W^2-I)\sinh^2 h\big)^{-1}\ge0 .
$$
For a subset $S$ of copies multiplying $O$, use the $Z$ group
for even $|S|$ and the $Y$ group for odd $|S|$, replacing the
axis by the signed string with $Y$ on $S$ and $Z$ elsewhere.
The sign is $(-1)^{\lfloor |S|/2\rfloor}$. Multiply by the odd
part of $x_S W^{-1}L$ or $x_S L$ respectively. The sums of
these multipliers in each group are both the odd part of
$J=L\sinh h$, since $L\cosh h=I+WJ$.

In a joint $X$ word let $u,v$ sum the variables of the positive
and negative bits. Put $D=2L\sinh u\sinh v$, $B'=L\sinh(u-v)$.
After paying the two groups the remaining odd part is that of
$$
 E+D(WP_X-E)+\tfrac12\sum_{a=\pm1}
       (J-WD+aB')(P_X+aTE).
$$
Expand using $L( I\cosh h-W\sinh h)=I$ to check the identity.
For the minus sign the matrix multiplier is
$$
 2\sinh v\,(I\cosh v-W_u\sinh v)^{-1},\qquad
 W_u=(W\cosh u-I\sinh u)(I\cosh u-W\sinh u)^{-1}.
$$
This is nonnegative since
$W_u-I=(W-I)e^u(I\cosh u-W\sinh u)^{-1}\ge0$.
Exchange $u,v$ for the plus sign. This proves the odd step,
and induction applies to the other sites since all their
contacts are still formal.

For instance, suppose every block has order at most twelve after
retaining two representatives of each chosen type, or one when
only one is present. Then there is a common finite price for (5)
on all restrictions retaining the edge, independent of those
multiplicities. Indeed the corollary applies to the block of
the distinguished edge, and ordinary certificates attach at
cut vertices as detailed below. Take the maximum over the
finite reduced family, since increasing the price only adds
a prepared term. The odd-copy argument now applies.

## An exponential gap in charging the differences

Take left sites $i,u,v$ and right sites $f,g$ and a set $R$
of $k\ge1$ more sites. Give $f$ neighbours $i,u$, give $g$
all three, and give each site of $R$ neighbours $u,v$.
Every site lies on a square sharing the edge $ug$.
The graph is two-connected. Orient $f$ towards $i$.

**Example.** Price one works for every $k$. Charging (4) only
against the individual uniform reserves in the corollary’s two sums
requires $\lambda\ge4^k$.

For the first claim keep at most two sites of $R$. This leaves
at most seven vertices, so the ordinary block certificates and
the [oriented certificates](oriented-edge.md) through order eight
suffice. The latter extend over attachments at any cut vertex by
the usual gluing rule. For an ordinary shared site, take the
linear term of the denominator matrix and of the numerator as
in the three-row proof. The former gains the sign ratio from
the attachment, and the latter gains its neighbouring $Z$
string. Both acquire the quotient on the attachment with the
shared site omitted. At $f$ the terms without its selection
contain $r$ or $c$ and at $i$ they contain $s$ or $c$, giving
exactly the same rule. This also works at price $\lambda$, when a single edge
gives $\lambda(I+K_f)+(I+K_f K_i)$ directly. Apply the odd-copy argument.

For the second claim take any $S=\{i,f,g,u\}\cup J$ with
$J\subseteq R$. The prescribed coefficient is positive and
equals $3^{k-|J|}$, since the complement is a star at $v$, with reciprocal weight three per edge by gluing.
Its only neighbour in (1) is $S-\{f,g\}$. Indeed the letter at
$i$ forces either both $f,g$ or neither. At $f,g$ compatibility
then forces $u$ present and $v$ absent in either case. Every
site of $R$ consequently sees odd parity and must keep its
selection. Thus $4^k$ units must cross edges of difference
$\{f,g\}$. The first sum, from $cF$, cannot pay this difference
since it never contains $f$. In the second sum $s=R_{\{g\}}$,
so every term retaining $g$ has weight zero except the full
term. Its credit for this difference is just $\lambda$.

In fact every Pauli preparation has to use the indicated
two-generator columns. Any column contributing positively at
$S$ must have another flip since its character is nontrivial.
Its flip coset is a clique of size at most two, so it is precisely
the column (3) from $S$ to its unique neighbour. Thus the large
charge is unavoidable. A sharper estimate must
use more of the remaining operator than the uniform reserve.

The [one-colour calculation](colour-reserve.md) gives the exact
amount available from the full term for this difference alone.
It also shows on a six-cycle why different demands need to be
tested simultaneously.

## Formalization

Written proof with an integer computation, without Lean verification.
The [component verifier](flip_components.cpp) takes one short
graph6 block per line. It enumerates each compatible triple
$S,T,S\triangle T$ once, in decreasing mask order, and joins
each pair at every shared site. It then uses the reciprocal
recurrence to check (2). Through order twelve every intermediate
reciprocal sum is bounded in magnitude by the number of ordered
partitions, at most $12^{13}$. Each component sums at most
$2^{10}$ entries on at most ten residual sites, so signed
64-bit arithmetic suffices. The [additional check](flip_components_check.py)
tests the projection, prices and forced differences independently. It compares all components
through order eight, checks 254 forced transfers and reconstructs
each coefficient in 45 rational examples of (8). In the examples
the full support exceeds the uniform sufficient price while
both inequalities with variable prices hold strictly.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror flip_components.cpp -o /tmp/flip_components
for n in {4..12}; do nauty-geng -qbC "$n"; done | /tmp/flip_components
python3 -B flip_components_check.py
```
