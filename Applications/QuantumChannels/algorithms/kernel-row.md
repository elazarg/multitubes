# Removing odd groups from a parity kernel

Fix an odd selection $X$ on the left of a bipartite graph.
The [mixed problem](mixed-colours.md) asks for products of
two nontrivial characters. On this row the left character can
simply be negative at $X$. Which right-hand entries can we
supply without spending anything on another row?

Write $Q$ for the binary space of right sets $Z$ such that
$X\cup Z$ has even induced degrees. Each site of $Z$ must
see $X$ evenly and the sum of the incidence vectors on $X$
must vanish. A right site missing $X$ can be toggled freely.
Sometimes several sites can be toggled together. For example,
on three left sites the three pairs sum to zero, and none of
their proper nonempty subfamilies do.

Choose disjoint odd sets $C_1,\ldots,C_m$ in $Q$ such that
every word of $Q$ contains or misses each $C_i$ in its entirety.
Put $J=\bigcup_i C_i$ and let $K$ be the subspace of words
missing $J$. For $F\subseteq [m]$ write $C_F=\bigcup_{i\in F}C_i$.
Every word is uniquely $C_F\cup Y$ with $Y\in K$.
Put $U=G-X$, $H=U-J$, and let $c$ be the zero-pattern reciprocal.
The mixed entries on this row are
$$
       r(F,Y)=(-1)^{1+|F|+|Y|}c(U-C_F-Y)
                 \qquad ((F,Y)\ne(\varnothing,\varnothing)).
$$

**Theorem.** One can supply all entries with $F\ne\varnothing$
using mixed columns confined to this row. The remainder on
each nonempty $Y\in K$ is
$$
 (-1)^{1+|Y|}
       \sum_{F\subseteq[m]}(-1)^{|F|}c(U-C_F-Y).                \tag{1}
$$
The sum without its prefactor is the weight of partitions of
$U-Y$ in which no $C_i$ consists entirely of singleton parts.

There is also room for simultaneous changes. Put
$$
 q_i=\prod_{j\in C_i}(1+\deg_U j),\qquad
 M_\beta(H)=\sum_{Y\in K}(-1)^{|Y|}\beta(Y)c(H-Y)
$$
for each character $\beta$ of $K$, including the trivial one.
All $M_\beta(H)$ are nonnegative. If all $q_i\ge2$, one
can replace $r(F,Y)$ for $F\ne\varnothing$ by
$r(F,Y)-b(F,Y)$ provided
$$
    \sum_{Y\in K}\beta(Y)b(F,Y)
       \le M_\beta(H)\prod_{i\notin F}(q_i-2)
          \qquad(F\ne\varnothing,\ \beta\in\widehat K).       \tag{2}
$$
Subtract $\sum_{F\ne\varnothing} b(F,Y)$ from (1) as well.

**Proof.** First consider the unchanged entries. In the
connected partition expansion of $c(U)$ let $I$ be the right
vertices that are singleton parts. The partition contributes
its weight times $-(-1)^{|Z|}$ on words $Z\subseteq I$ in
$Q$ and zero elsewhere. If $I$ contains any $C_i$, parity
is nontrivial on this subspace, giving a mixed column.
Otherwise the partition contributes only on $K$.
Inclusion-exclusion gives (1).

We prove the quantitative assertion. On any graph $B$
obtained from $H$ by adding edges among left sites, define
$M_\beta(B)$ by the same sum. A partition contributes its
weight times
$$
       \sum_{Y\in K:\ Y\subseteq I}(-1)^{|Y|}\beta(Y).
$$
This is zero or the size of the subspace in the sum.
Each partition weight increases weakly with edge additions.
Indeed the connected weight $[z_S](-2\log Z(z/2))$ on a
nonempty part $S$ satisfies the same deletion and contraction
recurrence as $c$ on the induced graph. The edge substitution
works in the logarithm because the correction squares to
zero. The contracted connected weight is nonnegative on
arbitrary simple graphs. Thus $M_\beta(B)\ge M_\beta(H)\ge0$.

For a nontrivial character $\chi$ on the group of $F$,
consider the quantity
$$
       A_{\chi,\beta}=\sum_{\chi(F)=-1}\sum_{Y\in K}
                                      \beta(Y)r(F,Y).
$$
Extend the entries at $F=\varnothing$ to make each sum
over $F$ zero, separately at every $Y$. Fourier inversion
then gives weight $2A_{\chi,\beta}/(2^m|K|)$ on the
column $-\chi(F)\beta(Y)$. This reproduces precisely the
required entries off $K$, and leaves the sum over $F$ on
$K$. We need to show that these weights stay nonnegative
under the changes.

Apply the [independent coin expansion](singleton-coins.md)
to the sites of $J$ of positive degree in $U$. Sites of
degree zero give a factor one. Contracting any chosen
$D\subseteq J$ of positive-degree sites adds edges only
among the left sites of $H$. The choices and added edges
are independent of $Y$, which consists of right sites off $J$.
Thus after summing against $(-1)^{|Y|}\beta(Y)$ the weight
for $D$ is at least
$$
                  M_\beta(H)\prod_{j\in D}(\deg_U j-1).
$$
This substitution of a lower bound is valid even in the
alternating sum defining $A_{\chi,\beta}$. Indeed for fixed
$D$ a group meeting $D$ must stay unselected and gives a
positive factor from its remaining leaves. Every other group
can be omitted with factor $t_i$ or selected with factor one,
where $t_i$ is two to the number of its positive-degree sites.
On the available groups the signed sum is
$$
      \tfrac12\left(\prod_i(t_i-\chi(\{i\}))
                        -\prod_i(t_i-1)\right)\ge0 .
$$
Summing the lower bounds now gives factor $q_i$ at each
omitted group, since each positive-degree site contributes
$2+(\deg_U j-1)$. Consequently
$$
 A_{\chi,\beta}\ge \frac{M_\beta(H)}2
     \left(\prod_i(q_i-\chi(\{i\}))-\prod_i(q_i-1)\right).
$$
By (2) the decrease in $A_{\chi,\beta}$ is at most
$$
 \frac{M_\beta(H)}2
     \left(\prod_i(q_i-1)-\prod_i(q_i-2+\chi(\{i\}))\right).
$$
The first bound dominates the second by expanding both
outer products about $q_i-1$. Only even positive orders
survive in their sum after removing the constant twice.
This proves the assertion.

## The remaining interaction between rows

There is a simple extreme choice if only one row matters.
Use every partition on which the shortened space
$Q_I=\{Z\in Q: Z\subseteq I\}$ contains any odd word.
Again parity gives a column on that entire space.
This supplies every odd word and leaves only nonpositive
entries on even words containing no odd subword in $Q$.
The exception is necessary for a rule working separately
on each partition. If $Q_I$ is nonzero and entirely even,
that partition alone gives a strictly negative sum over
the nonempty words. Every column with left space spanned
by $X$ has sum one when summed over all nonempty
words of $Q$, by character orthogonality.

Taking $K=0$ and singleton groups recovers the
[whole-row bound](singleton-coins.md). With arbitrary $K$
the reduction can be applied to all odd left rows at once.
Applying the transposed rule to all odd right rows as well
would count some entries twice. Already a pair of nonadjacent
sites on opposite sides can be used by either rule. A
general construction still has to allocate these shared
entries and supply the residual terms on the smaller spaces.

The [four-terminal construction](mixed-four.md) coordinates
the rows by processing left sets in decreasing order. On
five terminals a pair of overlapping children can be needed.

## Formalization

Written proof and exact integer checks without Lean formalization.
Run `python3 -B kernel_row_check.py` with assertions enabled.
The [checker](kernel_row_check.py) tests 29,790 choices of
row and groups on the two-connected bipartite representatives
through ten sites. Of these 2,405 use a group of size greater
than one. It reconstructs the columns and the remainder,
and checks 85,384 bounds against the maximum decrease allowed
by (2).
