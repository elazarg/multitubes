# Copying with six types or local binary rank four

At a vertex $v$ of a bipartite graph group its neighbours by
identical open neighbourhoods. Write the adjacency matrix between
the colours with $v$ on the row side and keep only columns incident
to $v$. The rank of this matrix over $\mathbb F_2$ will be called
the local rank at $v$. Its row at $v$ consists of ones.

**Theorem.** Assume [squarefree Pauli certificates](squarefree.md)
for all induced subgraphs. In [simultaneous substitution](joint-substitution.md)
one may also substitute at any number of vertices satisfying at least
one of these conditions.

* At most six neighbour types occur.
* At most seven types occur and every other row meeting them misses
  at most four types.
* The local rank is at most four.

Each type can contain arbitrarily many sites. The marked expressions
include arbitrary independent copies. The colour partial transpose
decides full separability for independent dephasing, with the same
local conclusion at connected positive singular passes with an edge.
For the squarefree property itself, a class of copies at such a
vertex can be reduced to two if larger. One can iterate on either
side. We also obtain the [strong branch inequality](copy-branches.md)
for three types with no overlap condition.

**Corollary.** The squarefree property through global binary rank
four is equivalent to the property on the graph with two copies
of each nonzero binary quadruple on each side and dot product one
for adjacency. This is one 60-site graph, including all its induced
restrictions. Indeed rank factorization represents every graph in the
class by repeated labels and isolates. Reduce each label to at most
two representatives, keeping different labels separate even if their
neighbourhoods coincide. Conversely the doubled graph has rank four.

This is a finite reduction for the [correlated simplex](double-triples.md).
Verification on the doubled graph remains open. For independent
noise the [30-site calculation](dot-four.md) already settles rank four.
The local theorem also applies at unbounded global rank. For instance,
start with all eight affine labels described below, duplicate them
arbitrarily and attach a matching of new columns to arbitrarily many
other rows, all missing $v$. Those columns do not affect the test at $v$.

### Size of a direct verification

There is a substantial gap between a finite reduction and a
feasible enumeration here. Even after exchanging twins, changing
basis and exchanging the colours, the rank-three verifier's approach
would encounter more than $5\cdot 10^{18}$ orbits of pairs
(restriction, stabilizer word) on the doubled rank-four graph.

Indeed each of the 30 labels has six choices of retained count
and selected count, $0\le s\le n\le 2$. Require at least two
retained neighbours for every label, even absent ones. Among its
eight opposite neighbours there are only $1+8\cdot 2=17$ patterns
violating that requirement. Thus a union bound leaves at least
$6^{30}-510\cdot 6^{22}$ pairs passing this stronger minimum-degree
test. Divide by $2|\mathrm{GL}(4,2)|=40320$ to get the bound.
For restrictions alone replace six by three and seventeen by
nine, still giving more than 4.8 billion orbits. These bounds
concern this symmetry reduction only. A proof covering many
restrictions together would avoid this count.

## Why the affine planes matter

When the local rank is at most four, extend the all-ones row to
a basis and pad with zero rows to get four rows. Each type is
labelled by a distinct point of $\mathbb F_2^3$ from the last three
rows. Every other row is an affine function on these labels.
It vanishes everywhere, nowhere or on a plane of four points in
the ambient space. On six or more labels any contact therefore
meets at least two. On four labels forming an affine plane every
contact meets zero, two or four. The latter extra saving will
be used only at order eight.

Deleting other vertices may identify old types. We can keep
the old groups and discard empty ones, so the hypotheses still
suffice. In the squarefree reduction restore copies in reverse
order. Repeating a column keeps its type and repeating a row
cannot split the types. The local rank does not increase.

## A sharper cost for an even group

Use the notation and induction of the
[five-type proof](neighbour-types.md#the-inequality).
We recall the necessary formulas. Set $H=G-v$, $N=N_G(v)$,
$B=H-N$, $F=L_H/Z_H$ and $F_0=F|_{z_N=0}$. Work modulo squares
in $N$ after the [quadratic reduction](joint-substitution.md#two-bounds-from-one-calculation).
Number the types by $I$, write $C_i$ for the contacts in $B$,
$h_i$ for the sum of variables of type $i$, $a_i=\cosh h_i$,
$b_i=\sinh h_i$, $x_i=b_i/a_i$. Set subscripts on $a,b,x$
denote products. Put
$$
 r_S=Z_B(-_{\triangle_{i\in S}C_i}z)/Z_B,\quad
 Q(x)=\sum_S(-1)^{|S|}r_S x_S,\quad M=1/Q(x),\quad c_S=[x_S]M .
$$
Then $c=Z_B/Z_H=M/a_I$, $R=Z_H(-_N z)/Z_H=M Q(-x)$
and $l=\sum_i r_i h_i$. We prove $R(1+l)F_0\ge_P E_N F$
where $E_N$ keeps selections of even size in $N$. With at most
three types we prove the inequality with $F$ itself.

In a selection let $O$ be the types used oddly, $D$ those used
a positive even number of times. Use $w_O=c_O$ by default.
If every contact of $O$ meets at least two of its types we may
instead use $w_O=\prod_{i\in O}r_i$. Use this option on sets of
size at least six in the overlap and affine cases, and on affine
planes in the eight-type case. It only decreases $w_O$, by keeping
singleton blocks in the exponential of $\log M$.

For either sign the selection in $L_H/Z_B$ costs at most
$$
                 w_O\prod_{i\in D}\left(\frac{1+r_i}2\right)^2 F_0 .
                                                               \tag{1}
$$
Indeed the [mixed insertion argument](neighbour-types.md#what-an-even-group-costs)
gives $c_O A_D^2 F_0$ with $A_D=Z_{B-\cup_{i\in D} C_i}/Z_B$.
For the cheaper option use the
[double-contact insertion](double-contacts.md#where-overlap-enters)
on all selected sites. This gives $A_{O\cup D}^2 F_0$, and
$A_{O\cup D}^2\le A_O^2 A_D^2\le (\prod_{i\in O}r_i) A_D^2$
by counting the terms of the deletion logarithm. Both proofs
allow exterior powers two. Finally $A_D\le\prod_{i\in D} A_{\{i\}}$,
and $2A_{\{i\}}\le 1+r_i$. Indeed adding the two signs on $C_i$
retains twice the even selections of this independent set, each
with a nonnegative sign quotient on its complement after division
by $Z_{B-C_i}$. The empty selection suffices.

Set $\delta_i=(r_i^2-1)(a_i-1)/2$. The inequality
$((1+r_i)/2)^2-1\le(r_i^2-1)/2$ follows by squaring $r_i-1$.
Thus the cost relative to $F_0$ is bounded by
$$
         c\sum_{O} w_O b_O\prod_{j\notin O}(a_j+\delta_j).       \tag{2}
$$
Here and below take even $O$ for the main estimate, all $O$ for
the stronger one. With $L_i=1/(a_i-r_i b_i)$ we have
$$
 4L_i\delta_i\le L_i(r_i^2-1)b_i^2
              = L_i-a_i-r_i b_i\le L_i r_i b_i .
$$
The last inequality uses $L_i a_i=1+L_i r_i b_i$ and $a_i\ge1$.
All series comparisons are coefficientwise. The logarithm of
$c/L_i$ is nonnegative by deletion. Thus under $c$ each
$\delta_i$ can be replaced by $r_i b_i/4$ in (2).

## Splitting the cost

Replacing every $\delta_i$ immediately charges a term on a single
representative even though $a_i-1$ starts at degree two. Instead
split each nonempty product of these factors equally among its
indices. Keep the distinguished factor and replace just the others.
Put $M_{-i}=M|_{x_i=0}$, and define
$$
\begin{aligned}
 J&=Q(-x)+\sum_i r_i x_i Q(-x)|_{x_i=0}-\sum_O w_O x_O,\\
 U_i&=\sum_{O\subseteq I-i} w_O x_O
       \sum_{D\subseteq I-i-O}\frac{\prod_{j\in D}r_j x_j}
                                  {(|D|+1)4^{|D|}} .
\end{aligned}
$$
In $Rl$ keep $h_i a_i\ge b_i$ and the term
$r_i^2 h_i b_i\ge4\delta_i$ with the other types unselected.
The budget minus (2) is therefore at least
$$
             MJ+\sum_i c\,a_{I-i}\delta_i(4-U_i).              \tag{3}
$$

Choose a multiaffine polynomial $E_i$ on the other labels.
It suffices to check the squarefree coefficients in $x$ of
the following three expressions for nonnegativity,
$$
\begin{aligned}
 \mathcal E_i &= M_{-i} E_i,\\
 \mathcal H_i &= M_{-i}(4-U_i+E_i),\\
 \mathcal T &= M\left(J-\tfrac14\sum_i r_i x_i E_i\right).
\end{aligned}                                                   \tag{4}
$$
The squarefree coefficients of $\mathcal E_i$ can be chosen freely.
Multiply their polynomial by $Q|_{x_i=0}$ and discard powers above
one to recover $E_i$.

Here is why the finite checks suffice. For any multiaffine numerator
$Y$, squarefree positivity of $Y/Q$ implies positivity after
$x_j=\tanh h_j$. Indeed set $u_j=e^{2h_j}-1$, so $x_j=u_j/(2+u_j)$.
After multiplying numerator and denominator by $\prod_j(1+u_j/2)$
both are multiaffine. The [deletion identity](neighbour-types.md#two-scalar-estimates)
writes the new denominator as $P_{-j}(1-u_j D_j)$ with $D_j\ge0$.
For powers two and higher in $u_j$ each coefficient is $D_j$
times the preceding one. Squarefree coefficients change only by
powers of two. This applies to all three lines of (4).

Although $E_i$ itself may have signs, $c\,a_{I-i}/L_i$ is
$M_{-i}$ times a nonnegative factor. Indeed the logarithm of
$c/(L_i c|_{h_i=0})$ keeps exactly the mixed terms meeting
type $i$ and some other type in $\log c$. Consequently
$c\,a_{I-i}(4-U_i+E_i)\ge0$ and
$$
      c\,a_{I-i}\delta_i E_i\le\tfrac14 M r_i x_i E_i .
$$
This proves (3) nonnegative using (4). The
[linear coefficient](joint-substitution.md#the-additional-terms)
and [odd-copy rule](squarefree-twins.md#separating-the-copies)
now give the theorem. As in the five-type proof, handle these
vertices before sites needing the special ten-terminal case.
For a branch with at most three types the full bound gives (I),
so any number of these branches can accompany one branch needing
only the even bound in the [gluing proof](joint-substitution.md#combining-branches).

## Checking the finite identities

For order $n$ use all $n$ points for $\mathcal T$ and the other
$n-1$ points for $\mathcal E_i,\mathcal H_i$. The distinguished
point is labelled zero. The [table](type-payments.txt) gives
positive sums of products on disjoint blocks. A block with digits
listing its points denotes the corresponding coefficient of $\log M$.
A minus prefix denotes the sign quotient $r_S$ on that block.
Dots separate blocks and an underscore is the empty product.
Both kinds of factors are nonnegative by the signed logarithm.
Average over all permutations, fixing zero for rows E and H.
At order eight use the affine group on the binary triples instead,
again fixing zero for E and H. Translate to move any other
distinguished point to zero.

Use full rows through three for the stronger bound. For the even
bound use even rows through six, overlap rows at seven, affine rows
at eight. At lower orders we may ignore any additional savings in (1),
since $c_O-\prod_{i\in O}r_i\ge0$ and the subtractions enter
(4) with nonnegative multipliers. At order one the E and H tests
use the empty set. The constant of T vanishes.

For each partition $p$ into $m$ blocks with $j$ singletons, count
the unions of blocks allowed for $O$, using only singleton blocks
when the cheaper option is prescribed. Call this count $W(p)$.
The coefficient of the partition product for $MJ$ is
$$
         (2+j)2^{m-1}\mathbf1_{\text{all blocks odd}}-W(p).
$$
Indeed $Q(-x)/Q(x)$ doubles odd blocks of $\log M$ and drops even
ones. In the linear term one singleton can be distinguished.
For $M_{-i}(4-U_i)$ the multiplier is
$$
  4-\sum_{D\subseteq\text{singletons}(p)}
            \frac{W(p-D)}{(1+|D|)4^{|D|}} .
$$
Add the E row to this expression to get H. Subtract one quarter
of the E row for each distinguished singleton from the first
expression to get T. Expand each minus block of size $s$ into
partitions with sign $(-1)^{s+\#\text{parts}}$ by the exponential
identity. This verifies (4) on labelled partitions. For example
at full order three E is $25r_{12}/48$ on the two remaining labels,
H is $71/48$ times their logarithm coefficient, and T is $743/64$
times the average of $r_{12}r_0$.

## Seven unrestricted types need a different estimate

In (4) even arbitrary choices of the $E_i$ cannot handle seven
unrestricted types with the default $w_O=c_O$. Use a common contact
set of $m$ independent sites, distinguishing the seven types by
private sites at degree zero. Write $r$ for the ratio on the common
set. Then $r_S$ is $r$ on odd sets and one on even sets. The
highest possible term of $c_S$ is $|S|!r^{|S|}$ from singletons
in the reciprocal expansion.

On all seven labels the coefficient of $r^7$ in $[x_I]MJ$ vanishes.
In units of $7!$ the first two terms give two each, and the four
even choices of size give one each. But on the six remaining
labels, in units of $6!$, the coefficient of $r^6$ in
$[x_{I-i}]M_{-i} U_i$ is
$$
   \sum_{d=0}^6\frac{1+\lfloor(6-d)/2\rfloor}{(d+1)!4^d}
        =\frac{90990173}{20643840}>4 .
$$
Indeed choose $d$ singletons for $D$ and any even size for $O$
from the other labels. The two reciprocal factors supply the
factorials on $O$ and its remaining complement.

Add the top coefficient of $\mathcal T$ to the top coefficients
of all $\mathcal H_i$ weighted by $r_i/4$. This eliminates every
$E_i$ and leaves a polynomial with strictly negative coefficient
at its highest degree seven. The full squarefree coefficient
on the common contacts sends $r^j$ to $(2j)^m$, so the sum is
negative for large $m$. All seven types may have multiple copies.
The calculation rules out (4) with these costs. It leaves actual
separability and sharper costs open.

## Formalization

Written proof with an exact finite calculation, without Lean
formalization. Run `python3 -B type_payments_check.py` with assertions
enabled. The [checker](type_payments_check.py) verifies 138 positive
rational weights on 6,463 labelled partition identities. The search
used linear programming. The checker uses only the Python standard
library, generates all affine permutations by the parallelogram
identity, and tests each labelled partition separately. A separate
division on physical site variables checks 17,920 coefficients of the
scalar difference using (2) on three backgrounds with repeated sites.
