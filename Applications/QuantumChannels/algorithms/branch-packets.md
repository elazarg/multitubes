# Three ways to finish the split

In the [eleven-site obstruction](split-obstruction.md) two
final partitions compete for the same term. There is a third
way to finish. Keep $a,b,y$ together and use the two edges
$c_i r_i$ and four singletons. What happens if we keep the
whole [partition class](partition-classes.md) intact?

**Theorem.** Take two left sites $a,b$ and add any number
$n$ of stars and $m$ of links, with $n+m\ge3$. Each star
adds a left site $c$ and three right sites $r,u,v$ with
neighbourhoods $abc,ac,bc$ respectively. Each link adds
one right site $y$ with neighbourhood $ab$. Mark every $c,r$,
and either both terminals $a,b$ or neither. Every
partition class with this pattern has a Pauli product
preparation, hence so does the entire replica.

In each pattern the partitions keeping all $cr$ pairs
together form a single class. It contains the one-part
partition when the terminal marks agree with the parity
of $m$.
The eleven-site example has $n=2,m=1$ and both terminals
marked. Its class has
325 partitions and three that admit no further split.
Thus the conflict disappears within one class, without
using any of the other classes in the squarefree operator.
The [two-terminal replacement](same-colour.md) already
prepares the total operator for this family.

## Which moves are possible?

First mark both terminals and keep all $cr$ pairs together.
The terminals must be together since neither can meet a
right neighbour alone under these conditions. Indeed a
selected $r$ would have degree two, and a selected $u$
or $v$ next to its terminal would require $c$ and hence
$r$. A selected $y$ requires both terminals or neither.
Away from the part containing $a,b$, each $cr$ is an
isolated edge within its part, and all other sites are
isolated vertices. In the part containing $a,b$, each
star supplies nothing, $cr$, or $cruv$. Indeed $u,v$
need $c$ and parity at $c$ forces them to occur together.
A link can supply $y$. Call $cr$ without $u,v$ and a
selected $y$ single contributions. Their total must be odd
by the marks at $a,b$.

These conditions survive every even merge and split.
For a split of the part containing $a,b$, a selected $y$
forces them to stay together. So does a single contribution
$cr$, since $c$ must stay with $r$ and parity at $r$ then
forces $a,b$ together. Now every $r$ in that part must
stay with its $c$. The other parts split only between
components.

Split off $u,v$ from any full star together with one
single contribution elsewhere. This cut is even at every
site. It turns the full star into a single contribution
and removes the other one. Repeat, then split off pairs
of single contributions until just one remains. All
outside components can be separated. To exchange the
remaining contribution for a different one, merge in the
desired contribution and a third one together, then split
off the old and third together. This proves connectivity.

## A difference of products

Write $T=K_a K_b$. On one star use $X=K_c K_r$,
$U=K_u$, $V=K_v$, $S=XUV$. On a link use $Y=K_y$.
All are ambient stabilizer products. For each branch use
the following four factors.
$$
\begin{array}{c|cc}
 &\text{star}&\text{link}\\ \hline
 M &21+4X+8(U+V)+3UV &3+Y\\
 N &13+4X+4(U+V)+UV &1+Y\\
 C_+ &4+X+S &1+Y\\
 C_- &4-X+S &1-Y
\end{array}
$$
With products over branches the class operator is
$$
     \frac12\left(\prod M-\prod N+
                  T\left(\prod C_+-\prod C_-\right)\right).          \tag{1}
$$

To see this, use the squarefree quotient for the class,
with one variable for each inseparable pair. On a star
use $x$ for $cr$ and $u,v$ for the two remaining sites.
Without $ab$ the denominator and numerator are
$$
 D=(1-u)(1-v)-x,\qquad F=(1+uU)(1+vV)+xX .
$$
With $ab$ the branch factors at a sign $d=\pm1$ are
$$
 R_d=1-dx-xuv,\qquad G_d=1+dxX+xuvS .
$$
Indeed the edge $cr$ alone with the terminals adds three
edges, the full star seven. On a link replace $D,F,R_d,G_d$
by $1-y,1+yY,1-dy,1+dyY$. Take the odd part in $d$ after
multiplication to impose the terminal marks. Writing $z$
for the pair $ab$, the denominator is $\prod D$ plus $z$
times that odd part of $\prod R_d$. The numerator uses
$\prod F$ and $zT$ times the odd part of $\prod G_d$.
Since $z^2=0$, we need only the full branch coefficients
of $G_d/D$ and $FR_d/D^2$. They are $C_d$ and respectively
$M$ at $d=-1$, $N$ at $d=1$. This gives (1).

## A rule for combining branches

The difficulty in (1) is at the two terminals. An $X$
can change their axes in a term containing $T$. We keep
both choices until the last step.

Use the following letters $L$ and their operator absolute
values $A_L$.
$$
\begin{array}{c|cccc}
 &p&q&r&s\\ \hline
 L&1+X&1-X&S-X&S+X\\
 A_L&1+X&1-X&1-UV&1+UV
\end{array}
$$
On a link use just $p,q$ with $Y$ in place of $X$.
Extend both rows by products to words. Let $J$ exchange
$p,q$ and $r,s$ at every position simultaneously. On the
first row this reverses $X,Y$ and preserves $S$.

For any word $w$ the two operators
$$
   A_w+A_{Jw}\ \pm\ T(L_w-L_{Jw})                              \tag{2}
$$
have Pauli preparations. For positivity, on simultaneous
stabilizer eigenvalues use the triangle inequality.
For the axes, the sum of absolute values keeps even
terminal neighbour parity, so both terminal letters
are identity. The difference keeps odd parity, hence
uses $Y$ axes at both terminals after multiplication by
$T$. On a star of type $p,q$, the two transverse sites
$c,r$ in $X$ see no change of axis from $T$ since $r$
meets both terminals. At $u,v$ only computational letters
occur. For type $r,s$ the factor $TX$ cancels both
computational letters at $u,v$, allowing the transverse
letters of $UV$. The two contributions of $UV$ at $c$
cancel. On a link $T$ has identity at $y$. This proves
local compatibility throughout (2).

Group branches into disjoint batches. Within one batch
write $M,N,C_+,C_-$ for products. Seek nonnegative
numbers $a_w,e_w,d_w$ with
$$
 C_+=\sum_w a_w L_w,\quad
 e_w\ge\max(a_w,a_{Jw}),\quad
 |a_w-a_{Jw}|\le d_w\le e_w .
$$
Then $C_-=\sum_w a_{Jw}L_w$. Require that both remainders
$$
     N-\sum_w(e_w-d_w)A_w,\qquad
     M-N-\sum_w d_w A_w                                      \tag{3}
$$
have Pauli preparations using only computational axes
at the terminals.

These conditions compose. Expand $\prod M-\prod N$
using (3). Every term involving a remainder can be
prepared directly, since batches meet only at the
computational terminals. For a concatenation of words,
one from each batch, the remaining weight on its
absolute value is
$$
     \prod e_w-\prod(e_w-d_w)
          \ \ge\ \left|\prod a_w-\prod a_{Jw}\right| .
$$
Indeed the right side is bounded by the difference
between the products of the upper and lower ends of
the intervals with endpoints $a_w,a_{Jw}$. Moving each
interval up to $e_w$ can only increase that difference,
as can widening it downwards to length $d_w$. The right
side has the same value for the exchanged word, and
the signed coefficient reverses. Pair the two words
using (2) and keep the unused absolute values. This
proves (1) has a preparation.

## Why use pairs and triples?

For a single star evaluate at $X=U=V=-1$. These signs
are possible because the three generator masks are
independent. Here $M=4$. The sum of (3) requires
$4\ge 2(e_q+e_s)$. Yet $a_p+a_q=4$ and $a_r+a_s=1$
by the coefficients of identity and $S$. Thus
$2(e_q+e_s)\ge5$. A single star can never meet the rule.

Pairs and triples of stars do meet it. So do a star
with a link and a link alone. These four batches cover
all the stated cases. The following table gives $6(a,e,d)$,
omitting zeros and allowing permutations of star positions.
In the mixed batch the link is last.
$$
\begin{array}{c|rrr@{\qquad}c|rrr}
 \multicolumn{4}{c}{\text{one link}}&
 \multicolumn{4}{c}{\text{three stars}}\\
 p&6&6&6&ppp&48&48&42\\
 q&0&6&6&ppq&55&55&0\\
 \multicolumn{4}{c}{\text{star and link}}&pps&29&29&18\\
 pp&12&12&12&pqq&55&55&38\\
 pq&0&12&12&pqr&5&23&18\\
 qp&12&12&12&pqs&23&23&18\\
 qq&0&12&12&prs&3&3&0\\
 rq&0&6&6&pss&9&9&6\\
 sp&6&6&6&qqq&6&48&42\\
 \multicolumn{4}{c}{\text{two stars}}&qqr&11&29&18\\
 pp&24&24&18&qrr&3&9&6\\
 pq&33&33&3&qrs&3&3&0\\
 ps&15&15&15&rrs&1&1&0\\
 qq&6&24&18&rss&1&1&0\\
 qr&9&15&6&&&&\\
 rs&3&3&0&&&&
\end{array}
$$
For a short check of (3), expand each star on
$$
 1+X,\quad 1-X,\quad (1+U)(1+V),\quad
 (1+U)(1-V),\quad (1-U)(1+V).
$$
For $a+bX+cU+dV+eUV$ twice the coordinates are
$$
 (a-c-d+e+b,\ a-c-d+e-b,\ c+d,\ c-e,\ d-e).
$$
Use $1\pm Y$ on a link. Substitution gives nonnegative
coordinates for both remainders on all $2+10+25+125$
basis products. Each basis product uses common local
Pauli axes and is positive. The [integer checker](branch_packets_check.py)
performs these substitutions and checks the expansion
of $C_+$ in the ordinary monomial basis.

## When the terminals are unmarked

Keep every $cr$ paired. Now the number of single
contributions must be even if $a,b$ occur together.
A full star forces $a,b$ to stay together in a split
by parity at $u,v$. If no contribution or full star
remains, we can split $a,b$ apart. With the terminals
apart, $cr$ cannot meet either one by parity at $r$.
Only isolated vertices can accompany either terminal.
These observations give closure under the moves.
To see connectivity, remove pairs of single contributions
as before. With just full stars left, split off $u,v$
from two stars at once, then remove the resulting two
single contributions. If just one full star remains,
bring in two single contributions on other branches
and use the previous reduction. This reaches the partition
with all $cr$ edges and all remaining vertices single.

Write $O,P,Q$ for additional branch factors, and $B$ for
a scalar.
$$
\begin{array}{c|cc}
 &\text{star}&\text{link}\\ \hline
 O&27+4X+9(U+V)+3UV&3+Y\\
 P&12+4V&2\\
 Q&12+4U&2\\
 B&8&2
\end{array}
$$
In this subsection a letter without index denotes the
product over branches. The paired class operator is
$$
       2O-(M+N)/2+K_a P+K_b Q+T C,\qquad
       C=(C_++C_-)/2.                                         \tag{4}
$$
Indeed use the even part instead of the odd part for
the joint terminal selection. In the denominator the
terms selecting $a$ alone and $b$ alone have factors
$1-v$ and $1-u$ on a star, with a global minus for
each terminal. In the numerator they have $1+vV$ and
$1+uU$. All four factors are one on a link. Thus $O_i$
is the full coefficient of $F(1-v)(1-u)/D^3$ on a star,
and $P_i$ that of $(1+vV)(1-u)/D^2$, with $Q_i$ given
by exchange. The two orders in the reciprocal give
the factor two in (4).

Use the three preparations
$$
 B(1+K_a)(1+K_b),\qquad
 (1+K_a)(P-B),\qquad (1+K_b)(Q-B).
$$
For example $P_i-B_i=4(1+V)$ on a star and $K_a$
commutes locally with $V$ there. We must now supply
$T(C-B)$ with diagonal budget
$$
                2O-P-Q+B-(M+N)/2 .
$$

## Two steps to the empty selection

Write $C$ as a sum of words $Z$ with positive weights,
each choosing $1,X,S$ on a star and $1,Y$ on a link.
The total number of $X,Y$ is even. The total
weight is at most $6^n2^m\le B$. Write $C_0$ for its
value at all $X,U,V,Y=-1$, so that $S=-1$ as well.

For odd numbers of $S$ use the single column $1+TZ$.
For even numbers, replace all $S$ by $X$ to get $R$.
Use the two columns
$$
       (1+TZ)(1-ZR),\qquad (1+TR)(1-R).
$$
The first connects $TZ$ to $TR$ by deleting $UV$
on the changed stars. The second connects $TR$ to
$T$. All terminal parities in these differences are
even. On the changed stars $TX$ cancels the computational
letters at $u,v$, and $UV$ has identity at $c$. On
the second step $T$ has identity at the sites selected
by $R$. This verifies local compatibility. The terms
involving $T$ sum to $TZ-T$.

Use $1-T$ for the remaining weight $B$ less the weight
of the even cases. The total constant cost of this last
step and the odd cases is $B-C_0$. Thus we have left
$$
 2(O-B)-(P-B)-(Q-B)-((M+N)/2-C_0)                            \tag{5}
$$
to pay the weighted costs $1-ZR$ and $1-R$.

Here comparisons mean that the difference has a Pauli
preparation with computational terminal axes. Set
$H_i=O_i-B_i$. On a star,
$$
 H_i=4(1+X)+3(1+U)(1+V)+6(2+U+V),
$$
and on a link $H_i=1+Y$. Subscript zero on a factor
indicates evaluation at the same minus signs as for
$C_0$. The tables give
$$
 0\le M_i-M_{i,0},\ N_i-N_{i,0}\le H_i,\qquad
 0\le M_{i,0},N_{i,0}\le B_i .
$$
Indeed on stars the coefficients in the displayed
expansion for $H_i$ change from $(4,3,6)$ to $(4,3,5)$
and $(4,1,3)$ respectively. Also $(M_0+N_0)/2=C_0$,
since $M_{i,0},N_{i,0}$ are the two values of
$C_{-,i},C_{+,i}$ in that order. Expanding over
nonempty subsets gives $((M+N)/2-C_0)\le O-B$.
Likewise the two increments $P_i-B_i,Q_i-B_i$ are
nonnegative with sum at most $H_i$. Expanding again
and keeping just the singleton differences bounds (5)
below by
$$
 \sum_i \left(H_i-(P_i-B_i)-(Q_i-B_i)\right)
                    \prod_{j\ne i} B_j .
$$
On a star the parentheses dominate $4(1+X)+(1-UV)$,
since $2+U+V$ dominates $1-UV$. On a link they equal
$1+Y$.

Finally $1-ZR$ is bounded by the sum of $1-UV$ over
changed stars. Since $R$ has even length, $1-R$ is
bounded by the sum of $1+X,1+Y$ on its support.
Both bounds follow by evaluation in common local bases.
At a fixed star the weights using $X$ or $S$ sum to at
most $2\cdot6^{n-1}2^m$, and at a link the bound is
$6^n2^{m-1}$. The other branches supply $8^{n-1}2^m$
and $8^n2^{m-1}$ respectively. For stars one must
count the two costs separately. The $1-UV$ cost
requires $S$, so has half the first bound. The
$1+X$ cost can use the coefficient four of $1+X$
in the parentheses. This pays both costs and proves (4).

## All remaining classes

If some $c,r$ are apart then $a,b$ must be apart,
since $r$ needs exactly one terminal. Every connected
component within a part is a tree. Indeed with at most
one terminal present a cycle would require the two
paths through $r$ and $u$ or through $r$ and $v$ on
one star, making the degree at $r$ two. Hence all
connected parts have negative sign. The sink formula
for partition classes gives a preparation immediately.
This completes both terminal cases.

When the two terminals have identical neighbourhoods,
a [parity reduction](twin-filter.md) allows arbitrary
interactions in the interior at every odd common degree
if both terminals are marked.

## Formalization

Written proof and finite integer certificates without Lean
formalization. Run `python3 -B branch_packets_check.py` with
assertions enabled. The checker also traverses the partition
class of the eleven-site graph and compares the signed sums
directly with (1) and (4). It checks all 533 partitions with
both terminal marks and 1,344 with neither against the
respective replica quotients. The rule requires a factorization and
compatible local letters. Its applicability to general
covering classes remains open.
