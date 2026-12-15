# Arbitrary exceptions on one colour

How much information about exceptional sites must survive
elimination? Asking for an exact output monomial gives signed
coefficients. Asking whether a specified subset survives gives
nonnegative integers. A mark with just one neighbour cannot
survive the loss of that neighbour. These facts remove both
rate conditions in the [marked construction](independent-columns.md).

**Theorem.** Give a bipartite graph with $n$ sites per colour
independent fair edges. Fix $k$. With probability tending to one
the colour transpose decides full separability simultaneously
for every choice of at most $k$ sites on one colour, arbitrary
coherences there and any common coherence on all remaining sites.
The preparation uses local Pauli bases. At every connected
positive singular pass the equivalence holds locally among
arbitrary states.

## Which marks survive together?

Use the columns $L_A(K_J)$ of the marked construction with
marks $H$ on the left. Prefer direct splits whenever possible.
In a split with a nonempty change $C$, both children then have
ordinary right sites. Indeed if one child has all right sites,
toggle $C$ in that child. Its partner commutes locally with
$C$ because it has no right sites, giving a direct split.

Write $h_B=(-1)^{|B|+e(B)}$, $W_B=h_BK_B$ as before. Invert
in signed coordinates
$$
 W_B=\sum_{S,F} g_B(S,F)\, h_{S\cup F}L_S(K_F),
 \qquad S\subseteq V-H,\quad F\subseteq H .
$$
For fixed ordinary output $S$, let $N=N(S)$ be its marked
neighbours. Fix $J_0\subseteq N$ and $Q\subseteq H-N$. Consider
$$
 G_B(S,J_0,Q)=\sum_{F\cap N=J_0,\ Q\subseteq F} g_B(S,F).      \tag{1}
$$
The input must contain $S,J_0,Q$. Every site of $S$ sees
$B-(S\cup J_0\cup Q)$ evenly by local commutation and the even
incidences of $C$ at each split. Let $j$ count the discarded
right sites. Then
$$
 0\le G_B\le L_j,\qquad
 (L_0,L_1,L_2,L_3,L_4)=(1,1,1,3,5),\qquad
 L_j=2^{j-2}-1\quad(j\ge5).                                  \tag{2}
$$
If $Q$ misses the discarded sites the upper bound is one. If any
member of $Q$ has exactly one neighbour in $B$ the value is zero.

To prove this, multiply on components. An isolated mark is
retained. On a connected input the leading coefficient is one.
For a proper nonempty ordinary output, only one child can
contain it, with coefficient $+1$ in signed coordinates.
For empty ordinary output the projection with $Q=\varnothing$
is always one by all-minus evaluation. For nonempty $Q$ the
constant terms disappear. A negative connected input with
ordinary sites contributes zero. A direct split adds the child
projections and a change adds also $\mathbf1_{Q\subseteq C}$
from the term $W_C$ in inversion. This proves nonnegativity.
A mark of degree one must follow its neighbour in every split
by local commutation and can never enter $C$. It cannot end
up exterior after that neighbour is lost.

A direct split can pass a nonempty $Q$ to at most one child.
At a change with just two right sites, any contributing forced
mark on the connected input must see both. It cannot survive in
a child with just one right site. Thus only the $C$ term can
contribute in this case. For larger $j$ the bounds in (2)
dominate both $1+L_i+L_{j-i}$ and $L_iL_{j-i}$ for $0<i<j$.
Check $j\le8$ by substitution. Thereafter the larger part
has size at least five. For the sum use $L_i\le2^{i-1}$ on
the smaller part and the formula on the larger. For the product
use $L_i\le2^{i-1}$ on the smaller part. This proves (2),
since only the empty ordinary output branches in a connected
input and components with no discarded right sites cost one.
If $Q$ misses all discarded sites it consists of isolated marks
in the input, leaving the bound for empty $Q$.

## The signs of the extra terms

Write $t$ for the ordinary coherence and $p_i$ for the marked
ones. Use $p_F=\prod_{i\in F}p_i$. Expand an exterior word of
signs $\sigma$ in indicators of plus signs, using
$-\sigma_i=1-2\mathbf1_{\sigma_i=+1}$. For the product of
indicators indexed by $Q$, divide its coefficient by
$2^{|Q|}t^{|S|}p_{J_0}p_Q$. The resulting sum has terms
$$
 t^{|D|}p_J\,G_B(S,J_0,Q)\,
 h_{D\cup J}(-1)^{e(D_R,J_0\cup Q)} .                         \tag{3}
$$
Here $B$ is the disjoint union of $S,J_0,Q$, extra ordinary
sites $D$ and extra marks $J$. Subscripts $L,R$ indicate
colours. Indeed the sign before simplification is
$h_B h_{S\cup J_0}(-1)^{|Q|}$, and the incidences at $S$
cancel. With the prefactor restored this holds also at zero rates.

It suffices to show strict positivity of these sums at the
ordinary threshold, except for $S=Q=\varnothing$, where the
sum is exactly zero. Work on the same typical graphs as in
the marked construction. Marks at coherence one are handled
by the edge test as before. For all other inputs, at threshold
$$
 c=nt,\qquad a=e^c,\qquad d=a-1=P+o(c),\qquad
 P=\prod_{i\in H}(1-p_i),\qquad \alpha=d/a .                  \tag{4}
$$
The derivation there uses only bounded $k$ and applies also
when $c$ tends to zero. Take subsequences on which every rate
and every fraction below has a limit.

Put $T=N-J_0$, $U=H-(N\cup Q)$, and set
$$
 \begin{aligned}
 u&=\prod_T(1-p_i),& v&=\prod_U(1-p_i),&
 M&=\prod_T(1+p_i),& A&=(M+u)/2,\\
 x&=2^{-|S_L|},& y&=2^{-|S_R|},&
 s&=x2^{-|Q|},& z&=s2^{-|J_0|}.
 \end{aligned}
$$
Normalize (3) further by dividing by $v$. First sum over marks
of $U$ missed by $D_R$. They are isolated and contribute their
factors $1-p_i$ exactly. With $j>0$ discarded right sites
the mean remaining absolute factor from $U$ is
$$
 R_j=\frac1v\prod_U(1+(1-2^{1-j})p_i),\qquad
 R(b)=\sum_{j\ge1}R_j b^j/j! .
$$
Indeed each mark is missed with probability $2^{-j}$ in the
limiting pattern count. With signs and with the multiplier $G_B$
omitted the mean is $1/v$, since every nonempty subset of $U$
has fair parity. At $j=0$ both factors are one.

Limiting counts below have additive error $o(1)$ unless
specified. For fixed sizes the pattern counts on bounded sets
have relative error $o(1)$. A prescribed parity on a growing
set has probability $o(1)$ by testing arbitrarily many fixed
sites. Mixed signed sums with both colours of $D$ present
vanish by signed discrepancy. Fix all but one site of each
colour and absorb the conditions into row and column factors
bounded by one. These uses of discrepancy are after dropping
$G_B$ or where it is one. For growing test sets use the
absolute parity bound first. Division by $v$ is harmless
for $j>0$ since $c/v$ stays bounded, marked products before
division cost at most $2^k$, and (2) costs at most $2^j$.
Thus exponential tails are uniform. At $j=0$ the factor $v$
cancels exactly.

## Counting the negative terms

First suppose $Q$ misses $D_R$. In the part where $D\cup J$
misses $S,J_0,Q$ and $J\subseteq U$, the multiplier is one
by factorization. This part is the all-minus sum on the
available non-neighbours divided by $v$. Restore also the
ordinary sites of $S$ that miss $S,J_0,Q$. This gives a lower
bound by deletion monotonicity at a pass. Call this enlarged
part $W$. Its signed and absolute sums after the isolated
factors cancel are respectively
$$
 W_- = e^{-cy}+(e^{-cz}-1)/v,\qquad
 W_+ = e^{cy}(1+R(cz)).                                       \tag{5}
$$
The available fractions on the left and right are $y,z$.
Only pure selections contribute to the signed limit.

Outside this part count all negative terms allowed by parity
at $S$, using $G_B\le1$. Allow even sites of $S$ in the count,
using the sign in (3) throughout, and subtract the negative
terms of $W$. This is valid since the actual extra terms are
disjoint from $W$. Omit $D=\varnothing$ throughout this count,
as a leading term cannot lose any marks. Its contribution to
$W_+-W_-$ is zero.

With only ordinary left sites discarded, twice the negative
mass is $y(dM-\alpha u)$. For each subset of $T$ the left
sites must realize a prescribed parity on $S_R$.

With right sites discarded, twice the negative mass is at most
$sR(c)(A+ydM)+s\alpha\mathbf1_{J_0=\varnothing}/v$.
Indeed the parity at $S_L$ and avoidance of $Q$ cost a
factor $s$. With no left sites discarded the subsets of $T$
must have zero incidence sum on $S_R$. Their weight is at
most $A$ by the character average in the marked construction,
since every column of $T$ is nonzero there. With left sites
discarded the factor is $ydM$. In the signed sum only the
pure right terms with $J_0=J=\varnothing$ survive, by fair
parity on $J_0,T,U$.

Consequently twice the normalized sum so far is at least
$$
 \begin{aligned}
 m={}&e^{cy}+e^{-cy}+(e^{-cz}-1)/v+e^{cy}R(cz)\\
     &-y(dM-\alpha u)-sR(c)(A+ydM)
                       -s\alpha\mathbf1_{J_0=\varnothing}/v .
 \end{aligned}                                               \tag{6}
$$
Here the two contributions from $W$ combine as
$2W_-+(W_+-W_-)$.

When $Q$ is touched, write $h=|Q|\ge1$. The fraction with
no degree one in $Q$ and at least one positive degree there is
$$
 q_j=(1-j2^{-j})^h-2^{-jh}\le 1-(j+1)2^{-j}\qquad(j\ge2).
$$
Indeed the bases sum to at most one, so their difference of
powers decreases. By (2), the absolute cost to subtract from
(6) is at most
$$
 2x(A+ydM)\sum_{j\ge2} L_j q_j R_j c^j/j!
 \ \le\ \frac{2x(A+ydM)}{v^2}\left(\frac{d^2}4-\frac{c^2}8\right).
                                                                    \tag{7}
$$
Use $R_j\le v^{-2}$. At $j=2$ the multiplier $L_j q_j$ is
at most $1/4$. For $j\ge3$ it is at most $(2^j-2)/4$,
by direct substitution at three and four and (2) thereafter.

## Uniform margins

Write $b=\prod_{J_0\cup Q}(1-p_i)$ and $r=vb$. In limiting
bounds we can use $d=ur$ by (4), with relative error $o(1)$
even when $d$ tends to zero. The useful estimates are
$$
 \frac{e^{cz}-1}v\le R(cz),\qquad
 R(c)\le\frac d v\left(1+\frac{u-d}4+o(1)\right).
$$
Indeed $vR_j\le v^{-(1-2^{1-j})}$ by taking logarithms,
and the chord bound gives $vR_j\le1+(1-2^{1-j})(1/v-1)$.
The series with coefficients $1-2^{1-j}$ sums to $d-2(\sqrt a-1)=d^2/(1+\sqrt a)^2$.
Now use $d/v=ub(1+o(1))$ and $b(1-v)\le1-r$.

Put $K=(1+u^2)/2+yd$ and $F=1+(u-d)/4$. Using $M\le1/u$
and $c\ge2d/(2+d)\ge2d/3$ in the limit, the losses in (6)
and (7) together are at most
$$
 yr(1-u^2/a)+sFK+su\mathbf1_{J_0=\varnothing}/a
               +\tfrac7{18}uK\mathbf1_{Q\ne\varnothing}.      \tag{8}
$$
The first line of (6) is at least two since the terms involving
$z$ have nonnegative sum.

Suppose $y\le1/2$. Then $FK\le(1+u^2+u)/2\le3/2$, since
$F(1+u^2+d)$ increases up to $d=u$. If $J_0$ is nonempty,
the last three terms of (8) cost at most $FK$, as $s\le1/2$
when $Q$ is nonempty. The total is at most
$1+u/2+u^2/4\le7/4$. For empty $J_0$ and $s\le1/2$ the
first and third terms together cost at most
$$
 \tfrac12(r+u(1-ur)/(1+ur))\le5/8 .
$$
Use convexity in $r$ and $u(1-u)\le1/4$ at $r=1$.
Adding $3/4+7/12$ still gives less than two.

Suppose $y=1$. Then $u=1$, $J_0$ is empty, $z=s\le1/2$
since the empty all-minus coefficient is excluded, and $K=a$.
The gain $a+1/a-2=d^2/a$ cancels the first loss in (8).
The terms involving $z$ in the first line of (6) give at least
$dcs+c^2s^2$ by the exponential series and $v\le1$.
Using $uK/2$ for the last loss in (8) leaves at least
$$
 2-s(Fa+1/a)-a/2+d^2(2s/3+4s^2/9).
$$
This decreases in $s$ since $Fa+1/a\ge2$. At $s=1/2$,
using $1/a\le1-d/2$, it is at least
$3/8-3d/4+41d^2/72>0$.

## When only right sites remain

It remains to handle $s=1$ with $J_0$ empty and $y\le1/2$.
Here $S$ consists of right sites, $Q$ is empty and $r=v$.
Retain the cancellation in (6). The coefficient of $-R(c)$
is at most
$$
 (1-u)^2/(2u)+yd(1-u)/u+1+yd-e^{cy}.
$$
The remainder $1+yd-e^{cy}$ is at most $d^2/8$
by Taylor's formula for $(1+d)^y$. Use $R(c)\le(3/2+o(1))u$.
Then (6) is at least, up to $o(1)$,
$$
 \frac{(1-u)(3-u)+3d}{2a}
 -\frac34(1-u)^2-\frac34d(1-u)-\frac3{16}ud^2 .              \tag{9}
$$
Indeed the terms outside $R(c)$ give at least
$2-2u/a-v(1-u^2/a)/2$, which bounds the fraction from below.
Using $a\le2$ in (9) leaves
$u(1-u)/2+3ud/4-3ud^2/16$. At $u=0$ use (9) itself.
Only $u\to1$, $c\to0$ needs finer control.

In this limit compare the enlarged $W$ directly with the full
threshold sum, zero. First remove $T$ from the full sum.
After division by $v$ the gain is
$(1-u)e^{-c}+o(1-u)$. Indeed the pure left difference has
this leading term. For terms involving right sites the
difference requires a nonempty subset of $T$, of total
absolute weight $M-1=O(1-u)$. The right parity cancels
for each such marked selection, or by discrepancy in mixed
terms, giving error $o(c)(M-1)/v$. This error is zero for
$u=1$. Next remove ordinary left sites touching $S$. The gain
is $e^{-cy}-e^{-c}+o(c)$, since pure right terms are unchanged
and mixed errors cost $o(c^2)/v$. Here $c/v\to1$.
The total gain is bounded below by a positive constant times
$1-u+c$.

The extra terms without a mark of $T$ must touch $S$ evenly,
requiring at least two ordinary left sites, of cost
$O(c^2)(1+R(c))$. With a mark of $T$ and an ordinary left site
the cost is $O(c)(M-1)(1+R(c))$. With a mark of $T$ and only
right sites discarded the zero incidence condition costs
at most $(A-1)R(c)$ in the limiting count, where
$A-1\le(1-u)^2/(2u)$. All these upper estimates allow a
relative $1+o(1)$ factor by counting the bounded marked
patterns before summing. Since $R(c)$ is bounded, the costs
are $o(1-u+c)$, proving positivity here too.

Thus no violating sequence exists. Restoring the prefactors
gives nonnegative weights even at zero marked rates. At
positive rates all columns except the empty all-minus one
have strictly positive weight. Dephasing supplies the entire
passing interval, and independence of the columns gives
relative interior at the positive threshold, as required
for the local conclusion.

The [exceptional-site reduction](dense-parity.md#why-the-box-matters)
still needs marks on both colours. Edges among marks would
already change the all-minus sum at zero background, and the
exterior signs used in (3) would no longer be freely preparable
by local Pauli measurements.

Even marking an entire colour can fail on a fixed graph for
[both choices of colour](colour-choice.md), although marking
an independent set across the colours succeeds there.

For [interacting exceptional sites](uniform-extension.md)
the test extends uniformly to sufficiently small total background
coherence when the connected core satisfies the local hypothesis.

## Formalization

Written proof without Lean formalization. Run the
[checker](marked_parity_check.py) with Python 3 and assertions
enabled. It evaluates 1,341,481 projections across 5,037
marked instances, checks the bounds and sign identities and
reconstructs the exterior sign coefficients exactly.
