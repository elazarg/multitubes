# Eliminating ordinary sites before the exceptions

In the [doubled triangle](dense-exceptions.md#why-a-different-expansion-will-be-needed)
five highly coherent sites lie on one colour. A selection of
ordinary sites loses weight to terms adding only exceptional
sites. We avoid that competition by keeping a whole polynomial
on the exceptional sites until the ordinary selection decreases.

**Theorem.** On a bipartite graph with $n$ sites per colour and
independent fair edges, fix any positive integer $k$ and any
$0<\beta<1$. With probability tending to one the colour transpose
decides full separability simultaneously for all the following
inputs. Choose any $k$ marked sites $H$ on one colour. Give
them coherences $p_i\ge\beta$ satisfying
$$
                   P=\prod_{i\in H}(1-p_i)\le\beta^2/36.       \tag{1}
$$
Give all other sites any common coherence $t$. At a connected
positive singular pass the equivalence holds locally among
arbitrary states.

This includes the five sites of coherence $19/20$ throughout
the background range, including the threshold where the earlier
expansion fails. For every fixed $\beta>0$ the product condition
holds automatically for all sufficiently large fixed $k$.

The [joint survival argument](marked-parity.md) removes both
rate conditions by changing how the same inverse is estimated.

## Columns for a marked colour

Let $H$ be any subset of the left colour in any bipartite
graph. Call the remaining sites ordinary. Write $N(A)$ for
the marked neighbours of an ordinary set $A$, $K_s$ for a
stabilizer product, $h_s=(-1)^{|s|+e(s)}$ and $W_s=h_sK_s$.
Locally commuting signed strings multiply by symmetric difference,
since the cross term of the edge parity is the sum of the local
commutators on one colour.

For $J\subseteq N(A)$ construct a product mixture $U(A,J)$ with
leading term $K_{A\cup J}$. Every other term uses a proper subset
of $A$ and only marks in $J$. For nonempty $A$ the all-minus
colour evaluation is zero. Two changes to the
[overlap construction](overlap-frame.md) are important here.
We allow ordinary edges and insist that no new mark ever enters.
Multiply columns on the components induced on $s=A\cup J$,
using the empty product for the empty graph. Each component
contains an ordinary site. Factors commute locally, including
on outside sites where they have only identity and $Z$.

On a connected selection with $h_s=-1$ take $I+K_s$. Otherwise
we will change $J$ to $J'\subseteq J$ and find locally commuting
strings $X,Y$ with symmetric difference $s'=A\cup J'$ whose
ordinary parts split $A$ nontrivially. The sites in $C=J-J'$
have even degrees into $A$ and meet every vertex of $A$ evenly.
With no change take $(I-W_X)(I-W_Y)$. With a change take
$$
 (I+W_s)(I-W_C)+(I-W_X)(I-W_Y)
              =2I-W_C+W_s-W_X-W_Y .                         \tag{2}
$$
The unwanted $W_{s'}$ cancels. The parity conditions ensure
local commutation in the first product. Both products vanish
at the all-minus evaluation.

Here is the split argument with ordinary edges included.
Over the binary field let $D$ be the adjacency matrix within
$A$ and $M$ the incidence matrix from $A$ to $J$. Split the
columns into odd and even sets $O,E$. Choose a shortest subset
$w\subseteq E$ summing to the column sum of $E$. Put
$J'=O\cup w$. The columns of $w$ are independent.

If $h_{s'}=1$, use a nontrivial even cut of $s'$. Separate
components if disconnected. Otherwise the binary cycle space
has odd dimension and alternating dot product, so a nonzero
radical vector is both a cut and an even subgraph. Neither
side is purely marked, since such a side would require a
nonempty dependence within $w$.

If $h_{s'}=-1$, the removed columns form an odd dependence.
Then $|w|<r=\operatorname{rank} M_E$. Indeed if $w$ were a
basis, any column using two or more basis directions would
shorten it by substitution. Duplicates alone cannot give an
odd dependence, and every column is nonzero. Allow $X,Y$ to
overlap within $C$. For ordinary and marked bits $B,z$ of
$X$, local commutation with $s'$ requires
$$
 \begin{aligned}
 z_O&=M_O^\top B,\qquad M_w^\top B=0,\\
 M_E z_E&=(D+\operatorname{diag}(D{\bf1}+M{\bf1}_{J'})
                             +M_OM_O^\top)B .
 \end{aligned}                                               \tag{3}
$$
Use $\mathbf1_{J'}$ for the indicator within $J$. The right
side has even coordinate sum once $M_w^\top B=0$, since the
two contributions from $D$ cancel in this sum. Membership
in the image costs at most $|A|-1-r$ further conditions.
The solution space for $B$ has dimension at least
$1+r-|w|\ge2$, giving a nonempty proper part. Set
$Y=X\triangle s'$. This proves the construction.

## Inverse estimates

Extend the column map to monomials by
$$
 L_A(K_J)=U(A,J\cap N(A))K_{J-N(A)}\qquad(J\subseteq H).
$$
For exterior marks use the basis of sign projectors
$\prod_{i\in H-N(A)}(I+\sigma_iK_i)/2$.
Multiplying these by $U$ gives product mixtures since exterior
marks have no edge to $A$. The weight is obtained by fixing
the monomial on $N(A)$ and evaluating the exterior variables
at $\sigma$. The maps $L_A$ together are invertible by their
identity diagonal blocks. Write
$$
 K_{A\cup J}=\sum_{S\subseteq A} L_S(f_{A,J,S}(K_H)).
$$
Only subsets of $J$ occur in $f$. If $K_B$ occurs, each vertex
of $S$ sees $(A-S)\cup(J-B)$ evenly. Indeed at a split the
retained ordinary sites have the same axes in the retained
string and the original string, and parity adds along the steps.

For $l=|A-S|$ the sum of absolute monomial coefficients of $f$
is at most
$$
             C_l=\begin{cases}1&l\le2,\\2^l&l\ge3.\end{cases}    \tag{4}
$$
Invert separately on components of the selected graph,
carrying along isolated marked monomials. The inverses
multiply since no new marks are introduced, so restrictions
of distinct components stay separate. In a connected selection
a proper nonempty $S$ can survive in at most one of $X,Y$.
For $S=\varnothing$ the direct terms cost at most three in
(2), plus the bounds on the two smaller parts. One ordinary
site gives norm one. With two ordinary sites a connected
positive selection must have an even positive number of common
marks. Indeed if the two sites are adjacent all marks are
leaves and the sign is negative. Otherwise common marks are
required for connectivity and the sign is their count parity.
Remove all common marks in (2) and take one ordinary site with
its private marks on each side. In inversion the two negative
stars cancel the constant $-2I$, leaving just $W_C$ in the
empty ordinary block. With three sites the bound is at most
five. For larger sizes $3+C_i+C_{l-i}\le2^l$ for $0<i<l$.
This proves (4), including the product case.

One evaluation is better at every order. If $N(S)=\varnothing$
then
$$
                         |f_{A,J,S}(-{\bf1})|\le1.            \tag{5}
$$
For empty $S$ the value is exactly $h_{A\cup J}$ by all-minus
evaluation. For nonempty $S$ again only one side survives in
a connected split, and we multiply on components.

## Rates on a typical graph

Use the [typical graph properties](dense-exceptions.md#two-facts-about-a-typical-graph)
of small signed discrepancy and uniform frequencies on any
fixed number of sites. They hold uniformly over the choice of
$H$. If a marked coherence equals one, any $t>0$ fails on an
incident edge, and $t=0$ gives a product mixture. Otherwise
it suffices to prepare the first singular pass as $t$ increases.
At zero the pass is strict. A threshold exists by the edge
test, and passing persists downwards by dephasing.

Write $c=nt$, $a=e^c$, $d=a-1$. Work along any sequence of
such thresholds and markings. The background alone fails at
$t=1/n$ for large $n$ by discrepancy. At threshold the
all-minus sum gives
$$
             0=P e^{-c}+e^{-c}-1+o(c),\qquad
             d=P+o(c),\qquad c\le P(1+o(1)).                 \tag{6}
$$
Indeed for the left background alone one obtains $P e^{-c}$.
A nonempty right selection with any nonempty marked selection
has cancelling signs in the limit. Mixed background selections
cancel by discrepancy. For each fixed size $j>0$ the errors
are $o(c^j)$ and the absolute tails are bounded by
$2^k\sum_{j>m}(2c)^j/j!$ after truncation at $m$. This also
proves (6) when $c$ tends to zero.

## Rows with a marked neighbour or a positive exterior sign

Consider the weight indexed by ordinary $S$, $J_0\subseteq N=N(S)$
and signs $\sigma$ on $H-N$. Divide by its direct contribution
$$
        t^{|S|}p_{J_0}\prod_{i\in H-N}(1+\sigma_i p_i),
        \qquad p_D=\prod_{i\in D}p_i .
$$
Put $P_F=\prod_{i\in F}(1-p_i)$ and $M_F=\prod_{i\in F}(1+p_i)$.
For each nonempty set $D$ of discarded ordinary sites, (4)
bounds the absolute correction by
$$
 C_{|D|} t^{|D|} M_N
       \prod_{i\in N(D)-N}\frac{1+p_i}{1+\sigma_i p_i}.       \tag{7}
$$
Indeed exterior factors on marks missed by $D$ cancel exactly,
and the input must contain $J_0$. Sum freely over the remaining
input bits on $N$ and the newly touched marks.

### Two or more discarded sites

For a fixed number $j$ of discarded right sites, their patterns
on the marks have the frequencies of $j$ independent uniform
words up to $o(1)$. We may allow all ordinary sites, including
$S$, in positive upper bounds. Replacing exterior signs by minus,
the mean product in (7) is at most $1+o(1)$ times
$$
        \prod_{i\in H-N}\frac{1+(1-2^{1-j})p_i}{1-p_i}.       \tag{8}
$$
The error is relative since each fixed pattern has positive
limiting frequency. For two discarded sites with $j=0,1$,
multiplying (8) by $P^2 M_N$ gives at most $P$, since
$P_N M_N\le1$. For $j=2$ the bound is $\sqrt P$ since
$(1-p)(1+p/2)\le\sqrt{1-p}$. For all larger sizes simply use
$M_H/P\le1/P^2$ for the factor multiplying $C_{|D|}t^{|D|}$.
Summing (7) using (6), the cost is at most
$$
         \frac{\sqrt P}2+\frac32 P+
         \frac{64}{6}e^{4P}P+o(1)
         \le\frac{\sqrt P}2+\frac{27}2 P+o(1).               \tag{9}
$$
Here the two-site counts divided by $n^2$ are bounded by
$1/2,1,1/2$ respectively. For the tail sum $(4c)^j/j!$
over $j\ge3$ and use $P\le1/36$, $e^{1/9}<9/8$.

### One discarded site

If $N$ is empty and some exterior sign is positive, (7)
costs at most $P$ on the left and $1-\beta$ on the right,
up to $o(1)$. Indeed in (8) at $j=1$ a plus sign replaces
its corresponding factor by one.

Otherwise suppose $N$ nonempty. Write $u=P_N$, $v=P_{H-N}$,
$D_0=uM_N$. For a discarded right site the input bits on
$N$ in addition to $J_0$ must have zero incidence sum on
the retained right sites, by parity. Their total weight
is at most $(M_N+u)/2$. To see this, allow the whole of
$N$ and average the sign product over binary characters.
Dividing by $M_N$, each factor is either one or
$q_i=(1-p_i)/(1+p_i)$ with equal probability since every
column is nonzero. The average product is at most
$(1+\prod q_i)/2$, by the chord bound for the exponential
on $[\sum\log q_i,0]$. Thus (8) gives cost at most
$(D_0+u^2)/2+o(1)$ on the right.

For a discarded left site its pattern on the retained right
sites must match the incidence sum of the extra input bits
on $N$. For each choice of bits this permits at most half
the sites up to $o(n)$, by testing just one retained right
site. The cost on the left is at most $vD_0/2+o(1)$.
If $u\ge1/2$, use $D_0\le1-\beta^2$, $u\le1-\beta$ and
$v/2\le P$. If $u<1/2$, use
$$
 \frac{D_0+u^2+vD_0}{2}\le D_0+P/2,\qquad
 1-D_0\ge\beta(1-u).
$$
The first follows from $u^2\le D_0$ and $uv=P$, the second
by telescoping the products of $1-p_i^2$ and $1-p_i$.
Thus all these rows have singleton cost at most
$1-\beta/2+P+o(1)$. Adding (9) gives strictly less than one
since $\sqrt P/2+29P/2\le35\beta/72$ by (1).

## Rows without marked neighbours at the all-minus word

The empty ordinary row at this word gives the threshold
equation itself. For nonempty $S$ with no marked neighbour,
divide just by $t^{|S|}$. Set $x=2^{-|S\cap L|}$ and
$y=2^{-|S\cap R|}$ where $L,R$ are the full colours.
Take subsequences so each size is fixed or tends to infinity.
Let $B(z)=e^{-cz}-e^{-c}$ and $G(z)=1+dz-e^{cz}$.

Selections of extra sites missing $S$ give the all-minus sum
on the remaining non-neighbours by factorization and (5).
To lower bound it restore the ordinary sites in $S$ themselves
that miss $S$, using monotonicity at a pass. The difference
from the full sum, which is zero, is
$$
                  B(x)+P B(y)+o(c)\quad(x<1).               \tag{10}
$$
This is the calculation in (6) with background fractions
$y,x$ on the left and right. The right sites missing the
retained left vertices still have fair patterns on the marks
when the number of retained left sites is bounded. Otherwise
their fraction tends to zero by testing any fixed number.
If $x=1$ the bound is $P B(y)+o(c^2)$. Indeed the right
background is then unchanged. Only terms selecting an ordinary
left site enter the difference. The mixed errors start at
$o(c^2)$ and the pure left errors are $P\,o(c)$.

Now charge selections that touch $S$ and meet each retained
site evenly, using (5). On the left the mass of nonempty
selections inducing any prescribed parity on the retained
right sites is $yd+o(c)$ by fixing all but one selected site.
In particular the mass giving zero parity but touching is
$G(y)+o(c^2)$, since the singleton terms cancel exactly.
The corresponding right bound is $G(x)+o(c^2)$. These estimates
also hold for growing retained sets by restriction to arbitrarily
many fixed tests and the exponential tail bound. When no
ordinary right site is added, the marked polynomial factors
out at the all-minus word and costs only $P$. Otherwise bound
the marked terms by $M_H$. Thus the cost is at most
$$
       (P+dM_H)G(y)+M_H(1+dy)G(x)+o(c^2).                    \tag{11}
$$
Count left touches first, then right touches, allowing overlap
in the upper bounds. When $x=1$ the right touch term is absent.

As in the [chord estimate](dense-exceptions.md#increments-missing-the-support),
$G(z)\le ad B(z)/(2(1+\sqrt a))$ for $z\le1/2$ or $z=1$.
Since $d=P+o(c)$ and $PM_H\le1$, (11) costs at most
$$
          \left(\frac{a^2}{2(1+\sqrt a)}+o(1)\right)
                  (B(x)+P B(y))+o(c^2).
$$
The multiplier is bounded away from one even for $a$ up to
two. When $x<1$, $B(x)$ is at least a constant times $c$.
Otherwise $P B(y)$ is at least a constant times $c^2$.
This proves strict positivity in both cases.

All rows except the empty all-minus row are now strictly
positive. The argument is uniform, since a violating sequence
would admit the subsequences used above. Dephasing gives the
whole passing interval. Independence of the columns gives
relative interior in the diagonal face at threshold, so the
[local theorem](local-separability.md#unbounded-blocks) applies.

## The eight-site calculation

On the doubled triangle itself put $p=19/20$ on the five
degree-two marks and give the three ordinary sites common
coherence $t$. The first threshold lies between $1/2433000$
and $1/2432000$. The [checker](independent_columns_check.py)
expands all 256 weights as cubics. The empty all-minus weight
changes from positive to negative across the interval.
Bounding each other polynomial term by the appropriate endpoint
gives a strictly positive lower bound throughout. Thus at a
root all other columns have positive weight, proving a singular
pass and full separability. Scaling down from a passing positive
input strictly increases the minimum transpose eigenvalue from
zero here, since setting all ordinary sites to zero gives a
strict pass and occurs with positive weight under dephasing.

## Formalization

Written proof without Lean formalization. The [implementation](independent_columns.py)
uses finite subset searches. Run the checker with Python 3 and
assertions enabled. It tests 5,037 choices of graph and marks,
including 1,269 lifts with more than one product column, checks
1,050,806 inverse rows and reconstructs 683 tables exactly.
