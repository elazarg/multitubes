# Substitution with six terminals

Consider a bipartite core with left side $L$, $|L|\le6$, and
arbitrarily many right sites. Assume the same squarefree certificates
on all induced subgraphs as in the [simultaneous substitution theorem](substitution.md).
We use its notation and continue its equation numbering.

**Theorem.** Any set of right sites may be replaced by marked
expressions, including sites of degree four, five or six. At the same
time any left sites of degree at most three may be replaced.
PPT on one colour still decides full separability, with the same
local stability at connected positive singular thresholds.

There is an immediate finite reduction. On six left sites put
one right site per neighbourhood of size at least two. If this
graph on $6+57=63$ sites has the required induced certificates, the
independent-noise conjecture follows for every subgraph of
$K_{6,n}$. Delete unused types, use unions to restore arbitrary
multiplicities and attach leaves and isolates by the block rule.
The [pair argument](pair-cover.md) certifies this graph itself
and all deletions of the 42 sites of degree above two. The
[orientation argument](missing-pair.md) also allows the deletion
of any one pair site.
The full induced hypothesis remains open. The [six-terminal pair calculation](six-pairs.md)
allows every pair and one larger type with arbitrary repetitions. Also
the theorem applies to all six-terminal graphs in which the
right sites have at most six distinct neighbourhoods of size
at least two, since
the reduced core then has [at most twelve vertices](squarefree.md#exhaustion-and-scope). With five
terminals the [known 31-site calculation](squarefree-flow.md) allows all types at once.

## What remains after the degree-three argument

Continue the induction in (4), choosing low-degree repetitions
first. A low-degree step still uses only coefficients of smaller
total degree, so it may leave high-degree repetitions in its
subproblems. Once none remain, every left exponent still needed is at most one.
Thus we may treat all left sites as ordinary, lifting their
certificates by $p\pm d=(p-b\pm d)+b$ afterwards.
A repeated right vertex $v$ has independent neighbours $N$
on the left. Keep the notation $H,B,R,F_0,L_U,r_U,c_U$ from (5).
Reduce repetitions in $N$ as before. For a coefficient supported
on $S\subseteq N$ with $s=|S|\ge4$ at most $6-s$ left sites
remain outside $N$. Unused left sites can be conditioned in
the computational basis. We call the remaining sites outside $N$
on the left the exterior terminals. Only right sites can carry
the quadratic correction in the estimates below.

Set $p_U=\prod_{i\in U}r_i$ in this section, using $p$ without
a set subscript for the local vector of (2). We will prove
$$
             d_s p_U F_0\pm L_U\ge0,
 \qquad d_4=4/3,\qquad d_5=d_6=1,                         \tag{6}
$$
for every nonempty $U\subseteq S$. All bounds are coefficientwise
through the caps. For example $c_{ij}=2r_i r_j-r_{ij}$ can be nearly twice
$r_i r_j$. The saving on the six pairs is what allows us to
cover the four-site term as well.

## The scalar calculation

Use squarefree variables on $N$. Put $g_D=[z_D]\log(Z_B/Z_H)$
for nonempty $D\subseteq N$. These are nonnegative by the
logarithm lemma, and $g_i=r_i$. Define
$$
 D_s=[z_S]\left(R-\frac{Z_B}{Z_H}
      \left(1+d_s\sum_{\substack{\varnothing\ne U\subseteq N\\
                        |U|\ \mathrm{even}}} p_U z_U\right)\right).
$$
We need $D_s\ge0$, since substitution of (6) in (5) leaves
$D_s F_0$. In a bracket $[a_1,\ldots,a_k]$ randomly permute
$S$, cut it into blocks of lengths $|a_j|$, take $g$ on positive
blocks and $r$ on negative ones, and average the product.
Then
$$
\begin{aligned}
 3D_4={}&10[1,3]+14[1,-3]+18[2,-2]+3[-4],\\
 D_5={}&7[1,1,1,1,1]+4[1,4]+9[1,-4]+14[2,-3]+24[3,-2]+[5],\\
 4D_6={}&4[1,1,1,1,1,1]+240[1,1,1,3]+105[1,1,-4]+360[1,2,-3]\\
       &+33[1,5]+15[1,-5]+120[4,-2]+10[3,3]+70[3,-3]+4[-6].
\end{aligned}                                                   \tag{7}
$$
Here is a direct way to verify all three identities. In the
partition expansion in $g$, a partition with $k$ blocks of which
$j$ are singletons has multiplier in $D_s$
$$
 2^k\mathbf1_{\mathrm{all\ blocks\ odd}}
      -1-d_s(2^{\max(0,j-1)}-1).
$$
Indeed $\log R$ retains twice the odd blocks, and the last
term distinguishes a nonempty even set of singleton blocks.
On the right expand each negative block $-a$ by all partitions
of its $a$ labels with sign $(-1)^{a+\#\mathrm{blocks}}$,
since $\sum r_U z_U$ is the reciprocal of $Z_B/Z_H$
with the neighbour signs reversed.
Collecting by block sizes gives the stated multipliers.
In particular (7) has only nonnegative terms.

## Reducing the operator estimate

Write $W$ for the exterior terminals, keeping only those with
positive exponent in the coefficient under consideration. Thus
$|W|\le2$. Each right site $j$ of $B$ has variable $z_j$. Write
$$
 f_j=\frac{1+z_j}{1-z_j},\qquad
 a_D=\prod_{j:\ |N(j)\cap D|\ \mathrm{odd}} f_j
$$
for sets of left sites. Write $a_{ia}$ for $a_{\{i,a\}}$ and similarly for other sets.
The ratio $r_i$ is the quotient
$$
 r_i=\frac{\sum_{T\subseteq W}(-1)^{|T|}z_T a_{T\cup\{i\}}}
           {\sum_{T\subseteq W}(-1)^{|T|}z_T a_T}.             \tag{8}
$$
This follows by summing over right selections first.

For clarity, the following rules describe the operator accounting
in (6). Call a product of local vectors a string, with the overall
sign left implicit. At ordinary sites each Pauli letter is bounded
with either sign by identity. At a right site divide the local
numerator by $1-z_j$. With no selected neighbour the coefficients
at degrees zero, one and two are respectively
$$
           p,\qquad p+d,\qquad p-b+d .
$$
With odd neighbour parity they are $x,x+y,x+y$, up to the
individual string signs. Each individual summand, treating
$p-b$ as one summand, is bounded by $p$ in the order (2).
Indeed $p-b$ and $b$ are positive. Thus a right site of positive
exponent contributes at most two strings. If a scalar factor
$f_j^k$ is also present, counting the strings at exponent $l$
gives $[z_j^l]f_j^{k+1}$, since the series of counts without
that factor is $f_j$. The bounds multiply by correlated signs.

We may discard right sites of exponent zero. For the others
use the following reductions.

* A site missing both $U$ and $W$ factors out after conditioning
  on the unused terminal bits. An entire piece attached through
  just one exterior terminal $w$ and missing $U$ may also be
  removed. To see this, write its denominator as $A-z_w B'$.
  On the remaining graph replace $z_w$ by $z_w B'/A$ in the
  scalar ratios (8). In the coefficient linear in $w$, terms
  without a selection at $w$ acquire the factor $B'/A$ times
  the attached quotient with $w$ omitted. Terms selecting $w$
  acquire the selected part of the attached linear coefficient.
  This is precisely gluing the two linear coefficients by the
  computational copy map at $w$. Indeed that map kills mismatched
  flips and multiplies the phases on matching flips. The case of exponent zero at $w$
  uses the constant coefficient in the same way. The
  attached quotient is positive by induction and the gluing
  preserves the cone since $w$ is ordinary.
* Strip the sites meeting $U$ but missing $W$. In $p_U$ each
  such site contributes $f_j^{|N(j)\cap U|}$ independently of
  $W$. Take its entire positive exponent there, obtaining at
  least two copies of $p$ from the constant part of $F_0$ at
  that site. On the $L_U$ side there are at most two summands.
  Each merely tensors a bounded letter and changes axes and
  signs at the selected ordinary sites of $U$. In detail the
  new local letter at a selected terminal comes from right
  multiplication by Pauli Z for an extra selected neighbour.
  On the X,Y plane this is a signed interchange up to a common
  phase. The total phase, including the new site's letter, is
  real. Signed interchanges preserve the cone. The unused
  terms of $p_U F_0$ are positive by induction.

Let $V$ now consist of sites meeting both $U$ and $W$, called
contacts. The only other sites needed form a set $C$ meeting
both exterior terminals and missing $U$. Write $l_j\in\{1,2\}$
for the chosen exponents and $m=2^{|V|}$. If the contacts see
only one site $i$ of $U$, (6) follows with factor one from
$r_i F_0\pm L_{\{i\}}\ge0$ by the sign average preceding (5).
The other selected sites of $U$ contribute just bare Pauli
letters. This use of induction is valid also after the reductions,
since the remaining graph is induced and omits $v$. With no contacts use $F_0\ge0$ directly.

## One exterior terminal

Suppose $W=\{a\}$ and put $A=\prod_{j\in V}2l_j$. The string
count for $L_U$ is at most $m(A+1)$, from $a_a$ when $a$ is
omitted and from one when it is selected. For every $i$ incident
to a contact, the term
$$
          (a_i a_a-a_{ia})\prod_{k\in U-i}a_k
$$
in the linear coefficient of $p_U$ supplies at least $mA$
identities. Assign every contact to one incident member of $U$,
assigning at least one to $i$. Use just the assigned factors
and $a_a$. At that one contact the subtraction has no factor
from either $i$ or $a$, so it cancels none of these choices.
Each squared factor gives $4l_j$ at the chosen exponent. Since
there are at least two possible $i$, the bound follows. We have used
only the constant part of $F_0$ with the full coefficient of $p_U$.
All other contributions are positive. With
no exterior terminal the stripping rule already proves (6).

## Two exterior terminals

Now $s=4$. Call the terminals $a,b$. If only one meets contacts,
the other and $C$ attach through that one. Use the gluing rule.
Split $V$ into $X,Y,Z$ according as a contact meets just $a$,
just $b$, or both. Define
$$
 A=\prod_{X\cup Z}2l_j,\qquad B'=\prod_{Y\cup Z}2l_j,\qquad
 D=\prod_{X\cup Y}2l_j,\qquad
 T=D\prod_Z(2l_j^2+1),\qquad \gamma=\prod_C f_j .
$$
If both $Z$ and $C$ are empty, the two calculations for one
exterior terminal combine. The scalar ratios factor. Glue
the ordinary sites of $U$ by the computational copy map.
Averaging the two choices of signs with prescribed product
cancels the mixed terms. The selected terms match at $U$, as
do the unselected terms, giving exactly (6) with factor one.

Write $m(P\gamma^2-Q)$ for the coefficient of $z_a z_b$ and
the prescribed powers on $V$ in $p_U$, leaving $C$ formal. The expansion below shows why only these two powers of $\gamma$ occur.
We will use just this coefficient times the part of $F_0$ with
no variables on $V$ or $W$. Denote the remaining normalized
right product on $C$, including its terminal phases, by $J_C$.
It is positive coefficientwise, with constant identity.
All unused products of coefficients of $p_U$ and $F_0$ are
positive by induction. Here identity means the product of $p$ at the formal sites
and ordinary identities elsewhere.

For the part of $L_U$ selecting neither $a$ nor $b$, the scalar
is $2a_a a_b-a_{ab}$. The resulting cost is bounded by
$m(2T\gamma^2-D)J_C$. Indeed the scalar has nonnegative
coefficients, so count its strings on $V$ using the rules above,
with $[z^l]f^3=2(2l^2+1)$ for $l=1,2$. The remaining Z
letters at the exterior terminals commute locally with $J_C$,
as can also be seen by conditioning there. The other three
selections cost at most $m((A+B')\gamma^2+\gamma)$ identities,
by counting all strings also on $C$. The scalars for these
selections are $a_a,a_b,1$.

Consequently it suffices to check
$$
\begin{aligned}
 \tfrac43(P-Q)&\ge 2T-D+
 \begin{cases}A+B'+1&C=\varnothing,\\1&C\ne\varnothing,\end{cases}\\
 \tfrac43 P&\ge 2T+A+B'+\tfrac12\qquad(C\ne\varnothing).
\end{aligned}                                                   \tag{9}
$$
Indeed when $C$ is nonempty the first inequality ensures that
the constant multiplying $J_C$ after the first cost is removed
is nonnegative. The second covers the remaining cost at the
prescribed positive powers on $C$ using only the identity in
$J_C$, since the coefficient of $\gamma$ there is at most
half that of $\gamma^2$.

## Counting the available terms

Here is the verification of (9). Before extracting in $V$,
(8) gives the following coefficient of $z_a z_b$ in $p_U$:
$$
 \sum_i h_i\prod_{k\ne i}a_k+
 \sum_{i\ne k}(a_i a_a-a_{ia})(a_k a_b-a_{kb})
                       \prod_{j\ne i,k}a_j ,
$$
where the indices range over $U$ and
$$
 h_i=2a_i a_a a_b-a_i a_{ab}-a_{ia}a_b-a_{ib}a_a+a_{iab}.
$$
Removing incidences from contacts to $U$ can only decrease the
coefficients. For a linear difference, adding an incidence on a contact
missing $a$ multiplies by $f$. On one meeting $a$ the increase
is $(f-1)(f a_i a_a+a_{ia})$ with factors taken before the
contact is introduced. For $h_i$, write all factors first
without the contact, then restore its factor $f$. Adding the
incidence at $i$ for a contact in $X$ increases $h_i$ by
$$
 (f-1)\left[f(2a_i a_a a_b-a_i a_{ab}-a_{ib}a_a)
                    +a_{ia}a_b-a_{iab}\right]\ge0 .
$$
For $Y$ interchange $a,b$. For $Z$ the increase is
$$
 (f-1)\left[2f^2 a_i a_a a_b-a_i a_{ab}
                    +f(a_{ia}a_b+a_{ib}a_a)+a_{iab}\right]\ge0 .
$$
The same differences are nonnegative starting with no contacts
at $i$, when $h_i=0$. These inequalities use $a_{D\triangle E}\le a_D a_E$.

Assign each contact to just one incident site of $U$, using
at least two sites if there are at least two contacts. Such
an assignment exists because the contacts together see at least
two sites. Let $x,y$ count distinct assignees on $X\cup Z$
and $Y\cup Z$, respectively, and $e$ count those common to
both lists. Let $q$ count the assignees on $X\cup Y$.
Define $u_i$ to be zero when $i$ has no assignment in
$X\cup Z$, one when it has one in $X$, and otherwise
$$
 u_i=1-\prod_{j\in Z\ \text{assigned to }i}(2l_j^2+1)^{-1}.
$$
Define $v_i$ by exchanging $X$ and $Y$. For the reduced pattern
of assigned incidences we have
$$
 P/T=\sum_i(u_i+v_i)+\sum_{i\ne k}u_i v_k,\qquad Q=qD.     \tag{10}
$$
Indeed, in the terms contributing to $P$ each assigned contact
carries one factor $f_j$ from its assignee and one or two more
from the exterior terminals. This gives $mT$ before subtractions.
Replacing $a_i a_a$ by $a_{ia}$ removes two factors on each
contact assigned to $i$ in $X\cup Z$. On $X$ this leaves no
factor, hence zero at a positive exponent. On $Z$ the ratio
of the single to the cubed coefficient is $1/(2l_j^2+1)$.
Thus the difference retains fraction $u_i$. For distinct
assignees the two subtractions affect disjoint contacts,
so the fractions multiply. The terms without $\gamma$ give
$-D$ after division by $m$ when $i$ meets $X\cup Y$ and cancel
otherwise. This proves (10). Lower bounds for $P$ and $P-Q$
transfer to the original incidence pattern by monotonicity,
taking respectively a positive power on a common site and the
constant on all common sites.

If $Z$ is empty then $C$ is nonempty, $T=D=AB'$, and
$P\ge3D$, $P-Q\ge D$ since $xy-e\ge1$ and $P-Q=xyD$
on the assignment. Now $A,B'\ge2$ give (9).

If $Z$ is nonempty and there are at least two contacts, then
$x+y\ge3$, $xy-e\ge1$, $T\ge3D$ and $q\le x+y-e$.
We claim $P\ge3T$ and $P-Q\ge7T/3$. When $x+y=3$ the
assignee outside the intersection contributes one, and the
common assignee contributes at least $2/3$ on each side.
The ordered pair contributes at least $2/3$, and $q\le2$.
For $x+y\ge4$ we have $xy-e\ge2$. Every nonzero fraction
is at least $2/3$, so (10) gives
$P/T\ge 2(x+y)/3+8/9$ and
$(P-Q)/T\ge(x+y+e)/3+8/9$.
Finally $A+B'\le T$. If $X\cup Y$ is nonempty
at least one product omits a factor of at least two, and each
factor on $Z$ has ratio $2l/(2l^2+1)\le2/3$. Otherwise there
are at least two such ratios. This proves (9).

Finally a single contact in $Z$ sees at least two sites of $U$.
Keep two separate $h_i$ terms, restricting the incidence to
that $i$ in each term. They give $P,P-Q\ge4(T-1)$ with
$T=2l^2+1$, $D=1$ and $A=B'=2l$. Both $l=1,2$ satisfy (9).
This proves (6) and completes the induction.

## A limit at seven

Even the smaller charge $d_s=1$ fails in the scalar calculation
at seven. Partition the seven neighbours into groups of sizes
$2,2,3$. In $B$ put one right site on each pair and two on the
triple, with no other edges. For each group let $a$ be the
product of its right factors $f_j$. Its $r_U$ is one for even
subsets and $a$ for odd ones. Put $c=Z_B/Z_H$ and
$E_\pm=\prod_i(1\pm r_i z_i)$. The full coefficients in the
neighbour variables of $R,cE_+,cE_-$ respectively are
$$
 \begin{array}{c|ccc}
 2&4a^2&5a^2-1&a^2-1\\
 3&12a^3-4a&16a^3-8a&2a^3-2a .
 \end{array}
$$
Multiply the rows across groups and extract the four right
variables once each. The result for $R-c(E_++E_-)/2$ is
$-2816$. The original graph is a union of complete bipartite
blocks at $v$. This disproves the scalar bound alone. Already
here a more economical proof can work separately on the blocks.

The [neighbourhood inequality itself can fail](neighbourhood-obstruction.md)
at larger degrees, even with arbitrary one-qubit factors.

## Formalization

Written proof without Lean formalization. Run
`python3 -B six_terminal_check.py` with assertions enabled.
The [exact checks](six_terminal_check.py) expand all three identities
in the logarithm blocks, extract the seven-site deficit by direct
polynomial division, and test the bounds in the exterior calculation
for 6,715 incidence patterns and exponent choices with two selected
sites in $U$ and up to four contacts. We also compare (10)
with direct extraction in (8) on 20,474 assignments to up to
four sites, including all contact exponents one and two.
These checks address the reduction alone. The [joint argument](joint-substitution.md)
extends substitution to degree seven and to ten left terminals.
The reference sampler now covers the six-terminal case by degree alone.
