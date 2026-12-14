# A certificate with one dedicated neighbour per pair

For six terminals there are 57 possible right neighbourhoods of size
at least two. The graph containing them all has 63 sites. Its
[squarefree operator](squarefree.md#a-change-of-basis) has
$2^{63}$ stabilizer coefficients. We can certify it without
listing them. The proof works for any number of terminals.

**Theorem.** Let $L$ be the left sites of a bipartite graph. For
each pair $ij$ in $L$, designate a separate right site $p_{ij}$
whose neighbourhood is exactly that pair. Write $P$ for these
sites and $X$ for all other right sites. There is no condition on
the neighbourhoods or multiplicities in $X$. Then $Q_G$ is a
nonnegative sum of products of one-qubit Pauli eigenprojectors.

More generally put $t_j=x_j/(1+x_j)$ for $j\in X$ and $t_i=z_i$
elsewhere. Every coefficient in the $x_j$ of
$$
       [z_{L\cup P}]\frac{\prod_{i\in V}(I+t_i K_i)}{Z_G(t)}
                                                               \tag{1}
$$
has such a preparation. The expression is polynomial in $x$.
Taking every $x_j$ once gives $Q_G$ since $t_j=x_j+O(x_j^2)$.

For six terminals the 15 designated sites leave 42 optional
neighbourhoods. This proves all $2^{42}$ labelled choices at once.
It also certifies the full graph used in the
[ten-terminal reduction](joint-substitution.md).
In fact deleting terminals is allowed if
all pairs of surviving terminals remain represented. The [orientation argument](missing-pair.md)
allows one surviving pair to lose its last dedicated site.
The thermal implication needs all induced subgraphs
in that reduction. In particular a smallest counterexample to
squarefree Pauli certification has at least two pairs without dedicated
neighbours on each side, by interchanging the colours.

There is an immediate consequence for correlated phase noise.
Take any mixture of the normalized simplex vertices whose supports
satisfy the pair condition. It is fully separable, since conditioning
on the omitted computational bits extends each product preparation
by local sign changes. The supports can use different designated sites.

## The scalar coefficients

Work modulo squares in $z$ and with ordinary powers in $x$. Write
$K_S=\prod_{i\in S} K_i$, $K_i=X_i\prod_{j\sim i}Z_j$ and
$Z_G(t)=\sum_S(-1)^{|S|+e(S)}t_S$, with $e(S)$ counting induced
edges. Products over empty sets are one. Inequalities are
coefficientwise, in the Pauli product cone for operators.
Locally commuting Pauli strings admit a common product basis.

Identify a pair with its designated site. Write $\binom{F}{2}$
for the set of unordered pairs in $F$. For a terminal set $F$
and $m\subseteq\binom{F}{2}$ put
$$
 a_D=\prod_{j\in X:\ |N(j)\cap D|\text{ odd}}(1+2x_j),\qquad
 H_{F,m}=\sum_{D\subseteq F:\ \binom{D}{2}\subseteq m}(-1)^{|D|}z_D a_D,
 \qquad B(F,m)=[z_F]H_{F,m}^{-1}.
$$
Write $a_i$ for $a_{\{i\}}$. In particular
$a_D\le\prod_{i\in D}a_i$. All coefficients of $-\log H_{F,m}$
are nonnegative. Before adding $X$, the polynomial $H_{F,m}$ is the signed
independence polynomial on the pairs outside $m$. To see the claim, delete
a terminal $i$. The polynomial factors as the deletion polynomial
times $1-z_i R$, with $R$ the ratio of the further deletion of
all neighbours to the deletion polynomial. By induction the log
of this ratio retains only nonnegative terms. When adding an extra
site $j$, the polynomial changes from $H$ to
$H(1-x_j(H^*/H-1))$, where the star reverses signs on $N(j)$.
The log of $H^*/H$ retains twice the odd terms of $-\log H$.
This proves the claim. In particular $1/H$ and every ratio
of a terminal restriction to $H$ have nonnegative coefficients.

Write $d(F)=\binom{|F|}{2}$. At a fixed selection $A$ of
terminals put $F=L\setminus A$. Designated sites internal to $F$
use the basis $I,I+K_p$. Denote a product of the second factors
by $D_m=\prod_{p\in m}(I+K_p)$. For $Y\subseteq X$ write
$D_Y=\prod_{j\in Y}(I+K_j)$ as well. Among the extra sites
missing $A$, choose a subset $Y$ at which to take $x_j(I+K_j)$,
and take identity at the rest. For an arbitrary selection $o$ of
designated sites crossing from $A$ to $F$, the contribution is
$$
\begin{aligned}
 &4^{d(F)-|m|}3^{|A||F|-|o|} B(F,m)\,x_Y D_m D_Y K_{A\cup o}\\
 &\qquad{}\cdot\prod_{p\in\binom{A}{2}}(I+K_p)
      \prod_{j\in X:\ N(j)\cap A\ne\varnothing}(I+x_j(I+K_j)).
\end{aligned} \tag{2}
$$
Sum over $A,m,Y,o$. The factor $D_m D_Y$ commutes locally
with every other factor here and can be carried unchanged.

To verify (2), factor $\prod_{j\in P\cup X}(1-t_j)$ out of
$Z_G$. The residual polynomial sums over terminal subsets $D$
with factors $(-1)^{|D|}z_D a_D$ and $1+2z_p$ on designated
pairs meeting $D$ oddly. In its reciprocal, a partition of $F$
into $k$ blocks has weight $(-1)^{|F|+k}k!$ times their factors.
If $p$ meets $r$ blocks oddly, extracting $z_p$ including the
numerator gives $I+K_p+2rI$. Inside $F$ the identity choice
$2rI$ requires the ends in distinct blocks and then gives $4I$.
Thus the pairs outside $m$ forbid common blocks, giving exactly
$B(F,m)$. Across the cut we get $3I+K_p$, and inside $A$ we
get $I+K_p$. This also proves polynomiality.

## The two-terminal cancellation

At fixed $m,Y$ call the term at $A=\varnothing$ the right-only
term. Its scalar multiplying $x_Y D_m D_Y$ is
$4^{d(L)-|m|} B(L,m)$. A singleton $A=\{i\}$ gives strings
$K_{\{i\}\cup o'}$ after expanding the extras that meet $i$,
where $o'$ now includes selected extras. We can add identity to
each such string at its own weight, paid from the right-only
term. We first use some of these strings for pairs.

Let $A=\{i,j\}$, $p=p_{ij}$ and $C$ be the extras meeting both.
Expand the sites meeting just one into their two choices. Write
$U=K_{\{i\}\cup o_i}$ and $V=K_{\{j\}\cup o_j}$ with all
selected sites assigned to the endpoint they meet. These commute
locally. Define
$$
 T=\prod_{e\in C}((1+x_e)I+x_e K_e K_p),\qquad
 s=\prod_{e\in C}(1+2x_e).
$$
Since $K_p(I+K_p)=I+K_p$, the remaining expression in (2) is
$UV(I+K_p)T$. The key identity is
$$
 (I+UVK_p)T+(I-UV)(sI-T)+s(I+U)(I+V)
       =UV(I+K_p)T+s(U+V)+2sI.                               \tag{3}
$$
All three summands on the left have product preparations.
Indeed each $K_e K_p$ cancels its Z letters on both terminals,
so it commutes locally with $UV$ and $UVK_p$. In the common
basis the eigenvalues of $T$ are products of a subset of the
factors of $s$. The complementary weights $sI-T$ therefore
cost nothing beyond $sI$. The right side consumes $s$ of
each singleton string, with exactly the same identity cost
as preparing those strings separately.

Here is why the singleton weights suffice. Fix $i,m,Y,o_i$.
Write $F'=L-\{i\}$, $o_i^P=o_i\cap P$ and let $g_i$ be the
product of $x_e$ for selected extras meeting $i$ and $1+x_e$
for the other extras meeting $i$. Its initial scalar, apart
from $x_Y$, is
$$
 4^{d(F')-|m|}3^{|F'|-|o_i^P|} g_i B(F',m).
$$
A charge from $j$ requires that no pair of $m$ meets $j$,
that $p_{ij}$ be absent from $o_i$ and that $Y$ miss $j$.
Summing over the choices on the $j$ side gives the same
prefactor with $B(F',m)$ replaced by at most
$a_j B(F'-\{j\},m)/3$. Indeed each of the $|F'|-1$ other
designated pairs at $j$ sums to four. The missing pair $ij$
removes one factor of three. Extras meeting $j$ give $a_j$,
including $s$ from (3). No selected extra of $o_i$ can also
meet $j$, so the extra factors of $g_i$ on the overlap are
all $1+x_e\ge1$.

In any $F$ let $T_0$ be the endpoints of $m$ and
$U_0=F\setminus T_0$. Then
$$
 H_{F,m}=H_{T_0,m}-\sum_{i\in U_0}z_i a_i,\qquad
 B(F,m)-\sum_{i\in U_0}a_i B(F-\{i\},m)
       =[z_F]\frac{H_{T_0,m}}{H_{F,m}}\ge0.                   \tag{4}
$$
This proves the one-third bound. Prepare each remaining
singleton with identity. To count the total cost, sum the
original singleton weights over all selections. Each designated
pair incident to $i$ sums to four and the extras give $a_i$.
Thus by (4) with $F=L$, the remaining right-only scalar divided
by $4^{d(L)-|m|}$ is at least
$$
 [z_L]\frac{H_{T_0,m}}{H_{L,m}}
   = k!\Big(\prod_{i\in U_0}a_i\Big)[z_{T_0}]H_{T_0,m}^{-k},
 \qquad k=|U_0|.                                                \tag{5}
$$
This is a lower bound because terms with $Y$ meeting $i$ never
charged this row.

## Triangles and the remaining terms

For $|A|\ge3$ choose any three terminals of $A$. Let $C$ be
their three designated pairs. In (2) match each selection of
internal pairs with its symmetric difference with $C$. The
weights agree. If one resulting string is $K_S$, the other
is $K_S K_C$. They can be supplied by
$(I+K_S)(I+K_C)$ since $K_C$ has only X on the three pair
sites and $K_S$ has only X or identity there. In the common
right basis
$$
                   I+K_C\le\sum_{p\in C}(I+K_p).
$$
Indeed product sign plus on three sites requires at least one
plus. Charge one copy to each of the three rows obtained by
adding $p$ to $m$. All unspent terms have product preparations.

Fix a receiving row $m,Y$ and use $T_0,U_0,k$ as in (5).
The added pair $p=ij$ must be an isolated edge of the graph
with edge set $m$. The charging set $A$ consists of its ends
and a nonempty set $D\subseteq U_0$. In particular no charge
is possible when $k=0$. For $b=|D|$ its cost, in the units
of (5), is at most
$$
  2^{1-\binom{b+2}2}\Big(\prod_{i\in A}a_i\Big)
            B(L-A,m-\{p\}).                                   \tag{6}
$$
There are $2^{d(A)-1}$ matched pairs, the crossing weights
sum to $4^{|A||L-A|}$, and the original row has one fewer
member of $m$. The sum of the extra-site weights is bounded
by the product over the terminals they meet.

Expanding as in (5) gives
$$
 B(L-A,m-\{p\})=(k-b)!\Big(\prod_{i\in U_0-D}a_i\Big)
       [z_{T_0-\{i,j\}}] H_{T_0-\{i,j\},m-\{p\}}^{-(k-b+1)}.
$$
We may increase the last exponent in absolute value to $k$.
For each $b$ the factorials and subset count relative to (5)
give $1/b!$. The remaining numerical sum is less than one,
since $2^{1-\binom{b+2}2}\le 4^{-b}$ for $b\ge1$.

Finally, the isolated edges can all be charged simultaneously.
Abbreviate $H_{T_0,m}$ by $H$ and a restriction by its set
of terminals. We claim for $k\ge1$ that
$$
 [z_{T_0}]H^{-k}\ge
 \sum_{ij\text{ isolated in }m}
      a_i a_j [z_{T_0-\{i,j\}}]H_{T_0-\{i,j\}}^{-k}.          \tag{7}
$$
Separate each isolated edge as a part and take all remaining
vertices as one further part. No allowed nonempty terminal set
in $H$ crosses parts. Thus $H=1-\sum_W(1-H_W)$.
Its reciprocal is the sum over words in the parts with no
consecutive equal letters, including the empty word, giving
each letter weight $H_W^{-1}-1$. To see this, expand the
geometric series and collect maximal runs of each letter.
All the resulting weights are nonnegative. In the first of
$k$ words, require the first letter to be the part $ij$ and
use its full coefficient $2a_i a_j-a_{\{i,j\}}\ge a_i a_j$.
The rest of that word and the other words may use every
other part freely. Different first letters are disjoint choices.
This proves (7), covers (6) by (5), and completes the proof.

## An exact test without a dedicated pair

One part of this argument survives even if some designated
sites are missing. Fix two terminals $i,j$. As in (3), take
$U=K_{\{i\}\cup o_i}$ and $V=K_{\{j\}\cup o_j}$, with the
selected right sites in each set meeting just the corresponding
terminal of the two. Let $C$ consist of any right sites meeting
both. For a real polynomial $g$ on their signs put
$$
 q=\min_{\sigma}g(\sigma),\qquad s=\max_{\sigma}g(\sigma).
$$
Suppose $q\ge0$ and $g(\sigma)+g(-\sigma)\le s+q$ throughout.
For arbitrary real $c,u,v$, the operator
$$
           cI+uU+vV+UVg((K_e)_{e\in C})
$$
is fully separable if and only if it is positive semidefinite.
Both conditions amount to
$$
             c+q\ge |u+v|,\qquad c-s\ge |u-v|.                \tag{8}
$$
For instance $g(\sigma)=\prod_e(1+x_e(1+\sigma_e))$ for
$x_e\ge0$ has $q=1$ and $s=\prod_e(1+2x_e)$. The two
antipodal products use complementary factors, so their sum is
at most $1+s$.

Indeed the signs of $U,V$ and the $K_e$ can be prescribed
independently, by their distinct generator indices at $i,j$
and on $C$. Equal and opposite choices give (8).
For sufficiency put $d=(s+q)/2$ and first take $c=s$, $u=v=d$.
Write $g=E+O$ for the even and odd parts under simultaneous
sign reversal, evaluated at the $K_e$. For $C\ne\varnothing$
pick any $p\in C$. We have the decomposition
$$
\begin{aligned}
 &d(I+U)(I+V) +(I-UV)(dI-E) \\
 &\quad+\tfrac12\sum_{\epsilon=\pm1}
   (I+\epsilon UVK_p)(E-qI+\epsilon K_p O)
    = sI+d(U+V)+UVg .
\end{aligned}
$$
In the last two terms the second factors are positive by $E\le dI$ and
$E-qI\ge\pm O$ in the common right basis. They involve
only even strings on $C$, cancelling Z on both terminals.
They therefore commute locally with their respective first
factors. If $C$ is empty just use $d(I+U)(I+V)$.

Simultaneously reversing both signs in $U,V$ gives the other
endpoint, so every common coefficient in $[-d,d]$ works.
Put $r=c-s\ge0$. The allowable pairs $(u,v)$ in (8) are the
sum of this diagonal segment and the ball $|u'|+|v'|\le r$.
Indeed in sum and difference coordinates the ball is a square.
The remaining $rI+u'U+v'V$ is a positive combination of identity
and single-string preparations. This proves the test.

At equality $c+q=u+v$ the second inequality forces both
$u,v\ge d$. Thus the symmetric choice gives the smallest
possible coefficients on both singleton strings for this local
problem. What is missing in general is a simultaneous allocation
of those coefficients across pairs and larger terminal sets.

## Formalization

Written proof without Lean formalization. Run
`python3 -B pair_cover_check.py` with assertions enabled.
The [independent reconstruction](pair_cover_check.py) obtains
(2) directly by a change of basis in the reciprocal coefficients.
It expands (3), checks the eigenvalues of both complementary
weights by a Walsh transform, verifies local commutation and the
one-third bound, charges the triangles and compares every resulting
coefficient to the defining operator. The check covers 154 graphs
and 376,120 coefficients. It includes every multiset of up to four
extra nontrivial neighbourhoods on two or three terminals, up to
two on four terminals, and the bare pairs on five terminals.
We also test 75 choices of extra sites and powers on three terminals,
including powers zero through four on each of two extras. The targets
for these 19,200 coefficients come from clearing the extra-site
denominators in (1) and dividing directly.
The general theorem and the test (8) are analytic. Neither depends on the computations.
