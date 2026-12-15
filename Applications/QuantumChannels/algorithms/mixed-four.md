# Sharing mixed coefficients on four terminals

A positive entry can help pay for a negative entry in
its row or in its column. How do we keep track of which
entries have already been spent? Change coordinates along
each row. A split now has the same cost at both children,
and the children can themselves be split. We give a rule
for all graphs and solve its inequalities on four terminals.

**Theorem.** On a two-connected bipartite graph with four
left sites and arbitrarily many right sites, the zero
replica satisfies the [mixed criterion](mixed-colours.md).
One can use left spaces of dimension at most two, generated
by disjoint words. The right spaces may have arbitrary
dimension.

The [earlier four-terminal theorem](squarefree-four.md)
prepares the sum over all replicas. Here the constraint on
the preparation is stronger for the particular piece under
study. The argument below is analytic, including when all
eleven possible neighbourhoods occur with repetitions.

## A rule for any number of terminals

Call the left sites terminals. At a nonempty terminal set
$X$ let $Q_X$ be the binary space of right words $Y$ for
which $X\cup Y$ induces even degrees. Write $c$ for the
zero-pattern reciprocal. For mixed entries in signed coordinates
and each character $\chi$ of $Q_X$, use
$$
 r_X(Y)=(-1)^{|X|+|Y|}c(G-X-Y),\qquad
 a_X(\chi)=\sum_{Y:\ \chi(Y)=-1}r_X(Y).
$$
A row can be supplied on its own precisely when all its
balances $a_X$ are nonnegative. Extend the row at zero
to have sum zero. The weights on the columns $-\chi$
for nontrivial characters are $2a_X(\chi)/|Q_X|$.

For $X=U\sqcup V$ with two nonempty children, put
$K=Q_U\cap Q_V\subseteq Q_X$. Choose any nontrivial
character $\beta$ of $K$. A transfer of amount $b\ge0$
acts on the remaining balances as follows.

* Add $b$ at $X$ at every character restricting to $\beta$.
* Subtract $b$ at each child at every character restricting to $\beta$.

Indeed use the left character negative on $U,V$ and positive
on $X$, paired with $\beta$, with weight $2b/|K|$.
Orthogonality gives the stated updates on subtracting this
column. All sites of $K$ see each child evenly, and all
selected terminals see each word of $K$ evenly.

Thus nonnegative transfers leaving nonnegative balances
suffice. They are also necessary if the allowed left factors
are single generators or two disjoint generators with
negative signs on both. On a two-dimensional left
space the other two nontrivial characters give a positive
sign on a child instead of the parent. If these are allowed,
one must also allow that child to be the sum of the other
two words, which now overlap. More generally the rule works
with $X=U\mathbin{\triangle} V$ if the right space is
restricted to words seeing every site of $U\cup V$ evenly
and whose sites see both $U,V$ evenly. This is again
$Q_U\cap Q_V$. A smaller right space is handled by averaging
extensions. In the four-terminal construction every positive
left sign is at a disjoint union.

## Four terminals

Let $A$ be the four terminals. Every right degree is at least
two. For a right site $s$ let $d_s$ be its degree. Write $n_D$
for the number with neighbourhood $D$, $w=n_A$, and
$B=\prod_s d_s$. We abbreviate sets such as $\{i,j\}$ by $ij$.
Represent a character by signs $\sigma_s$ on sites. Such a
representation always exists by extension to the full binary
space. For a family $J$ of right sites put
$$
 R(J)=\prod_{s\in J}\frac{d_s-2}{d_s},\qquad
 L(J)=(1-R(J_+))(1-R(J_-)),
$$
where the two subfamilies have the indicated signs. Empty
products are one. The value of $L$ depends only on the
character on even subsets of $J$, since reversing all signs
does not change it. It increases weakly when sites are added.

### Four selected terminals

The space $Q_A$ consists of dependencies among pair and
full neighbourhoods over the binary field. The row is parity
on its nonzero words. If parity is trivial there is nothing to
pay. Otherwise the sole negative balance is at parity, with
magnitude $M=|Q_A|/2$. Some minimal dependency has odd size,
by successive removal of minimal dependencies. Their size
is at most four since the rank is at most three. An odd one
has size three, so is a triangle of pairs or two complementary
pairs and a full neighbourhood.

Prefer a triangle. Split off the terminal outside it, or
in the second case split into the two complementary pairs.
Make one transfer of $M$ with $\beta$ parity. The displayed
dependency lies in the common space. Since the rank is at
least two,
$$
                 M\le \frac{B}{8\cdot 2^w 3^{\sum_{|D|=3}n_D}}.      \tag{1}
$$

### Three selected terminals

Fix $X=A-d$, using deletion of a letter for deletion of
one terminal. For each pair $P\subset X$ let $J_P$ consist
of right sites meeting $X$ exactly in $P$. These are the
only possible sites, and the three selected counts must
all have the same parity. For the split into $P$ and the
remaining singleton the common space consists of even
subsets of $J_P$. For each nontrivial character on this
space transfer
$$
         \frac{B}{8\cdot 2^w 3^{n_X}}
                     L(J_P)\sum_{T\ne P}R(J_T),                \tag{2}
$$
summing over the other two pairs of $X$.

To prove sufficiency, the omitted graph before selecting
right sites is a star at $d$ with isolates. Independently
retain sites of type $P$ surely and sites of type $P\cup\{d\}$
with probability $1/2$. If $I$ is the retained set, write
$Q_I$ for the words of $Q_X$ supported in $I$. The row is
$-2^{\deg d}$ times parity restricted to $Q_I$, averaged
over $I$ and extended by zero outside. This follows from
the factor two per leaf in $c$.

If every group is represented, parity is nontrivial on
$Q_I$, so this gives a nonnegative balance at every label.
Otherwise the space is the product of the three even spaces.
Its cost at any label is at most $2^{\deg d}|Q_I|/2$ times
the sum of indicators that the label is nontrivial on each
retained even space, since one such indicator suffices.

Here is the expectation for a specified group $J$.
Normalize by $Z_J=\prod_{s\in J}(1+p_s)$, with $p_s$ the
retention probabilities. The expected number of even subsets
divided by $Z_J$ is $(1+R(J))/2$ and the expected number of
odd subsets divided by $Z_J$ is $(1-R(J))/2$. The even count
restricted to the event of a nontrivial character on the
retained even space has normalized expectation $L(J)/2$.
Indeed subtract the expected character sum on the even
space, which after division is $(R(J_+)+R(J_-))/2$.
When this event holds in one group, at least one other
group must be empty for a cost to arise. For the other two
groups subtract the product of their odd counts from the
product of their even counts. This keeps precisely that event,
since the counts agree on nonempty groups. The normalized
difference is half the sum of their $R$ values. Finally,
$2^{\deg d}\prod_P Z_{J_P}=B/(2^w3^{n_X})$, giving (2).

A charge from the four-terminal triangle can occur only
at a character restricting to parity on the pure pair
dependencies in $X$. All three groups have a pure site.
The event that no optional site is retained already gives
balance $B/(8\cdot2^w3^{\sum_{|D|=3} n_D})$ there. Indeed
the pure pairs have rank two. This pays (1).

### Two selected terminals

Write $P=ab$, $A-P=cd$. The right words consist of an
arbitrary subset of the family $D$ of sites of type $cd$
and an even subset of the family $J$ of sites containing
$P$ in their neighbourhood. Write $\delta,\eta$ for the
two characters in this order. Use $a_P$ for the original
balance, before transfers. For each nontrivial $\delta$
transfer to $a,b$ the amount
$$
                       \Delta_P(\delta)=-a_P(\delta,1),         \tag{3}
$$
adding $M$ for parity on $D$ if the four-terminal split
was into $P$ and $cd$.

For any set $E$ of right sites define $c^{!E}$ by excluding
singleton parts at $E$ in the connected partition formula for
$c$. Equivalently this is inclusion-exclusion over deletions
from $E$. If $T\subseteq D$ is the set of minus signs of
$\delta$, the amount in (3) is
$$
 \sum_{\varnothing\ne F\subseteq T}2^{|F|-1}
       \sum_{Y\subseteq J:\ |Y|\ {\rm even}}
                  c^{!(D-F)}(G-P-F-Y).                        \tag{4}
$$
Indeed a partition with singleton set $I$ on $D$ contributes
zero unless $\varnothing\ne I\subseteq T$, when it contributes
$2^{|I|-1}$. Thus (3) is nonnegative. The same expansion
shows
$$
 a_P(\delta,\eta)-a_P(\delta,1)\ge a_P(1,\eta).
$$
For each even $Y$ with $\eta(Y)=-1$ the difference uses
the sum over subsets of $D$ with signs $(-1)^{|F|}\delta(F)$.
This counts singleton sets contained in $T$ with weights
$2^{|I|}$, hence dominates the contribution with none.

We claim
$$
              a_P(1,\eta)\ge \frac{B}{4} L(J),                 \tag{5}
$$
with an extra factor $3/2$ if $D$ is nonempty.
For each such $Y$, the contribution is $c^{!D}(G-P-Y)$.
On the two remaining terminals with $l$ common neighbours
and $k$ leaves the reciprocal is $2^k(3^{l+1}-1)/2$ by the
[coin calculation](singleton-coins.md). Excluding singleton
parts at $D$ replaces each factor three for those sites
by two and kills the subtracted term when $D$ is nonempty.
Thus we get at least $B/\prod_{s\in J}d_s$ times
$\prod_{s\in J-Y}(d_s-1)$, with the extra factor as stated.
Summing over even $Y$ with negative character gives (5)
by the two parity projections.

Put $u=n_{abc}$ and $v=n_{abd}$. For distinct $i,j,k$ write
$R_{ij}^{k}=\mathbf1_{n_{ij}=0}3^{-n_{ijk}}$.
By (2) and monotonicity of $L$, the two triple charges together
are at most $B L(J)/(8\cdot 2^w)$ times
$$
        3^{-v}(R_{ad}^{c}+R_{bd}^{c})
        +3^{-u}(R_{ac}^{d}+R_{bc}^{d}).                        \tag{6}
$$
This is at most $2\cdot2^w$. Indeed $w\ge1$ is immediate,
as is $u,v>0$. When $w=u=v=0$, deleting $b$ still leaves
$a$ connected to the other terminals. Thus a pure pair
from $a$ to $c,d$ exists or $n_{acd}>0$. In either case
the two terms for $a$ sum to at most one, and likewise
for $b$. When $w=v=0$ and $u>0$, deleting $c$ leaves $d$
connected to $a,b$, so one of the first two terms is at
most $1/3$. The second pair of terms contributes at most
$2/3$. Interchange $c,d$ for the other case. This proves
that (5) pays the triple charges.

If the split at four terminals was into $P$ and $cd$,
both pure types and the full type occur. A character
charged there must have $\delta$ trivial or parity on
$D$, since all even subsets of $D$ are common words.
Parity was handled in (3). For trivial $\delta$, a pure
$P$ site and a full site have opposite signs by testing
a dependency with one site of each of the three types.
Thus $L(J)\ge1/2$. The extra half of (5) supplies at least
$B/16$, enough by (1).

### One selected terminal

Fix $i$. All right sites missing $i$ are free. Let $T$
be the minus signs on these sites. The original balance
at this label is
$$
 \sum_{\varnothing\ne F\subseteq T}
           2^{|F|-1} c^{!E}(G-i-F),                           \tag{7}
$$
where $E$ consists of the sites missing $i$ outside $F$.
This is the singleton calculation of (4) with the opposite
overall sign. A term $F$ can be charged by (4) only if
every site in it is of the same pair type $kl$. It can then
be charged by just one parent $ij$, where $j$ is the fourth
terminal. This uniqueness is where four terminals matter.

We compare the two summands at this $F$, dividing by
$2^{|F|-1}B/\prod_{s\in F}d_s$. For each pair $ab$
of the other three terminals put
$$
 r_{ab}=\mathbf1_{\text{no site of type }ab\text{ remains}}3^{-n_{iab}},
 \qquad z=2^{-w}3^{-m},
$$
where $m$ is the remaining number of sites of the triple
type missing $i$. The normalized contribution of (7) is
$$
        S=3-\tfrac34 z\sum r_{ab}
                          +\tfrac14 z\prod r_{ab}\ge1.         \tag{8}
$$
For the pair type $kl$, the normalized charge in (4) is
at most
$$
        P=\tfrac34(1+\mathbf1_{n_{ij}=0}
                              3^{-n_{ijk}-n_{ijl}}2^{-w}).     \tag{9}
$$

To verify these formulas, expand $Z(z/2)^{-2}$ in the
remaining terminal variables. A partition of $h$ terminals
into $b$ blocks has multiplier
$(-1)^{h+b}(b+1)!/2^h$. Each right site contributes one
plus the number of blocks it meets oddly. Indeed factor
out $\prod_s(1-z_s/2)$ from the signed polynomial on the
right sites. A terminal block then contributes $1+z_s$
at a site it sees oddly, and the negative binomial expansion
orders the blocks. Excluding a singleton part subtracts one
from the site's factor. On three terminals the singleton
partition gives three after normalization. Merging a pair
multiplies the product of site factors by $z r_{ab}$, and
merging all three by $z\prod r_{ab}$. This gives (8),
minimized when all four parameters are one. On two terminals
discard the nonpositive merged term. In the singleton term
of (4), summation over even $Y$ gives (9) by parity projection.

For $F$ of pair type $kl$ we have $S-P\ge1/2$. If $w>0$
or $m>0$ then $S\ge2$, $P\le3/2$. Otherwise $j$ must have
a contact to $k$ or $l$ after deleting $i$. At least one
of $r_{jk},r_{jl}$ is at most $1/3$, giving $S\ge4/3$.
If $n_{ij}>0$ or $n_{ijk}+n_{ijl}\ge2$, then $P\le5/6$.
If neither holds, one triple and minimum degree two at $j$
force a pure pair to $k$ or $l$, so $S\ge3/2$ and $P=1$.
With no triple either, $j$ needs both pure pairs since
there is no cut vertex. Then $S\ge9/4$ and $P=3/2$.

It remains to pay the direct costs from triples and the
possible extra charge $M$. For each pair type with a minus
sign, one such site alone in (7) leaves at least $B/4$
after (4). This pays (2) for the unique triple consisting
of $i$ and that pair. If $w>0$ or the triple type missing
$i$ occurs, this margin is at least $3B/8$, since $z\le1/2$
gives $S\ge2$ and for $w>0$ we have $P\le9/8$, while
for $m>0$ we have $S\ge7/3$.

If there are minus signs on the triple type missing $i$,
take one such site alone in (7). If there are at least two
sites of that type, $m\ge1$ after removing one. Thus
$BS/3\ge 7B/9$ pays even three costs of $B/4$. If
there is just one such site, a pair without a minus sign
on its pure sites can incur a cost only if it has a pure
site, since the character must be nontrivial on the even
space. For each such pair $r_{ab}=0$. Hence these costs
total at most $B\sum(1-r_{ab})/4$, covered by $BS/3$
by (8). With no minus sign on the triple type those
remaining costs vanish.

A charge $M$ through a complementary pair requires a
minus sign on that opposite pair type and $w>0$.
A charge through a triangle requires a minus sign on
some pure pair in it, with signs constant on each pure
pair type. If $w=m=0$ the corresponding triple cost in
(2) vanishes. Otherwise the larger margin above suffices
together with (1). This settles every singleton balance
and proves the theorem.

## Where disjoint splits stop working

Use five terminals with bits $1,2,4,8,16$ and five right
sites with respective neighbourhood masks $3,3,5,26,28$.
Use the same five bit values locally on the right. At each
of $X=7,11,19$ the only nonzero right word is $3$.
Their balances are $-13,-16,-16$. The only disjoint
split helping any of them has child $3$. In row $3$ the
nonzero words are $3,16,19$. The character negative on
$3,19$ has balance $44$. Every one of the three transfers
charges it, but splitting $3$ itself cannot help, since
the common right space then has only word $16$ besides
zero. The demand is at least $45$.

One overlapping transfer of amount one at $7$ with children
$27,28$ and right word $3$ fixes the shortfall. The
calculation below gives all remaining transfers with
disjoint children. This rules out the directed rule using
only disjoint children. The mixed criterion itself survives.

The [conditional bias bound](conditional-bias.md) shows
that larger spaces on both sides are necessary in general,
even allowing overlapping children.

## Formalization

Written proof with exact checks, without Lean formalization.
Run `python3 -B mixed_four_check.py` with assertions enabled.
The [checker](mixed_four_check.py) reconstructs every mixed
entry by rational arithmetic on 1,426 two-connected graphs
with four distinguished terminals and two through seven
right sites, using 117,741 columns. It also verifies the
five-terminal obstruction and repair.
