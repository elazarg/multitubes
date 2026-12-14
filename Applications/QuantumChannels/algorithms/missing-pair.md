# Removing a dedicated neighbour

A single deletion changes the proof. If the pair $ab$ loses its
dedicated neighbour, no triple $abk$ has the triangle used to pay
for large terminal selections. These triples all compete for the
same singleton coefficients. The following argument counts which
terms can draw on the same coefficient, by orienting a graph on
the terminals.

**Theorem.** In the [dedicated-pair theorem](pair-cover.md)
one pair $ab$ may be omitted from the designated sites. There
is no condition on the other right sites, even those meeting
both $a$ and $b$. Every coefficient in (1) still has a Pauli
product preparation. In particular this holds for the squarefree
operator $Q_G$.

On six terminals this certifies all $16\cdot 2^{42}=2^{46}$
labelled choices with at most one of the fifteen pairs missing
and any subset of the 42 larger neighbourhoods. It does not
certify all induced subgraphs. Any counterexample to the
squarefree conjecture must have at least two pairs lacking
dedicated neighbours on each side.
The [four-cycle identity](matching-pairs.md) allows any matching
of missing pairs under a restriction on extra sites.

## An orientation formula for arbitrary missing pairs

Continue the notation and equation numbers of the dedicated-pair
proof. Allow any graph $J$ of designated pairs on $L$ for now.
Use $d(F)=|E(J[F])|$ and replace $|A||F|$ by the number of
designated pairs crossing from $A$ to $F$. In $H_{F,m}$ sum
over independent sets of $H=J[F]-m$, where the deletion removes
edges only. With these conventions (2) still holds by the
same extraction. All products over designated pairs use only
the edges present in $J$.

For the graph with no designated pairs let
$$
 g_B=[z_B]\left(-\log\sum_{D\subseteq L}(-1)^{|D|}z_D a_D\right),
 \qquad \varnothing\ne B\subseteq L .
$$
These weights are nonnegative by the logarithm argument before
(2), and $g_{\{i\}}=a_i$. Partition $F$ into blocks independent
in $H$ and orient the graph obtained by contracting each block
and identifying parallel edges. Count each acyclic orientation
with weight $\prod_{B\in\pi}g_B$. For any $U\subseteq F$ we have
$$
 \sum_{D\subseteq U\ \mathrm{independent\ in}\ H}
   (-1)^{|D|}a_D B(F-D,m|_{F-D})
   =\text{weight with no source block contained in }U.          \tag{9}
$$
Here $m|_W$ retains just the pairs inside $W$ and a source has
no incoming edge. In particular $B(F,m)$ counts all orientations.

To prove this last assertion expand the exponential defining
the $g_B$. On each independent set $D$ the coefficient
$(-1)^{|D|}a_D$ is the sum over partitions of $D$ with weight
$\prod_B(-g_B)$. In the reciprocal group by the resulting
partition of $F$. The remaining factor is the full coefficient
of the reciprocal signed independence polynomial of the
contracted graph. It counts acyclic orientations. Indeed,
multiplying by the signed independence polynomial gives
inclusion-exclusion over source sets. Prescribing independent
vertices as sources forces their incident edges outwards and
leaves any acyclic orientation of the rest. Every nonempty
acyclic orientation has a source. Finally expand the numerator
on the left of (9) into blocks as well. The same inclusion-exclusion
now forbids only sources contained in $U$.

In particular $a_i B(F-i,m|_{F-i})$ counts the orientations
with singleton source $i$. For any nonnegative prices $c_i$,
the sum of these terms times $c_i$ is bounded by $B(F,m)$
times the maximum weight of an independent set with prices
$c_i$. This estimate does not require a dense graph.

## Preparing the triples without triangles

From now on $J$ is complete except for $ab$. In (2) fix $m,Y$.
Call the coefficient with $A=\varnothing$ the right-only row.
We first describe the exact terms used from that row and
from smaller selections. We then show they are all available.

For the pair $ab$ use (8) with $g=\prod_e(1+x_e(1+\sigma_e))$
on the common extra sites, $q=1$, $c=s$ and $u=v=(s+1)/2$.
The proof there works coefficientwise. For each sign word the
two antipodal products have disjoint sets of factors, so the
coefficients of their sum are bounded by those of $1+s$.
Relative to preparing the two singleton strings separately
this saves one identity, before the common scalar factors.
All other pairs use (3).

Now select $A=\{a,b,k\}$. Put $p=p_{ak},q=p_{bk}$ and
$P=K_p,Q=K_q$ locally in this calculation. Expand the extras
meeting $A$ oddly. Let $o_i$ consist of the selected right sites
meeting $A$ only at $i$, including the selected crossing
designated sites. Let $D$ consist of selected extras meeting
all three. Put
$$
 U_i=K_{\{i\}\cup o_i},\qquad Z=U_a U_b U_k K_D .
$$
The remaining extra sites touching $A$ meet it in a pair $ij$.
Use the following factors with
$M_{ak}=P,M_{bk}=Q,M_{ab}=PQ$.
$$
 T_{ij}=\prod_{e:\ N(e)\cap A=\{i,j\},\ e\in X}
          ((1+x_e)I+x_e K_e M_{ij}),\qquad
 s_{ij}=\prod_{e:\ N(e)\cap A=\{i,j\},\ e\in X}(1+2x_e).
$$
Write $T=\prod T_{ij}$ and $s=\prod s_{ij}$ over the three
pairs. The target, after removing the common factors, is
$Z(I+P)(I+Q)T$ since the designated factors absorb every
$M_{ij}$. Each $K_e M_{ij}$ is identity on the three terminals.
Its other nonidentity letters are X on right sites and Z on
unselected terminals. The factors are therefore compatible
with one another and with each $ZP^iQ^j$. In this common basis
$0\le T_{ij}\le s_{ij}I$ coefficientwise.

Use $(I+Z)T$ and $(I+ZPQ)T$. For the term $ZPT$ take the
following additional products and for $ZQT$ interchange
$a,b$ and $p,q$. Set $V=U_bK_D$.

**Even $|D|$.** Write $R=T_{ak}s_{bk}s_{ab}$ and
$W=U_a U_k P$. Use
$$
 (I-ZP)(R-T)+(I+W)(I+V)R+(I+V)(sI-R).                         \tag{10}
$$
The strings $W,V$ commute locally because the selected triple
sites contribute even parity on $a,k$. Also $R$ commutes locally
with each of them. Expanding gives $ZPT+(I+W)R+s(I+V)-T$.
The two copies of $-T$ cancel the identities in the first two
products. Thus each side uses one singleton with its identity
and part of the first summand of (3) for the pair $ak$.

**Odd $|D|$.** Use
$$
\begin{aligned}
 &(I-ZP)(sI-T)+s(I-U_aU_k)(I-VP)\\
 &\qquad{}+s(I+U_a)(I+U_k)+s(I+V)(I+P).
\end{aligned} \tag{11}
$$
This time $P$ cancels the odd parity of $D$ at $a,k$, making
$U_a U_k$ and $VP$ commute locally. Their sum expands to
$$
 ZPT-T+s\big((I+U_a)+(I+U_k)+(I+V)+(I+P)\big).
$$
Again the two negative terms cancel. Each side now uses three
singletons with their identities and one right-only contribution
in the row $m\cup\{p\},Y$. This change of row is why a count
of right-only coefficients is needed.

## Availability of pair and singleton terms

In the comparisons below cancel $x_Y D_m D_Y$ and use $B(F)$
with the same $m$ on the remaining terminals. Dropped terminals
are disjoint from the endpoints of $m$. All estimates are
coefficientwise.

**Pair.** In (10) fix the string $W$ of the pair $ak$. The
charge from $b$ requires $q$ unselected. In (2) for the pair,
$q$ therefore contributes three. Summing over the choices at
$b$ instead in the triple gives four for every designated pair
from $b$ to $L-A$, replacing precisely its factor four inside
$F=L-\{a,k\}$. The extra sites meeting $b$ contribute at most
$a_b$. In particular the sum over the even choices of $D$
is bounded by the sum over all choices. The factor $T_{ak}$
is common. The multiplier in (3) has in addition the factors
from triple sites, each of which dominates identity in the
common basis. Hence the charge uses at most a third of that
summand, by $a_b B(F-b)\le B(F)$ from (9). There is just one
possible third terminal for this charge.

**Singleton.** Fix a terminal $i$ and one of its strings,
put $F=L-i$ and divide out the common factors of its coefficient
in (2), leaving $B(F)$. Let $U$ be the vertices of $F$ missed
by $m$ and $Y$. A charge can only add terminals in $U$.
Each charge admits the following bound.
$$
\begin{array}{c|c}
 \text{added terminals}&\text{bound}\\ \hline
 j & a_j B(F-j)/3^{\mathbf1_{ij\in J}}\\
 j,k\ \text{in a triple without a triangle}
 & a_j a_k B(F-\{j,k\})/
      (4^{\mathbf1_{jk\in J}}3^{\deg_{J[\{i,j,k\}]}(i)})
\end{array}                                                       \tag{12}
$$
Indeed a designated pair from $i$ to an added terminal must
be unselected in the singleton, losing its factor three. An edge
between two added terminals loses its factor four. All other
designated pairs at added terminals sum to four, cancelling
their previous factors. For the missing pair the price
$(s+1)/2$ is at most $s$. In a triple the price is $s$ per
singleton in (10) or (11). Each extra site meeting an added
terminal contributes at most $1+2x_e$ on summing its choices.
If already selected in the fixed singleton, its $x_e$ factor
is common instead. Other extras meeting $i$ keep their fixed
factors. This gives exactly the bounds in (12).

For $i=a$ the charge from $b$ is at most the weight with
singleton source $b$. For each $k\ne a,b$ the ordinary pair
uses at most one third of the weight with singleton source $k$.
In the triple $abk$ the singleton $a$ can occur once as $V$
on one side and once as $U_a$ on the other. Each costs at most
$a_b a_k B(F-\{b,k\})/12$. This is at most one twelfth of the
weight with singleton source $k$, by (9) after deleting $k$.
In $F$ all vertices of $U$ are mutually adjacent in $J[F]-m$,
so the source events are disjoint. This suffices also for $i=b$.

For $i=k\notin\{a,b\}$, at most two vertices of $U$ can be
singleton sources at once. All ordinary pairs therefore use
at most $2B(F)/3$. The only exceptional triple is $abk$.
Its two charges cost at most $2a_a a_b B(F-\{a,b\})/9$,
bounded by $2B(F)/9$ by (9) with both singleton sources.
This leaves at least one ninth. All remaining singleton terms
can be prepared with their own identities.

## The right-only rows

In the receiving row $m,Y$ put $H=J-m$ and let $U$ be all
terminals missed by $m$ and $Y$. Normalize by
$4^{d(L)-|m|}x_Y D_m D_Y$, meaning that this factor is carried
throughout. Charge all original singleton identities. As in
(4), this costs $\sum_{i\in U}a_i B(L-i)$. The saving on
the missing pair is $a_{\{a,b\}}B(L-\{a,b\})$ if $a,b\in U$.
Indeed the sites meeting just one of them supply exactly the
factors of $a_{\{a,b\}}$. These are all the independent subsets
of $U$ apart from the empty set. Thus (9) says that the remaining
weight counts orientations with no source block contained in $U$.

There are two kinds of further charges. A selection containing
a triangle uses the matching argument before (6) on any one
of its triangles. This covers all sets of size at least four
and all remaining triples. The other charge is the last term
of (11). In both cases the added edge $p$ is isolated in $m$.
The charging selection $A$ consists of its two ends and a
nonempty set of $r$ vertices of $U$. Its cost is at most
$$
 c(A)\Big(\prod_{i\in A}a_i\Big)B(L-A,m-\{p\}),\qquad
 c(A)=\begin{cases}
  2^{1-d(A)}&\text{triangle matching},\\
  1/4&\text{odd case of (11)}.
 \end{cases}                                                     \tag{13}
$$
The first count is (6) with $d(A)$ actual edges. For the
second there are two internal edges and no matching factor,
so the scalar is $4/4^2$. In both counts summing over exterior
choices cancels the crossing powers of four. Extra sites meeting
$A$ contribute at most the product indicated.

Here is how to fit all charges into (9). For (13) take singleton
blocks on $A$ and any partition and orientation of the rest
counted by $B(L-A,m-\{p\})$. Direct every edge between $A$
and the rest outwards. For a triangle charge direct the chosen
triangle's two remaining edges from the ends of $p$ towards
the third vertex. Put all further vertices of $A$ later in a
fixed order. For (11) direct the one remaining edge of the
triple from $k$ to $b$ when $p=ak$, and symmetrically for
$p=bk$. In each case the only sources are the ends of $p$.
Indeed every outside vertex sees at least one vertex in $A$,
since no edge of $m$ other than $p$ meets $A$ and at most one
edge is missing from $J$. This also applies to every outside
block. This extension preserves the product weight and is
injective for fixed $p,A$.

An orientation determines $p$ by its two sources. For a fixed
$r$ it can receive charges from at most two sets $A$. If
two such sets differ, every vertex of one difference must be
nonadjacent to every vertex of the other difference, since
a crossing edge would be directed both ways. The differences
lie in $U$, where only $ab$ can be absent. The only possibility
is therefore a swap of $a$ and $b$. For $r=1$ the coefficient
is always $1/4$. For $r\ge2$ it is at most
$2^{2-\binom{r+2}{2}}\le4^{-r}$. The total fraction used is
at most $2\sum_{r\ge1}4^{-r}=2/3$. This proves that the
right-only coefficients suffice and completes the proof.

## Formalization

Written proof without Lean formalization. Run
`python3 -B missing_pair_check.py` with assertions enabled.
The [checker](missing_pair_check.py) uses the
[direct reciprocal calculation](pair_cover_check.py) to form the
operator, then expands the triple, pair and singleton preparations.
It checks local commutation and diagonalizes the even strings by
integer or rational Walsh transforms. It verifies the one-third
pair bound, the one-ninth remainder for ordinary terminals, the
right-only balances and every reconstructed coefficient.

The check covers 1,359,392 coefficients on 435 graphs. Use all
multisets of extra neighbourhoods of size at least two with up to
four extras on three terminals and up to three on four terminals,
then the bare designated sites on five terminals. Another 12,800
coefficients use 100 choices of two extra neighbourhoods and
powers through degree four. The theorem does not require enumeration.
