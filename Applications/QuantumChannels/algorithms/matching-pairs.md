# A matching of missing pairs

The obstruction to repeating the [one-missing-pair proof](missing-pair.md)
is already visible on four terminals. Remove two disjoint pairs and
a four-cycle remains. There is no triangle to pay for the term using
all four terminals. Yet the cycle has a useful symmetry of its own.
Each complementary pair of odd edge selections supplies the correction
needed by a complementary pair of even selections.

**Theorem.** Let the designated pairs in (1) be all edges of a
complete graph except for a matching of arbitrary size. There is
no restriction on the extra sites. Then every coefficient in (1)
has a Pauli product preparation, including $Q_G$.

For example, on six terminals there are $1+15+45+15=76$ ways to
omit a matching. Each allows any of the $2^{42}$ choices of larger
neighbourhoods. The [component argument](initial-blocks.md) allows some gaps
to share endpoints. Further deletions can take the graph outside
both hypotheses.

Continue the notation and equation numbers of the [one-missing-pair proof](missing-pair.md).
A set containing no triangle meets at most two parts of the complete multipartite
graph $J$ whose doubleton parts are the missing pairs. Thus the
only new selection is the union of two doubletons.

## Preparing the four-cycle

Fix such a selection $A$, with missing pairs $ab,cd$. Denote
the four designated sites by their edges $C=\{ac,ad,bc,bd\}$.
As in (2) fix $m,Y$. Expand the factors at sites meeting $A$
oddly, including the crossing designated edges. Let $o$ be the
selected sites in this expansion. They may touch one or three
corners. For each extra $e$ meeting $A$ twice or four times
choose $M_e\subseteq C$ with odd degree precisely at its contacts
in $A$. Put
$$
 T=\prod_e T_e,\qquad T_e=(1+x_e)I+x_e K_e K_{M_e},
 \qquad s_e=1+2x_e.
$$
Each $K_e K_{M_e}$ acts trivially on $A$, and $0\le T_e\le s_e I$
in the common right basis. The designated factors absorb $K_{M_e}$.
Writing $Z_w=K_{A\cup o\cup w}$, the target is therefore
$\sum_{w\subseteq C} Z_w T$ up to the common factors.
The two possible choices of $M_e$ differ by $C$. Thus
$(I+K_C)T$ is independent of the choices, as is
$(Z_w+Z_{C-w})T$. We can choose the paths separately for
each complementary pair.

For each of the four odd pairs, represented by a single edge $w$,
use $(I+Z_w)(I+K_C)T$. This gives the desired pair with excess
$(I+K_C)T$. For each of the four even pairs take a representative
$w$ with zero or two edges. We will recover exactly that excess.

## Splitting a signed string

Write $h_S=(-1)^{|S|+e(S)}$ and $D(S)=I-h_S K_S$.
Start with $S=A\cup o\cup w$, for which $h_S=1$. At each node
strip any isolated designated sites as separate leaves. Then
stop if the sign is negative. Otherwise split the node by a
nontrivial cut of even crossing degree everywhere and recurse.
For any split $S=B\sqcup B'$ so obtained, local commutation
and $h_S=h_B h_{B'}$ give
$$
 D(B)D(B')=D(B)+D(B')-D(S).
$$
Such a cut always exists at positive sign. A disconnected graph
splits into components. For a connected one the binary cycle
space has odd dimension $e(S)-|S|+1$. Its dot product is alternating
by bipartiteness, so has nonzero radical. Any nonzero vector there
is both a cycle vector and a cut.

Each site of $o$ continues to touch an odd number of terminals on
its own side. Each edge site continues to touch either two or zero.
After stripping isolates, a cut placing all terminals on one side
would have to detach a nonempty even subgraph of $w$, impossible
since $w$ is a forest. Hence the terminal leaves have at most three
terminals. Since their sign is negative, the number of terminals
plus the number of retained edge sites is odd. The only possibilities
are a singleton, a pair with its edge, or a triple with neither
or both of its two edges. Other leaves are single designated sites.

Now choose $M_e$ inside a terminal leaf whenever all contacts of
$e$ in $A$ lie there. This is possible since each terminal leaf
induces a connected graph in $J$. For each leaf $B$ let $R_B$
keep just such internal factors of $T$ for that leaf, replacing
the others by $s_e I$. Let $R$ keep the internal factors of all
leaves. Thus $T\le R\le R_B$ coefficientwise in the common basis.
Each retained factor commutes locally with the strings of every
node. Indeed the node contains all or none of that leaf's terminals,
so its selected terminals contribute even parity on the extra site
and on each edge of the path.

Writing $\sum_{B,B'}$ for the sum over sibling pairs and $\sum_B$
for the sum over leaves, we obtain
$$
\begin{aligned}
 &(I+Z_{C-w})(I-K_C)T + 2(I-Z_w)(R-T)\\
 &\qquad{}+2\sum_{B,B'} D(B)D(B')R
       +2\sum_B D(B)(R_B-R)\\
 &\quad=(Z_w+Z_{C-w})T-(I+K_C)T
       +2\sum_B D(B)R_B .
\end{aligned}                                                     \tag{14}
$$
Indeed the sibling sum telescopes to the leaf sum less the root.
The left side consists of product preparations. In the first two
terms $Z_w,Z_{C-w}$ commute locally with $K_C$ and $T$. The
four negative terms on the right cancel the four odd excesses.

## Paying for the splits

Each terminal leaf asks for a product already present. A singleton has its
own identity. A pair uses the first term of (3). A triple uses
one of the two products $(I+Z)T$ and $(I+ZPQ)T$ preceding (10),
with the notation local to that triple. In each case the
designated edges to the other side are unselected. The internal
even factors kept by $R_B$ agree exactly with the corresponding
multiplier on that side. A selected site from $o$ assigned to this leaf still
meets it oddly. All other extra sites touching this leaf and
another are taken unselected in its smaller preparation, giving
$1+x_e\ge1$ for odd contacts or a multiplier at least $I$ for
even contacts. When estimating a fixed charge, the selected
factors on the leaf are common. Summing the remaining choices
costs at most $s_e$ for each site touching a discarded terminal.

Fix a receiving side $S$, put $F=L-S$, and let $D=A-S$.
After cancelling common factors as in (12), each occurrence in
(14) costs at most
$$
  \frac{2\left(\prod_{i\in D}a_i\right) B(F-D)}
       {4^{d(D)}3^{|E_J(S,D)|}} .                               \tag{15}
$$
Indeed the unselected crossing edges lose their threes, edges
inside $D$ lose their fours and all other designated edges from
$D$ sum to four. Each scalar replacement $s_e$ meets $D$, so
it is included in the product of the $a_i$. This also covers
summing the choices at the discarded terminals. Only vertices
missed by $m,Y$ may be discarded.

A receiving triple determines the fourth vertex uniquely.
Any given leaf occurs at most once per even representative.
Thus each of the two triple products costs at most $8B(F)/9$
by (9) and (15), summing over all four representatives. A receiving pair with a designated edge determines
the other two vertices uniquely, as their respective mates. It
pays at most $8B(F)/(4\cdot 9)$ by prescribing the two new
vertices first in an acyclic orientation, in a fixed order.
In (10) the two possible additional terminals are also mates
of the endpoints. If both are eligible they are adjacent, so
their source events are disjoint. The old one-third bound
therefore holds for their sum. The total pair fraction used is
at most $1/3+2/9=5/9$.

For a singleton $i$ compare charges per orientation in (9).
Count only singleton sources among eligible vertices. There
are at most two. If the mate of $i$ is a source it is the only
eligible singleton source and the missing pair may use its
whole weight. Otherwise each ordinary source $k$ pays at most
one third for its pair with $i$.

For the triple formed by $i$, its mate and $k$, the two charges
in (12) each cost at most one twelfth of the weight with $k$
first and the mate a source after removing $k$. This event
excludes a second eligible singleton source, since such a
source would have to be the mate of $k$, adjacent to the mate
of $i$. With only one ordinary source the total is thus at
most one half.

With two ordinary sources $k,l$, these form a missing pair.
The triple $ikl$ costs at most two ninths of that event as
before. For (15) the discarded vertices must be $k,l$ and
the mate of $i$. Prescribe $k,l$ as sources and the mate
next, directing all edges to the rest outwards. Each occurrence
costs at most $2/(4^2\cdot 3^2)$ of this weight and there are
at most four occurrences. The total fraction is at most
$2/3+2/9+1/18=17/18$. These estimates also cover terminals
without a mate by omitting the corresponding charges.

## Right-only coefficients

The savings for the missing pairs now sum over all eligible
doubletons. Together with the singletons these are exactly the
nonempty independent sets of the eligible vertices. Hence (9)
again gives the remaining weight. In addition to (13), a single designated leaf $p$
in (14) uses $I+K_p$ in the row with $p$ added to $m$.
Its price in (13) is at most $2\cdot4/4^4$ per occurrence.
The factor two comes from (14), the four from adding $p$ to the
receiving row, and all four internal edges lose their fours.
Summing over the representatives gives at most $1/8$ per edge.

The orientation extension after (13) still has exactly the two
ends of $p$ as sources. For the new four-cycle charge put the ends of $p$
first and the other two vertices next in either order. Each of
the latter sees one of the two sources. Outside vertices miss at
most one terminal of the charging set.
At fixed $p,r$ two distinct charging sets must again have their
differences completely nonadjacent. Since the gaps form a matching,
this requires exchanging a single vertex for its unique mate.
There cannot be three such sets, since two different exchanges
from one set would differ by two vertices on each side.

For $r=1$ the price is $1/4$. For $r=2$ a set charged by a
triangle has at least five edges, since four edges would give
the four-cycle handled above. For $r\ge3$ we have
$d(A)\ge\binom{r+2}{2}-\lfloor(r+2)/2\rfloor\ge 2r+1$.
Including the four-cycle price at $r=2$, the total fraction
is at most $2(1/4+1/8+\sum_{r\ge3}4^{-r})=19/24$. This proves the theorem.

## Formalization

Written proof without Lean formalization. Run
`python3 -B missing_pair_check.py` with assertions enabled.
The [reconstruction](missing_pair_check.py) also checks the one-gap
case. For two gaps it checks all 364 multisets of up to three
nontrivial extra sites on four terminals and all 27 choices
with at most one such site on five terminals. It verifies local
commutation, positivity of the differences in (14), the $8/9$
and $5/9$ bounds for triple and pair products and the remaining
balances. All 1,093,376 stabilizer coefficients are compared to the
reciprocal. A further 179,200 coefficients use 175 choices of
extra sites and powers. The proof works for all sizes independently
of the calculation.

The following longer test checks all 262,144 coefficients for three
gaps on six terminals, including charges from all three four-cycles.

```sh
python3 -B -c 'from missing_pair_check import check; print(check(6, (), gaps=(3,12,48)))'
```
