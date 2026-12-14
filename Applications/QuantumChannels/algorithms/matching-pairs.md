# A matching of missing pairs

The obstruction to repeating the [one-missing-pair proof](missing-pair.md)
is already visible on four terminals. Remove two disjoint pairs and
a four-cycle remains. There is no triangle to pay for the term using
all four terminals. Yet the cycle has a useful symmetry of its own.
Each complementary pair of odd edge selections supplies the correction
needed by a complementary pair of even selections.

**Theorem.** Let the designated pairs in (1) be all edges of a
complete graph except for a matching of arbitrary size. Whenever
two missing pairs have union $A$, require that no extra site meet
$A$ in exactly three terminals. Then every coefficient in (1)
has a Pauli product preparation, including $Q_G$.

In particular any pair sites can be repeated arbitrarily. With
zero or one gap the condition on extra sites is empty. With two
or more it allows, for example, sites meeting either both ends
or neither end of each gap. The hypothesis on triples is used in
the construction below.

Continue the notation and equation numbers of the [one-missing-pair proof](missing-pair.md).
A set containing
no triangle meets at most two parts of the complete multipartite
graph $J$ whose doubleton parts are the missing pairs. Thus the
only new selection is the union of two doubletons.

## Preparing the four-cycle

Fix such a selection $A$, with missing pairs $ab,cd$. Denote
the four designated sites by their edges $C=\{ac,ad,bc,bd\}$.
As in (2) fix $m,Y$ and expand all sites meeting $A$ once.
Put $U_i=K_{\{i\}\cup o_i}$ for their selected sites at $i$.
The remaining extras touching $A$ meet it twice or four times.
For each of these extras $e$ choose an edge set $M_e$ with odd
degree precisely at the terminals it meets in $A$. Use the edge
itself for an adjacent pair, $ac,bc$ for $ab$, $ac,ad$ for
$cd$, and $ac,bd$ for all four. Put
$$
 T=\prod_e T_e,\qquad T_e=(1+x_e)I+x_e K_e K_{M_e},
 \qquad s_e=1+2x_e.
$$
Each $K_e K_{M_e}$ acts trivially on $A$, and $0\le T_e\le s_e I$
in the common right basis. The designated factors absorb $K_{M_e}$.
Writing $Z_w=K_w\prod_{i\in A}U_i$, the target is therefore
$\sum_{w\subseteq C} Z_w T$ up to the common factors.

Group selections into complementary pairs $w,C-w$. The four
odd pairs have representatives $w$ consisting of one edge.
For each use
$$
                    (I+Z_w)(I+K_C)T.
$$
This gives the desired pair with an excess $(I+K_C)T$.
For the even pairs use the following representatives and splits.
Each side carries its $U_i$ and all selected edges on that side.
Call the two products $X_1,X_2$, so $X_1 X_2=Z_w$.
$$
\begin{array}{c|c|c}
 w & A_1 & A_2 \\ \hline
 \varnothing & abc & d \\
 ac,bc & abc & d \\
 ac,ad & acd & b \\
 ac,bd & ac & bd
\end{array}
$$
Let $R_j$ agree with $T$ on the factors whose contacts with
$A$ lie in $A_j$ and replace every other factor by $s_e I$.
Let $R$ keep factors internal to either side and replace just
the crossing ones. Thus $T\le R\le R_j$. The paths chosen for
every retained factor lie entirely on its own side in the table.
Consequently $R$ commutes locally with $X_1,X_2$, as do both
$R_j$. The two strings commute locally with each other since no
selected edge crosses the split. Both $Z_w$ and $Z_{C-w}$ commute
locally with $T$ and $K_C$.

For each even pair use the following sum of product preparations.
$$
\begin{aligned}
 &(I+Z_{C-w})(I-K_C)T + 2(I-Z_w)(R-T)\\
 &\qquad{}+2(I+X_1)(I+X_2)R
       +2\sum_{j=1}^2 (I+X_j)(R_j-R)\\
 &\quad=(Z_w+Z_{C-w})T-(I+K_C)T
       +2\sum_{j=1}^2 (I+X_j)R_j .
\end{aligned}                                                     \tag{14}
$$
The negative terms cancel the four odd excesses. There is no
right-only charge. We need precisely the last terms in (14)
from the smaller preparations.

## Paying for the splits

Each requested $I+X_j$ is already present. A singleton has its
own identity. A pair uses the first term of (3). A triple uses
one of the two products $(I+Z)T$ and $(I+ZPQ)T$ preceding (10),
with the notation local to that triple. In each case the
designated edges to the other side are unselected. The internal
even factors kept by $R_j$ agree exactly with the corresponding
multiplier on that side. Any further odd contacts on that side
coming from crossing extras are unselected and give $1+x_e\ge1$.

Fix a receiving side $S$, put $F=L-S$, and let $D=A-S$.
After cancelling common factors as in (12), each occurrence in
the table costs at most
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
Each of its two products costs at most $2B(F)/9$ by (9) and
(15). A receiving pair with a designated edge determines the
other two vertices uniquely, as their respective mates. It
pays at most $2B(F)/(4\cdot 9)$ by prescribing the two new
vertices first in an acyclic orientation, in a fixed order.
In (10) the two possible additional terminals are also mates
of the endpoints. If both are eligible they are adjacent, so
their source events are disjoint. The old one-third bound
therefore holds for their sum. The total pair fraction used is
at most $1/3+1/18=7/18$.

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
at most two occurrences. The total fraction is at most
$2/3+2/9+1/36=11/12$. These estimates also cover terminals
without a mate by omitting the corresponding charges.

## Right-only coefficients

The savings for the missing pairs now sum over all eligible
doubletons. Together with the singletons these are exactly the
nonempty independent sets of the eligible vertices. Hence (9)
again gives the remaining weight. Only the triangle and odd
triple charges (13) have to be paid.

The orientation extension after (13) still has exactly the two
ends of $p$ as sources. Each further vertex sees all but at most
one of the preceding vertices, apart from the removed edge $p$.
At fixed $p,r$ two distinct charging sets must again have their
differences completely nonadjacent. Since the gaps form a matching,
this requires exchanging a single vertex for its unique mate.
There cannot be three such sets, since two different exchanges
from one set would differ by two vertices on each side.

For $r=1$ the price is $1/4$. For $r=2$ a set charged by a
triangle has at least five edges, since four edges would give
the four-cycle handled above. For $r\ge3$ we have
$d(A)\ge\binom{r+2}{2}-\lfloor(r+2)/2\rfloor\ge 2r+1$.
Thus each price is at most $4^{-r}$ and the same geometric sum
suffices. This proves the theorem.

## Formalization

Written proof without Lean formalization. Run
`python3 -B missing_pair_check.py` with assertions enabled.
The [reconstruction](missing_pair_check.py) also checks the one-gap
case. For two gaps it checks all 120 allowed multisets of up to
three nontrivial extra sites on four terminals and all 19 choices
with at most one such site on five terminals. It verifies local
commutation, positivity of the differences in (14), the $2/9$
and $7/18$ bounds for triple and pair products and the remaining
balances. All 507,648 stabilizer coefficients are compared to the
reciprocal. A further 102,400 coefficients use 100 choices of
extra sites and powers. The proof works for all sizes independently
of the calculation.

The following longer test checks all 262,144 coefficients for three
gaps on six terminals, including charges from all three four-cycles.

```sh
python3 -B -c 'from missing_pair_check import check; print(check(6, (), gaps=(3,12,48)))'
```
