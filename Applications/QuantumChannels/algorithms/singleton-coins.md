# Independent coins for singleton parts

The [degree bound](degree-growth.md) controls one ratio at
a time. To see why that can lose information, consider a row
with one selected left vertex and every nonempty subset of
four right vertices missing it. There are fifteen entries.
Each of the four sites affects eight of them at once.
We give a joint description for any number of sites,
then use it to pay for many splits at once.

## A positive basis for all deletions

Use either the squarefree reciprocal $C=b$ with $k=2$,
or a [marked reciprocal](replica.md) $C=c_a$ with $k=1$.
In both cases the vertex set is implicit and the empty
graph has value one. In the squarefree case all sites
are unmarked. Write $q=1+k$.

**Theorem.** On any simple graph take an independent set
$J$ of unmarked vertices of positive degree. Put $H=G-J$.
There are nonnegative integers $u_D$ for $D\subseteq J$
such that
$$
 C(G-F)=\sum_{D\subseteq J-F} u_D q^{|J-F-D|}
                     \qquad(F\subseteq J).                    \tag{1}
$$
If the neighbourhood of each site in $J$ is independent,
then, writing $d_j$ for its degree,
$$
           u_D\ge C(H)\prod_{j\in D} k(d_j-1).                 \tag{2}
$$
In particular $u_\varnothing=C(H)$.

**Proof.** Order the neighbours of each $j$. For $j\in D$
choose a neighbour other than the first. Toggle the edges
from that neighbour to all earlier neighbours of $j$ in
$H$. Apply all toggles, cancelling repetitions, and write
$H'$ for the result. Then $u_D$ is the sum of
$k^{|D|}C(H')$ over these choices.

Indeed, apply the edge recurrence $C(G)=C(G-e)+kC(G/e)$
to the incident edges in reverse order, stopping at the
first contraction or when just one edge remains.
Contracting onto a chosen neighbour performs exactly the
toggles stated above. A single remaining edge makes $j$
a leaf. Deleting that edge contributes the value without
$j$, and contraction contributes $k$ times that same value.
Thus a leaf gives the factor $q$. No other site in $J$ has
its list changed and no marks move, since the contracted
site is unmarked. Starting with $F$ absent gives (1).
For (2), every toggled pair was initially absent, so $H'$
contains $H$. Edge monotonicity gives the bound.

## A probabilistic reading and sharpness

Sample a partition with probability proportional to its
product of connected log coefficients in $C$, assuming
$C(G)>0$. In the marked case every part must contain
an even number of marks. A specified unmarked singleton
has weight one. Hence $C(G-F)/C(G)$ is the probability
that every vertex of $F$ is a singleton part.

First draw $D$ with probabilities $u_D q^{|J-D|}/C(G)$.
No site in $D$ is a singleton. On $J-D$ toss independent
coins of success probability $1/q$ to choose the singletons.
Equation (1) matches every inclusion probability, which
determines the law. The independence is conditional on $D$.

Even if every site in $J$ has degree two, no smaller
common success probability works uniformly. Take $G=K_{2,n}$
with $J$ the side of size $n$ and no marks. Write $C_n=C(G)$.
In (1) each contraction toggles the same edge. The two
base values are $1$ and $1+k$. Separating the two parities
of the number of contractions gives
$$
          C_n=(1+k/2)(1+2k)^n-k/2 .
$$
A success probability $1/r$ requires the coefficient
$u_J$ obtained with $r$ in place of $q$ to be nonnegative.
By binomial inversion it is
$$
 \sum_{s=0}^n\binom ns(-r)^{n-s} C_s
      =(1+k/2)(1+2k-r)^n-(k/2)(1-r)^n.
$$
For $r>1+k$ this is negative for sufficiently large even $n$.

## Paying for a whole row

Use the [mixed criterion](mixed-colours.md) for the zero
pattern. Write $c=c_0$. Fix an odd set $X$ on the left
and a set $J$ on the right missing $X$, with all degrees
$d_j\ge1$. Put $H=G-X-J$. The mixed entries for nonempty
$F\subseteq J$ are $r_F=(-1)^{1+|F|}c(G-X-F)$.

**Lemma.** Simultaneously subtract any amounts
$$
             0\le b_F\le c(H)\prod_{j\in J-F}(d_j-1).          \tag{3}
$$
The remaining row is a nonnegative sum of mixed columns
supported on this row alone.

**Proof.** Take the negative character on the span of $X$
and any nontrivial character $\chi$ on the full binary
space of $J$. These columns give $-\chi(F)$ at nonempty
$F$. For a row $v$ their required weights are
$$
                 2^{1-|J|}\sum_{\chi(F)=-1} v_F .
$$
Indeed extend the row at the empty set to have sum zero
and use Fourier inversion. The claim is vacuous for empty $J$.

Let $T$ be the support of the character label. In the
sum over $\chi(F)=-1$, a term of (1) with $L=J-D$
contributes to the original row
$$
        u_D\sum_{F\subseteq L:\ \chi(F)=-1}
        (-1)^{1+|F|}2^{|L-F|}
             =u_D\frac{3^{|T\cap L|}-1}{2}.
$$
This follows by expanding products with factors $2\pm1$.
To compare the total with (3), sum using (2). This gives
the lower bound
$$
 \frac{c(H)}2\prod_{j\in J-T}d_j
 \left(\prod_{j\in T}(d_j+2)-\prod_{j\in T}d_j\right).
$$
The maximum total debit in the same sum is given by
replacing the parenthesis with
$\prod_{j\in T}d_j-\prod_{j\in T}(d_j-2)$.
The difference is nonnegative by expanding about $d_j$
and retaining even positive orders. This proves the lemma.

## Three terminals and arbitrarily many opposite sites

**Theorem.** The mixed criterion holds with three left
vertices and every right degree at least two, with arbitrary
multiplicities of all four neighbourhoods.

**Proof.** Denote the left side by $A$. Every mixed even
selection with two left sites has an even number of right
sites, each seeing both. Its entry is positive. With one
left site $i$ the entire row consists of subsets of the
sites of type $P=A-\{i\}$. We shall use the lemma on it.

With all three left sites selected, only pair types can
occur. The counts in the three types have the same parity,
by evenness at each terminal. Three odd counts give a
positive entry. Three even counts with at least one
nonzero give $-1$, since the omitted sites are independent.

For such a negative entry split the right side into its
nonempty types successively using the columns
$-e_S+e_U+e_V$ of the [degree test](degree-growth.md).
Each type separately meets each terminal evenly. On reaching
a single type $P$ with selection $F$, split $A$ into $P$
and $\{i\}$. Internal terms cancel. The only positive terms
left by this procedure are one unit each at $(P,F)$ and
$(\{i\},F)$ for every type used in the original entry.

Fix $P,F$ and let $m$ count all right sites of other types.
At most $2^m$ original entries use this $F$. At $(P,F)$
the omitted graph is a star with $m$ leaves at $i$ and
some isolates. Its coefficient is $2^m$. At $(\{i\},F)$
use (3) with $J$ all sites of type $P$. Every $d_j=2$,
and $H$ contains $P$ and the other $m$ sites, each seeing
at least one vertex of $P$. Keeping one edge per site
gives $c(H)\ge2^m$. This pays all demands on the row at
once. Every unused positive entry outside these rows is
a single mixed column. This completes the construction.

The conclusion here concerns the prescribed mixed columns.
Full separability in this size range also follows from the
earlier [five-terminal theorem](squarefree-flow.md).

## Why the separate degree bounds cannot suffice

Take left sites $p,q,i$ and four right sites $J$ of type
$\{p,q\}$, one of type $\{p,i\}$ and one of type $\{q,i\}$.
On mixed even selections put $r_S=(-1)^{|S|}a_S$. Set the
following magnitudes, with $j,k$ distinct in $J$, and set
all others to zero.
$$
 a_{ij}=48,\qquad a_{ijk}=16,\qquad
 a_{pqjk}=3,\qquad a_{pqijk}=1 .
$$
All degree comparisons $a_T\ge D(T,S)a_S$ of the
[degree test](degree-growth.md) hold. The three immediate
comparisons use factors $3,16,3$ respectively for
$ij\subset ijk$, $ijk\subset pqijk$, $pqjk\subset pqijk$.
For $ij\subset pqijk$ the products are $48,40,25$
according as $k$ is removed first, second or last.

Yet the sum of entries containing both $i$ and a fixed
$j\in J$ is $48-3\cdot16-3=-3$. Every mixed column has
nonnegative sum there. In each character factor the sum
over words containing the specified site is zero or minus
half the space size, by orthogonality. Thus even the full
mixed cone cannot be certified from the separate bounds
alone. The actual zero pattern on this graph is covered
by the preceding construction.

The [parity kernel extension](kernel-row.md) allows other
right sites to participate in the same columns, even with
constraints coupling their bits.

## Formalization

Written proofs and exact checks without Lean formalization.
Run `python3 -B singleton_coins_check.py` with assertions
enabled. The [checker](singleton_coins_check.py) compares
571,448 transformed coefficients with direct contraction
sums on bases of up to four vertices, including marks and
nonbipartite graphs. It verifies the construction on 95
three-terminal graphs with up to seven opposite sites,
checking 1,117 Fourier weights. It also tests all deletion
orders needed for the nine-site obstruction.
