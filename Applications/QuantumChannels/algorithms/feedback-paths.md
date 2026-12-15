# Keeping a spanning forest intact

Pick any spanning tree of a connected bipartite graph. Leave
all its edges alone. How far apart must we move the ends of
the remaining edges to make the colour test exact?

**Theorem.** Fix a spanning forest of a simple bipartite graph
$G$ and write $C$ for the edges outside it. Replace each edge
$e$ by an internally disjoint path of length $2k_e+1$, allowing
$k_e=0$. Suppose
$$
        \sum_{e\in C} \min(1,2/4^{k_e})\le \log\frac{1+\sqrt5}{2}.
$$
On every subgraph of the result, the colour partial transpose
decides full separability for all independent coherences. All
induced squarefree operators admit Pauli product preparations.

The bound can be used separately on each block. For example,
if $r=|C|>0$, it suffices to take $4^k\ge5r$ on the $r$
edges outside the forest. There is no degree restriction.
The [uniform estimate](attenuated-paths.md) permits shorter
paths when every edge is lengthened. We will give a third
test that uses the actual locations of the paths. On the
Heawood graph it certifies odd lengths of at least three
on all edges.

## Counting cycles by weight

Use the weighted table $Q_G(p)$ and the ratios $R_Y(u)$ of
the [path calculation](attenuated-paths.md), now allowing
every $p_e\in[0,1]$. The [optimal shortcut](sharp-path.md) gives $p_e=\min(1,2/4^{k_e})$.
For any weighted graph $L$ put
$$
       \Lambda(L)=\prod_{e\in E(L)\setminus T_L}(1+p_e)
$$
where $T_L$ is a maximum weight spanning forest. For every
$t>0$, the number of omitted edges of weight at least $t$
is the cycle rank of the graph of edges of weight at least
$t$. Indeed Kruskal's algorithm in decreasing order has
already spanned that graph when it passes the threshold.
Thus deleting edges or vertices or decreasing weights can
only decrease $\Lambda$.

For a nonempty vertex set $S$ define
$$
 E_S=\sum_A p(A)\,\Lambda((G-A)-S).
$$
Here $A$ ranges over nonempty even edge sets touching $S$
with no edge internal to $S$. First delete the edges of
$A$, then the vertices of $S$. The bound is
$$
   |[P_S]Q_G(p)-p(S)r_\varnothing|
         \le E_S\, p(S)r_\varnothing .                         \tag{4}
$$
The leading term and triangular basis are those of (1) in
the [cycle calculation](attenuated-paths.md#a-test-on-the-cycle-space).
In particular $\max_S E_S\le1$ suffices. The same test
then passes on every subgraph at any smaller weights,
since every summand there occurs in the original bound
with at least the same weight.

For $s=\sum_{e\in C}p_e$ we have
$$
\begin{aligned}
 \max_S E_S
 &\le \sum_{A\ne\varnothing\ \mathrm{even}}p(A)\Lambda(G-A)\\
 &\le \prod_{e\in C}(1+2p_e)-\prod_{e\in C}(1+p_e)
 \le e^{2s}-e^s .
\end{aligned}
$$
Indeed $A$ is determined by $A\cap C$, since a forest
contains no nonempty even set. Bound $p(A)$ by $p(A\cap C)$.
Extending the surviving forest gives
$\Lambda(G-A)\le\prod_{e\in C-A}(1+p_e)$, proving the product
bound by expansion. The coefficient on each squarefree
monomial of degree $j$ in the difference is $2^j-1$.
The sum of such monomials is at most $s^j/j!$.
Hence (4) implies the theorem by the whole-path contraction
and the [simplex](squarefree.md), since $e^{2s}-e^s\le1$
in the stated range.

## A rooted inequality

The problem at unit weight is a second arrival at a site.
The two negative signs can give a positive multiplier of one,
so that the two continuations cancel. We will keep a separate
ratio for each root and keep the multiplier negative whenever
a site is reached. The cost of restoring a negative sign will
be paid by an edge outside a forest.

Write $\theta_i$ for the vector equal to $-p_{ij}$ at
neighbours $j$ of $i$ and one elsewhere, restricted to the
current variables. All polynomial comparisons below are
coefficientwise modulo squares. Recall that $R_Y(u)\ge0$
for $u\in[-1,1]^Y$ and $R_Y(u)R_Y(v)\ge R_Y(uv)$.
With $Y'=Y-i$, deletion gives
$$
 R_Y(u)=D_0-u_i z_i R_{Y'}(u\theta_i),\qquad
 D_0=\frac{Z_{Y'}}{Z_Y}R_{Y'}(u)
    =(1+z_i R_{Y'}(\theta_i))R_{Y'}(u).
$$
In particular increasing any multiplier decreases the ratio.

**Lemma.** Let $L$ have roots $P$ and remaining vertices $Y$.
Edges within $P$ can be omitted. Then
$$
 \sum_J z_J p(P,J)p(J)
       \frac{Z_{Y-(J\cup N(P\cup J))}}{Z_{Y-J}}
 \le \Lambda(L)\prod_{v\in P} R_Y(\theta_v),                   \tag{5}
$$
where $J\subseteq Y$ and each component of $J$ touches $P$.

**Proof.** Start with all roots included. A site becomes active
as soon as an included neighbour reaches it. That neighbour
is its parent. In a tie fix an order. The parent edge gives
a permanent priority $b_i$ equal to its weight. The site
inherits the root of its parent. Always decide an active
site of highest priority, with fixed tie breaking.

Maintain one ratio per root on the undecided sites. In the
ratio for its root an active site $i$ has multiplier $-w_i$,
where $w_i$ is the product of the weights to its included
neighbours of that root. In particular $w_i\le b_i$.
All other multipliers are one. Initially one obtains these
ratios by increasing multipliers at sites reached by several
roots, which only decreases the product.

Consider the ratio of the root of $i$. Use $Y$ for the
current undecided sites. On exclusion take $D_0$. On inclusion
take $w_i z_i R_{Y'}(v)$ with the updated multipliers just
specified. On both branches restrict all other ratios away
from $i$, which discards only nonnegative terms.

The vector $v$ differs from $u\theta_i$ in two places.
At active neighbours of another root we put one. At active
neighbours $j$ of the same root we replace $+\delta_j$ by
$-\delta_j$, where $\delta_j=w_j p_{ij}$. Call this latter
set of neighbours $M$. Let $v^*$ make only the sign changes.
Then
$$
 D_0\ge z_i R_{Y'}(v^*)\ge z_i R_{Y'}(v).
$$
Indeed set $\theta_i$ to one on $M$ in the product defining
$D_0$ before combining the two ratios. The combined vector
has $-w_j\le-\delta_j$ on $M$ and agrees with $v^*$ elsewhere.
Also
$$
 R_{Y'}(u\theta_i)\ge a R_{Y'}(v^*),\qquad
 a=\prod_{j\in M}\frac{1-\delta_j}{1+\delta_j}.
$$
Each coefficient is affine in one multiplier and nonnegative
at both endpoints $\pm1$. Interpolate between those endpoints
and change one sign at a time.

Consequently the sum of the two branches is bounded by the
original ratio times
$$
 \frac{1+w_i}{1+w_i a}
 \le \prod_{j\in M}(1+\min(w_i,\delta_j))
 \le \prod_{j\in M}(1+\min(b_i,b_j,p_{ij})).
$$
If some $\delta_j\ge w_i$ the first bound follows at once.
Otherwise the fraction is at most $2/(1+a)$ and
$\prod_j(1+\delta_j)+\prod_j(1-\delta_j)\ge2$.

Record every $ij$ with $j\in M$ before taking either branch,
with value $\min(b_i,b_j,p_{ij})$. No edge is recorded twice.
It cannot be a parent edge since both ends are already active.
Fix a threshold $t>0$. During the initial run of decisions of
priority at least $t$, all active sites of that priority or
higher belonging to the same root are connected through parent
edges of weight at least $t$. After these sites run out, a new
run can start only by including one lower priority site.
Every high priority discovery in this next run descends from
that single site along edges of weight at least $t$.
Thus every recorded edge of value at least $t$ closes a cycle
in the forest of parent edges of weight at least $t$. These
cycles are independent since each contains just one recorded
edge. The threshold count for $\Lambda$ bounds the product
of the factors along every branch by $\Lambda(L)$.

Stop when no active site remains. All ratios are then one.
Every allowed $J$ occurs once, since a path of included sites
from a root reaches all its vertices. The inclusion factors
give at least $z_Jp(P,J)p(J)$, as ignored weights are at most
one. In the exclusion factors $Z_{Y'}/Z_Y$ set the variables
in $J$ to zero, as permitted by $z_J$. These factors telescope
to the quotient in (5). Backward induction bounds the sum of
the leaves by the initial product times the largest product of
costs on a branch, proving (5). $\square$

## Reserving the vertices of an even set

Fix one $A$ arising in (1). As in the proof of (2), let $U=V-S$,
$B=U\cap N(S)$, $W=U-B$, $P$ the vertices of $A$ outside
$S$, and $H=P\cap B$. Each component of $A$ touches $S$.
Every contributing $D$ for this $A$ contains $P$ and has
$D\cap B=H$. Before combining ratios in (3) we have
$$
 r_\varnothing\ge [z_{U-H}]
       \frac{Z_W}{Z_{U-H}}\prod_{h\in H} R_W(\theta_h).
$$
Add the sites of $P-H$ in order along edges of $A$ outwards
from $H$. For each new site $i$ use the ratio of an earlier
neighbour $v$. Its multiplier at $i$ is nonpositive.
Keep the term $z_i R_{Y'}(\theta_i)R_{Y'}(\theta_v)$ in
$D_0$ and restrict the other factors away from $i$.
This adds a separate ratio for $i$. With $Y=W-P$ we obtain
$$
 r_\varnothing\ge [z_{U-P}]\frac{Z_Y}{Z_{U-P}}
                           \prod_{v\in P} R_Y(\theta_v).
$$

Write $D=P\cup J$. Then $J\subseteq Y$, every component
of $J$ touches $P$, and $p(S,D)p(D)\le p(A)p(P,J)p(J)$.
Use (5) on $P\cup Y$ with the edges internal to $P$ removed.
This graph is a subgraph of $(G-A)-S$. Multiply (5) by
$Z_Y/Z_{U-P}$ and extract $z_{U-P}$. For each $J$, the
factor $z_J$ replaces $Z_Y$ by $Z_{Y-J}$ in the numerator
and $Z_{U-P}$ by $Z_{U-D}$ in the denominator, leaving
exactly $r_D$ after extraction. Hence
$$
 \sum_{D\text{ giving }A}p(S,D)p(D)r_D
    \le p(A)\Lambda((G-A)-S) r_\varnothing .
$$
Summing proves (4), since $|F(S\cup D,S)|\le1$.

On the Heawood graph at weight $1/2$, the sum over all
nonempty even sets with factor $\Lambda(G-A)$ is $601/512$.
Keeping track of $S$ gives $\max_S E_S=337/512$.
At unit weights a single cycle passes with equality. Three
internally disjoint paths between two vertices already give
three nonempty even sets touching one endpoint. The test is
then inconclusive. The original conjecture still requires
a way to use cancellation or to change the preparation.
One can also [change the weights](weighted-simplex.md) directly
on the original graph while keeping a given physical input.

## Formalization

Written proof without Lean verification. The [algorithm](feedback_paths.py)
implements the three bounds with rational arithmetic.
The [checker](feedback_paths_check.py) tests three weight assignments
on each of the 57 bipartite blocks of orders four through eight.
It checks (4) on 36,261 coordinates and (5) on 60,219 rooted
examples through order seven. In 3,518 of those examples
the factor one in place of $\Lambda$ fails. It also checks
the Heawood bounds and all 16,383 nonempty triangular coordinates
there. Run `python3 -B feedback_paths_check.py` in this directory.
