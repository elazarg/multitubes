# What every finite cover can certify

Put independent coherences $t_i=s p_i$ on a connected bipartite graph
with an edge, $p_i>0$ and $0\le s\le1/\max_i p_i$.
On a finite graph cover pull each coherence back to every copy of its site.
A cover maps neighbours bijectively at each vertex. Write

* $E$ for the last scale at which separately prepared edges suffice,
* $L$ for the last scale passing the colour partial transpose on **every**
  finite connected cover, including the graph itself,
* $C$ for the last scale at which the connected-set expansion below
  has nonnegative weights on every induced subgraph,
* $S,P$ for the full-separability and colour-PPT thresholds on the base.

**Theorem.** At $L$ every finite cover is fully separable. On a tree
$E=L=C=S=P$. On a graph containing a cycle,
$$
                    E\le L<C<S\le P.
$$
The first inequality is strict exactly when $|E(G)|-|V(G)|+1\ge2$.
Neither physical infimum over finite covers is attained in the cyclic case.
The strict inequalities separate preparation methods. A gap between
$S$ and $P$ remains unknown.

For example, on *any* cubic bipartite graph, $E=(\sqrt2-1)^3$ and
$L=(5\sqrt5-11)/2$ for common coherence. Thus $t=2/25$ works on
every cover even though no allocation to individual edges works.
On $K_{3,3}$ the connected-set expansion works at $1/10$, above $L$.
At $29/200$ it has a negative identity weight and two squares repair it.

## Walk trees characterize all covers

Write $r(y)=(1+y)/(1-y)$ and $b(y)=1/r(y)$.
The condition at positive levels is the existence of directed numbers
$0<x_{i\to j}<1$ with
$$
 m_{i\to j}=t_i\prod_{k\sim i,\ k\ne j} r(x_{k\to i})\le x_{i\to j},
 \qquad m_i=t_i\prod_{k\sim i}r(x_{k\to i})\le1.             \tag{1}
$$

The unnormalized state is $\prod_i(I+t_iK_i)$, with
$K_i=X_i\prod_{j\sim i} Z_j$. Its colour transpose has eigenvalues
$\sum_A (-1)^{e(A)}\sigma_A t_A$ for site signs $\sigma$, with
subscripts denoting products. Averaging signs deletes vertices.
On a tree, summing the two choices at a leaf of level $y$ and
sign $\sigma$ extracts $1+\sigma y$ and scales its parent's level
by $(1-\sigma y)/(1+\sigma y)$. The worst choice is minus, by
downward closure under local dephasing. On an edge the test is
$x+y+xy\le1$, so no incident positive neighbour allows $y=1$.
This proves the tree recursion, including equality one at the last root.

Every finite ball in the tree of walks without immediate reversals
embeds as an **induced** subgraph of a finite cover. The labels of
the ball give a partial matching across each base edge. Give every
vertex twice the ball size in copies. Match each unmatched ball
endpoint to an outside copy, then complete the remaining bijections.
The component containing the ball still covers the connected base.
Consequently passing on all covers implies passing on all walk balls.
For an arbitrary base the same implication holds if only bipartite
covers are tested, by first passing to the bipartite double cover.

Starting at $x^0_{i\to j}=t_i$, iterate the directed expression in
(1). These are precisely the effective levels obtained by peeling
the branches of the balls. The messages increase weakly and are
bounded by $b(t_j)<1$ using a ball rooted at $j$ one level deeper.
Their limits satisfy (1). Conversely (1) bounds the iterates and
the roots. It pulls back to every cover and gives a product
preparation there, as proved next. Thus even for a nonbipartite
base, colour PPT on all finite **bipartite** covers is equivalent
to full separability on **all** finite covers.

For common coherence let $B_h$ be the minimum threshold of radius-$h$
walk balls. The [averaging proof](local-threshold.md#averaging-finite-iterates)
uses only these finite iterates to give $B_h-36/h^2\le L\le B_h$.
There is no girth hypothesis here. [Bisection](thermal_covers.py)
gives width at most $36/h^2+2^{-m}$ in $O(mh(|V|+|E(G)|))$
arithmetic operations for $m$ bisections. For a $d$-regular graph,
$d\ge2$, the common iteration gives
$L=\max_{0<x<1}x b(x)^{d-1}$. The maximizer
$x=\sqrt{(d-1)^2+1}-(d-1)$ satisfies $xr(x)\le1$, as needed at roots.
Multiplying all edge inequalities in product form, each edge
contributes at most $\max_y y b(y)=(\sqrt2-1)^2$ to the product of
all levels. Equal shares attain $E=(\sqrt2-1)^d$.

## Strictness of the connected-set bound

For $U\subseteq V$ set $Q(U)=\sum_{A\subseteq U}(-1)^{c(A)}t_A$
with $c(A)$ the number of induced components. This scalar is distinct
from the [squarefree operator](squarefree.md). Take the columns
$P_A=\prod_D(I+K_D)$ over components $D$ of $A$. They commute
locally since distinct components meet only through Z factors.
Expanding each $K_D=(I+K_D)-I$ gives the unique coordinates
$$
          w_A=t_A Q(V\setminus N[A]),                        \tag{2}
$$
where $N[A]$ includes $A$. Thus nonnegative $Q$ on all restrictions
suffices. These tests are downward closed by multiaffinity.

Here is the [connected-set proof](local-threshold.md#a-directed-sufficient-condition)
with the endpoint included. Induct on $U$ and bound
$$
 1-\frac{Q(U)}{Q(U-i)}
   =\sum_{i\in D\subseteq U,\ D\text{ connected}}
        t_D\frac{Q(U\setminus N[D])}{Q(U-i)}
$$
by $m_i$, or by $m_{i\to j}$ if neighbour $j$ is absent.
Explore $D$ from $i$ in fixed order, deleting each new neighbour
$v$ of an active vertex $u$ at first inspection. Continue precisely
at vertices in $D$. The deletion ratios telescope, and the parent
is already absent so each costs at most $1/(1-x_{v\to u})$ by
induction. The records determine $D$. Embed them in the walk tree
through depth $|U|$, making every skipped forward child inactive,
omitting $j$ at the root in the directed case. At a child the
sum before deletion is at most $1+x_{v\to u}$, by induction up
the walk tree, since stopping costs one and continuing costs its
coherence times the bounds below it. Including deletion gives $r$.

For the root estimate, activate its entire component in $U$.
A boundary edge or a cycle forces at least one skipped child, whose
inactive charge $1/(1-x)$ is strictly greater than one. Thus
$Q(U)>0$ for every nonempty proper restriction and also for the
whole graph if cyclic. This justifies the positive denominators.
Every level is strictly below one by the edge tests, so continuity
gives $L<C$ on a cyclic graph. Every connected finite cover of a
cyclic graph is cyclic (its edge and vertex counts scale alike).
Its walk balls are identical above each base vertex. Hence the
infimum $L$ is attained by no such cover.

## Spending a cycle

At $C$ all proper $Q$ are strictly positive. Indeed, if a minimal
zero $U$ has an outside neighbour $v$, the recursion at $v$ on
$U+v$ gives a negative value already from $D=\{v\}$, a contradiction.
The edge tests exclude the upper end of the parameter interval,
so $Q(V)=0$. All nonempty weights in (2) are strictly positive.

Take a shortest cycle $R=X\sqcup Y$ of length $2k$ and put
$\eta=(-1)^k$. The cycle is induced. The column
$D_R=(I-\eta K_X)(I-\eta K_Y)$ commutes locally since each
cycle vertex sees two opposite vertices and off the cycle only Z
occurs. Substituting $K_i=P_{\{i\}}-I$ within each independent side gives
$$
 D_R=P_R-2I+
 \sum_{\varnothing\ne A\subseteq X\ \text{or}\ Y}
                   (-1)^{|A|+1}P_A.                          \tag{3}
$$
When $w_\varnothing<0$, use $-w_\varnothing/2$ copies of (3)
if $w_R$ and all odd-side weights can pay and all other weights
are nonnegative. This works on an interval beyond $C$, proving
$C<S$. Several cycles may share the cost by subtracting
nonnegative multiples of their coordinate vectors. The
[exact checker](thermal_covers_check.py) expands the resulting
columns independently, checking all local commutators.

## Edge allocation

Use one share $x_{i\to j}$ at each end of each edge, with
$x_{i\to j}\le b(x_{j\to i})$ and outgoing product at least $t_i$.
Join copies of a vertex by the local map taking the two constant
bit strings to their respective bits and killing all other strings.
Stabilizer selections must agree there, and graph phases multiply,
so the coherences multiply. Excess can be dephased away.
These inequalities imply (1). On trees, peel a leaf $i$ by giving
it $t_i$ and its neighbour $b(t_i)$ and dividing the neighbour's
target by that share. This is exactly the tree test, proving all
equalities on trees. Peeling is also exact for edge feasibility
since no larger share can be left at the neighbour.

On a graph with one cycle, peel to the ring. Feasibility of (1)
descends at every step because the outgoing leaf message is at least
its target. In cyclic order use the clockwise messages as outgoing
shares. The incoming share needed at $i$ is $t_i/x_{i\to i+1}$,
at most $b(x_{i-1\to i})$ by (1). Hence $E=L$.

Now suppose there are at least two independent cycles. At $E$ peel
to the core of minimum degree two. The effective targets depend
continuously on scale near $E$ since every peeled level is strictly
below one. Saturate each core edge, increasing shares if needed.
Every vertex product equals its target. Otherwise propagate spare
capacity along a spanning tree, slightly decreasing a share at a
slack vertex and increasing the share opposite, leaving both slack.
Making every vertex slack would permit a larger scale. Thus all
bounds in (1) on the core hold with equality at this allocation.

The derivative of the directed update in log coordinates is
$J_{i\to j,k\to i}=a_{k\to i}=2x_{k\to i}/(1-x_{k\to i}^2)$
for $k\ne j$, zero elsewhere. Opposite weights multiply to one
by saturation. Average the predecessors in each row with probabilities
$1/(\deg i-1)$ to form a doubly stochastic matrix $B$.
It is irreducible. After deleting any edge, the component at either
end still contains a cycle. For a bridge this follows from minimum
degree two and for a nonbridge from cycle rank at least two.
An excursion to that cycle and back allows each directed edge to
reach its reverse without an immediate reversal. Connectivity suffices now.

Set $g_{i\to j}=\log(\deg i-1)+(B\log a)_{i\to j}$.
Its mean $\bar g$ is positive by reciprocity and branching.
Solve $(I-B)u=g-\bar g\mathbf1$, possible since only constants
are fixed by the maximum principle and the column sums are one.
For $h=\exp u$ the arithmetic-geometric mean inequality gives
$Jh\ge e^{\bar g}h>h$. Lower log shares by $\epsilon h$.
The directed updates decrease strictly faster than their bounds,
and root products decrease strictly too. This permits a larger
scale in (1) on the core. Every cover reattaches copies of the
peeled trees, which can be joined back by the edge rule. Thus
$E<L$.

## An obstruction for larger pieces

Partition the edges into nonempty connected pieces, each independently
dephased and colour PPT. Join them by the same local map, requiring
positive resulting levels. If the bipartite incidence graph of pieces
and sites contains a cycle, the resulting colour transpose is
**positive definite**.

In each connected piece at positive levels only the all-minus sign
can have eigenvalue zero. Indeed on a minimal singular induced set,
every single sign flip raises the value by twice its coherence
times a strictly positive signed sum on the deletion. An adjacent
outside vertex would then make the all-minus sum negative by
the deletion identity. Thus the singular set is the entire piece.

Normalize the eigenvalue lists to probability distributions. Their
Fourier moments on selections $A$ are $(-1)^{e(A)}t_A$. Consequently
the joined distribution is obtained by independent sampling in
each piece and multiplying signs at shared sites, since moments
multiply. Take a spanning connected subgraph of the incidence
graph with one cycle. Orient that cycle consistently and its trees
away from it. Force a plus sign at the incoming incidence of each
piece. Each site still has its own incoming incidence free to realize
any desired product. This gives positive probability to every outcome.

For a two-connected graph any partition into two or more such pieces
has an incidence cycle, since an incidence tree would exhibit a
separating site. Thus a singular colour-PPT state there cannot be
obtained by this construction, even by mixing such joins at positive
levels. This does not exclude mixtures of arbitrary product states.

## Every proper connected cover lowers the PPT threshold

For a positive input passing strictly, let $Z_A$ be the signed
colour sum with plus signs on $A$ and minus elsewhere. Write
$R_A=Z_A/Z_\varnothing$. For $A$ in one colour and
$\partial U$ the sites seeing an odd number of members of $U$,
$$
 R_A=\sum_{U\subseteq A} \prod_{i\in U}\frac{2t_i}{1-t_i^2}
           \prod_{i\in A-U}\frac{1+t_i^2}{1-t_i^2} R_{\partial U}.       \tag{4}
$$
Indeed fix the opposite selection. At a site of $A$ with sign
$e=(-1)^{\#\text{ selected neighbours}}$ the factor changes from
$1-et_i$ to $1+et_i$. Their ratio is $(1+t_i^2+2et_i)/(1-t_i^2)$.
Expand. In (4) the empty state is fixed at one. Starting the other
states at zero and iterating converges to the true ratios. Each
nonempty row has a strictly positive constant term, so the linear
part is a strict contraction in the maximum norm weighted by the
positive solution (divide each coordinate by its $R_A$).

Let a graph upstairs be a bipartite cover. In the strict region of
both graphs, choose one lift per member of $A$, or any superset of
these lifts in the same colour. Its ratio dominates $R_A$.
For the iterations select just the chosen copies of $U$.
Every vertex in $\partial U$ has at least one odd copy since the
sum of incident counts over the fibre is odd. Extra unselected factors
are at least one. This proves the comparison at every iteration.

Here is the strict conclusion. On a connected bipartite base with
an edge and positive profile, **every connected cover with more
than one sheet has strictly smaller colour-PPT threshold**.
Indeed, assume the lift passes. Prove descent of the test by
induction on base order, allowing disconnected covers and bases
componentwise. A connected covering component over a connected
base suffices. For one sheet descent is immediate. Otherwise
delete the whole fibre over $v$. The restriction upstairs passes
strictly by strict deletion, so the base deletion passes strictly
by induction (one can increase scale slightly). Reinserting just
one lift of $v$ still gives a proper restriction, hence
$t_v R_{N(\tilde v)}<1$ upstairs. Comparison gives
$t_v R_{N(v)}<1$ downstairs. The full all-minus sum is positive,
and the [prefix criterion](rank-ppt.md#why-prefixes-suffice)
gives strict positivity of every signed sum. The isolated base is
immediate. Applying this at the lift threshold proves strictness.

In particular **every nontrivial connected lift of a singular
passing input fails PPT**. Even two sheets suffice on a cyclic
graph, by exchanging the copies along one nonbridge edge. No
assumption about full separability on the base is used.

## Formalization

Written proof, without Lean formalization. Run
`python3 thermal_covers_check.py` from this directory with assertions enabled.
The checks use exact rational arithmetic and do not establish the theorem
by enumeration.
The [boundary check](cut_boundary_check.py) independently constructs
205 exact singular inputs and verifies strict descent on 639 connected
double covers obtained by a single edge exchange.
