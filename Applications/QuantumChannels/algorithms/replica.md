# Pairing two copies of the spectrum

Can one avoid choosing among three Pauli axes at every qubit?
Pair two independently sampled graph labels after the colour
transpose. Keep their difference. This fixes the transverse axis
at each site, leaving only that axis and $Z$. The same operation
on formal series splits the integer table into positive pieces.
On a two-connected graph the difference tells us exactly which
eigenvalues vanish.

Take a bipartite graph $G$ with stabilizers $K_i=X_i Z_{N(i)}$.
Identify subsets with binary words, write $+$ for symmetric
difference and let $\partial S$ consist of the vertices with
an odd number of neighbours in $S$. Use $h_S=(-1)^{|S|+e(S)}$,
$Z(z)=\sum_S h_S z_S$ and $Z_x(z)=Z((-1)^x z)$ with signs
applied coordinatewise. A graph label $x$ has plus signs precisely
on $x$. Thus $K_S$ contributes $h_S(-1)^{x\cdot S}$ after
the colour transpose. Call $S$ allowed for $a$ when
$$
                   S\cap\partial S=S\cap a .                 \tag{1}
$$
Wherever selected it uses $Y$ on $a$ and $X$ elsewhere.
Outside the selection it uses only identity and $Z$.

## Physical noise

Let $p(x)=Z_x(t)$ be the spectrum after colour transpose of
$V(t)=\prod_i(I+t_iK_i)$. Define the graph-diagonal $B_a$ by
prescribing its spectrum after this transpose to be $p(x)p(x+a)$.
Then
$$
 V(t)=2^{-|V|}\sum_a B_a,\qquad
 B_a=\prod_i(1+t_i^2)
 \sum_{S\ {\rm allowed}} w_S q_{\partial S+a} K_S,           \tag{2}
$$
where $w_i=2t_i/(1+t_i^2)$ and $q_i=(1-t_i^2)/(1+t_i^2)$.
At a pass each $B_a$ is positive under every partial transpose,
including the empty one.

Indeed the mean of $p$ is one. Pair the selection $T$ of the
second copy with $T+S$ in the first. The identity
$$
                 h_T h_{T+S}=h_S(-1)^{T\cdot\partial S}
$$
leaves two contributions at each selected site. They cancel
unless (1) holds, in which case they give $2t_i$. The remaining
sites give $1\pm t_i^2$ as in (2). Changing the transposed set
by $D$ now acts by conjugation with $Z_{D\cap a}$, since only
$Y$ changes sign.

For $a=0$ one product suffices before averaging over stabilizers.
Use the factors $I+w_i X_i+q_i Z_i$, positive since
$w_i^2+q_i^2=1$. The average keeps precisely the stabilizer
coordinates. An allowed selection induces only even degrees,
so its edge count is even by summing degrees in one colour.
Its Pauli sign is therefore positive, as required in (2).
The remaining factor is the displayed scalar.

## The integer pieces

Work modulo all $z_i^2$. Put
$$
 \begin{aligned}
 H_a&=Z(z/2)Z_a(z/2)=\sum_{S\ {\rm allowed}}h_S z_S,\\
 c_a(U)&=[z_U]1/H_a,\qquad
 R_a=\sum_{S\ {\rm allowed}}c_a(V-S)K_S .
 \end{aligned}                                               \tag{3}
$$
The same cancellation gives the expansion of $H_a$.
A restriction to $U$ uses just $a\cap U$.

**Theorem.** The squarefree operator satisfies $Q_G=\sum_a R_a$.
Each $R_a$ is integral in stabilizer coordinates and positive
under every partial transpose. It vanishes unless each connected
component meets $a$ evenly. On a two-connected graph and for
even $|a|$, the kernel of its colour transpose is spanned
precisely by the graph labels $0,a$, counted once if they coincide.

**Proof.** For $b(U)=[z_U]1/Z$ the two copies give
$$
 c_a(U)=2^{-|U|}\sum_{T\subseteq U}(-1)^{a\cdot T} b(T)b(U-T).
 \tag{4}
$$
For fixed $S$, (1) prescribes exactly the bits on $S$.
Summing (4) over the remaining bits leaves $b(V-S)$.
Integrality follows by triangular inversion of $H_a$.

Write $g(C)=2^{1-|C|}[z_C](-\log Z)$ for nonempty $C$.
The signed logarithm shows that $g(C)$ is nonnegative and
positive exactly on connected supports. Now
$$
 -\log H_a=\sum_{a\cdot C=0}g(C)z_C,\qquad
 \lambda_x(R_a^\Gamma)
 =[z_V]\frac{H_a((-1)^x z)}{H_a(z)}
 =\sum_{\pi}\prod_{C\in\pi}2g(C),                           \tag{5}
$$
where $\pi$ partitions $V$ into connected parts with
$a\cdot C=0$ and $x\cdot C=1$. For $c_a(U)$ partition $U$,
drop the condition on $x$ and omit the factors two. This proves
positivity, using (1) again for the other transposes. It also
gives the component condition and the zeros at $0,a$.

Suppose the graph is two-connected and $|a|$ even. For odd
$|x|$ the one-part partition suffices. For even $|x|$ with
$x\ne0,a$, we show that two parts suffice. On a spanning tree
label each edge by $(a\cdot C,x\cdot C)$ on either side of
its deletion. We seek a label $01$. If none occurs, both
$10$ and $11$ must occur, since summing the incident labels
at any vertex recovers its two bits.

Call two tree edges adjacent when a fundamental cycle contains
both. This adjacency is connected. Indeed at each vertex the
branches there are linked by edges of the graph after deleting
that vertex, so the incident tree edges are linked. Choose a
tree minimizing the distance from a $10$ edge to an $11$ edge,
assuming no tree has $01$. Along a shortest path the intermediate
labels are $00$. Exchange the first edge for a chord witnessing
the first step. Its label transfers to the chord and adds to
every other edge on the cycle, by conservation of the incident
sums. At distance one this produces $01$. Otherwise the second
edge becomes $10$, and all cycles witnessing the remaining steps
survive since none contained the first edge by shortestness.
This contradicts minimality. The two sides of the resulting
$01$ edge supply the required partition. $\square$

At every order one can [match all vertex covers](missed-edges.md)
simultaneously in each replica. More generally the same works
for any prescribed set of missed edges, allowing changes only
on selections missing additional edges.

## A product criterion

**Proposition.** Suppose $G$ is connected. Consider the nonempty
proper connected allowed sets $C$ such that every component of
$G-C$ meets $a$ evenly. If all of them have $h_C=-1$, then $R_a$
has a Pauli product preparation. In particular every piece on
an even cycle has one.

**Proof.** We may assume $|a|$ even. Call an allowed $S$ eligible
when $c_a(V-S)>0$. For proper eligible $S$ every component $C$
of $S$ satisfies the hypothesis. Indeed each meets $a$ evenly
by (1), and removing just one leaves unions of the other components
and components of $G-S$. Use the columns $P_S=\prod_C(I+K_C)$
over components of $S$. They are positive in product bases because
distinct components have no edges between them. Dropping any
components again gives an eligible set. In the inverse expansion
of $K_S$ this drops each component at a cost of a minus sign.

Fix a nonempty proper eligible $S$. Contributions to its column
from selections retaining it as a union of whole components give
$$
              [z_U]\frac{H_a|_{U-N(S)}}{H_a|_U},
              \qquad U=V-S,                                  \tag{6}
$$
where restriction sets the other variables to zero. Indeed the
extra selection avoids all neighbours of $S$, and its sign is
the product of the minus signs of its components. By (5) the
logarithm of the ratio keeps exactly the terms on $U$ meeting
$N(S)$. Each component of $U$ supplies such a term of positive
weight. Thus (6) is a positive integer.

Only an allowed full selection needs separate treatment. If
$h_V=-1$, use $I+K_V$. Otherwise take a nontrivial cut
$V=X\sqcup Y$ with every crossing degree even, which exists
by the alternating form on the binary cycle space. Both sides
are allowed and $h_X h_Y=1$. Use
$$
 K_V=(I-h_XK_X)(I-h_YK_Y)-I+h_XK_X+h_YK_Y .
$$
The product uses locally commuting strings. Each proper nonempty
column gets a correction of magnitude at most one since it can
occur on at most one side, and those sides are eligible. Thus
(6) absorbs every correction. The identity column has weight
zero by the zero at label zero, since every other column vanishes
there after colour transposition. On a cycle every proper
connected selection is a path, of negative sign. $\square$

**Joining.** At a shared vertex $v$, take the bits of $a$ away
from $v$ in each piece and choose its bit at $v$ to make the
piece even. For even $|a|$ these bits add to the original bit.
Then the two $R$ operators join exactly by the local map
$|0\rangle\langle00|+|1\rangle\langle11|$. For a selection
containing $v$, (1) forces these very bits on the two pieces
whenever the complement has nonzero weight, by evenness on
each selected part and on each remaining component. The
complementary coefficients multiply. When $v$ is omitted,
use (4) on the complement. Complementing $T$ preserves its
summand, so fix the bit of $T$ at $v$ to zero and double.
The factorization of $b$ at a shared vertex now separates the
two sums, each with that bit fixed to zero. This proves the
claim since the local map keeps exactly matching selections.
Disjoint components factor directly.

**Finite check.** Integer product certificates also work for
every piece on every two-connected bipartite graph through
nine vertices. The counts for orders four through nine are
$8,16,160,512,5376,37376$, retaining every even word on each
representative. The check inverts (3), independently evaluates
(4), sums the pieces, and verifies signed subgroups, local
commutation and the exact kernel for each piece. Thus cycles
and these small blocks can also be joined in any pattern.
This tests the stronger decomposition. The [partition reduction](partition-classes.md) extends the
product conclusion for every piece through ten vertices. The [reconnection rule](reconnecting-paths.md)
handles all patterns on complete bipartite graphs and every pattern
with at most one marked cubic vertex per block on graphs of maximum degree three.
The [two-set comparison](hub-bouquets.md) permits three
marked cubic sites on a graph of maximum degree three. It
also handles the zero pattern with one hub of arbitrary degree.
The [three-family comparison](three-families.md) extends
these bounds to five marked cubic sites and two arbitrary hubs,
respectively. The [four-index comparison](three-hubs.md)
allows three arbitrary hubs. For the zero pattern the
[mixed-colour criterion](mixed-colours.md) removes all
one-colour terms at arbitrary degrees. The [replica merge](replica-merge.md) gives product
preparations for every pattern with at most one vertex of
degree above two on one side, and a simultaneous cost bound
at every vertex on the other side. The unrefined $Q_G$
already has certificates through twelve vertices.

## Formalization

Written proof and integer checks, without Lean formalization.
Run the [checker](replica_check.py) with Python 3 in this directory.
The [squarefree reduction](squarefree.md) explains how a
preparation at all orders would imply the unrestricted thermal
result. The [signed logarithm](signed-log.md) supplies connected
positivity. General separability of the pieces remains open.
An entangled piece alone would not disprove the conjecture.
