# The optimal shortcut for a whole path

The [three-edge rule](attenuated-paths.md) turns a path of length
seven into an edge of weight $1/8$. Treating the entire path at
once gives $1/32$. The gain comes from changing a single internal
bit at a time. Each bit has a separate allowance, and we can make
all those allowances run out together.

**Theorem.** Let $H$ be the path $f,1,\ldots,m,g$ in a
bipartite graph, with $m\ge2$ even, internal vertices of degree
two and distinct nonadjacent ends. Number its edges from $0$
to $m$ and give them weights $p_i\in[0,1]$. Put
$$
 u=\prod_i p_i,\qquad \delta=\prod_i(1+p_i),\qquad
 t_j=\frac{\delta}{(1+p_{j-1})(1+p_j)},\qquad
 t=\min_{1\le j\le m} t_j .
$$
The least shortcut weight in the five-table Pauli rule is
$d=u/t$. For a unit-weight path it is $2^{1-m}$.
Thus preparations on all induced restrictions of the exterior,
with this shortcut and without it, suffice for the original table.

Here is the consequence for independent dephasing. For a simple
bipartite core of cycle rank $r\ge1$, use odd paths of length at
least $2k+1$ on every edge, with $4^k\ge6\sqrt r$. Alternatively
keep a spanning forest intact and require $4^k\ge5r$ on the
remaining edges alone. On every subgraph the colour partial
transpose decides full separability at all independent rates.
These claims follow by substituting $d=2/4^k$ into the
[uniform bound](attenuated-paths.md) and the
[forest bound](feedback-paths.md). For example, at rank $100$
the two sufficient lengths fall from $11,17$ to $7,11$.

At fixed internal coherences the [physical path rule](physical-paths.md)
also allows a direct edge and gives a strict gain from coordinating
parallel paths.

The [packing argument](cycle-packing.md) improves these two
sufficient bounds to $4^k\ge3\sqrt r$ and $4^k\ge 2r/\log 2$.

## The local calculation

Use stabilizer products $K_S$, signs $h_S=(-1)^{|S|+e(S)}$
and $W_S=h_SK_S$. A Pauli column has a character on a locally
commuting subgroup as its coefficients in the $K$ basis, and
zero elsewhere. Its constant coefficient is one. The evaluation
$K_S\mapsto h_S$ is nonnegative on each column by local
commutation or colour transposition.

Recall the [weighted rule](attenuated-paths.md) with endpoint
sectors $00,10,01,11$ in that order. A path column $(a,x,y,z)$
contributes $(a,a,x,y,z)$ to the five tables $(M,C,X,Y,Z)$.
A column on the cycle obtained by closing the path contributes
$(a,-da,x,y,dz)$, where $0\le d\le1$. Finally a pair of
preparations $(a,x,0,0)$ and $(a,0,y,0)$ on the path contributes
$(a,0,x,y,0)$. The diagonal tables in a pair must coincide.

The targets can be read off without a formal quotient calculation
on the exterior. Write $Q_H$ for the weighted squarefree table
and $Q_+$ for the same table after closing the path with an edge
of weight one. With $V=V(H)$,
$$
 Q_H=(2M-C,X,Y,Z),\qquad Q_+=(2M+C,X,Y,Z),\qquad M-C=\delta I .
$$
The first two formulas follow by extraction at the ends.
For the third, write $B=[1,m]$ and let $r_f,r_g$ be the ratios
of the weighted signed polynomial on $B$ obtained by multiplying
$z_1$ by $-p_0$ or $z_m$ by $-p_m$, respectively. The joint
ratio is $c=r_f r_g(z_1\leftarrow-p_0 z_1)$.
The difference $r_f r_g-c$ vanishes on deleting any internal
site, since the contacts then separate or one disappears.
Its full coefficient is $1+p_0$ times that of $r_g$.
By deletion at the last site,
$r_g=1+(1+p_m)z_m r'_g$ modulo squares, with the shorter
ratio using $-p_{m-1}$ at the new last site. Thus the difference
is $\delta z_B$. Multiplication by the internal quotient and
extraction gives the identity asserted.

## Spending the singleton columns

Expand $Q_H$ in
$P_T=\prod_J(I+K_J)$ over the connected components $J$ of
$H[T]$. For nonempty $T$ its weight is
$$
           p(T)[z_{V-T}]\frac{Z_{V-N[T]}}{Z_{V-T}},
$$
where $p(T)$ multiplies the weights of the edges induced by $T$,
$Z$ with a subscript denotes the weighted signed polynomial and
$N[T]$ includes $T$. Indeed inverting $K_J=(I+K_J)-I$
drops whole components and gives the indicated numerator,
since every nonempty connected path has sign minus.
The weights are nonnegative by the signed logarithm.
The empty column has weight zero.

A gap of unselected sites touching $T$ at one end contributes
the product of $1+p_i$ over its internal edges, by deletion
at that end and the single-end ratio. In particular internal
singleton $j$ has weight $t_j$. A proper prefix of $k$ vertices
from $f$ has weight
$$
          \prod_{i<k-1}p_i\prod_{i\ge k}(1+p_i).
$$
Summing telescopes to $\delta-u$, likewise from $g$.
The two end singleton weights each exceed or equal $t$.

Start with the plain path columns. They match the last
three tables and oversupply the first two by $(\delta,2\delta)I$.
Let $L,R$ be the alternating sides containing $f,g$ respectively.
Remove $P_V=I+K_V$ of weight $u$. Put in $t$ copies of the
closing-edge column
$$
                  (I-W_L)(I-W_R).
$$
It commutes locally since every cycle degree is two.
With $d=u/t$ it restores the full selection, introducing
$-tW_L,-tW_R$ in the single-end sectors.

On $L$ start at $S=L$ and remove one internal site $j$ at a
time until $S=\{f\}$. In the plain path use $t$ copies at each step of
$$
 (I+W_S)(I-W_{S-\{j\}})
      =(I+K_j)+W_S-W_{S-\{j\}} .
$$
All sets are independent within the side. Remove weight $t$ from the
existing $P_{\{j\}}$ term. The changes telescope to
$t(W_L-W_{\{f\}})$. Repeat on $R$. Removing $t$ copies each of
$P_{\{f\}}$ and $P_{\{g\}}$ now restores both single-end
sectors exactly.

The excess in the first two tables is now
$(\delta-u-t,2(\delta-u-t))I$. Pair the remaining proper
prefixes from the two ends by splitting weights, using the third option
instead of two plain columns. Each unit saves $(1,2)I$ and
the available amount is exactly $\delta-u-t$. This finishes
the preparation.

## A matching lower bound

First map every contribution to the open path by taking the
four sectors $(2M-C,X,Y,Z)$. The plain option is unchanged,
and a pair gives the sum of its two preparations. The shortcut
option gives $( (2+d)a,x,y,dz)$. This is the sum of the two
restrictions to patterns $\{00,10\}$ and $\{00,01\}$ and
$d$ times the restriction to $\{00,11\}$. Each restriction
is a path column. Indeed its endpoint bits span at most one
dimension, so removing the edge does not change any local
commutator.

For each internal $j$ evaluate the open path at $K_S\mapsto h_S$,
skipping selections in which $j$ occurs as an isolated vertex.
Call the result $D_j$. It is nonnegative on every path column.
For two compatible labels the determinant of their selection
bits at the ends of each path edge is zero modulo two. Local
commutation says these determinants sum to zero at each site,
so the assertion follows from the leaf inwards. Thus if any
member selects $j$ in isolation, every member selecting $j$
does so in isolation. The retained labels form a subgroup and
the evaluation sums a character on it.

On the target $D_j=t_j$. In a component column $P_T$ skipping
isolated $j$ removes just that singleton factor if present.
Every remaining component makes the evaluation zero. Only
$P_{\{j\}}$ contributes, as the empty weight vanishes.

No plain column in a solution can carry the full selection.
Indeed $Q_+$ has zero all-minus evaluation. Each contribution
has nonnegative evaluation here. For a plain column the
resulting $(3a,x,y,z)$ splits into the same three restrictions
as before, each now on the cycle. For a shortcut column use $d$
times the whole column and $1-d$ times each of the first two
restrictions. For a pair use both preparations.
A plain column containing the full selection must be $I\pm K_V$
by the path determinant argument. It contributes strictly
positively on the cycle, which is impossible.

Finally on the cycle the same determinants are constant around
the ring. Against the full selection this permits only the
empty set, the full set and the two alternating sides.
A shortcut column carrying $V$ therefore contributes at least
one to every $D_j$. In the restriction to the single end on
the same side as $j$, only the identity and possibly that
alternating side survive. The latter is skipped because $j$
is isolated. The other two restrictions contribute nonnegatively.
The total weight of columns carrying $V$ is thus at most $t$.
The full coefficient required is $u$, and each such column
contributes at most $d$, proving $dt\ge u$.
The same proof permits different shortcut weights and bounds
their maximum from below. It imposes no restriction on
preparations outside this local rule.

## Formalization

Written proof without Lean formalization. The [generator](sharp_path.py)
lists the three kinds of contributions. For a gap touching the
selection at both ends it uses the product of the $1+p_i$
inside the gap plus the sum of products omitting one factor.
Indeed delete the two ends successively. In the product of
the two ratios allocate a nonempty prefix to the first and
the remaining suffix to the second. Both parts are intervals
by the one-end recursion, and only their joining edge is omitted.
A singleton gap has weight one.
The [checker](sharp_path_check.py) tests local commutation, the
characters, the five tables by direct division and the lower-bound
functional. It checks 87,820 entries on the six unit paths of
orders four through fourteen and 395 weighted paths, including
zero weights and unequal internal allowances. Run `python3 -B sharp_path_check.py` here.
