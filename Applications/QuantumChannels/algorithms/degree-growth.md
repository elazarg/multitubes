# How restoring a vertex pays for a split

The [eight-qubit example](mixed-face.md) passes the mixed
conditioning inequalities but violates the rectangle test.
Why does the zero replica on the same graph pass? The
answer uses only how fast its coefficients grow when we
restore an omitted site. We give sharp bounds, including
one for the original squarefree coefficients, then use them
to construct rectangles without evaluating any reciprocals.

## Growth with degree

Write $b(G)=[z_V]1/Z_G$ for the [squarefree](squarefree.md)
coefficient and use the [replica](replica.md) notation
$$
 c_a(G)=[z_V]1/(Z_G(z/2)Z_{G,a}(z/2)),\qquad
 Z_{G,a}(z)=Z_G((-1)^a z).
$$
Add sets by symmetric difference. Put $H=G-v$ and let
$N$ consist of the $d$ neighbours of $v$.

**Theorem.** If $N$ is independent, then
$$
 \begin{aligned}
 b(G)&\ge(1+2d)b(H),\\
 c_a(G)&\ge(1+d)c_a(H) &&(v\notin a),\\
 c_a(G)&\ge\sum_{j\in N}c_{a+\{v,j\}}(H) &&(v\in a).
 \end{aligned}                                                 \tag{1}
$$
For each fixed degree the first two factors are sharp
on bipartite graphs, already with no marks.

**Proof.** Use the [edge recurrence](spectral-difference.md).
For an edge $e$ merge its two ends into one in $G/e$,
cancelling parallel edges in pairs. Transfer marks by
parity to obtain $a'$. Then
$$
 b(G)=b(G-e)+2b(G/e),\qquad
 c_a(G)=c_a(G-e)+c_{a'}(G/e).
$$
Indeed in each signed polynomial the correction to deletion
is the part containing the merged variable with that variable
replaced by twice the product of the endpoint variables.
The factor two becomes one at scale $z/2$. The correction
squares to zero and kills both endpoint variables, so
the same substitution works in the reciprocal and in the
product of reciprocals. In particular both tables increase
weakly on adding edges, since the contracted coefficients
are nonnegative on all graphs by the connected partition
formula. Intermediate graphs need not be bipartite.

Start with $v$ isolated. This contributes $b(H)$ and, for
the marked table, $c_a(H)$ if unmarked and zero otherwise.
Add the incident edges in any order. On contracting the
new edge $vj$, the merged graph is $H$ with extra edges
from $j$ to the previously used neighbours. Independence
ensures no edges cancel. The mark at $j$ toggles precisely
when $v$ was marked. Monotonicity now gives (1).

For sharpness fix $d$ and take $K_{d,n}$ with $v$ on the
side of size $n$. For $p=1,2$ put
$C_p=[z_V]Z(z/p)^{-p}$. For the side of size $d$ write
$\pi$ for a partition into $k$ parts, of which $o$ have odd
size. Then
$$
 C_p(K_{d,n})=p^{-d}\sum_\pi
 (-1)^{d+k}p(p+1)\cdots(p+k-1)(1+2o/p)^n .
$$
Indeed first factor out $\prod_j(1-z_j/p)$ for the side
of size $n$ in $Z(z/p)$. Each odd part of the other side
contributes a further $1+2z_j/p$ at every $j$, whereas
each even part contributes one. The ordered parts
in the negative binomial expansion supply the rising
factorial. Only the singleton partition attains the largest
base $1+2d/p$, with positive coefficient. The ratio to
the value at $n-1$ tends to that base. This proves
sharpness since $C_1=b$ and $C_2=c_0$.

## A test using only degrees

On mixed even selections of a bipartite graph put
$r_S=(-1)^{|S|}a_S$ with $a_S\ge0$. For $T\subseteq S$
let $D(T,S)$ be the largest product over orders of the
sites of $S-T$. Start with $V-T$. Each time a site is
removed multiply by one plus its current degree in the
remaining induced graph, measured just before removal.
For the zero replica, $a_S=c_0(G[V-S])$, so (1) gives
$$
                         a_T\ge D(T,S)a_S.                     \tag{2}
$$

At an odd-order mixed even selection $S$, split one colour
into two nonempty parts each seeing every vertex in the
opposite part evenly. Such a split exists on the larger
side. The induced binary adjacency matrix from that side
has rank strictly less than the size of the smaller side,
since the column sums vanish. Its kernel therefore has
dimension at least two and contains the all-ones word.
A nonconstant word gives the split. Keep the other colour
intact in both children $T,U$. This gives the mixed column
$$
                           -e_S+e_T+e_U,                       \tag{3}
$$
where $e$ denotes a coordinate vector. Indeed use the
span of the two parts with character negative on both,
and the negative character on the other colour's single
generator. Every even-order selection has the column $e_S$
from the two single generators.

**Proposition.** Give each split $j$ a nonnegative number
$p_j$ and denote its parent by $S_j$. The following
inequalities suffice for the mixed criterion simultaneously
for every array obeying (2).
$$
 \sum_{j:\ T\text{ child of }j} \frac{p_j}{D(T,S_j)}
   -\sum_{j:\ S_j=T}p_j\ \le\ (-1)^{|T|}
                      \qquad(T\text{ mixed and even}).          \tag{4}
$$

Indeed process parents by decreasing size. An odd-order
parent must cover its own negative magnitude and any
positive contributions it has received. Distribute that
total over its splits proportionally to the proposed
numbers. Each split carries at most $p_j a_{S_j}$ by
induction using (2) and (4). At an even-order selection
the incoming contributions cost at most $a_T$, so use
$e_T$ for the balance. This constructs the required
nonnegative combination.

## Returning to the eight qubits

Use the masks of the [mixed face](mixed-face.md).
The only negative entries are at $220,59,56,28$.
Use the following four splits, each parent pointing to
both children.
$$
 220\to(204,28),\qquad 59\to(51,56),\qquad
 56\to(40,24),\qquad 28\to(20,24).
$$
Take $p=1,1,2,2$ respectively. The first two splits
cost at most one unit at each child by monotonicity.
For $40\subset56$ and $20\subset28$ the removed vertex
has degree two, so the cost at each of $40,20$ is at
most $2/3$. At $24$ the two removed vertices each have
degree three in $G[V-24]$. Each split thus costs at most
$2/4$, just fitting the available unit. This proves (4).
The artificial array has $a_{24}=3$ and $a_{28}=1$,
violating the required $a_{24}\ge4a_{28}$.

The [joint comparison](singleton-coins.md) shows why these
degree comparisons alone cannot settle the mixed problem,
even using higher-dimensional spaces.

## Formalization

Written proof and integer or rational checks, without Lean
formalization. Run `python3 -B degree_growth_check.py` with
assertions enabled. The [checker](degree_growth_check.py)
verifies (1) on induced subgraphs of the 57 two-connected
bipartite representatives of orders four through eight,
including 783,459 marked comparisons. On every one of
the 57 graphs it also verifies (4). SciPy proposes split
weights and rational arithmetic verifies the inequalities.
This tests a uniform statement over arrays. The
[direct mixed check](mixed-colours.md) for the specific
zero replica goes through order ten.
