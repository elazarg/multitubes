# A single eigenvalue tests each restriction after splitting

The entangled term on the [eight-cycle](grouped-neighbours.md)
is short of two stabilizer words. Both occur in the same
marked replica. We give the exact repair below. First we ask
how far repairs by splitting can go on an arbitrary graph.

Fix the splitting trees in the [packing construction](cycle-packing.md).
For one final partition, test the resulting operator on every
restriction to a union of pieces. On each restriction it suffices
to look at one eigenvalue of the colour transpose. If these
numbers are nonnegative the proof gives a Pauli product preparation.
The criterion accounts for all overlaps among the requests.

## What is fixed

Let $G$ be bipartite, $K_S$ the product of the graph stabilizers
on $S$ and $h_S=(-1)^{|S|+e(S)}$. A mark pattern $m$ allows
a set if its vertices of odd induced degree are exactly its
marked vertices. At an even cut every vertex sees the opposite
side evenly. Splitting there preserves the pattern and multiplies
the signs, since the crossing graph is Eulerian and bipartite.

For each connected positive set ($h=+1$) fix a tree of even
splits ending in connected negative pieces. Separate disconnected
sets into components and stop at connected negative sets.
Such trees exist by the alternating form on the cycle space.
Write $D(S)=I-h_SK_S$. The identity
$$
 D(X)+D(Y)-D(X\cup Y)=D(X)D(Y)
$$
at an even split gives a Pauli product preparation of the
difference on the left. The two words commute at each site.

Fix a partition $\pi$ into connected negative pieces $B_i$.
Join indices in $L$ when an edge of $G$ joins their pieces.
A request $b$ is the index set of the chosen leaves of a
connected positive union $C_b=\bigcup_{i\in b}B_i$.
It has even size. In squarefree variables $y_i$ form $N,H$
by summing over selections on $L$, multiplying the following
factors over their connected components. No other components
are allowed. The empty selection contributes the identity
or the scalar one.
$$
\begin{array}{c|cc}
 & N & H \\ \hline
 i & y_i K_{B_i} & -y_i\\
 b & a_b y_b K_{C_b} & a_b y_b
\end{array}
$$
Here $y_b=\prod_{i\in b}y_i$ and $a_b\ge0$. For the ordinary
table take all $a_b=1$.

The full coefficients of $N/H$ sum over $\pi$ to the squarefree
operator $Q_G$. Indeed split the components in the numerator
selection and in each term of the ordered geometric expansion
of the reciprocal. This gives exactly one partition, since the
trees are fixed. Reading the selections back on the original
vertices reverses the procedure. Even splits stay in the same
[partition class](partition-classes.md), so the grouping works
separately in each class and hence in each marked replica.
For the weighted table use the product of edge weights between
the leaves for $a_b$ and multiply the contribution of $\pi$ by
the product on edges inside its pieces.

## Exact criterion

**Theorem.** The following are equivalent for a fixed partition
and fixed activities.

1. Every coefficient of $N/H$ has a Pauli product preparation.
2. Every coefficient is positive after the colour transpose,
   allowing zero eigenvalues.
3. In every nonempty coefficient, the eigenvalue after that
   transpose at a label reversing one site from all minus in
   one participating piece is nonnegative.
4. Every coefficient of $-\log H$ is nonnegative.

The choice in the third condition is arbitrary and can vary
with the coefficient. All operators use the ambient generators.

Indeed the first two implications are immediate. At all minus
each word $K_S$ evaluates to $h_S$ after the transpose.
Reversing a site in $B_i$ therefore gives the scalar series
$$
 \frac{H(y_1,\ldots,-y_i,\ldots)}{H(y)}
     =1+2y_i[y_i](-\log H).
$$
This proves the third implication.

For the converse assume the logarithm condition. Write $H_U$
for restriction to $U$. Every ratio $H_J/H_U$ for $J\subseteq U$
has nonnegative coefficients, by exponentiating the terms of
$-\log H_U$ meeting $U-J$.

Use the following triangular columns for connected components.
$$
 D_i=I+K_{B_i},\qquad A_b=\sum_{i\in b}D_i-D(C_b).
$$
The second is the sum of the product columns at the internal
nodes of the chosen tree, by telescoping. Columns on distinct
components multiply with compatible local axes, since there
are no edges between them and only $Z$ can occur off their union.
The inverse rules are
$$
 K_{B_i}=D_i-I,\qquad K_{C_b}=A_b+I-\sum_{i\in b}D_i .
$$
Thus a request can contribute its whole column, the identity,
or a single tagged piece with a minus sign.

Fix an output. Each intact request must occur in the input.
Remove its vertices and exclude their neighbours from the
remaining numerator. This costs the nonnegative activity and
a restriction ratio on the exterior variables. Indeed the
variables of the intact request have already been used, and
the denominator on the exterior can be changed to the one
on the permitted subset by multiplying by that ratio.

It remains to retain an independent set of tags $S$ on an
exterior $U$ disjoint from $S$. Let $R(S;U)$ be the sum over
completions on $S\cup U$ divided by $H_U$, stripping $y_S$.
Every tag must occur. An isolated tag contributes one, a
request $b$ meeting just one tag $i$ contributes
$-a_b y_{b-\{i\}}$, and a request meeting two or more tags
is forbidden. Components without tags use their factors in
$H$. Thus $R(\varnothing;U)=1$.

Induct on the number of tags on all restrictions. Remove
$i\in S$, put $S'=S-\{i\}$, $V=U-N_L(i)$ and $J_b=U-N_L[b]$.
The isolated contribution is
$$
       \frac{H_V}{H_U}R(S';V).
$$
Each possible attachment through $i$ contributes
$$
      -a_b y_{b-\{i\}}\frac{H_{J_b}}{H_U}R(S';J_b).
$$
Here $b$ misses all other tags and their neighbours. Since
$J_b\subseteq V$, the last series is a restriction of the
nonnegative $R(S';V)$. Replacing it by that whole series
can only decrease the expression. Subtract also the missing
attachments through $i$ in $U\cup\{i\}$. Separating the
component of $i$ in the denominator now gives
$$
 R(S;U)\ \ge -\frac{[y_i]H_{U\cup\{i\}}}{H_U}R(S';V)
 =\big([y_i](-\log H_{U\cup\{i\}})\big)R(S';V)\ \ge\ 0 .
$$
This proves the theorem. All comparisons are coefficientwise.

## A test using only neighbours

At each index $i$ choose a binary vector space $W_i$ of subsets
of $N_L(i)$ containing $b\cap N_L(i)$ for every request $b$
through $i$. Call a selection $T$ locally allowed if
$T\cap N_L(i)\in W_i$ at each selected $i$.

**Corollary.** Suppose every connected locally allowed selection
of size greater than one has even size. Then the theorem gives
preparations for all $0\le a_b\le1$ simultaneously in the sense
that the same triangular columns work throughout the box.

To prove it put
$$
 H^*=\sum_{T\ {\rm locally\ allowed}}(-1)^{|T|}y_T.
$$
Replace $i$ by copies indexed by $\sigma_i\in W_i^\perp$, giving
each variable $y_i/|W_i^\perp|$. Use pair interaction
$(-1)^{\sigma_i(j)+\sigma_j(i)}$ across an edge $ij$ and one
elsewhere. In the [signed interaction polynomial](signed-log.md)
repeated copies vanish by squarefreeness. Averaging the characters
at selected sites leaves exactly $H^*$. The signed logarithm
therefore gives $-\log H^*\ge0$. In particular the argument
takes the logarithm after introducing the copies. It requires
no interchange of logarithm and expectation.

All requests occur in this polynomial. Every other nontrivial
connected component has positive sign by hypothesis. Lowering
the current activity of such a component $b$ by $d\ge0$
changes the current polynomial $P$ to
$P-dy_b P_{L-N_L[b]}$. The negative logarithm increases by
$$
              d y_b P_{L-N_L[b]}/P,
$$
a nonnegative series by restriction. Remove unwanted components
and lower the requested activities to their targets. This proves
the corollary.

The smallest possible $W_i$ is the span of the prescribed
neighbour sets. A simpler choice imposes even degree separately
at each original vertex in $B_i$ toward the selected neighbours.
These are linear equations. They hold on requests because
each edge between leaves crosses exactly one even split.
Equivalently one can use an independent random sign at every
original vertex and multiply the two endpoint signs on each
edge between pieces.

Consequently every partition class of a pattern has a preparation
if no connected allowed negative set admits a partition into
two or more connected allowed negative sets. Indeed a connected
locally allowed union has the specified marks. Its edges between
pieces form an Eulerian bipartite graph, so an odd number of
pieces gives negative sign. This would be a forbidden partition.
For example the condition holds when every connected allowed
set has cycle rank at most one. A negative one is then a tree,
which contains no nonempty Eulerian edge set.

The span test can go further. In the complete bipartite graph
with parts of sizes two and three, mark the two vertices of
degree three. Take as pieces a path joining them and two
singletons. The whole union passes the original vertex equations
and has three pieces. No request exists, since adding just one
singleton to the path changes both marks. The span test accepts
only independent sets here.

## Sharing terms across partitions

Consider a star on the pieces with centre $c$ and leaves $J$.
The coefficient of $y_c$ in $-\log H$ is
$$
 \left(1-\sum_{b\ni c} a_b y_{b-\{c\}}\right)
                         \prod_{j\in J}(1+y_j).
$$
Thus two distinct unit requests already give a negative
coefficient. There is a way to pay for both. If their leaf
sets are $D,E$, take also the term for their symmetric
difference. It has the opposite sign, and comes from a
different final partition.

The same idea works for many centres sharing leaves.
Partition the negative pieces into centres $C$ and leaves
$J$, with no edges within either family. For each $i\in C$
take a binary space $U_i$ of leaf subsets $T$ such that
$K_{B_i}$ commutes locally with $K_{B(T)}$, where
$B(T)=\bigcup_{j\in T}B_j$. Write $U_A=\bigcap_{i\in A}U_i$,
with $U_\varnothing$ the full space. Keep exactly the selections
$A\cup T$ with $A\subseteq C$, $T\in U_A$.
Use the quotient
$$
 F=\frac{\sum_{A,T} x_A y_T K_{B(A)}K_{B(T)}}{P},
 \qquad P=\sum_{A,T}(-1)^{|A|+|T|}x_A y_T
$$
in squarefree centre and leaf variables, with both sums
over these selections. Each selection has the indicated
sign, since the centres can be split off individually by
even cuts. This quotient describes an actual group of terms
in the original expansion. Each part is a union of whole
pieces and must satisfy the selection rule. When combining
groups one needs to check that their lists are disjoint.

**Theorem.** Every coefficient of $F$ has a Pauli product
preparation, with no bound on the dimensions or overlaps
of the spaces $U_i$.

First $-\log P\ge0$, by the copy construction with spaces
$U_i$ at the centres and no tests at the leaves. Use all
centre-leaf pairs for the construction, including those
without a physical edge. Expand each centre word as
$K_{B_i}=(1+K_{B_i})-1$. Retain exactly the factors
$1+K_{B_i}$ at the centres $i\in S$, stripping $x_S$.
The remaining operator uses only leaf words indexed by
$U_S$, hence shares local axes with all the retained
factors. Its eigenvalue at leaf signs $k_j=\pm1$ is
$$
 \frac{1}{|U_S^\perp|}
 \sum_{a\in U_S^\perp}
 \frac{P_{-S}(x,((-1)^{a_j}(-k_j)y_j)_{j\in J})}
      {P_{-S}(x,y)} .
$$
Here $P_{-S}$ sets the variables of $S$ to zero. Indeed
the other selected centres give minus signs, and the
character average restricts the leaves to $U_S$. Each
ratio has nonnegative coefficients by exponentiating
twice the terms of $-\log P_{-S}$ odd under the indicated
sign change. This proves the theorem.

In particular the rule permits simultaneous parity checks
at the centres. It does require that deleting any selected
centre preserves admissibility of the remaining selection.
In a general marked replica two centres can be needed
together to make the degree even at a leaf.

For the star with two requests take $U_c$ spanned by $D,E$.
The two leaf sets have odd size. Both are compatible with
the centre because the crossing edges of a request are
even and leaves are pairwise nonadjacent. The extra choice
$D\triangle E$ has even size, so merging these leaves with
the centre makes one connected negative piece. When the
coarser partition has no requests, its group is exactly
the missing contribution. Indeed a geometric list uses
the centre once. It can now appear alone, with $D$, with
$E$, or with $D\triangle E$. Only the last case belongs
to the coarser group, and in every case all other parts
are arbitrary subsets of the remaining leaves.

The [paired extension](paired-centres.md) permits the two
centres to cancel at old sites. It works over an arbitrary
old quotient with preparations and nonnegative coefficients
in its negative logarithm.

## The exact price on the eight-cycle

Use the eight-cycle with the edges $05,25$ restored, marks
$0,2$, and $I=\{0,2,5\}$. Write $J$ for the joint term
in the restored generators, with scalar identity denoted by
one. Restoring the edges on this term amounts to local changes
of axes. Write $X=\{3,5,7\}$, $Y=V-X$ and $P_S=1+K_S$.

**Proposition.** Adding $P_X+P_Y$ to $J$ gives a Pauli
preparation. The rest of the marked replica has a Pauli
preparation after paying for both terms. Among additions
$\sum_S w_S D(S)$ with $w_S\ge0$ on nonempty proper sets,
the least total weight for a Pauli preparation of the repaired
operator is two.

For the upper bound put $L=V-I$. Write $H_L$ for the denominator
on zero marks and $F_L$ for the numerator divided by $H_L$.
The three components of $L$ are the site $1$ and the edges
$34,67$. The joint denominator is $H_L+z_I(-1+z_L)$, so
$$
 J=K_V-1+[z_L]\frac{(F_L-1)+P_I}{H_L}.
$$
The coefficient on the right has a preparation. On a singleton
the nonconstant coefficient of $F$ is $P_i$. On an edge $ij$
the single coefficients are $P_i,P_j$ and the double one
is $P_i+P_j$. The reciprocal has nonnegative coefficients.
Moreover $X,Y$ give an even cut, with both signs negative.
Thus $K_V-1+P_X+P_Y=P_XP_Y$ is one product column.

For clarity, write $B=\{0,1,2\}$ and use bare digits for
singletons. Direct division gives the following remainder
of the marked replica after subtracting $J+P_X+P_Y$.
$$
\begin{aligned}
 &8(P_B+P_3+P_4+P_5+P_6+P_7)
      +8(P_3+P_4)(P_6+P_7)\\
 &\qquad +4P_B(P_4+P_6)+4P_5(P_3+P_7).
\end{aligned}
$$
All products shown use compatible axes.

For optimality use the colour transpose. Write $e_T$ for
its eigenvalue reversing the sites $T$ from all minus and
$c_V$ for the original coefficient of $K_V$. On any Pauli
preparation with $e_\varnothing=0$ we claim
$$
                      e_{\{0,5\}}\ge4c_V.
$$
One may twirl each Pauli product by the stabilizers and
normalize its identity coefficient to one. Every product
must have zero all-minus value. Only products using the
axes of $K_V$ can contribute to $c_V$. For those axes
the surviving words are exactly $\varnothing,X,Y,V$.
Indeed a binary selection $s$ must satisfy
$\sum_{j\sim i}(s_i+s_j)=0$ modulo two for every $i$.
The degree-two vertices force $s_0=s_2=s_4=s_6$ and
$s_3=s_5=s_7$, and the equation at zero forces $s_1=s_0$.
If the full coefficient is positive it is one, and the
zero all-minus value forces the coefficients of $K_X,K_Y$
both to be one. Reversing $0,5$ then gives four. All other
products contribute nonnegatively to the eigenvalue.

For $J$ the two eigenvalues in question vanish and $c_V=1$.
Each permitted addition keeps the all-minus value zero and
contributes at most two per unit weight to $e_{\{0,5\}}$.
This proves the price. The lower bound concerns Pauli
preparations with the stated form of additions. It does
not compute the price for arbitrary product axes.

## Formalization

Written proofs without Lean formalization.
Run `python3 -B piece_log_check.py` with assertions enabled.
The [checker](piece_log_check.py) sums back to each marked
replica, compares triangular elimination on every restriction
with the logarithm and one-site spectrum, checks both neighbour
tests, and expands the repair and remainder in integers.
It also tests the character average for the 816 unordered
triples with repetition of binary subspaces on three leaves.

For reproducibility, choose the first even split in descending
subset mask order with the vertex numbering of the block
enumerator. Counts below are of final partitions on all
two-connected bipartite graphs at each order. The last three
columns count successes of the original vertex equations,
the smaller spans and the exact criterion respectively.

| Order | Partitions | Vertex equations | Spans | Logarithm |
|---|---:|---:|---:|---:|
| 4 | 11 | 11 | 11 | 11 |
| 5 | 31 | 28 | 31 | 31 |
| 6 | 406 | 371 | 406 | 406 |
| 7 | 1976 | 1744 | 1976 | 1976 |
| 8 | 29097 | 25293 | 29076 | 29095 |

Both failures at order eight are stars with two unit requests.
In each case the coarser partition above has no requests.
The checker verifies that the coarser groups are available
without reuse and compares direct division with the character
average. Thus pooling repairs both failures for these trees.
The [eleven-site obstruction](split-obstruction.md) rules out
solving the unrestricted problem by choosing better trees
alone, even with randomization. The general problem is to coordinate payments
when several groups need the same coarser partition.
