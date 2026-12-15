# When the missed edges share endpoints

Take a connected dominating set $S$. Every omitted vertex has a
neighbour in $S$. Suppose the omitted vertices induce stars, with
no limit on the number or sizes of the stars. These selections can
be added to the [matching construction](matching-projection.md)
without losing any of its conclusions.

**Theorem.** On any bipartite graph, for any state in the
squarefree simplex, a single fully separable graph-diagonal
state matches the all-minus evaluation after colour transpose
and every stabilizer expectation $K_S$ satisfying the following
rule in each block. Either the missed edges form a matching,
or the selection in the block is connected and dominating
and the missed edges form a star forest. The choice can differ
between blocks. In particular this holds for independent noise
passing the colour test.

Here star forests allow isolated vertices. For example, take
a complete bipartite graph with both parts large. Select all but
one vertex on the left and any nonempty set on the right. The
missed edges can all meet at the omitted left vertex. On this
graph even the full preparation is known, but the same pattern
can now be used with an arbitrary connected graph on the selected
vertices, provided every omitted site has a selected neighbour.

## Isolating one coefficient

Assume minimum degree two. For now request **all dominating**
$S$ whose complement induces a star forest. This includes every
selection missing a matching. As before put $W_S=h_SK_S$ with
$h_S=(-1)^{|S|+e(S)}$ and add sets by symmetric difference.

**Lemma.** One can supply coefficient one on any requested $K_S$
and zero on every other request, with at most
$f(s)=\max(1,3(\lfloor s/2\rfloor-1))$ unit Pauli columns
for $s=|S|$. Each column uses at most two generators, selects
only subsets of $S$ and vanishes at the all-minus evaluation.
A disconnected selection costs one column. A connected one
with at most one independent cycle costs at most three.

**Proof.** Use $I-W_S$ for negative sign. For positive sign
we must supply $+W_S$. As before, for distinct nonempty locally
commuting $A,B$ use
$$
 (I+W_{A+B})(I-W_A)=I+W_{A+B}-W_A-W_B .
$$
We need supply $+W_A$ or $+W_B$ only on requested sides.
A disconnected set can always be supplied with a plus in the
$W$ basis by splitting off a component. Neither side dominates.

Take a nontrivial even cut $S=T\sqcup D$ of a connected positive
selection, which exists by the cycle-space argument. If a side
is requested, each vertex on the opposite side sees it at least
twice, by domination and parity. In particular both sides then
have at least two sites. If both are requested, both are
disconnected. Indeed each side induces a star forest. A connected
star has a sole vertex in one colour, which would need a neighbour
across the cut, and that neighbour would see the star only once.
Thus the only case requiring work is a connected requested
side $T$ with $D$ outside the request. Also this case requires
at least two independent cycles since there are at least
$|T|-1+2|D|$ edges. For positive $T$ recurse on $T$.

Suppose then that $h_T=h_D=-1$. The star forest on $D$ has
an odd number of components. It cannot be connected, since a
sole site of one colour would violate evenness at its neighbours
in $T$. Thus there are at least three components. Write $L_T$
for the binary Laplacian on $T$ and $M$ for adjacency from
$D$ into $T$. We seek a nonempty proper union $Z$ of components
of $D$ such that
$$
                    L_T x=M{\bf1}_Z .
$$
The point is to find this split even if $L_T$ has a large kernel.

## Which parts of a star can obstruct the equation?

The kernel consists of the even cuts of $T$, including the
trivial ones. On it $h$ is a character by local commutation.
The positive half spans the kernel together with $T$. Choose
a basis of this half and examine its elements and their pairwise
sums. For each nonempty such $E$ put $F=T-E$. If $F$ is outside
the request or disconnected, split $T$ along this cut, correct
$F$ in at most one column, and recurse on $E$ if requested.
Hence we may assume that $E\cup D$ induces a star forest for
each tested $E$, since it is disjoint from the requested $F$.

A vertex of $E$ touching $D$ has at least two neighbours there
by parity. It must be a star centre, so it cannot touch any
nontrivial component of $D$. Consequently for any such component
$Z$, $M{\bf1}_Z$ is orthogonal to the positive kernel basis.
It is orthogonal to $T$ by evenness. Symmetry of $L_T$ now
gives the required solution.

If both colours occur in $D$ and one has odd size, use that
colour separately instead. Call it $J$. We have $M{\bf1}_J=0$
by bipartiteness and evenness. Its size is at least three.
Split $T$ into the locally commuting summands $J,T\cup J$.
The first is disconnected and the second has positive sign.
Recurse on the second if requested. At least two sites are
lost since the other colour in $D$ cannot be a singleton.
This also handles independent $D$ meeting both colours.

If $D$ is independent in one colour, $|D|$ is odd. Look at
the rows of $M$ indexed by the union of the positive kernel
basis supports. Their nonempty supports have even size and
are pairwise disjoint. Indeed any two indices occur together
in a tested set, using a sum if necessary. Two star centres
cannot share a leaf. Thus the image of $\ker L_T$ under
$M^{\mathsf T}$ has dimension at most $\lfloor|D|/2\rfloor$,
as $T$ maps to zero. Its orthogonal complement has dimension
at least two and contains the all-ones vector. Any nonconstant
word there gives a suitable $Z$.

## Why one of the two splits works

Write $Z'=D-Z$ and let $X$ support the solution $x$.
As in the matching construction, each of $J=Z,Z'$ gives
locally commuting summands $X\cup J,(T-X)\cup J$ of $T$.
The equation is the same since $M{\bf1}_D=0$. One summand
is negative and one positive. Switching $J$ reverses both
signs since $Z,Z'$ have no edges between them, $X$ sees $D$
evenly and $h_D=-1$. The two negative summands therefore
partition $S$.

Suppose both negative summands are connected and requested.
Each must then be a star, being in the complement of the other.
If $D$ has edges, we chose a nontrivial component $Z$, and
both colour sizes in $D$ are even. If $Z'$ contains an edge,
it also contains another component, impossible in an induced
subset of a star containing an edge. Otherwise $Z'$ consists
of isolates. The number of edges of $Z$ is odd by $h_D=-1$,
so $Z$ has odd size in both colours. Then $Z'$ meets both
colours without an edge, again impossible in a star.

It remains that $D$ lies entirely on the left. One negative
summand contains at least two of its sites and hence just one
right site $r$, necessarily in $T$. If the other has at most
one right site, each vertex of $D$ must see both right sites
by evenness and domination, contradicting the odd size of $D$
at $r$. Otherwise the other summand has just one left site
$u\in D$. All left sites of $T$ are then on the side of $r$.
The Laplacian equation at $r$ has left side zero since all
its neighbours in $T$ are on its side. Taking $J=\{u\}$ on the
right shows that $r$ misses $u$, contradicting domination
by the other summand.

Thus we can split $T$ with the negative side either unrequested
or disconnected. Correct it if needed and recurse only on the
positive side if requested. This side omits at least two sites
of $S$. Otherwise the discarded part of $D$ is a singleton
and $x$ is constant, forcing a zero column of $M$.

Each step costs at most three columns before the single
recursive call. Below four sites one column suffices, and
the two-negative-sign case with connected $T$ needs at least
six sites. Indeed $|D|\ge3$ and two adjacent sites cannot
supply two neighbours of the same colour. This proves the
cost bound.
$\square$

## Why require domination?

On the six-cycle in cyclic order take $T=\{1,2,3\}$ and
$S=T\cup\{5\}$. Then $S$ misses no edge, while $T$ misses a
two-edge star and fails to dominate its centre. One cannot
isolate $K_S$ from $K_T$ by Pauli columns selecting only subsets
of $S$ and vanishing at the all-minus evaluation.

Indeed a selection inside $S$ commuting locally with either
string must be one of $\varnothing,T,\{5\},S$, since its bits
on the three-site path must be constant. In such a column the
sum of the coefficients of $W_T,W_S$ is nonpositive. If only
one occurs its sign must be negative. If both occur, their
signs cannot both be positive since the character would then
be trivial. But $h_S=1$, so isolation would require sum one.
The actual squarefree coefficients in these coordinates are
$-9,1$. This obstruction concerns the method of supplying
coefficients separately. The cycle has a full preparation.

## Paying for the stars

For a connected dominating selection there is an extra source
of trace. Let $b$ be the squarefree reciprocal. If the star
components of its complement have $k_1,\ldots,k_p$ leaves
(count an isolate as zero), then
$$
              b(V)\ge b(S)\prod_{i=1}^p(2\cdot5^{k_i}+1).
$$
Keep just one edge to $S$ at each omitted site and keep the
stars. This can only lower $b$. Indeed adding an edge $uv$
increases the squarefree reciprocal on the whole graph by twice
the full coefficient on the remaining sites of $Z'/Z^2$, where
$Z'$ reverses signs at the symmetric difference of the two
neighbourhoods there. This follows by subtracting the two
reciprocals modulo squared variables. The sign ratio and the
reciprocal both have nonnegative squarefree coefficients. Add one star at a time, first attaching
its $k$ leaves to $S$, then inserting its centre. Attaching
the leaves multiplies the reciprocal by $3^k$.

For clarity, sample a connected partition with probability
proportional to the product of its log coefficients $g$.
Inserting a vertex multiplies $b$ by the expectation of $3^o$
where $o$ counts parts meeting its neighbours oddly. Indeed
the deletion formula multiplies $1/Z$ by the sign ratio for
the neighbours. In the exponential this triples exactly the
odd log coefficients. Each attached leaf independently stays
a singleton with probability $1/3$ and joins its parent's part
otherwise, since a pendant site doubles the log coefficient
of the part it joins by deletion at the leaf.

With $j$ singleton leaves we have $o\ge j$, with at least
one more if $k-j$ is even, by the centre's additional contact
in $S$. The total factor is therefore at least
$$
 \sum_{j=0}^k\binom kj 2^{k-j}3^j(2+(-1)^{k-j})
                    =2\cdot5^k+1 .
$$

Work on a two-connected block of order $n$. For $n\le12$
or a colour of size at most four use the known full squarefree
preparations. Otherwise the maximum degree $d$ is at most $n-5$.
Degree two throughout gives a cycle, already covered.
For disconnected selections we need only the matching requests.
By the matching count their total cost divided by $b(V)$ is at
most $18(\sqrt6)^n/(49\cdot3^{n-1})$.

For a connected selection of size $s$, the cost of its columns
times $3^{s-1}/b(S)$ is at most
$$
 c(s)=\max\left\{1,\frac{81}{49}{\bf1}_{s\ge4},
                 \frac{729}{601}(\lfloor s/2\rfloor-1)\right\}.
$$
A tree needs one column. For one cycle use the three-column
bound and $b(S)\ge49\cdot3^{s-4}$. For at least two independent
cycles we have $b(S)\ge601\cdot3^{s-6}$ by the cycle formula
if any cycle has length at least six. Otherwise two distinct
squares are disjoint, meet in one vertex or share a two-edge
path. Sharing just an edge would give a six-cycle. In the first
two cases keep both and a connecting path if needed, giving
a factor $(49/27)^2$ over a spanning tree. In the last use
$b(K_{2,3})=249$ by direct division. Extend by tree edges
in each case.

The target coefficient is $3^{\sum k_i}$. The connected
contribution divided by $b(V)$ is therefore bounded by
$$
  3^{1-n}\sum_U c(n-|U|)\prod_i a_{k_i},\qquad
              a_k=\frac{3^{2k+1}}{2\cdot5^k+1}.
$$
Sum over omitted star forests $U$, keeping the restriction
$k_i\le d-1$ from domination. We may drop the other restrictions.

## Bounding the weighted count

Here are the details of the finite arithmetic check. With $m$
undecided sites and $s$ already selected, write $B(m,s)$ for
an upper bound on the sum, starting with $B(0,s)=c(s)$. Use
a degree cap $D\ge d$ and allow stars with at most $D-1$
leaves. In a branch write $P(x,y)=B(m-x,s+y)$ for deciding
$x$ sites of which $y$ are selected. Take the maximum over
these cases.

* An isolated vertex gives $P(1,0)+P(1,1)$.
* If there is a leaf, pivot at its neighbour of degree $i$
  and set $h=1$. Otherwise at minimum degree at least two
  pivot at a vertex of degree $i$ and set $h=2$. Use
  $h\le i\le\min(D,m-h)$.

A selected pivot gives $P(2,1)+P(2,2)$ for $h=1$, deciding
the leaf as well, and $P(1,1)$ otherwise. An omitted pivot
isolated in $U$ contributes $P(i+1,i)$. Add the following
two bounds, truncating sums at $k=D-1$ and taking empty
maxima as zero.
$$
\begin{aligned}
 &\sum_{k=1}^i \binom ik a_k P(i+h,i+h-k-1),\\
 &(i+h-2)\max_{2\le j\le\min(D,m-i)}
       \sum_{k=2}^j\binom{j-1}{k-1}a_k P(i+j,i+j-k-1).
\end{aligned}
$$
The first sum counts a star centred at the pivot, including an
edge. When $h=2$ a leaf of the star forces at least one more
selected site outside the pivot's closed neighbourhood. The
second counts the pivot as a leaf of a larger star. Its centre
cannot be a degree-one neighbour. The two closed neighbourhoods
have union of size $i+j$ by bipartiteness.

For $13\le n\le71$ start at a maximum-degree pivot with
$h=2$, $i=d$, $3\le d\le n-5$. Use $k\le d-1$ in the first
sum and $j\le d$ in the second. Round the degree cap up to
the first of $4,8,12,72$ covering $d$. The
[integer check](star_trace_check.py) rounds $c,a$ and each
recurrence value upwards to multiples of $10^{-6}$. In every
case its initial bound $B_*$ satisfies
$$
       49(3^{n-1}-B_*)>18(\sqrt6)^n ,
$$
checked by positivity and squaring.

For $n\ge72$ omit $c$ temporarily. The sum is at most $r^n$
for $r=14/5$. Indeed $a_k\le(3/2)(9/5)^k$. Substitution
in the recurrence and division by $r^m$ bounds the two
pivot cases by
$$
 \begin{aligned}
 &2/r^2+3/(2r)+(1+27(i-1)/10)/r^{i+1} &&(h=1),\\
 &1/r+3/(2r^2)+(1+27i/10)/r^{i+1} &&(h=2).
 \end{aligned}
$$
Both are below one, with the last term maximal at $i=2$.
Now $c(s)\le61n/100$. The connected bound is below $0.99$
and the disconnected bound below $0.01$ at 72, both decreasing
thereafter.

Pad the remaining trace with $I-W_v$ at any singleton,
which cannot dominate at minimum degree two in a bipartite
graph. Join at articulation sites and apply the simplex
expansion. To check the restriction rule, an induced term
on a vertex set not containing $S$ contributes zero to $K_S$.
Otherwise a connected dominating selection stays connected
and dominating on the induced graph within its original block.
It restricts to a connected dominating selection on each
nontrivial subblock. A path between selected vertices of
the subblock can be taken simple and cannot leave it.
Any component outside attaches through just one vertex,
so if it contains a selected site the attachment must itself
be selected whenever the subblock also meets the selection.
A nontrivial subblock disjoint from the selection would
therefore have an undominated vertex. Isolated vertices
and bridges use full preparations. This proves the theorem.

## Formalization

Written proof with computer-assisted arithmetic, without
Lean verification. The [column check](star_projection_check.py)
expands the [construction](star_projection.py) on 444,453
individual requests on all 1,159 two-connected bipartite
graphs through ten vertices. It checks the trace for 362,261
requests under the normalized rule and compares the star
insertion bound with direct reciprocal division.
Run both checks with Python 3 in this directory.
