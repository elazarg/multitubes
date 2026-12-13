# Counting independent sets from thermal thresholds

Can an algorithm for critical temperatures count independent sets?
Take a bipartite graph, add a vertex adjacent to one whole colour
class, and attach leaves to the new vertex. Each choice of the number
of leaves gives a different sample of the same rational function.
A second interpolation recovers the number of independent sets
of each size in the input graph. The samples come from **uniform**
dephasing. No individual qubit needs a tunable noise level.

**Theorem.** On input a connected simple bipartite graph $G$ and a
binary rational $0<t<1$, each of the following decisions is #P-hard
under polynomial-time Turing reductions, even at diameter three
with all degrees on one colour at most three.

* Is $2^{-|V|}\prod_i(I+tK_i)$ positive under partial transpose (PPT)
  on one colour, where $K_i=X_i\prod_{j\sim i}Z_j$?
* Is it fully separable?

The same hardness holds for returning the largest passing $t$ to
absolute error $2^{-p}$ as a multiple of $2^{-p}$, with $p$ given in unary. On all queried graphs
the thresholds coincide, so the statement also holds for separability
across the colour cut. Smaller $t$ is obtained by local dephasing,
so comparison with the threshold is precisely the decision problem.

This addresses the computational part of [Kay's questions](kay-questions.md).
The parameter is retained coherence, monotone in inverse temperature.
A [second reduction](#maximum-degree-three) gives the same hardness
at maximum degree three with unrestricted diameter. Both reductions
use high precision. At fixed additive error the [local test](local-threshold.md)
approximates the colour-PPT threshold on every bipartite graph.
The unrestricted full-separability approximation problem remains open. We do not assume either separability conjecture.

## Matching decision upper bound

The colour test is PP-complete under polynomial-time Turing reductions.
For membership, take any connected order of the vertices (each prefix
connected) and check the signed sum on each prefix. Require strict
positivity before the last step and nonnegativity at the last.
Necessity follows by [strict deletion](ring-dephasing.md#the-signed-partition-sum).
Conversely, start each extension with zero coherence at the new vertex.
The spectrum starts strictly positive. At the first zero the all-minus
sum must vanish as well, by minimality while PPT holds. It is affine
in that one coherence and hence strictly negative beyond the zero.
This proves the prefix criterion by induction.

Clear denominators. Each integer sum is a difference of two #P counts,
by guessing a subset and counting integers below its absolute weight
on the appropriate side. Strict positivity is in PP, as is nonnegativity
by adding one. Use [closure under polynomial truth-table
reductions](https://doi.org/10.1006/inco.1996.0001) to combine the tests.
The same proof handles rational site-dependent coherences by deleting
zero sites and working componentwise. The hardness below implies PP
hardness since a #P oracle can simulate any PP test.

On the recognisable subclass with the extra vertex and at least $J$
leaves as below, full separability and colour PPT coincide at **all**
uniform coherences. Thus full separability restricted to this subclass
is PP-complete in the same sense. No PP upper bound for unrestricted
full separability follows. At diameter at most two a connected bipartite
graph with an edge is complete bipartite and has a
[linear test](complete-bipartite.md).

## A vertex with adjustable coherence

Let $H=(L,R,E)$ be bipartite with $n\ge2$ vertices, $R$ nonempty and no isolated
vertex in $L$. Add a vertex $v$ adjacent to all of $R$. Give $v$
coherence $x$ and the old vertices coherence $0<t\le\tau=1/(100n^2)$.
Put $h_T=(-1)^{|T|+e(T)}$ using induced edge counts and let
$$
 A(t)=\sum_{T\subseteq H} h_T t^{|T|},\qquad
 B(t)=\sum_{T\subseteq H} h_T (-1)^{|T\cap R|} t^{|T|}.
$$
Both differ from one by at most $(1+t)^n-1\le2nt$. The
[all-minus eigenvalue](ring-dephasing.md#the-signed-partition-sum)
of the partial transpose, multiplied by the dimension, is $A-xB$.
Thus $x>A/B$ fails PPT. We prove **full separability at $x=A/B$**.

Use the even cuts from [Kay, Appendix C](https://arxiv.org/pdf/1008.2316#page=12)
and a triangular basis like the one in the [integer certificate
construction](squarefree.md), with the following specific choices.
Write $K_T=\prod_{i\in T}K_i$. Take $P_\varnothing=I$, multiply
columns over connected components of the induced graph and, for
connected $T$, take
$$
 P_T=\begin{cases}
 I+K_T & h_T=-1,\\
 (I-h_DK_D)(I-h_EK_E) & h_T=1.
 \end{cases}
$$
In the second line split $T=D\sqcup E$ nontrivially so every crossing
degree is even. Such a cut exists. The binary cycle space has odd
dimension $e(T)-|T|+1$, and its dot product is alternating by
bipartiteness. Its radical therefore contains a nonzero vector,
simultaneously a cut and an even subgraph. This gives $h_Dh_E=1$.
Even crossing degrees make the Pauli strings commute at each site.
The same holds between components. Hence each column is positive and
diagonal in a product basis.

Write $K_T=\sum_{S\subseteq T} f(T,S)P_S$. We have
$$
 f(T,T)=1,\qquad f(T,\varnothing)=h_T,\qquad |f(T,S)|\le1 .
$$
Moreover $f(T,S)=0$ if any vertex of $S$ has odd degree into
$T\setminus S$. Indeed the inverse expansion multiplies on components.
For a connected negative sign only the diagonal and constant occur.
For a positive sign use
$K_T=P_T-I+h_D K_D+h_E K_E$. The constant coefficient is $-1+1+1=1$.
A nonempty proper $S$ can contribute only inside a single part, where
the parity of its vertices' degrees to the complement is unchanged.
This proves all assertions by induction.

Expand the state multiplied by the dimension and divide the coefficient
of each $P_S$ by the product of the coherences on $S$. The empty
coefficient is $A-xB=0$ by the formula for $f(T,\varnothing)$. For nonempty $S$ the result is
$$
 \sum_{U\subseteq V(H)\setminus S} t^{|U|}
 \left[f(S\cup U,S)+
 \mathbf1_{v\notin S}\,x f(S\cup U\cup\{v\},S)\right].
$$
At $x=A/B$ we have
$$
 0<1-x\le4nt,\qquad \big|1-x-2|R|t\big|\le16n^2t^2 .
$$
Indeed $B-A$ has linear term $2|R|t$ and tail bounded by
$4n^2t^2$ by summing the geometric series from degree two. Divide
by $B$ using $|B-1|\le2nt$.

If $v\in S$ or $S$ meets $R$, the constant term in brackets at
$U=\varnothing$ is one by the parity rule. The remaining terms
cost at most $4nt$. Otherwise $\varnothing\ne S\subseteq L$.
Let $b$ count right vertices with no neighbour in $S$. The sum is
$$
 (1-x)(1-|L\setminus S|t)-(1+x)b t+E_2,\qquad |E_2|\le4n^2t^2.
$$
Here the constant term is $1-x$ because $v$ is isolated from $S$.
An extra left vertex is isolated from $S$ and $v$. An extra right
vertex touching $S$ gives zero by parity. One with no neighbour in $S$ contributes
a singleton or, together with $v$, an edge, both of negative sign.
Consequently the sum is at least
$2(|R|-b)t-24n^2t^2>0$ since $S$ has a neighbour.
All coefficients are nonnegative as required.

## Using only uniform thresholds

Attach $j$ new leaves to $v$, now giving **every** site coherence $t$.
Set
$$
 r(t)=\frac{1+t}{1-t},\qquad u_j(t)=t r(t)^j,\qquad F_j=A-u_j B.
$$
For $0\le t\le\tau$ both tests pass exactly when $F_j(t)\ge0$.
Indeed the scaled all-minus eigenvalue is $(1-t)^j F_j(t)$.
Conversely if it is nonnegative, prepare the core at $x=u_j(t)\le A/B$
by further dephasing. Each leaf edge separately is separable with
coherences $t,1/r(t)$, since these and their product sum to one
and each $I+K_T$ is separable. At $v$ join the copies using
$|0\rangle\langle00|+|1\rangle\langle11|$. This maps products to
products or zero. In computational matrix entries it multiplies
the coherences and keeps each controlled-Z sign, so normalization
gives exactly the desired graph state. The case $t=0$ is immediate.

Let $P=100n^2$, $J=P(\lfloor\log_2 P\rfloor+3)$ and $M=J+2n$.
Query the thresholds $s_j$ for $J\le j\le M$. Since
$r(\tau)^P\ge 1+2P\tau=3$, we have $u_J(\tau)>4$.
All thresholds lie strictly between zero and $\tau$ and satisfy
$$
                    A(s_j)=u_j(s_j)B(s_j).                 \tag{1}
$$
They are strictly decreasing since $F_{j+1}(s_j)<0$.
The graphs are connected and every vertex lies within distance
two of $v$. The number of leaves is polynomial. The same argument
works for all $j\ge J$. To recognize the subclass try each $v$ adjacent
to the whole opposite colour and each possible leaf count $j$,
removing $v$ and those leaves to test the conditions on $H$.
Leaves of $v$ are interchangeable.

## Why approximate samples suffice

Fix a polynomial upper bound $N\ge n$ on the sizes of all $H$ used
below. Put $Q=2^{N+6}$, $q=1/Q$, $C=(Q+1)^n$ and $D=1024(M+n+1)$.
We recover **exactly** $A(q)/B(q)$ from (1), even if $A,B$ have
common factors.

First $s_j\ge1/(16M)$, since there $r^M\le e^{3/16}<2$ and
$A/B\ge1/4$. On $[0,s_j]$ we have $u_j\le4$ and
$r^j\le4/s_j\le64M$. Hence
$u_j'=r^j+2ju_j/(1-t^2)\le80M$. Also $|A'|,|B'|\le2n$ by the
binomial expansion, so $|F_j'|\le D/2$. At $s_{j+1}$,
$F_j=A(1-1/r)\ge s_{j+1}/2$. Consecutive samples therefore differ
by at least $D^{-2}$.

Choose $\delta$ to be the largest power of two at most
$D^{-8n-20}C^{-2}$. Take lower approximants $s_j-\delta\le z_j\le s_j$
by dyadic bisection on $[0,1]$ or by subtracting $\delta/2$ from a threshold estimate
accurate to $\delta/2$. Round $u_j(z_j)$ down to a multiple $y_j$ of $\delta$.
Then $|A(z_j)-y_j B(z_j)|\le D\delta$. Fit two polynomials $U,V$
of degree at most $n$ with constant terms one by minimizing
$$
 \sum_j (U(z_j)-y_j V(z_j))^2
 + (D\delta)^2(\|U\|_2^2+\|V\|_2^2)
$$
using coefficient norms. This is a rational linear solve with positive
definite normal matrix. Comparing the objective with the feasible
pair $A,B$, each of coefficient one-norm at most $2^n$, bounds
both fitted norms by $2^{n+2}$ and every residual by $2^{n+2}D\delta$.
Thus $W=UB-VA$ has degree at most $2n$ and
$|W(z_j)|\le2^{n+4}D\delta$ by subtracting the two residuals after
cross multiplication, using $|V(z_j)|\le 2^{n+2}/\sqrt{1-\tau^2}$.
Lagrange interpolation, with node gaps at least
$1/(2D^2)$ and all arguments in $[0,1]$, gives
$$
 |W(q)|\le (2n+1)(2D^2)^{2n}2^{n+4}D\delta < 1/(16 C^2).
$$
Both $V(q)$ and $B(q)$ exceed $1/2$ by the coefficient bounds and
choice of $q$. The reduced denominator of $A(q)/B(q)$ is at most $C$
by clearing $Q^n$. The nearest fraction of denominator at most $C$
to $U(q)/V(q)$ is therefore unique and correct, by separation
$1/C^2$. Continued fractions find it in polynomial time.

Only $O(n(\log D+N))$ bits of accuracy are used. Taking rational
powers up to $M$ before rounding still uses polynomial bit length.
All linear systems here and below have polynomial dimension and
polynomial input bit lengths, so exact rational elimination is
polynomial time by the determinant bounds for cleared systems.

## Reading the count

Start with a simple graph $F$ on $m\ge2$ vertices.
Counting independent sets is #P-hard even on bipartite inputs by
complementing the vertex covers of
[Provan and Ball](https://doi.org/10.1137/0212053).

Use the vertices of $F$ as $L$. On the right put one vertex adjacent
to each unordered pair in $L$, a second such vertex for each edge
of $F$, and $m-1-\deg_F(i)$ private neighbours of each $i$.
Thus the last two groups together give every left vertex degree $m-1$.
For $S\subseteq L$ of size $k$ the number of right vertices with an
odd number of neighbours in $S$ is
$$
 g(S)=G_k-2e_F(S),\qquad G_k=k(m-k)+k(m-1).
$$
Indeed the first group gives $k(m-k)$, and every internal edge
uses two incidences without changing parity. Independence is exactly
attainment of the upper bound $G_k$. After adding $v$ and its leaves
every two vertices of a colour have a common neighbour, so the
diameter is three (a leaf is distance three from any old left vertex).
Every right degree is at most three.

Make $H_a$ by adding $a$ more private right neighbours to **each**
left vertex, for $a=0,\ldots,2m$. Use $N=|V(H_{2m})|$ above.
Write $r=r(q)$, $X=r^a$ and $b_a=|R(H_a)|$.
Summing over right subsets first, a right vertex contributes $1+q$
instead of $1-q$ to $A_a$ precisely at odd parity. For $B_a$ the
two contributions exchange. Consequently
$$
 \begin{aligned}
 A_a(q)&=(1-q)^{b_a} P(X),&
 P(X)&=\sum_{S\subseteq L}(-q)^{|S|}r^{g(S)} X^{|S|},\\
 B_a(q)&=(1+q)^{b_a} X^{-m} T(X),&
 T(X)&=\sum_{S\subseteq L}(-q)^{|S|}r^{-g(S)} X^{m-|S|}.
 \end{aligned}
$$
Hence the recovered ratio times $r^{b_a} X^{-m}$ gives $P(X)/T(X)$.
The empty term dominates in $P$ on the closed unit disk, since
$r^N<2$ and $2((1+q)^m-1)<1$. In $T$ it dominates on and outside
the unit circle after division by $X^m$. Thus $P,T$ are coprime.
The $2m+1$ distinct samples determine their coefficients by linear
equations with $T$ monic of degree $m$. Cross multiplying two candidate
pairs gives a polynomial of degree at most $2m$ with $2m+1$ zeros,
and coprimality and normalization give uniqueness.

Finally write $r=p/d=(Q+1)/(Q-1)$ in lowest terms, with $d>2^m$.
For each $k$ compute the integer
$$
 d^{G_k} [X^k]P/(-q)^k
    =\sum_{|S|=k} p^{g(S)} d^{2e_F(S)}.
$$
Reduce modulo $d$ and multiply by the inverse of $p^{G_k}$ modulo $d$.
Only independent sets survive and the residue is their exact count
at size $k$. All integers have polynomial bit length. Summing over $k$
completes the reduction.

## Reducing the requested accuracy

On these queries $n=\Theta(m^2)$ and the graph sent to the oracle has
$h=\Theta(n^2\log n)$ vertices. Only $O(n\log n)=O(\sqrt{h\log h})$
bits of absolute precision per answer suffice, with no additional
threshold samples.

First recover the ratio at each of $2n+1$ arguments
$x_i=1/(100n^2+i)$ for $0\le i\le2n$. In the approximate recovery
above take $C=(100n^2+2n+1)^n$ and replace the two constant-term
conditions by $V(x_i)=1$ for the solve at $x_i$. The reduced denominator
is at most this new $C$. Compare with the feasible pair
$(A/B(x_i),B/B(x_i))$. Since $B(x_i)>1/2$, the norm and residual
bounds at most double. Thus $|W(x_i)|<1/(8C^2)$ by the same Lagrange
estimate. Dividing by $B(x_i)$ suffices for exact rational reconstruction.

Now fit polynomials $U_*,V_*$ of degree at most $n$ by exact linear
equations $U_*(x_i)=(A(x_i)/B(x_i))V_*(x_i)$ and $V_*(q)=1$. Scaling
the original pair gives a solution. Every solution satisfies
$U_* B-V_* A=0$ identically since the degree is at most $2n$ and
there are $2n+1$ distinct zeros. Thus $U_*(q)=A(q)/B(q)$ even in the
presence of common factors. All solves cost polynomial time. The
precision claim follows from $\log C=O(n\log n)$.

## Maximum degree three

The same hardness results hold for connected bipartite graphs of
maximum degree three. At degree two the paths and even cycles admit
polynomial algorithms by the [ring test](ring-dephasing.md).
The new construction has unrestricted diameter. It uses uniform
coherence and all three predicates agree on every queried graph.

### The separable core

Start with a tree of $b\ge2$ vertices with distinguished leaf $v$.
Connect disjoint pairs of other vertices by internally disjoint new
paths of length $2l$, $l\ge100b$. Require bipartiteness, maximum
degree three and no adjacent degree-three vertices. Write $n$ for
the resulting order. Give $v$ coherence $x$, the others
$1/32\le t\le1/10$. Write $A-xB$ for the signed sum.

On any induced subgraph omitting $v$, at arbitrary signs the ratio
of a sum to its deletion of $i$ is $1\pm m_i$, with
$m_i=t Z_{-i}^{\rm flip}/Z_{-i}$ flipping the remaining neighbours.
Inductively all sums are positive. Each neighbour missing the
deleted site costs at most $r(m_j)=(1+m_j)/(1-m_j)$ for a flip.
For sites missing an original neighbour, $m_i\le1/4$ at original
degree three and $\le1/6$ otherwise, by $t r(1/6)^2\le1/4$ and
$t r(1/4)\le1/6$. With every neighbour present both $t r(1/6)^3$
and $t r(1/4)^2$ are below $3/10$. Thus each deletion costs at
most $10/7$.

For $U$ omitting $v$ let $R_U$ be the ratio of the sum flipping
the neighbour of $v$ if present to the ordinary sum. Write $R=B/A$
for the full deletion. By [log positivity](signed-log.md) these
ratios have convergent nonnegative expansions, so $1\le R_U\le R
\le5/3$. If a missing vertex distinct from $v$ has distance $k$
from $v$, then $R-R_U\ge(2t)^k$. Restrict to the induced shortest
path. The recursion $R_i=r(z_i R_{i+1})$, starting from one, gives
the full squarefree coefficient $2^k$, absent in $R_U$.

At $x=1/R$ use the triangular inverse $f$ above. The empty
coordinate is zero. For $S\ne\varnothing$ divide its coordinate by
$t_S$ with $t_v=x$. Group each enlarged support according to the
added sites $D$ in components meeting $S$. With $W_D$ the complement
of the closed neighbourhood of $S\cup D$, summing over all other
sites gives
$$
 \sum_D f(S\cup D,S)t_D Z_{W_D}.
$$
Write $U=W_\varnothing\setminus\{v\}$. The baseline is $Z_U$ if
$v$ is absent, otherwise $Z_U(1-R_U/R)$. Every vertex lies within
$b+l$ of $v$ by taking the nearer endpoint. Hence the baseline
is at least $\tfrac35(2t)^{b+l}Z_U$.

For a nonzero correction the first inverse split on a component
meeting both $S,D$ is an even cut retaining its selected sites on
one side. Each cut edge lies on a cycle, and a cycle must use a
new path. Parity at its internal sites forces the entire path to
cross the cut edge by edge. Thus at least $l-1$ internal sites
belong to $D$. Also any edge between $S$ and $D$ must cross some
such cut when its endpoints separate. On a path not wholly present
no such edge occurs, so internal sites in $D$ form at most two
runs from its endpoints.

For $a=|D\setminus\{v\}|$ at most $a+3b$ deletions take $U$ to
$W_D\setminus\{v\}$, counting tree sites and at most two extra
positions per path beyond the runs. Adding back $v$ only decreases
the sum, which stays nonnegative by monotonicity of $R_U$. Set
$p=10t/7$. Each cost is at most $(10/7)^{3b}p^a Z_U$.
Choose the tree sites, mark one whole path paying $p^{l-1}$,
and on each other path allow full presence (one choice) or two
runs. The total cost divided by $Z_U$ is at most
$$
 b\,2^b(10/7)^{3b}(1+(1-p)^{-2})^b p^{l-1}
 <\tfrac35(2t)^{b+l}.
$$
Use $p\le1/7$, $1/p<23$, $p/(2t)=5/7$, $(2t)^{-1}\le16$ and
$l\ge100b$. Thus all nonempty coordinates are positive.

### Sampling at the leaf

Attach a full binary tree of depth ten by one edge to $v$ and a
path of $j$ new sites by another edge. With uniform coherence $t$
the leaf elimination and restoration argument above gives
$$
 y_0=t,\quad y_{i+1}=t r(y_i)^2,\qquad z_0=0,\quad
 z_{i+1}=t r(z_i),\qquad u_j=t r(y_{10})r(z_j).
$$
For $t\le1/10$, $z_j\le1/6$. At $1/32$ the tree values are below
$1/8$ and $u_j<3/5$. At $1/10$ they increase to $y_9<0.525$ and
$y_{10}>1$. Before that pole the increasing $u_j$ crosses $1/R$
exactly once. At the crossing the core is separable and all leaves
can be restored by the edge join. Immediately above it the signed
sum is negative. Dephasing proves this is the common threshold $s_j$.

Use $0\le j\le2n$. At $s_{j+1}$,
$u_{j+1}-u_j\ge2t^2(2t)^j$ since $r'\ge2$. Up to $s_j$ the path
derivative is bounded by $t r'(z_i)<1/3$ in the recurrent term,
and $r(y_{10})\le32$ bounds the fixed tree derivatives.
Since $B\ge(7/10)^n$ and $|A'|,|B'|\le n2^n$, the mean value
theorem on $A-u_jB$ gives spacing $2^{-O(n)}$ or greater.
The rational fit above therefore works with $D=2^{20n+200}$,
using $r'(y_i)\le2\cdot32^2$ for ten updates. Fractional linear
path iteration has polynomial rational bit cost. This recovers
$A(q)/B(q)$ at $q=2^{-N-6}$ for any $N\ge n$.

### Decoding arbitrary graphs

For any simple graph $H$ and vertex $w$ let $A_H,B_H$ denote sums
with the bit fixed to zero and one respectively, omitting the factor
$-q$ at $w$. Once these ratios are known, repeated deletion via
$Z_H=Z_{H-w}(1-qB_H/A_H)$ recovers the entire sum.

Make a chain of bits in groups indexed by vertices, starting with
$w$. Each group begins with a representative followed by an incidence
bit and an auxiliary bit per incident edge. The first representative
is $v$. Join consecutive bits by two arms of common even length
at least two meeting at a mediator. Give within-group mediators,
between-group mediators and auxiliary bits three independent fields
$a,c,f$ by adding pendant paths of lengths chosen per type. At $q$
each yields the effective field $q r(z_j(q))$. Connect the two
incidence bits of each edge by one long path. All chain bits lie
on one colour, branching sites are separated and the core satisfies
the hypotheses above. Handle a singleton directly.

A path of length $k$ has endpoint interaction $J(DJ)^{k-1}$, with
$J$ having rows $(1,1),(1,-1)$ and $D=\operatorname{diag}(1,-q)$.
Normalize by the positive first entry. By Cayley–Hamilton all entries
are affine in the normalized upper-right entry, since lengths one
and two distinguish that parameter. Different lengths have different
parameters since $DJ$ has two distinct positive eigenvalues.

Use five variables, the three fields and the two path parameters
for the arms and long paths. Removing common scalars gives a ratio
of polynomials of degree in each variable at most its number of
occurrences. Sample a Cartesian grid with twice each degree bound
plus one distinct settings. Choose long lengths after bounding the
tree sizes over all arm and pendant settings. The field settings
are distinct by strict increase of the path iterates. Choose $N$
dominating all core orders over all settings and deletions and the
bound needed for the original decoder.

Interpolate both lengths to one and $a=-1,c=0,f=1/q$. Summing out
a mediator gives $1-a(-1)^{i+j}$ or $1-c(-1)^{i+j}$ on adjacent
bits $i,j$. This enforces equality within groups and decouples
groups. An incidence and auxiliary pair has selected weight
$(-q)(-1/q)=1$. The representatives retain weight $-q$, and the
long paths have become the original edges. The target ratio is
therefore $A_H/B_H$.

Solve the sample equations for two polynomials normalizing the
denominator to one at the target. The true pair scales this way
since $B_H>1/2$ by the choice of $q$. Cross multiplication vanishes
on the entire grid, hence identically by successive univariate
interpolation. The dimension five is fixed so this takes polynomial
time and rational bit cost. Apply the construction to $H_a$ above
for $0\le a\le m$. After division by $(1-q)^{b_a}$ we have $P(r^a)$
directly. Interpolation and the modular decoder finish the reduction.


## Formalization

Written proof by Codex, without Lean formalization or a claim of priority.
The [degree-three checks](subcubic_threshold_check.py) verify the
tree parameters, correction bound, path identities and the layouts
and decoding on two and three vertices.
[Exact checks](threshold_hardness_check.py) test three stages separately.
They expand the separable decomposition at $t=\tau$ on 441 labelled
cores, recover $A(q)/B(q)$ for one edge at both precisions from five
bisected thresholds,
and decode independent-set counts from exact ratios for every labelled
graph on two through four vertices (74 graphs). They do not run
the full nested reduction on large inputs.

`python3 -B Applications/QuantumChannels/algorithms/threshold_hardness_check.py`
