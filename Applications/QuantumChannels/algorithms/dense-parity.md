# The colour conjecture on dense graphs of small discrepancy

For two equal sides of size $n$, include each edge independently
with probability one half. With probability tending to one, the
colour transpose decides full separability at **every** uniform
coherence. The common threshold is asymptotic to $(\log 2)/n$.
This is the same model in which the
[auxiliary-edge preparation](crowns.md#two-applications)
fails from both colours with probability tending to one.

We prove a deterministic statement. Give each side $L,R$ a
probability distribution, writing $a_i$ for the weight of any
site. Put $H_{ij}=-1$ on edges and $+1$ elsewhere, with rows
in $L$. Assume
$$
 \max_{|u_i|,|v_j|\le1}\left|\sum_{i,j}a_i a_j H_{ij}u_i v_j\right|
 \le\delta,\qquad
 \max_i\left|\sum_{j\text{ opposite }i}a_j H_{ij}\right|\le\delta,
 \qquad \delta=10^{-4}.                                      \tag{1}
$$
Read $H$ symmetrically in the second bound. The first controls
edge counts between subsets and the second controls each degree.
One can certify the first by the spectral norm of the matrix
with entries $\sqrt{a_i a_j}H_{ij}$ by Cauchy--Schwarz.

**Theorem.** Put $q=0.694$. For every $0\le t_i\le q a_i$,
the following are equivalent.

1. The state is fully separable.
2. The colour partial transpose is positive semidefinite.
3. The all-minus sum $Z_V(t)$ is nonnegative.

On the ray $t_i=r a_i$ the equivalence of the first two
conditions holds for every physical $r$. At a positive singular
pass in the box on a connected graph the equivalence persists in an open
neighbourhood among arbitrary states. Given the exact value of
$Z_V(t)$ in the box, a product preparation on acceptance can
be sampled in expected polynomial arithmetic time. At a known
singular pass this value is zero.

The box matters. Its upper corner is already beyond the threshold.
The algorithm assumes one scalar which can itself be costly to
compute.

## Cancellation of mixed terms

Write $Z_D=\sum_{J\subseteq D} h_J t_J$ where
$h_J=(-1)^{|J|+e(J)}$. For $D$ with total coherences $x,y$
on the two sides, throughout the box we have
$$
 \left| Z_D-(e^{-x}+e^{-y}-1)\right|<0.0002 .                 \tag{2}
$$
Indeed (1) bounds every $a_i$ by $\delta$, by testing a single
row or column against its signs. Thus the pure products
$\prod(1-t_i)$ differ from the corresponding exponentials
by at most $\sum t_i^2/2$ by telescoping. For mixed selections
of sizes $k,l>0$, sum over ordered distinct sites, dividing
by $k!l!$. Fix all but the first site on each side. The only
interaction between the two remaining choices is $H_{ij}$.
All other signs and exclusions factor by site. Thus (1)
bounds the mixed sum in absolute value by
$\delta\sum_{k,l>0}q^{k+l}/(k!l!)=\delta(e^q-1)^2$.
Together the errors are at most $\delta(q^2+(e^q-1)^2)$.
In particular at $t_i=q a_i$ we get $Z_V<0$
since $2e^{-q}-1<-0.0008$. Further up
the ray, a pass would imply a pass here by local dephasing.

## Retaining a support

Use the [triangular columns](free-edge.md#a-stronger-statement-on-the-boundary)
that multiply over components. For a negative connected support
use $I+K_S$ and for a positive connected support use
$(I-h_A K_A)(I-h_B K_B)$ on any nontrivial even cut
$S=A\sqcup B$. Such a cut exists by the binary cycle-space
argument. Write $P_S$ for these columns with $P_\varnothing=I$.
Each has trace $2^{|V|}$ and is diagonal and positive in a
product basis. Write $K_J=\sum_{S\subseteq J} F(J,S)P_S$.

The diagonal of $F$ is one and $F(J,\varnothing)=h_J$.
Also $|F(J,S)|\le1$, and a retained vertex seeing the discarded
set oddly forces zero. Indeed inversion on a split is
$K_J=P_J-I+h_A K_A+h_B K_B$. A proper nonempty retained
support can survive in at most one side and the discarded
side has even crossing degrees. On components inversion
multiplies. This proves all the assertions by induction.

The coefficient of $P_\varnothing$ in the thermal numerator
is therefore $Z_V$. For nonempty $S$ the coefficient is
$t_S c_S$ with
$$
 c_S=\sum_{D\subseteq V-S}t_D F(S\cup D,S).
$$
We show $c_S>0.01$ for every $S$, independently of how the
cuts were chosen. Let $W$ consist of sites outside $S$ with no
neighbour in $S$. The terms $D\subseteq W$ give exactly
$Z_W$ by component multiplication. The remaining cost is
at most the sum of $t_D$ over sets $D$ outside $S$ such that every
retained vertex sees an even number of sites of $D$, and at
least one sees a positive number. Bound this cost at the upper corner, writing
$w_i=q a_i$ and $w(D)=\sum_{i\in D}w_i$. Write $x,y$ for
$w(W\cap L),w(W\cap R)$. By (2),
$$
                     Z_W\ge e^{-x}+e^{-y}-1-0.0002.            \tag{3}
$$

We need two elementary bounds on positive sums of products of
$w_i$. The mass on one colour with even parity at a specified
opposite site is at most
$$
                 (e^q+e^{q\delta})/2 < 1.501 .                \tag{4}
$$
Average the unrestricted product of $1+w_j$ with the product
of $1+H_{ij}w_j$ and use (1). Also on any subset $U$,
$$
             \prod_{i\in U}(1+w_i)\ge e^{w(U)}-0.0003 .       \tag{5}
$$
Use $\log(1+w_i)\ge w_i-w_i^2/2$ and
$e^{2q}q^2\delta<0.0003$.

### One colour retained

Suppose $S\subseteq L$ and fix $i\in S$. Among the right
sites let $U$ be the non-neighbours of $i$ and $Y=W\cap R$.
Then $Y\subseteq U$ and $w(U)\ge q/2-0.0001$.
In (4) we can omit all selections in $Y$, which do not
touch $S$. We can also omit any selection in $Y$ augmented
by just one site in $U-Y$. That site touches some retained
vertex and is the sole selected neighbour there. Allow all
left selections. The cost is at most
$$
 e^q\left(1.501-\prod_{j\in Y}(1+w_j)(1+w(U)-y)\right)
 \le 2(1.5-e^y-q/2+y)+0.007 .                                \tag{6}
$$
Indeed (5) bounds the subtracted product with its multiplier
below by $e^y+q/2-y-0.0004$, and $2<e^q<2.002$.
Using $x\le q$ in (3) gives
$$
 c_S\ge e^{-y}+2e^y-2y-3.5+q-0.008
       \ge q-1/2-y+3y^2/2-0.008 > 0.01 .
$$
The second inequality follows by expanding the exponentials,
since every coefficient of degree at least three is positive.
The quadratic loses at most $1/6$. Either colour works.

### Both colours retained

Fix one retained site of each colour. Let $U$ be the sites
seeing neither of these two, even allowing retained sites.
Then $W\subseteq U$ and $w(U)\ge q-0.0001$. We can use (4)
twice, initially allowing selections on all vertices. Remove
all subsets of $W$ and their extensions by one site of $U-W$.
Each extension either selects a retained site or violates a
retained parity. With $s=x+y$, the cost is at most
$$
 1.501^2-\prod_{j\in W}(1+w_j)(1+w(U)-s)
 \le 2.254-e^s(1+q-s)+0.001 .                                \tag{7}
$$
Here $s\le w(U)\le q+0.0001$ by (1), so (5) suffices.
Now $e^{-x}+e^{-y}\ge2-s$ and $e^s(1+q-s)-s$ is decreasing
on this interval, since its derivative is $e^s(q-s)-1<0$.
At the upper endpoint it exceeds $1.305$. Thus (3) and (7)
give $c_S>0.04$.

This proves strict positivity for all nonempty supports.
Consequently the sign of the empty coefficient decides
separability, since a negative value is detected by the colour
transpose. At a connected positive singular pass the all-minus
value vanishes by strict deletion. The nonempty columns are
affinely independent after normalization and have strictly
positive weights. The [local argument](local-separability.md#unbounded-blocks)
therefore applies without any restriction on the perturbation.

## Sampling given the all-minus sum

First choose the identity column with probability $Z_V$.
For the rest propose a nonempty $S$ with probability proportional
to $t_S$ using independent coins of probabilities $t_i/(1+t_i)$
conditioned on a nonempty outcome. The conditioning can be done
by suffix products. Accept with probability $c_S/5$ and repeat
on rejection. If all $t_i$ vanish only the identity is needed.

To realize this coin compute the terms through $|D|=6$ directly.
For the tail choose $D$ with probability proportional to $t_D$
among larger sets outside $S$, using suffix sums by cardinality.
Add its signed contribution $F(S\cup D,S)$ times the total tail
mass, skipping an empty tail. This unbiased estimate of $c_S$
differs from the true value by at most twice
$$
           \sum_{j\ge7}(2q)^j/j! < 0.0024 .
$$
The first omitted term and the geometric ratio bound $2q/8$
suffice. Hence the estimate is positive and at most
$e^{2q}<5$ in absolute value. Divide by five and flip a biased
coin. The expected number of proposals is bounded by $500$.

For each connected selection choose its cut deterministically
by binary elimination on the Laplacian, with fixed tie breaking.
Each evaluation of $F$ takes polynomial time by the inversion
above. For a selected column use the common local eigenbases
and draw independent fair signs conditioned on the specified
generator products, again by binary elimination. This proves
the arithmetic bound with exact biased coins.

## Random graphs

With uniform weights on each side of size $n$, both left sides
of (1) tend to zero in probability for independent fair edges.
Indeed the first maximum occurs at signs, and for each choice
the probability of exceeding $\epsilon$ is at most
$2\exp(-\epsilon^2 n^2/2)$ by the exponential moment bound
$\cosh x\le e^{x^2/2}$. Sum over $2^{2n}$ choices.
For the second use the same estimate with $n$ trials at each
of $2n$ vertices. The graph is connected with probability tending
to one, since each same-colour pair has a common neighbour except
with probability $(3/4)^n$ per pair.

For any fixed $0\le r\le q$, (2) with the actual discrepancies
gives $Z_V=2e^{-r}-1+o(1)$ in probability at $t_i=r/n$.
Taking $r$ on either side of $\log 2$ proves the threshold claim
by monotonicity. The deterministic theorem also allows arbitrary
reductions of the individual coherences from $q/n$ and all
perturbations in some neighbourhood of the singular state.

### Why the box matters

Allowing all coherences on a typical graph would settle the
unrestricted conjecture. Even the following statement would
suffice. For each fixed integer $k$ and each fixed $0<c<q$,
with probability tending to one the implication holds when
all but at most $k$ sites have coherence $c/n$, with arbitrary
values on the exceptional sites.

Indeed suppose a finite graph on $k$ sites has a passing
entangled input. Scale down slightly to keep entanglement and
make the colour transpose strictly positive. Local dephasing
mixes in the uniform state with positive weight, and the
separable set is closed. Write $\mu>0$ for the minimum
transposed eigenvalue times $2^k$. With high probability the
random graph contains this graph as an induced subgraph,
by trying disjoint groups of sites independently. Set all
exterior coherences to $c/n$. The signed sums
with the exterior selections omitted are at least $\mu$ at
every label. The sum of absolute values of terms using an
exterior site is at most $2^k(e^{2c}-1)$. Choose a fixed
$c>0$ small enough that this is below $\mu$. The enlarged
state passes, yet measuring the exterior in the computational
basis recovers the entangled input up to local signs.
Thus even a fixed number of exceptional sites would suffice
to transfer a counterexample to the random model.

The [exceptional site theorem](dense-exceptions.md) proves
this implication for two exceptions and separately for any
number of increases above the floor $\log(7/4)/n$.

## Formalization

Written proof without Lean formalization. The [checker](dense_parity_check.py)
checks the numerical margins by rational bounds, and the
triangular inversion and parity estimates by exact enumeration
on all 682 labelled bipartite graphs with one to three sites
per colour. These graphs test the identities before (1) is imposed.
