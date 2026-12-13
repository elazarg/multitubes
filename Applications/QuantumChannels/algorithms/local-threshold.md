# Fixed accuracy from local data

The [exact hardness result](threshold-hardness.md) uses high precision.
At any fixed additive error the uniform colour-PPT threshold on bipartite
graphs admits a deterministic algorithm with a linear number of arithmetic
operations and polynomial bit complexity. Its dependence on the accuracy
can be large.

There are two different ways to go from neighbourhoods to a global
conclusion. The first certifies positivity by a truncated logarithm.
The second gives an actual product decomposition and bounds the gap
between the thresholds for full separability and colour PPT on graphs
of large girth.

## A finite log test

Use the [signed interaction notation](signed-log.md) with real edge
weights $w_{ij}\in[-1,1]$. Nonedges have weight one. Denote the
induced sum by $Z_U$ and its formal negative logarithm by $L_U$.
Call $p\ge0$ passing when all signed corners are nonnegative, strictly
passing when positive. A strict pass is equivalent to positivity of
all $Z_U(p)$, by averaging one way and induction on deletions with
multiaffine interpolation the other. It is also equivalent to a
zero-free closed polydisc. The interaction $-1$ gives the bipartite
graph-state test. Zero edge weights give the independence polynomial
at negative arguments.

For $0<\delta<1$ put $\lambda=1-\delta$, $q=\lambda p$,
$M=\lceil\log_2(1/\delta)\rceil$. For maximum degree $\Delta$ take
any positive integer $k$ with
$$
              2\cdot 9^{(\Delta+1)M}\lambda^k\le\delta.
$$
Form one polynomial per vertex, using ordinary univariate Taylor
truncation including the term of degree $k$,
$$
 B_i(x)=[L_V(xq)-L_{V-i}(xq)]_{\le k}.
$$

**Theorem.** A pass at $p$ implies $B_i(1)\le M$ for all $i$.
These inequalities imply a strict pass at $\lambda^3p$.
In particular, if every induced ball of radius $k-1$ passes at $p$,
the full graph passes strictly at $\lambda^3p$.

**Necessity.** For a vector $a$ with entries in $[-1,1]$ put
$R_H(a)=Z_H(axq)/Z_H(xq)$ with coordinatewise products.
Deletion gives
$$
 Z_U(xq)=Z_H(xq)(1-xq_iR_H(w_i)),\qquad H=U-i.
$$
The log ratio retains each monomial of $L_H$ with multiplier
$1-a^\nu\ge0$. A pass at $p$ gives strict passes on all smaller
positive scales and convergence there. By monotonicity up to that
boundary, $q_iR_{V-i}(w_i)$ at $x=1$ is at most $\lambda$.
The full log difference is then at most $\log(1/\delta)\le M$.
Truncation can only decrease it.

**Sufficiency.** We must establish positivity without presuming
convergence. Consider every multiplier $\sigma\in\{-1,0,1\}^U$.
Choose $i$ with $\sigma_i\ne1$, set $b=-\sigma_i$ and write
$\sigma'$ for the restriction to $H=U-i$. For weights in
$\{-1,0,1\}$ take $\tau=w_i$. Otherwise take independent signs of
means $w_{ij}$. Multiaffine interpolation and deletion give
$$
 R_U(\sigma)=
 \frac{R_H(\sigma')+b xq_i\,\mathbb E R_H(\sigma'\tau)}
      {1-xq_i\,\mathbb E R_H(\tau)}.
$$
At a positive denominator this is increasing in every child ratio.

Write $P_U(a)=[\log R_U(a)]_{\le k}$ and define
$$
 D=P_U(\sigma)-P_H(\sigma'),\qquad A_\tau=P_H(\tau),\qquad
 C_\tau=P_H(\sigma'\tau)-P_H(\sigma').
$$
Coefficientwise $0\le D\le2B_i$, since all terms missing $i$ cancel.
The absolute coefficients of $C_\tau$ are bounded by $A_\tau$ by
the multiplier rule, and $A_\tau\le2\sum_{j\sim i} B_j$. Thus the
number of changed signs away from the deleted site never enters
the estimate.

Divide the cross-multiplied recursion by $R_H(\sigma')$. Since
truncating logarithms preserves equality through order $k$,
$$
 e^D-1=xq_i\,\mathbb E(e^{D+A_\tau}+b e^{C_\tau})
                     \pmod{x^{k+1}} .
$$
The left side has nonnegative coefficients. Inside the expectation
the absolute coefficient sum is bounded by $2e^{2(\Delta+1)M}$.
Consequently at $x=\lambda$ its tail starting at degree $k$ costs
at most $\delta$. With $F$ the expectation evaluated there, $F\ge1$,
so $e^{D(\lambda)}-1\ge\lambda q_i(F-\delta)\ge\lambda^2 q_i F$.

Set $T_U(a)=\exp(P_U(a)|_{x=\lambda})$. Rearranging,
$$
 T_U(\sigma)(1-\lambda^2 q_i\,\mathbb E T_H(\tau))
 \ge T_H(\sigma')+b\lambda^2 q_i\,\mathbb E T_H(\sigma'\tau).
$$
The right side is positive. Inductively $T_H$ bounds all exact child
ratios at $\lambda^2q=\lambda^3p$. Replacing child bounds by these
ratios only increases the denominator and decreases the numerator.
This proves positivity by deletion and the new ratio bound by the
recursion. The all-ones ratio is identically one. Finally every term
touching $i$ through order $k$ has connected support within its
radius-$(k-1)$ ball, proving the locality claim.

## Algorithm and other applications

Enumerate connected sets of size at most $k$ by adjoining neighbours.
A depth-first walk on a spanning tree bounds their number by
$n(1+\Delta)^{2k}$. Compute $L_S(xq)$ by formal division of
$-Z'_S$ by $Z_S$ and integration. Subtract contributions assigned
to smaller connected subsets to retain exactly support $S$.
Add this series to every vertex in $S$. The arithmetic cost is
$n(2+\Delta)^{O(k)}$. Fixed degree and slack bound both the number
of inputs per root and the orders of the rational operations.

For uniform colour PPT and desired width $0<\varepsilon<1$, a
maximum-degree vertex induces a star. If
$\varepsilon((1+\varepsilon)/(1-\varepsilon))^\Delta\ge1$,
return $[0,\varepsilon]$ by the star sum. Otherwise the degree
is bounded in terms of the error alone. Set $\delta=\varepsilon/6$.
Bisect $[a,b]=[0,1]$, raising $a$ on acceptance at the midpoint and
lowering $b$ on rejection. The invariant is
$\lambda^3a\le t_*\le b$. Stop at $b-a\le\varepsilon/2$ and return
$[\lambda^3a,b]$. Width is at most $\varepsilon/2+3\delta$.

With zero edge weights this gives a bounded-degree fixed-slack
membership test for Shearer's region, including nonuniform inputs.
[Harvey, Srivastava and Vondrák](https://arxiv.org/abs/1608.02282)
distinguish approximate membership from approximating a value with
a zero-free promise and give a subexponential membership algorithm
on general graphs. The star shortcut here uses uniform coherence.

### Earlier stopping on a particular input

For interactions $-1,0$, take any order $j$ and form $B_i$ through
that order and $A_i=[\log R_{V-i}(w_i)]_{\le j}$. Both $D+A_\tau$
and the absolute coefficients of $C_\tau$ are bounded by $2B_i+A_i$.
If twice the tail from degree $j$ of $\exp(2B_i+A_i)$ at one costs
at most $\delta$ everywhere, the proof works at $x=1$, certifying
$\lambda q$. Conversely if the partial sum for $xq_i R_{V-i}(w_i)$
reaches one at $x=1$, $p$ fails. The log difference through order
$j+1$ gives both quantities by deletion. The implementation bounds
an exponential at a nonnegative argument at most $2j$ by its series
through $4j$ plus one further copy of the last term. At larger
arguments it defers acceptance. Narrow graphs can use exact
[variable elimination](graph_ppt.py) instead.

## A common interval for full separability and PPT

Let every radius-$h$ ball be an induced tree, $h\ge1$. Denote by $b_h$
the minimum colour-PPT threshold of these trees. Then
$$
 b_h-36/h^2\le t_{\rm full}\le t_{\rm colours}\le t_{\rm PPT}\le b_h.
$$
This estimate needs no conjecture about the graph. We give a
construction with site-dependent coherences as well.

### A directed sufficient condition

For every directed edge and an extra root copy $i\to *$ at each
site, suppose there are $0\le x_{i\to j}<1$ with
$$
 t_i\prod_{k\sim i,\, k\ne j} r(x_{k\to i})\le x_{i\to j},
 \qquad r(x)=(1+x)/(1-x).
$$
Then the state is fully separable. The root uses all neighbours.

Use a connected-set comparison as in [Kiani](https://arxiv.org/abs/2609.30149).
For graph stabilizers the adjacency in this comparison can be the
graph itself since overlaps at distance two only use Z. With $c(S)$
the number of components, put $Q(U)=\sum_{S\subseteq U}(-1)^{c(S)}t_S$.
This scalar differs from the squarefree operator. In the product
columns $\prod_C(I+K_C)$ over components of $S$, the coefficient
for the unnormalized state is $t_S Q(V\setminus N[S])$. Indeed,
expanding $K_C=(I+K_C)-I$ drops only whole components.

Induct on $U$ to prove positivity and bound $1-Q(U)/Q(U-i)$ by
$x_{i\to j}$ when $j$ is absent or the root symbol. The left side is
$$
 \sum_{i\in C\subseteq U,\ C\ {\rm connected}}
 t_C\,Q(U\setminus N[C])/Q(U-i).
$$
Explore from $i$ in a fixed order. Inspect unseen neighbours of each
active vertex $u$, marking a child $v$ active exactly when it belongs
to $C$. Delete it upon inspection. Its parent is absent, so the
deletion costs at most $1/(1-x_{v\to u})$. This deletes precisely
the required sites. Charge each active vertex its coherence.

These records identify $C$ and embed in the tree of walks with no
immediate reversals. Include all skipped forward neighbours as
inactive children at cost at least one. Sum over all records in
this tree through depth $|U|$. At a child $v$ of $u$, stopping costs
one and continuing at most $x_{v\to u}$ before deletion. With the
common charge the sum is at most $r(x_{v\to u})$. Applying the
directed bound recursively proves the claim at the root, giving
positive $Q(U)$.

### Averaging finite iterates

Start with $x^0_{i\to j}=p_i$ and iterate the left side of the
directed inequality at $p$ through depth $h$. For $p<b_h$ these
messages stay strictly below one by elimination on the tree balls.
Averaging signs outside each ball gives the upper bound. More generally
the following construction needs only the strict finite iterates.

Write $a_s=\min(s+1,h-s)$, $W=\sum_{s=0}^{h-1}a_s^2$,
$w_s=a_s^2/W$ and $\bar x=\sum_s w_s x^s$. Suppress the arc subscript
on one outgoing message. By convexity of $\log r$,
$$
 \log p_i+\sum_{k\sim i,\,k\ne j}\log r(\bar x_{k\to i})
 \le\sum_s w_s\log x^{s+1}.
$$
For $s<h-1$ use $\log y\le y-1$ at
$y=w_{s+1}x^{s+1}/(w_s\bar x)$. The linear terms sum to
$w_{h-1}-w_0 x^0/\bar x$. The final log ratio is at most
$\log(1/\bar x)$. Since $w_0=w_{h-1}$ and $1-u\le-\log u$ at
$u=p_i/\bar x$, this gives
$$
 \sum_s w_s\log(x^{s+1}/\bar x)
 \le\sum_{s<h-1}w_s\log(w_s/w_{s+1})+\log(1/p_i)/W.
$$
By reflection $W$ times the first sum is
$\sum_{s<h-1}(a_s^2-a_{s+1}^2)\log(a_s/a_{s+1})$.
Each term is at most three by $(2b+1)\log(1+1/b)\le3$ for $b\ge1$.
Hence the averaged messages certify
$t_i=p_i^{1+1/W}\exp(-3(h-1)/W)$. Zero sites remain zero.
The loss is at most $(3(h-1)+1/e)/W\le36/h^2$ by $W\ge h^3/12$.
Taking the uniform limit up to $b_h$ proves the common interval.

For rational computation divide each averaged message by the product
of incoming ratios, taking minima per site. This gives at least the
same guarantee. Bisection for $m$ steps and one final averaging give
width at most $36/h^2+2^{-m}$ in $O(mh(n+|E|))$ arithmetic operations
given the tree-ball promise. On a cycle the smallest message along an
orientation forces $t\le\max_x x/r(x)=3-2\sqrt2$. The exact
[ring threshold](ring-dephasing.md) at order $2h+2$ exceeds this by
order $h^{-2}$. This shows the rate limitation for this particular
certificate. It does not show a gap between the physical thresholds.

## Formalization

Written proofs without Lean formalization. The algorithms are
[local_threshold.py](local_threshold.py) and [tree_window.py](tree_window.py).
The former has a large worst-case dependence on inverse accuracy.
The latter can have large exact fractions on branching computation trees.

[Log tests](local_threshold_check.py) check against independent series
and signed corners. [Tree tests](tree_window_check.py) verify complete
product expansions, uniform intervals and the tree-ball premise.

```sh
python3 -B Applications/QuantumChannels/algorithms/local_threshold_check.py
python3 -B Applications/QuantumChannels/algorithms/tree_window_check.py
```
