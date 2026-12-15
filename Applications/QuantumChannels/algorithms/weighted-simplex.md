# Changing the simplex on the original graph

The weights in the [path construction](attenuated-paths.md)
also work without changing a single physical edge. We can
shrink the simplex until a difficult vertex admits a product
preparation, provided the physical state stays inside. We give
an exact test for this and a sufficient condition using just
the weights incident to each site. On the first example where
every choice of triangular cuts fails, changing a single weight
suffices for the entire thermal family.

## Nested simplices

Fix a bipartite graph on $n$ sites. Use weights $0<p_e\le1$ and write $Z_{p,U}$ for the weighted
polynomial on $U$. Write $Z_U$ without a weight for the original
polynomial. Put $b_p(U)=[z_U]1/Z_{p,U}$ and
$$
    \widehat Q_T(p)=\sum_{S\subseteq T} p(S)b_p(T-S) K_S
$$
using the ambient generators. Let $\mathcal S(p)$ be the convex
hull of these operators divided by $2^n b_p(T)$. For a vertex
$i$ outside $T$, abbreviate the product of the weights from
$i$ to $T$ by $p(T,i)$.

**Theorem.** These are simplices of states PPT on every cut.
If $0<q_e\le p_e$ on every edge then
$\mathcal S(q)\subseteq\mathcal S(p)$. For the physical state
with positive coherences $t$, membership in $\mathcal S(p)$ is
equivalent to the following test for every $T$. Delete $T$,
replace each remaining $t_i$ by $t_i/p(T,i)$, and require
the colour test to pass on the remaining graph.

**Proof.** For coefficients $v_S$ the unique expansion
$\sum_S v_S K_S=\sum_T a_T\widehat Q_T(p)$ is given by
$$
   a_T=\sum_{J\subseteq V-T} h_J p(J)\frac{v_{T\cup J}}{p(T\cup J)} .
$$
Divide the coefficient of $K_S$ by $p(S)$ and use reciprocal
convolution. The diagonal of the change of basis is positive.
For $v_S=q(S)b_q(U-S)$ on $S\subseteq U$ and zero elsewhere,
only $T\subseteq U$ contribute, with
$$
 a_T=\frac{q(T)}{p(T)}[z_{U-T}]
        \frac{Z_{q,U-T}(u z)}{Z_{q,U-T}(z)},\qquad
 u_i=\frac{q(T,i)}{p(T,i)}.
$$
These are nonnegative by the sign ratio inequality. Normalizing
by trace proves nesting. Taking the outer weights all one and
using the [original simplex](squarefree.md) proves the PPT claim.

For $v_S=t_S$ the formula becomes
$$
 a_T=\frac{t_T}{p(T)}
      Z_{V-T}\big((t_i/p(T,i))_{i\notin T}\big).
$$
Passing all the indicated tests therefore suffices. Conversely,
assume all $a_T\ge0$ and induct downwards on $|T|$.
Every proper induced subgraph of the boosted graph passes,
since deleting more sites in the test can only increase the
boosts, and one can dephase back. Its full all-minus value is
nonnegative by $a_T\ge0$. Reversing any one sign adds twice
the coherence times a signed sum on a proper subgraph, so all
signs pass. This also bounds every boosted coherence by one
by averaging over all the other signs. $\square$

In particular the admissible vectors $(-\log p_e)_e$ form a
convex set, by [geometric interpolation](signed-log.md) of the
boosted inputs. For completeness, at a strict pass the deletion
recursion for $-\log Z$ converges at the input. Induct on the
deleted graph and use $t_v Z_{G-v}(-_{N(v)}t)/Z_{G-v}(t)<1$
in the last scalar series. Conversely convergence gives strict
positivity at each signed corner by absolute convergence and
exponentiation. Apply Hölder's inequality to the nonnegative
series, first shrinking the inputs strictly and then taking limits.

## How far can the weights move?

For a connected bipartite graph with at least two sites and
a positive passing input, changing just one edge $ij$ has an
exact interval. Put $H=V-\{i,j\}$. The condition is
$$
   1\ge p_{ij}\ge
       \max\left(1-\frac{Z_{H+i}(t)}{Z_H(t)},
                 1-\frac{Z_{H+j}(t)}{Z_H(t)}\right).
$$
Here $H+i$ adds back vertex $i$. Strict deletion gives $Z_H>0$.
Only the tests deleting just $i$ or just $j$ need checking,
since further deletions inherit a pass. Deleting $j$ changes
the all-minus value to $Z_H+(Z_{H+i}-Z_H)/p_{ij}$.
To see why this single value suffices, increase $t_i$ from
its current value until a first zero.
At every pass the all-minus value is minimal. Its slope is
strictly negative by strict deletion on $H$. Thus it is
exactly this affine function that first reaches zero.
The other order gives the second bound. In particular, at
a threshold symmetric under exchanging the endpoints the
weight can be halved. Indeed
$Z_{H+i}+Z_{H+j}=Z_H+Z_V+t_i t_j Z_H(-_{N(i)\triangle N(j)}t)$,
where the sign mask is restricted to $H$, and $Z_V=0$.

**Corollary.** At a positive passing input with $t_i<1$,
any simultaneous changes satisfying
$$
          \prod_{j\sim i}p_{ij}\ge\frac{1-t_i}{1+t_i}
                 \qquad\text{for every }i
$$
keep the state in the simplex. In particular at common
coherence $t$ one may give every edge of a matching weight
$(1-t)/(1+t)$ and leave the rest at one.

**Proof.** Delete a vertex $i$. For any neighbour $j$, first
erase all edges from $i$ except $ij$. The colour test still
passes by edge deletion. Summing over the leaf $i$ with its
all-minus sign gives $1-t_i$ times the polynomial on the
remaining graph with $t_j$ multiplied by $(1+t_i)/(1-t_i)$,
for every choice of remaining signs. We may therefore spend
the whole logarithm of this factor on any one neighbour.
Geometric interpolation with the unboosted deletion permits
any nonnegative allocation with at most this total.
The product condition pays for the boosts $1/p_{ij}$.
Now delete the sites of $T$ successively. Previously boosted
coherences only increase the available factors. If a site
reaches one, it has no remaining neighbours by the two-site
test. The result is the required pass on $V-T$. $\square$

## Repairing a negative coordinate

Take the [eight-site obstruction](squarefree.md#a-limitation-at-arbitrarily-large-girth).
Its three original sites are $0,1,2$. Vertices $3,4$ join
$0$ to $1$, vertices $5,6$ join $0$ to $2$, and vertex $7$
joins $1$ to $2$. Put weight $p$ on the edge $\{1,7\}$ alone.
The coordinate for $S=\{0,1,2\}$ in the full triangular
expansion becomes
$$
                         1+2-4p .
$$
Indeed the four negative cycles use that edge and the two
positive ones avoid it. The complement of every contributing
selection is independent, so its reciprocal coefficient is
one. This holds for every choice of cuts.

Take $p=3/4$. Direct elimination on each nonempty induced graph
gives nonnegative coordinates throughout. For reproducibility,
on each connected positive support choose the nonempty proper
side of least binary mask giving even crossing degrees at every
site. Use the negative column on negative connected supports
and multiply over components. Starting with the coefficients
$p(S)b_p(T-S)$, in decreasing mask order subtract the current
coefficient at $S$ times its column. All $3^8-1$ coordinates
over nonempty $T$ are checked, including the empty selections.

The input $t=1/7$ passes. Directly summing on all 256
induced graphs gives $\min_U 7^8 Z_U(t)=78{,}912>0$.
These values suffice by induction on the number of sites,
using the sign reversal argument above. The sharp lower
bound for the one edge at this input is $4337/9191$.
The choice $3/4$ covers the entire thermal family. At any passing $t\ge1/7$ the product condition holds,
and below $1/7$ one can dephase from that point. This graph
was already known to have a different preparation. The gain
is that the very rule giving $-1$ on the original simplex
now works unchanged on a smaller one. On a general graph
the open step is to find admissible weights for which every
induced table admits a product preparation. A
[limit at a single root](rooted-weights.md) shows why this
would imply the full squarefree conjecture even if one only
needed to treat uniform noise.

## Formalization

Written proof without Lean verification. The [coordinate transform](weighted_simplex.py)
uses exact rationals. The [checker](weighted_simplex_check.py)
checks 3,969 nested coordinates on all bipartite blocks through
order six starting at order four, then verifies the example,
including the sharp lower bound and a weight below it.
Run `python3 -B weighted_simplex_check.py` in this directory.
