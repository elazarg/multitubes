# When many rings share an edge

Take an edge $uv$ and any number of internally disjoint paths
$u-X_i-v$. Each $X_i$ is a list of $m_i\ge2$ internal vertices,
with $m_i$ even. Call the cycle consisting of one such path and
$uv$ a page. The pages can have different lengths. Start in the
controlled-Z graph state and independently retain a fraction
$t_j\in[0,1]$ of each qubit's coherence under Z dephasing.

**Theorem.** The state is fully separable if and only if its partial
transpose on one color is positive semidefinite (PPT). The decision
takes linearly many arithmetic operations. The proof gives an explicit
positive decomposition, whose enumeration can take exponential time.

This includes the [even ring](ring-dephasing.md) and the
[domino](domino-dephasing.md). The number of independent cycles
through one edge is unbounded. The result concerns a family in
[Kay's graph-state questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php).
The general bipartite question remains open.

The difficulty with adding a page is that it changes many terms in
a separable decomposition at once. We will bound all the corrections
to any given term by the change in two endpoint ratios on paths.

## The decision rule

Write $t_S=\prod_{j\in S}t_j$, $h_S=(-1)^{|S|+e(S)}$, with $e(S)$
the internal edge count, and $Z(W)=\sum_{S\subseteq W}h_S t_S$.
For a page interior $X$, write $F,L,H,D$ for its sum with no signs
reversed, the first sign reversed, the last reversed, or both reversed.
Set $\alpha=L/F$, $\beta=H/F$, $\gamma=D/F$ when $F>0$.
With $x=t_u,y=t_v$, the test for strict interiors is

$$
 \boxed{\quad x\prod_i\alpha_i+y\prod_i\beta_i+
                  xy\prod_i\gamma_i\le1 .\quad}                 \tag{1}
$$

First check each interior path for PPT. When its spectrum is strictly
positive, (1) follows by separating the four choices of endpoints
in $Z(V)$ and dividing by $\prod F_i$. It suffices by the
[boundary test](ppt-boundary.md), since it also implies the two
one-endpoint inequalities. A zero coherence cuts a path. A singular
passing component forces any adjacent endpoint to zero and can then
be discarded. The [path scan and transfer matrices](ring-dephasing.md#an-exact-threshold-and-the-cost-of-closing-a-path)
give all four sums in linear time.

For example, with $r$ square pages at uniform coherence $t$, the
inequality up to the first zero becomes

$$
 2t(1+t^2)^r+t^2(1+2t-t^2)^r\le(1-2t-t^2)^r.
$$

The products in (1) suffice to **decide** PPT. The rest of the proof
shows why passing this test guarantees full separability.

## The decomposition

Let $K_j=X_j^{\rm Pauli}\prod_{k\sim j}Z_k^{\rm Pauli}$ and
$K_T=\prod_{j\in T}K_j$. We have $2^{|V|}\rho=\sum_T t_T K_T$.
The [stabilizer spectrum argument](ring-dephasing.md#the-signed-partition-sum)
gives the following facts under PPT.

* Every induced sum with any choice of reversed signs is nonnegative.
  Reversing one more sign can only increase the sum. Indeed, the
  increase is twice the site's coherence times a signed deletion sum.
* We may assume every such sum is strictly positive. Replacing all
  coherences by $\lambda t_j$, $0<\lambda<1$, averages the sign
  variants with positive weights. The coefficients below are
  polynomials, so their signs persist as $\lambda$ tends to one.

For each support $T$ construct $P_T$ as a product over the connected
components $C$ of $G[T]$. Ordinarily take $I+K_C$. There is one
exception. When $C$ contains both endpoints and an **odd** number of
complete pages, let $A$ be the endpoints and all those complete
interiors. Split $A$ into its colors. Add the hanging tails in $C$
to the same part as their attachment vertex. For the resulting
two parts $B_1,B_2$ take

$$
                  (I-h_{B_1}K_{B_1})(I-h_{B_2}K_{B_2}).
$$

The crossing degrees are two inside the pages and one plus the
number of complete pages at the endpoints. They are even everywhere.
Thus the opposite factor contributes no Pauli $Z$ on a selected
site. On outside sites the factors use only $Z$ or the identity.
Distinct components are compatible for the same reason. Each $P_T$
is positive and diagonal in a product basis. Both parts are forests
with equally many components, one per core vertex of that color,
so the leading coefficient of $K_T$ is one.

We prove that in $2^{|V|}\rho=\sum_S w_S P_S$ every $w_S\ge0$.
Write $R=V\setminus(S\cup N(S))$. The **baseline** for $w_S$ is
$t_S Z(R)$. The additional contributions are indexed by $T\supseteq S$
with an exceptional core $A$ as above. Put $I_A=S\cap A$. Require

1. $I_A$ is nonempty and lies in one color of $A$.
2. Every edge between $S$ and $T\setminus S$ lies inside $A$.

With $J=T\setminus(A\cup S)$, the additional contribution is

$$
                t_T(-1)^{|I_A|} h_J(-1)^{e(J,A)},              \tag{2}
$$

where $e(J,A)$ counts edges between the two sets.

To see this, expand $K_T$ component by component. An ordinary component
gives $P_C-I$ with $h_C=-1$ since its cycle rank is even. In an
exceptional component,

$$
 K_C=P_C-I+h_{B_1}K_{B_1}+h_{B_2}K_{B_2}.
$$

Each $h_B K_B$ expands as $\prod_{Q}(I-P_Q)$ over its tree components.
The total constant is therefore $+1=h_C$. Keeping or dropping whole
components now gives exactly the baseline. A nonconstant choice from
one part keeps one tree for each selected core vertex and has sign
$(-1)^{|I_A|}$. A dropped tail contributes sign $+1$ because it is
a tree attached by one edge. A dropped detached component contributes
$-1$. These are precisely the signs in (2).

## Path estimates

We need a quantitative comparison between a path and a subset of it.
For a retained subset of an interior $X$ use primes $F',L',H',D'$
and $\alpha',\beta',\gamma'$. Reverse a sign only if the corresponding
**original** endpoint of $X$ remains. On the empty set all sums are
one. Write $t_X$ for the product along the path.

**First estimate.** For a nonempty path of length $m$ in vertices,

$$
                  LH-FD=2^{m+1}t_X .                           \tag{3}
$$

At one vertex flipping both ends cancels. Prepending a vertex of
coherence $b$ replaces $(F,L,H,D)$ by
$(F-bL,F+bL,H-bD,H+bD)$, proving (3). In particular, for a whole
page interior,

$$
              (D+t_X)/F\le\alpha\beta .
$$

When a vertex is missing from $X$, the two ends are separated or
absent and $\gamma'=\alpha'\beta'$.

**Second estimate.** Each of $\alpha,\beta,\gamma$ is at least its
primed counterpart. For $\beta$ only the final run matters. Prepending
a vertex of coherence $b$ to a nonempty run $P$ raises its last-end
ratio by

$$
          \frac{b(L_P H_P-F_P D_P)}{F_P(F_P-bL_P)}
                  \ \ge\ \frac{b\,t_P}{F_P}.                  \tag{4}
$$

Here $F_P-bL_P\le1$ by successive deletion. Starting with an empty
run the increase is $2b/(1-b)\ge b$. Reflection handles $\alpha$.

For $\gamma$, if an endpoint is missing use the one-end estimate
and monotonicity under flipping one more sign. Otherwise fill the
gaps one vertex at a time. Before inserting a vertex let $E$ denote
the two end flips and $N$ the flips at its present neighbors. Write
$Z_B$ for the current sum with flip set $B$. Then

$$
              Z_E Z_N\ge Z_\varnothing Z_{E\triangle N}.
$$

Indeed the components are paths. In a component touched by both
sets the flips are at opposite ends, possibly the same vertex,
so (3) applies. Other components give equality. Thus inserting the
vertex changes $Z_E/Z_\varnothing$ to
$(Z_E-bZ_{E\triangle N})/(Z_\varnothing-bZ_N)$, which is no smaller.

**Third estimate.** Pick a nonempty set $M$ of odd positions in
$X$ numbered from one at $u$. Delete $M$ and its path neighbors.
We may also delete the first position. Denote the remainder by $X'$.
Then

$$
               \frac{t_{X\setminus M}}{F'}\le\beta-\beta'.     \tag{5}
$$

The same bound holds for a set of even positions **including position
zero** (the external $u$), provided the last position is unselected.
In this version the first position is deleted and the numerator
uses internal vertices only. If the last position is selected in
this second version, the left side is at most one.

Here are the details. Each gap of unselected vertices between two
picks loses its first and last vertices, possibly the same vertex.
For a retained run $P$ adjoining a deleted neighbor $b$ at one end
gives $F_P\ge bL_P\ge b\,t_P$ in the corresponding order. The
second inequality follows by iterating $L_{aP}=F_P+aL_P$.
Unused factors are at most one. The same argument applies to a
prefix before the first pick, using its right neighbor. Empty runs
cost at most one. For the suffix after the last pick, the first
vertex $b$ is deleted and the remaining run $P$ reaches the last
position. All preceding gaps have already been paid for, leaving
at most $b\,t_P/F_P$. Apply (4) and extend to the whole path.
When the pick itself was last there is no suffix to pay for.

## Why the corrections fit

Fix $S$ and write $S_i=S\cap X_i$, $X'_i=R\cap X_i$.
We compare the sum of absolute values **after summing (2) over
incomplete interiors for each fixed set of complete pages**.
Factor out $t_S\prod_i F'_i$ throughout. This is polynomial
factorization and needs no division by a possibly zero $t_S$.

A complete page contributes $a_i=t_{X_i\setminus S_i}/F'_i$.
An incomplete page is forbidden if a selected interior site touches
an unselected terminal. Otherwise its remaining free sites are a
subset of $X'_i$, with signs flipped next to the unselected terminals
by (2). Exclude the choice that completes the page. That choice is
possible only if both terminals and the entire interior are outside
$S$, since a full path cannot cross from $S$ to its complement under
condition 2. In that case its signed monomial is $-t_{X_i}$, so
excluding it **adds** $t_{X_i}$ to the signed sum.

**Both terminals selected.** No correction can use both colors.

**Only $u$ selected.** The normalized baseline is one. A complete
page requires all selected positions in it to be even. If the last
position is selected the page must be complete, and $a_i\le1$ by
the third estimate. Otherwise the incomplete option costs $\beta'_i$
and any allowed complete option costs at most $\beta_i-\beta'_i$
by (5), using position zero. Thus even dropping the odd-parity
restriction, all corrections together cost at most $y\prod_i\beta_i$.
This is at most one by deleting $u$ in the PPT test. Reflection
covers the other terminal.

**Neither selected.** Set

$$
 U=x\prod_i\alpha'_i,\quad V=y\prod_i\beta'_i,\qquad
 U_0=x\prod_i\alpha_i,\quad V_0=y\prod_i\beta_i .
$$

Every incomplete page costs at most $\alpha'_i\beta'_i$.
For $S_i\ne\varnothing$ this is the separated-end identity, and
for $S_i=\varnothing$ it follows from (3) including the excluded
full monomial. On a page with $S_i=\varnothing$ the **sum** of
both options is at most $\alpha_i\beta_i$, since
$(D_i+2t_{X_i})/F_i\le\alpha_i\beta_i$ by (3).

Group corrections by the color of $I_A$. For odd positions, at least
one complete page must have $S_i\ne\varnothing$. On each such eligible
page (5) gives

$$
  \frac{a_i}{\alpha'_i\beta'_i}\le\frac{\beta_i}{\beta'_i}-1
$$

since $\alpha'_i\ge1$. Summing over nonempty choices of those pages
and allowing both options on empty pages bounds the total as follows.
An empty $S_i$ gives $X'_i=X_i$, so $\beta_i/\beta'_i=1$ there.
Ineligible pages may be included in the upper bound because every
ratio is at least one. The bound is

$$
 xy\prod_i(\alpha'_i\beta'_i)
       \left(\prod_i\frac{\beta_i}{\beta'_i}-1\right)
       =U(V_0-V).
$$

Reflection gives $V(U_0-U)$ for even positions. Both $U_0,V_0\le1$.

If both terminals lie in $R$, the normalized baseline is
$1-U-V-xy\prod_i\gamma'_i$. By (1) and the second estimate it
is at least $(U_0-U)+(V_0-V)$, which covers both groups.
If $u$ is absent from $R$, a first position belongs to $S$.
Its page must be complete, so only the odd group can occur.
With $v$ present the baseline $1-V$ covers it. The other endpoint
case follows by reflection. If neither terminal remains in $R$,
both colors would be forced and no correction is possible.

Thus all weights are nonnegative, proving full separability.
The converse holds for any mixture of product states. $\square$

## How much coherence survives as the graph grows?

Suppose all sites have the same coherence. Let $t_*$ be the largest
value giving a fully separable state. Lengthening any page by two
vertices **strictly lowers** $t_*$. Adding a page also strictly lowers
it. With $r$ pages, uniformly over all choices of their lengths,

$$
 2r t_* = \log r-\log\log r+\log(2(\sqrt2-1))+o(1)
                     \quad(r\to\infty).                       \tag{6}
$$

The noise can therefore be strong enough to make an isolated ring
of any size separable while the whole graph remains entangled.

To see this, write $a_m=L/F=H/F$ and $g_m=D/F$ on a uniform interior
of $m$ vertices. As long as the path is strictly PPT,

$$
 a_0=1,\qquad a_m=\frac{1+t a_{m-1}}{1-t a_{m-1}},\qquad
 g_1=1,\qquad g_m=\frac{a_{m-1}+t g_{m-1}}{1-t a_{m-1}}
              \quad (m\ge2).
$$

These follow by prepending one site. At $t>0$, $a_m$ increases
strictly with $m$ by iteration of an increasing map. Then $g_m$
does too, starting with $g_2>1$. At the original threshold every
interior path is strict, by connectedness and strictness on proper
induced subgraphs, and (1) is tight. Indeed the threshold is positive
and less than one by the single-edge condition. If any longer path
ceases to be strict at this value, the enlarged graph cannot pass.
Otherwise the left side of (1) increases strictly. Adding a page
works the same way since its ratios exceed one. The separable interval
is closed and downward closed by local dephasing, proving strict loss.

At the threshold, $1\ge 2t_*\prod_i a_{m_i}\ge 2t_* e^{2rt_*}$,
using $a_m\ge(1+t)/(1-t)$. Thus $t_*=O(\log r/r)$.
For $t\le1/8$, $a_m\le2$ by induction, so the paths stay strict
and $a_m=1+2t+O(t^2)$ uniformly for $m\ge1$. For $m\ge2$ we have
$g_2\le g_m\le a_m^2$ by (3), hence $g_m=1+4t+O(t^2)$ uniformly.
Since $rt_*^2=o(1)$, putting $s=t_*e^{2rt_*}$ in the threshold
equation gives $1=2s+s^2+o(1)$, so $s\to\sqrt2-1$.
With $z=2rt_*$ this says
$z+\log z=\log r+\log(2(\sqrt2-1))+o(1)$.
First $z/\log r\to1$, and substituting back yields (6).
This is a threshold for full separability under the specified noise
model. No thermodynamic singularity is assumed.

## Sampling without enumeration

[The product-state sampler](parallel-sampler.md) draws from the
decomposition using linear arithmetic and storage and at most two
biased coin tosses per site. It contracts signed contributions to
prefix probabilities before making each random choice.

## Formalization

The proof is by Codex and has not been formalized in Lean.
The stabilizer and compatible-product approach follows
[Kay](https://arxiv.org/abs/1008.2316). The simultaneous page
inequalities are the step beyond an individual ring. Priority
relative to all later work has not been established.

## Checks

[Exact profile and decomposition](fused_rings.py) ·
[Independent checks](fused_rings_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/fused_rings_check.py
```

`profile` takes lists of internal coherences only. Its result tests
endpoint values with `accepts` and composes by multiplication.
`coefficients` uses vertex order $u,v,X_1,\ldots,X_r$. The checker
compares sparse symbolic inversion with (2), checks local Pauli
compatibility, reconstructs rational examples and compares the
linear test against general partial-transpose elimination.
