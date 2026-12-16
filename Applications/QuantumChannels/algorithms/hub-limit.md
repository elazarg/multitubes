# The leading constants for repeated backgrounds

The [repetition formula](hubcost.md) gives exponential rates.
It leaves open the size of the prefactors. For example, if
several hub coherences can scale as $r_i^{-k}$, may we give
each of them half that value? The answer depends on which
hubs meet the same connected component, even when their
neighbourhoods are disjoint.

Use a fixed bipartite graph with **no edges between hubs**.
The background $H$ may have edges. Give it fixed positive
coherences and assume its state is interior to the fully
separable cone. Take $k$ independent copies sharing only the
hubs. Let $A_i$ be the background neighbours of hub $i$ and put
$$
     r_i=R_{A_i}^H,\qquad t_i=x_i/r_i^k,\qquad
     r_S=\prod_{i\in S}r_i,\quad x_S=\prod_{i\in S}x_i .
$$
Join two hubs in a graph $F$ if they touch the same connected
component of $H$. For each set $U$ of hubs put
$$
             I_U(x)=\sum_{S\subseteq U,\ S\text{ independent in }F}
                              (-1)^{|S|}x_S .
$$
A pass means nonnegativity on every $U$, including the empty
set. This defines Shearer's region. When $H$ is edgeless the
[shared-neighbour construction](colour-overlap.md) already
gives this limit and [eventual exactness](overlap-frame.md).

**Theorem.** Suppose every hub on its own is fully separable
at coherence $1/r_i$ on one copy. For each connected set $S$
of at least two hubs in $F$, suppose the [pair cost](hubcost.md)
has $L_S<r_S$. Then the colour-PPT region and the full-separability
region in $x$ both converge to the pass region of $I$ with
exponentially small **relative** error, uniformly in all directions.

In particular if every hub meets every background component
at most once and the induced squarefree operators of $H$ are
separable, the theorem applies. This follows from the
[component test](hubcontacts.md) for all selections. More
generally, verify the singleton conditions separately. It
suffices to check that test on each pair of hubs meeting a
common component, restricting the test to that component.
Indeed on each component touched by several selected hubs
adding more selected hubs can only shrink the exclusive sets
and the untouched graph. On a component touched by just one
selected hub use its singleton preparation, which follows
by the [multiplication rule](marked-capacity.md) and the
individual colour upper bounds. Tensor these lists over
components, repeating a singleton list's diagonal entry for
all words with the same bit. At least one component gives
strict savings for each connected nonsingleton selection.

For example take a path with seven vertices and attach one
hub at positions one and five, another at three and seven.
The singleton graphs are cycles with tails, and the two
contact sets interleave. Here the limiting region is
$x_1+x_2\le1$. More generally a connected background touched
by every hub gives $\sum_i x_i\le1$ under the hypotheses.
With separate components one obtains the entire independence
polynomial. Even an arbitrary graph $F$ can be represented
by a separate background edge per pair in $F$, with its
endpoints attached to the corresponding hubs when the hub
colours allow it, or a three-vertex path for hubs of the
same colour.

## Explicit bounds

For each connected $S$ with $|S|\ge2$ put
$$
 p_S=(R^H_{\triangle_{i\in S} A_i}/r_S)^k,\qquad
 m_S=2^{|S|-1} C_S(k)/r_S^k .
$$
Upper bounds on $C_S(k)$ may replace the exact costs. In
particular any one-copy list of cost $c_S$ works with $c_S^k$.
Define
$$
 \delta=\max_i\sum_{S\ni i}2^{|S|-1}p_S,\qquad
 \eta=\max_i\sum_{S\ni i}m_S
$$
over these sets only. For $\delta<1/2$ we prove
$$
 \begin{aligned}
   \text{colour pass at } x &\Longrightarrow
             I\text{ passes at }(1-\delta)x,\\
   I\text{ passes at }x &\Longrightarrow
             \text{full separability at } x/(1+\eta).
 \end{aligned}                                                \tag{1}
$$
Both errors decay exponentially. For $\eta$ use the root
limit defining $L_S$. For $\delta$, the signed logarithm
gives submultiplicativity, strict when a component meets two
hubs. Indeed one can choose multiplicities on that component
odd on both masks. Take one common contact, or one from each
if disjoint, and give all other sites multiplicity two.
Connected support makes this log coefficient strictly positive.
Thus the ratio in $p_S$ is strictly below one.

## Two polynomials with connected weights

For a set $J$ write $\mathcal C(J)$ for the components of
$F[J]$. Give singletons weights $p_i=m_i=1$. Form
$$
 P_U=\sum_{J\subseteq U}x_J\prod_{S\in\mathcal C(J)}(-1)^{|S|}p_S,
 \qquad
 M_U=\sum_{J\subseteq U}x_J\prod_{S\in\mathcal C(J)}(-m_S).
$$
The colour test implies a pass of $P$ by retaining only the
hubs in $U$ and dividing the all-minus sum by $Z_H^k$.
Indeed distinct components of $F[J]$ use disjoint background
components, so their ratios multiply.

A pass of $M$ gives a product preparation. Choose a random
collection of connected sets, disjoint and pairwise nonadjacent.
Prescribe inclusion probability $\prod_S x_S m_S$ for any
such subcollection, zero for incompatible ones. For a collection
with union $J$ the probability of exactly this collection is
its inclusion probability times $M_{V(F)-N[J]}$, by
inclusion-exclusion. Here $N[J]$ is the closed neighbourhood in
$F$. Hence these are probabilities.

With $V_0$ the product of all background generator factors
dressed by hub controls, use the table
$$
                V_0\prod_{S\text{ chosen}}
                      (I+K_S/(r_S^k m_S)).
$$
For one chosen set, fix all outside hub bits. On its incident
background components the off-diagonal part pairs each word
with its complement. For any one such pair the cost definition
prepares the pair using a fraction $C_S(k)/(r_S^k m_S)$ of
each diagonal, after local bit swaps and sign conjugations.
Unused components can be traced out of the list. The
$2^{|S|-1}$ pairs fit by definition of $m_S$, including the
singleton by multiplying its threshold preparations. Distinct
chosen sets have disjoint incident components. The remaining
hubs are computational controls. Thus the whole table is
separable. Taking expectations gives every thermal coefficient
$t_J$ since the only compatible collection with union $J$ is
$\mathcal C(J)$. This proves sufficiency.

## Comparing deletion ratios

It suffices to consider strict passes, by shrinking the argument
slightly and using continuity. Shrinking averages over induced
restrictions with positive weight on the empty set.

In any of the three polynomials, terms using $i\in U$ can be
grouped by the component containing $i$. For $P$ this gives
$$
 P_{U-i}-P_U=x_i P_{U-N[i]}+
 \sum_{\substack{S\subseteq U,\ i\in S\\ S\text{ connected},\ |S|\ge2}}
        (-1)^{|S|+1} p_S x_S P_{U-N[S]} .
$$
The difference is at least $(1-\delta)x_i P_{U-N[i]}$.
Prove this simultaneously for all $i$ by induction on $|U|$.
After deleting $N[i]$, take the other vertices of a given $S$
in connected order from $i$. At each step the next vertex $j$
is already absent from the remaining set $A$. Apply induction
to $A+j$, which still omits $i$. Positivity gives
$x_j P_{A-N[j]}\le P_A/(1-\delta)\le2P_A$.
Thus each error term in absolute value costs at most
$2^{|S|-1}p_S x_i P_{U-N[i]}$, proving the bound.

Now $I_U((1-\delta)x)/I_{U-i}((1-\delta)x)\ge P_U(x)/P_{U-i}(x)$
by induction. Indeed divide the deletion differences by the
corresponding values on $U-i$. The comparison of
$P_{U-N[i]}/P_{U-i}$ with the analogous ratio for $I$ follows
by deleting the remaining neighbours one at a time on smaller
sets. This proves the first implication.

Similarly at $y=x/(1+\eta)$ prove
$M_U(y)/M_{U-i}(y)\ge I_U(x)/I_{U-i}(x)$. This time every
connected term in the deletion difference for $M$ is positive.
After division by $M_{U-i}$, induction bounds
$M_{U-N[S]}/M_{U-i}$ by the corresponding ratio for $I$.
The connected order argument for $I$ uses
$x_j I_{A-N[j]}\le I_A$ without the factor two. Thus the
total normalized difference is at most
$y_i(1+\eta) I_{U-N[i]}/I_{U-i}$. This proves (1).

At the limiting boundary these estimates alone do not decide
membership at a fixed finite $k$. They do decide eventual
membership in the interior and eventual failure outside.
For two opposite-colour hubs the [strict one-copy test](branch-slack.md)
can remove the entire undecided strip at a finite repetition count.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hub_limit_check.py` for rational checks of both
comparisons and the inclusion probabilities.
