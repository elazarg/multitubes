# A connected zero-sum test for shared qubits

Use the [hub notation](hubxor.md). Assume the background state
is interior to the fully separable cone and all induced
squarefree operators on the background $H$ are fully separable.
Keep one nonempty selection of hubs. Label each background
vertex by the binary word listing its neighbours among the
selected hubs. Thus $T$ is the set of odd-weight labels and
$B=H-T$. The following test is independent of the noise parameters.

1. In any current component, restrict the hub masks to this
   component. If a nonempty mask is the binary sum of some of
   the others, delete its entire support from the component.
   Repeat as desired. The labels on surviving sites do not change.
2. For each connected induced set $W$ left with $W\cap T$
   nonempty, sum the labels in $W\cap T$ over the binary field.
   Require that sum to lie **outside** the span of the labels in
   $W\cap B$.

**Theorem.** Success gives
$$
 L\le C(1)\le\prod_h R_{A_h}^H.                              \tag{1}
$$
This is the one-copy bound for the pair of computational words
flipping all selected hubs. Thus these flips add no constraints
to the [closed region of exponential rates](hubcost.md) beyond
the colour test. The conclusion holds for any successful order.

For example, the second step passes whenever the odd labels are
independent modulo the span of the even labels. Connectivity
permits repetitions too. Take a path of odd labels and insert as
many zero labels between them as desired. Give the odd labels unit
vectors, repeating a given vector only when a vector occurring
exactly once separates the two occurrences. Every interval with
a repeated vector then contains a unique vector. More generally,
if all nonzero labels are unit vectors and deleting the sites
whose labels occur exactly once leaves each component meeting at most one other contact
site, the same test works on an arbitrary graph. There need be
no linear dependence among the nonempty hub masks.

The [component test](hubcontacts.md) strictly extends the
pass criterion and takes just one component search per hub.
The logarithm estimate below additionally quantifies a loss
by the degree of the first offending connected set.

## Which terms consume the diagonal?

Scale the coherences on $T$ by individual variables $z_i$ and put
$$
 D=\log(Z_B/Z_H(z)),\qquad r(z)=Z_H(-_T z)/Z_B.
$$
Write $a=Z_H/Z_B$ and $r=r(1)$ at the actual coherences.
Use the [signed logarithm](signed-log.md) at full precision,
including repeated powers on $B$. Its nonnegative monomials
have connected support. The series $D$ retains those meeting
$T$. Let $E$ be the sum of terms of $D$ with **even** total
degree in $T$ and each exponent on $T$ at most one. In
squarefree variables on $T$,
$$
                       e^D=r(z)e^{2E}.
$$
The [contact expansion](hubxor.md#linear-dependencies-can-pay-for-all-the-contacts)
gives an absolute signal cost $q$ bounded by the sum of the
squarefree coefficients of $e^D$. For each monomial in $e^{2E}$
the remaining sum from $r(z)$ evaluates $r$ with the sites of
that monomial erased. This is at most $r$, since restoring any
reversed site adds its coherence times a positive signed sum
divided by $Z_B$. This also works if $T$ contains edges.
Consequently $q\le r\exp(2E(1))$.

The induced squarefree hypothesis gives the sharp sign
comparison on $B$. In the list argument of the contact expansion
replace $(R^B_{A(j)})^2$ by $R^B_{A(j)}$, and use the common
factor $\prod_h (R^B_{A_h})^{1/2}$, sufficient by balance.
Thus
$$
 C(1)\le\frac r a\exp(2E(1))\prod_h(R^B_{A_h})^{1/2}.       \tag{2}
$$

## Paying for zero sums

For each monomial of the full negative logarithm, sum its labels
with multiplicities modulo two, and let $w$ be the number of
ones of this word. The parity of $w$ equals the parity of its
degree on $T$. In the logarithm of the right side of (1) its
multiplier is $2w$. Subtract the log of the upper bound (2).
The multiplier left is

* $w$ if the support misses $T$,
* $2w-2$ for odd degree in $T$ or membership in $E$,
* $2w$ otherwise.

The only negative multiplier is $-2$ for a term of $E$ with
zero word. For $w\ge2$ the multiplier is at least two.

At a deletion let $U$ be the mask removed in its current
component $F$. Consider terms supported in $F$ meeting $U$.
Those odd on $U$ have $w\ge2$, since an odd value in this
coordinate forces an odd value in at least one other summand
of the mask relation. Those even on $U$ have total weight
at most that of the odd ones. Indeed the difference of odd
minus even weights is
$$
             \log(Z_F(-_U t)/Z_{F-U}(t))\ge0
$$
by the same restoration argument. Thus the net contribution
is nonnegative. Each connected support is charged only at
its first deletion.

In the remaining graph every zero-word term of $E$ would
violate step 2, using its support and the vertices with odd
exponents in $B$. This proves the theorem. Even on failure
the factor lost in (1) is at most $\exp(2N)$, where $N$ is
the sum of the remaining zero-word terms in $E$. If the
smallest offending set meets $T$ in $d$ sites, multiplying
all coherences on $T$ by $s\in[0,1]$ bounds this loss by
$\exp(2s^d N)$ with $N$ evaluated before scaling.
With just one hub the test fails whenever two contacts lie
in the same component.

## Which flips can be tight?

Assume the test succeeds and all background coherences are
positive. Then $L=\prod_h R_{A_h}^H$ exactly when each background
component has at most one edge to the selected hubs. Otherwise
even $C(1)$ is strictly smaller than this product.

Indeed any deletion gives strict surplus, since restoring a
nonempty mask strictly increases the sign-reversed sum. Without
deletions, suppose two hub masks meet the same component.
There is a sum of vertex labels of weight at least two there.
Either one label already has that weight or we add two different
unit labels. Give the chosen sites multiplicity one and the
rest of the component multiplicity two. This connected support
has strictly positive logarithmic coefficient and multiplier
at least two. Finally a component meeting just one hub cannot
meet it twice. A shortest path between two of its contact sites
would violate the connected test.

Conversely suppose each component has at most one incident edge
to the selected hubs. Compress their two constant computational
words to a single qubit, killing all other words. This maps every
product to a product up to scale. Applied to the pair problem
on $k$ repetitions it gives the one-hub graph at coherence
$1/C(k)$ with the union of the contacts. Recolour each component
to put that contact opposite the new hub. The colour test then
requires $C(k)\ge(\prod_h R_{A_h}^H)^k$, since the sign ratios
factor over components. This proves equality.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hubsyndrome_check.py` with assertions enabled for
exact checks of the one-copy bound on 5,084 direct successes
and 116 additional successes of the deletion rule. The checker
performs 3,386 deletions in all.
