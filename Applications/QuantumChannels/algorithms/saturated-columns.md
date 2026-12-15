# Why a product basis has to adapt

A natural way to attack the squarefree conjecture is to pick
one separable table per nonempty selection $T$. Give it coefficient
one at $K_T$, keep every other selection inside $T$, and normalize
its identity coefficient to one. Invert this triangular basis once.
Could the right choices work at every passing input?

**Theorem.** There is a 15-site bipartite graph on which every
passing independent input has such a nonnegative expansion if the
basis may depend on the input. No fixed basis works, even just at
positive singular thresholds. This includes arbitrary fully
separable tables in the stated normalization. Three noise settings
force incompatible choices on one support of size twelve.

This obstruction goes beyond the [failure of the even-cut rule](squarefree.md#a-limitation-at-arbitrarily-large-girth).
The choice on a support can use the whole graph and can mix any
number of product preparations. The normalization matters. The
ordinary squarefree basis allows a larger identity coefficient and
escapes this restriction.

## What saturation forces

Work in the stabilizer coordinates with identity coefficient one,
so coefficients are expectations in the associated state. Call a
fully separable graph-diagonal table supported on subsets of $T$
with coefficient one at $K_T$ a saturated column on $T$.
Use identity for $T=\varnothing$. Write
$h_S=(-1)^{|S|+e(S)}$ and $\partial S$ for the set of sites
seeing $S$ oddly.

Every product in a preparation must attain expectation one on
$K_T$. Each local Pauli on $T$ is nonidentity, so its axis is
forced. Thus the only possible nonzero labels in the column are
$$
 \mathcal B_T=\{X\subseteq T:
   X\cap\partial(T-X)=(T-X)\cap\partial X=\varnothing\}.
$$
This is the binary Laplacian kernel of the induced graph on $T$.
Indeed the two conditions express sitewise commutation with $K_T$.
All strings in this group have common axes, using only identity
and $Z$ off $T$. Their expectations are a convex mixture of
characters of the group with value $+1$ on $T$, by simultaneous
measurement. Conversely each such character extended by zero
gives a saturated column, since its operator factors into
$I\pm K_X$ on independent generators in a common product basis.

At a singular passing input the all-minus functional
$\ell(K_S)=h_S$ vanishes. It is nonnegative on every separable
table, so every character used with positive weight has zero
evaluation. On the group $h$ is a character by local commutation,
hence we must exclude exactly that character.

## Three settings on the same graph

On the left take $a,b,x,y,z$. On the right put a site $o$ meeting
all five. For each $i\in\{x,y,z\}$ put two right sites with contacts
$ai,bi$, writing these sites as $a_i,b_i$. Finally for each pair
$i,j$ of the three indices add a right site $w_{ij}$ meeting $i,j$.
Let $T$ be all twelve sites other than the three $w$'s.

For the setting labelled $ij$ use
$$
\begin{aligned}
 D&=\{a_i,b_i,a_j,b_j\}, & S&=T-D,\\
 A&=\{a_i,a_j,w_{ij}\}, & B&=\{b_i,b_j,w_{ij}\}.
\end{aligned}
$$
Give $D\cup\{w_{ij}\}$ common coherence $p<1$ near one.
Temporarily set the other two $w$'s to zero. Increase the common
coherence on $S$ from zero to the first singular pass. It exists
at a positive value, since the five sites at $p$ are independent
and a two-site test eventually fails. These thresholds are limits
of positive singular passes by giving both zero sites small positive
coherences and again taking the first threshold. Indeed below the
old threshold all signed tests are strict, and dephasing the two
new sites back proves the upper bound.

In a nonnegative expansion no column using a zero site can occur.
Otherwise a maximal such support has a positive coefficient where
the target has zero. To contribute at $S$, the added sites must
have even incidence everywhere on $S$. Among the five available
sites these are exactly the even edge sets in the graph with
edges $ai,aj,bi,bj,ij$. Hence the only possible leading supports are
$$
                      S,\qquad S\cup A,\qquad S\cup B,\qquad T .
$$
The last three are incomparable. Each receives exactly its own
target weight since a larger support contributing there must also occur on this
list. Indeed the additional edges give even incidence at
every left vertex.

For $U=A,B$ the group on $S\cup U$ consists of
$\varnothing,S,U,S\cup U$. To see this, the cut bits on the five
left vertices agree because the pair contacts join them in a
connected graph. The bit on $o$ is the same by odd degree. The
remaining deviations are an even edge set on the unique cycle,
the triangle $U$. Now $h_S=h_U=-1$. A character positive at
$S\cup U$ and different from $h$ must therefore be positive on
$S$. Each of the two triangles uses the entire weight of its
leading term again at $S$.

Write $c_{ij}$ for the coefficient at $S$ of the chosen column on
$T$, averaging if several are used. Dividing the equation at $S$
by the positive product of its coherences gives
$$
                       1\ge 2p^3+p^4 c_{ij}.
$$
On $T$ the three sets $D$ belong to $\mathcal B_T$, and their
symmetric difference is empty. For each character the three
values at $T-D$ therefore multiply to one. Consequently
$$
                    c_{xy}+c_{xz}+c_{yz}\ge-1
$$
for any fixed column. This contradicts the preceding bound already
at $p=19/20$. A fixed basis for the positive thresholds would
work in the limit by compactness of the mixing weights. In fact
the same contradiction holds for some three strictly positive
settings. Otherwise take a sequence of common bases and pass
to a convergent subsequence of the columns and weights together.

There is a consequence for preparing an individual squarefree
operator. Take only $T$ and one chord $w_{ij}$. In the full
squarefree operator the four coefficients used above are all
one since their complements are independent. Thus $c_{ij}=-1$.
The graph induced on $T$ admits all permutations of $x,y,z$.
An invariant column on $T$ would have the three $c$'s equal,
which is impossible. Even at this one input a rule that uses
only the unlabelled induced graph to choose each column must
fail. The chord outside the support breaks the symmetry.

## How many choices can be needed?

Take $k$ disjoint copies. Require saturation on each copy separately,
allowing arbitrary correlations between the choices on different
copies. Specifically, on leading support $J$ the expectation of
$K_{J\cap V_i}$ must be one for each copy $V_i$. Fix a list of
allowed columns at the union of the $k$ twelve-site sets $T$.
At other supports allow unlimited choices depending on the input.

**Corollary.** To cover all positive singular passes the list
must contain at least $(3/2)^k$ columns. A finite list suffices.

Indeed choose the pair independently in each copy. In each copy
the all-minus functional applied to the marginal vanishes.
Thus the argument for the triangles still applies to the local
characters. Look at the coefficient with $S$ in one copy and $T$
in every other copy. No active chord can be added to any of those
other $T$'s. Their leading signs are positive by the separate
saturation. The same inequality follows for the average column
at the common leading support, in each copy, with the same
mixing weights. The total weight there is the positive product
of the selected coherences.

Take $p$ close enough to one that
$k(1+(1-2p^3)/p^4)<1/2$. In that mixture the expected sum over
copies of $1+c_{ij}$ is below $1/2$. Each summand is nonnegative.
Some list member therefore has $c_{ij}<-1/2$ at every requested
pair. It can meet at most two of the three requests per copy by
the character inequality. Counting the $3^k$ settings proves the
bound. The same compactness argument removes the zero coherences.
Finiteness follows by tensoring the finite preparations below.
The separate sign condition here is stronger than saturation of
just one global product. A positive global sign permits two
negative local signs. In particular, we impose the condition
on the copies. The components of an induced graph within
a copy may have correlated signs.

## The finite positive calculation

For every nonempty connected induced subgraph of the example we
prepare the squarefree operator as a nonnegative sum of saturated
columns. The singleton uses $I+K_i$. For the rest keep any subset
of at least one left site and restrict every right neighbourhood
to that subset. Drop empty neighbourhoods, take every nonempty
subfamily, and keep connected graphs. Identify permutations
within each colour, including permutations of equal neighbourhoods.
This leaves 300 cases.

Here is the algorithm for any graph. First invert the triangular
basis that joins at articulation sites, multiplies on components,
and uses a single negative-sign selection or a split at an even
cut on the remaining blocks. This gives a vector $w$ of signed
weights. Write $P$ for the basis matrix. For each negative row
$S$ use candidate supports $T\supseteq S$ such that
$S\cap\partial(T-S)=\varnothing$. Indeed a column on $T$ can
reach $S$ after inversion only along a descending chain of
compatible selections. Every step drops a set with even incidence
at each retained site. Enumerate the characters above at those
supports as columns of $C$. Seek
$$
                 y\ge0,\qquad P^{-1}C y\le w .
$$
The unused weights $w-P^{-1}Cy$ multiply the original basis.
One can drop any candidate with nonnegative inverse coordinates.
Failure of the restricted search is inconclusive. Other supports
may be useful to finance a repair. Using every support gives an
exact test for saturated preparations on the face.

The program converts the proposed weights to rationals and checks
the resulting sum directly, including sitewise commutation, the
character law, the leading signs, and the reciprocal convolution.
The run verified 526,616 terms. Disconnected restrictions
use products. Lifting back to the full
graph leaves the selected masks unchanged by conditioning on
the omitted computational bits. The ordinary simplex expansion
therefore supplies a finite list at each support for all passing
inputs. For any one input average the terms with the same leading
support. Complete unused supports with the initial triangular
columns to obtain a basis.

## Why the sign qualification matters

There is already a distinction on a connected 12-site restriction.
Keep the five left sites and give the right sites neighbourhoods
$ax,bx,ay,by,xy,xz,abxyz$ in that order. The squarefree
operator admits saturated columns by the calculation above.
It admits none if each column on $J$ must also have expectation
one at the selection of each connected component of $G[J]$.

Here is a short certificate. Number the bits starting at zero in
the order $a,b,x,y,z$ followed by the displayed right sites.
For a table with coefficients $v_M$ take
$-\sum_{M\in\mathcal D}h_M v_M$ where the masks are
$$
\begin{aligned}
 \mathcal D=\{&13,14,15,29,30,31,495,511,685,687,701,703,\\
 &846,847,862,863,2255,2271,2351,2367,2671,2687,2959,2975,\\
 &3229,3231,3358,3359,3645,3647,3678,3679,4031,4063\}.
\end{aligned}
$$
On the squarefree operator this gives $-2$. On each of the
4,456 characters satisfying the component signs and the face
condition it is nonnegative, by direct enumeration of the binary
kernels. This obstruction concerns the integer operator. It does
not show failure of the component signs for an independent input.

## Formalization

Written proof with exact finite verification, without Lean
formalization. The [search](saturated_columns.py) uses SciPy
to propose weights. The [checker](saturated_columns_check.py)
tests the three forcing calculations, the separating functional
and all positive certificates. Run with assertions enabled.

    python3 -B saturated_columns_check.py
