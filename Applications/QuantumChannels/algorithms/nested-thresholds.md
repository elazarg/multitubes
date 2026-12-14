# A smallest failure stays away from zero coherence

The **joint assertion** for a connected bipartite graph is that
colour PPT implies full separability for independent dephasing and,
at each singular pass with positive coherences, the unnormalized
table is interior to the separable cone in the graph-diagonal
hyperplane of zero all-minus colour eigenvalue. The second condition
gives the [local conclusion for arbitrary perturbations](local-separability.md).

**Theorem.** Suppose every proper connected induced subgraph of a
finite connected bipartite graph satisfies the joint assertion. There is an
$\varepsilon>0$ such that both conclusions hold whenever some
coherence is below $\varepsilon$.

Thus on a smallest graph violating the joint assertion there
is a failure on the positive singular boundary. Only a compact
part of this smooth hypersurface remains to be checked. The
[stationary argument](stationary-edges.md) gives simultaneous
necessary conditions on every edge there.

We prove a more general statement. It removes the lower bound on
rescaled coherences in the [independent-noise reduction](multiple-thresholds.md#a-reduction-using-only-independent-noise).

**Extension theorem.** In a finite connected bipartite graph fix
one or more disjoint connected induced
subgraphs with no edges between them. On each fix a positive singular
pass with the diagonal interior property. Assume the joint assertion on
every connected set of remaining sites touching each fixed subgraph
at most once. Then both conclusions hold sufficiently near the
specified settings on the fixed subgraphs, for all settings elsewhere.

Here and below a site touches a subgraph if it has a neighbour in it.
One remaining site can touch many fixed subgraphs. For example, take
any number of components at their certified thresholds. Join them
through new sites. It suffices that on every connected set of new
sites with no repeated contact one colour has size at most five,
by the [five-site theorem](squarefree-split.md) and its
[local version](local-separability.md). No such size bound is
needed on the full joining graph.

## Why there can be several scales

Consider a sequence of positive singular passes approaching the
prescribed settings, with at least one exterior site. An old component
close to singularity limits its neighbours' coherences. Divide
each remaining coherence by the largest value permitted by the
old components alone. Some of these fractions may still tend
to zero. The positive fractions can already saturate a new
inequality. We absorb a connected set that saturates it and
repeat. Each step absorbs at least one site.

The difficulty is that a separable neighbourhood obtained at one
step might shrink faster than the next perturbation. We keep
a basis at each step, retaining a copy of the whole operator
space at the scale of the small eigenvalue. Larger directions
come with a separable factor of zero evaluation on a region
avoiding the selected sites. This distinction lets us use the
same two projection arguments at every depth.

## Grouping the sites

Use vertex sets for induced graphs. Let $V_H$ be the unnormalized
independent table on $H$, with coefficient $t_X$ at $K_X$. Write
$\ell_H(K_X)=h_X=(-1)^{|X|+e(X)}$ and
$\lambda_H=\ell_H(V_H)$. For an exterior site $j$ put
$$
 \mu_{Hj}=\ell_{H,N_H(j)}(V_H),\qquad
 a^H_j=\lambda_H/\mu_{Hj},\qquad a^H_A=\prod_{j\in A}a^H_j .
$$
The second subscript on $\ell$ reverses the indicated signs.
We write $S+j$ for adjoining a single site.
Only proper components need ratios, so strict deletion makes
both eigenvalues positive. A site without a contact has ratio one.

Maintain pairwise nonadjacent connected old components $H_i$,
writing $a^i_j$ for their ratios. Each ratio for a contact will
tend to zero. This holds initially at the prescribed old points
by simplicity of their kernels. On the remaining sites put
$x_j=t_j/\prod_i a^i_j$. The test with $j$ alone gives $x_j\le1$.
Take a subsequence with limits $y_j$.

Here is the scalar invariant for each old component $H$. For
any exterior selection $A$ the quantity
$$
 f_H(A)=\frac{a^H_A}{\lambda_H}
    \ell_{H,\,\triangle_{j\in A}N_H(j)}(V_H)
$$
is one for at most one contact and tends to zero for two or
more. Initially this follows by counting powers of $\lambda_H$.
Thus after dividing by $\prod_i\lambda_{H_i}$, the signed
sum on the remaining sites tends to
$$
             P^*(y)=\sum_{S\text{ admissible}} h_S y_S ,
$$
where admissibility means that no old component is touched twice.
Indeed the exact summand before taking limits is
$h_S x_S\prod_i f_{H_i}(S)$. Join remaining sites in $J$ by
ordinary edges or by a shared component, giving the latter
precedence. The pair factors are minus one and zero respectively.
All restrictions pass and the full polynomial vanishes, by
continuity after the division and the exact summand formula.

Choose a component $C$ of $J[\{j:y_j>0\}]$ with zero sum. One
exists by factorization. Form $H$ from $C$ and just the old
components touching $C$, called its children. This is connected
and has no edges to any other old component. From now on products
over $i$ at this step use just these children. Write
$$
 \rho_H=\prod_i\lambda_{H_i},\qquad
 s_H=\lambda_H/\rho_H,\qquad p_j=\prod_i a^i_j .
$$
We have $s_H\to0$. For exterior $j$ touching $H$ put
$g_j=p_j\mu_{Hj}/\rho_H$. Its limit is the signed sum on $C$
with sites sharing a child with $j$ set to zero and all other
neighbours of $j$ negated. This follows by using $f_{H_i}(S+j)$
in the exact sum on $C$. The limit is strictly positive by
strict deletion and the box argument of the independent-noise
reduction. At least one variable changes. Consequently
$$
                   a^H_j=s_H p_j/g_j .                         \tag{1}
$$
For $A$ with $k$ contacts in $H$, expand the flipped old sum
over $S\subseteq C$. Multiplying by $\prod_{j\in A}p_j/\rho_H$
gives bounded terms, namely $h_S x_S\prod_i f_{H_i}(S\cup A)$
times the sign from edges between $S$ and $A$. Thus for $k\ge2$,
$f_H(A)=O(s_H^{k-1})$. This proves the scalar invariant for the
next step if $H$ is proper. Replace the children by $H$ and
continue until all sites are grouped. At the last step $H$ is
the entire graph and $s_H=0$. Connectivity excludes any other
old component when the remaining sites have all been used.

An original shared contact stays shared while both endpoints
remain outside. Hence the independent-noise hypothesis is
available on every connected admissible subset of $C$ at every
step. With no children, $C$ uses only ordinary edges.

## Bases at a component

We now follow this finite grouping from its leaves upwards.
Bounds are along the sequence, passing to subsequences when
necessary. All dimensions and all underlying graphs are fixed.
Table products on disjoint vertex sets below mean tensor products
of coefficient arrays, using the ambient generators. Separable
factors still give separable operators when the occupied regions
have no edges between them, by conditioning on omitted computational
bits.

For each proper component $H$ and each exterior mask $A$ we
construct a basis $D_H(A)$ of all its tables. An array is bounded
in a basis if its coordinates are bounded. To define these bases
at a new component, first form the basis
$$
 B_H(A)=\left\{ K_S\prod_i d_i :
       S\subseteq C,\quad d_i\in D_{H_i}(S\cup A)\right\}.       \tag{2}
$$
For an initially prescribed component use $C=H$, no children,
$\rho_H=1$ and $s_H=\lambda_H$. Thus (2) is the ordinary basis.
In all cases $B_H(\varnothing)$ has the distinguished vector
$\rho_H I$, from choosing the empty mask and scalar child factors.

Our inductive assertion is a uniform ball of separable tables
around $V_H-\lambda_H I$ in $\ker\ell_H$.
Use the coordinates of $B_H(\varnothing)$ with the distinguished
coordinate omitted. The ball around the indicated table in these
coordinates has radius bounded below by a positive constant.
Omission is an isomorphism on the hyperplane. The projected
centre has a finite nonzero limit. At a prescribed component
this is exactly the starting interior property and continuity.

Once proved, choose a basis $Z_H$ of this hyperplane made of
separable tables in the ball, with convergent projected columns
forming a basis in the limit and expressing the centre with
strictly positive limiting coefficients. A small simplex around
the limiting centre in a transverse affine slice suffices.
For a proper component define
$$
 D_H(A)=
 \begin{cases}
 \{\lambda_H I\}\cup Z_H,& A\text{ has no contact in }H,\\
 s_H B_H(A),& A\text{ has a contact in }H.
 \end{cases}                                                   \tag{3}
$$
At the root we need only the ball assertion.

## How the bases compare

Here are the elementary bounds used in the induction. They apply
after constructing (3) at a proper component.

* Every column of $D_H(A)$ is a positive scalar times $K_X$
  times a product of zero-evaluation separable columns on disjoint
  regions. Those regions have no edges to one another, to $X$ or
  to $A$. With no such factor the scalar is exactly $\lambda_H$.
  Indeed expand (2) recursively, stopping at each chosen $Z$
  column. The same description for $B_H(A)$ has scalar $\rho_H$
  in the case without a zero factor. In particular $\ell_H$ on
  $B_H(\varnothing)$ is bounded by $\rho_H$ in absolute value.
  Thus the omitted coordinates of $Z_H$ are bounded too.
* Every $\lambda_H K_X$ is bounded in every $D_H(A)$. First,
  $\rho_H K_X$ is bounded in $B_H(A)$ by the child assertion.
  This gives the contact case directly. Without contact, subtract
  $\lambda_H h_X I$ and use the bounded inverse of the projected
  $Z_H$ basis. The nonscalar coefficients are $O(s_H)$.
* If $A'\subseteq A$, columns of $D_H(A)$ are bounded in
  $D_H(A')$. The same holds if we erase their explicit mask $X$,
  keeping the scalar and all zero factors. To see this first
  compare the $B$ bases. Without erasure use the child comparison
  at fixed $S$. With erasure replace $S$ by the empty set and
  apply the child erasure from $S\cup A$ to $A'$. This proves
  the assertion when both masks touch $H$. If only $A$ touches,
  the column or its erasure is $O(s_H)$ in $B_H(\varnothing)$.
  Its evaluation is zero or $\pm\lambda_H$, so removing the
  scalar part leaves $O(s_H)$ coordinates in $Z_H$. If neither
  touches, (3) is unchanged and the explicit mask is empty.
* The table $a^H_A V_H$ is bounded in $D_H(A)$ and tends to zero
  there with at least two contacts. Without contact this follows
  from the choice of $Z_H$. With $k\ge1$ contacts, the entry at
  $S$ in (2), after dividing by $s_H$, is
$$
 \frac{s_H^{k-1}x_S}{\prod_{j\in A\text{ touching }H}g_j}
                \bigotimes_i (a^i_{S\cup A} V_{H_i}).
$$
  This follows from (1) and $t_S=x_S\prod_i a^i_S$.
  The child bounds give the claim. For an initially prescribed
  component use $x_S=t_S$ and $g_j=\mu_{Hj}$.

These arguments use only child bounds and the ball assertion at
the current component. We next show how the resulting bases serve
as inputs to the proof of the ball assertion at its parent.

## One exterior site

For $j$ touching a proper component $H$ we need separable
zero-evaluation tables on $H+j$ whose top at $j$ is near
$a^H_j V_H$ in $D_H(\{j\})$ coordinates. We can realize a
neighbourhood of fixed radius within the affine slice
$$
                 \ell_{H,N_H(j)}(w)=\lambda_H .                 \tag{4}
$$
For every such top $w$ the bottom can be chosen to converge
in $D_H(\varnothing)$ coordinates to the scalar basis vector,
uniformly on the neighbourhood.

Indeed split $w$ into $\lambda_H u$ from columns without zero
factors and the rest. The ordinary coefficients of $u$ are
bounded. The rest contributes nothing to either evaluation
$\ell_H$ or $\ell_{H,N_H(j)}$, since each zero factor avoids $j$.
Thus at the centre
$$
          \ell_{H,N_H(j)}(u)=1,\qquad \ell_H(u)=a^H_j\to0 .
$$
The first equality holds throughout the slice. Take the radius
small enough to have $|\ell_H(u)|\le1/2$ throughout. The
[one-site dual calculation](weak-extension.md#one-new-site-touching-the-core)
puts all these $u$ in the interior of the ordinary projection.
The pairing with a dual functional is
$\alpha\ell_{H,N_H(j)}(u)+\beta\ell_H(u)$ with
$\alpha\ge|\beta|$. The spanning step in that calculation
depends only on connectivity, by the hyperplane dimension
formula used in the [local proof](local-separability.md).
For a single qubit it is immediate. By compactness the lifts
of $u$ can have bounded ordinary coefficients. Cover the
bounded closed range by finitely many simplices in the
projection and lift their vertices. Multiplication by $\lambda_H$
gives the scalar bottom coefficient one in (3), with all
other bottom coefficients $O(s_H)$.

For each remaining basis column with explicit mask $X$ keep
the scalar and the zero factors. Replace $K_X$ by
$I\pm K_{X\cup\{j\}}$, using the sign of its coordinate and
multiplying by the absolute value. These are product mixtures
with zero evaluation from the separated factors. Their bottoms
are the erasures above, with zero scalar part and other
coordinates $O(s_H)$. This proves the claim. In these coordinates
(4) is a fixed affine hyperplane, since each basis vector
evaluates after the flip to zero or $\pm\lambda_H$.

## The ball at the parent

Consider a newly grouped $H$. In $B_H(\varnothing)$, the
entry of $V_H$ at $S\subseteq C$ is the coordinate tensor
$$
                x_S\bigotimes_i (a^i_S V_{H_i}) .              \tag{5}
$$
By the child bounds these tensors have limits along a subsequence,
zero for inadmissible $S$. The projected limit is nonzero. For
a singleton $S$ every touched child has a top in (4), and all
other children have scalar coefficient one. Removing
$\lambda_H I$ changes only the omitted coordinate.

We show that a finite family of separable zero-evaluation tables
has limiting projected coordinates generating a cone containing
this limit in its interior. To see why this proves the ball assertion,
represent the vertices of a small enclosing simplex by conic
combinations. Using the same coefficients before the limit gives
a simplex still containing a ball of fixed radius around the
projected centre.

First keep only admissible $S$. Among untouched children record
the set $F$ using $Z$ columns, with scalar columns on all others.
Write $A_F$ for the vertices of $C$ avoiding those children. At
fixed $F$ the scalar part of (5) is $y_S$ on admissible subsets
of $A_F$. By the [scalar splitting argument](multiple-thresholds.md#a-reduction-using-only-independent-noise)
this is a positive combination of ordinary separable tables
supported on admissible sets $D\subseteq A_F$. For $F$ empty
these tables have zero evaluation and span that hyperplane.
For $F$ nonempty they span the whole space, since each child
touches $C$ and every proper restriction is strict.

Lift each summand by joining at each $j\in D$ the one-site
tables just constructed for the children it touches. A child
is used at most once. Use $Z$ columns on $F$ and the scalar
columns on the unused children. Dress omitted sites. These
lifts are separable by the computational copy map. They have
zero evaluation, either from $F$ or because the two choices
at $j$ give the same child evaluation $\lambda_{H_i}$ by (4).

In the limit a child joined at an unselected site supplies
just its scalar coordinate. Thus at $S$ the lift tensors
the scalar entry with the chosen tops for contacts of $S$
and the chosen factors on $F$, independently of $D$. Use
the positive coordinates of $V_{H_i}-\lambda_{H_i}I$ on the
$Z$ columns for $i\in F$. For each possible contact choose
finitely many variations within (4) averaging to the central
top with positive weights and spanning in the limit. This is
possible since the slice misses zero and has a uniform relative
ball. Take all combinations. The resulting positive combination
has the required limiting entries on admissible sets and none
on inadmissible sets.

For fixed choices the scalar span gives every individual
selection on $A_F$ when $F$ is nonempty. For $F$ empty it gives
$I-h_S K_S$ for every nonempty admissible $S$. Its identity
entry disappears under projection. Varying the factors now
gives the whole projected space on admissible selections.

It remains to supply both signs at each inadmissible $S$, at
bounded cost on lower selections. Fix any basis vector in (2)
at $S$. If it includes a zero factor, write it as a scalar times
$K_X$ times all those factors, now including $S$ in $X$.
Replace the explicit mask by $I\pm K_X$. The two columns have
the required opposite tops and bounded remaining coordinates
by erasure. If there is no zero factor, the vector is
$\rho_H K_X$. Two sites of $S$ touch a common child. The
[two-contact projection](multiple-thresholds.md#coefficients-with-a-repeated-contact)
on all children and $S$ realizes either sign of this top
before multiplication by $\rho_H$, with zero evaluation.
These are fixed finite lifts since the underlying graphs are
fixed. After multiplication every lower selection is bounded
in (2) by the child bounds for $\lambda_{H_i}K_Y$.

Take limits of this finite list along a further subsequence.
A functional nonnegative on the limiting generators and
nonpositive on the projected centre must vanish first on
the admissible coordinates by the positive spanning combination.
In increasing order of $|S|$ the two signs then force it to
vanish at every inadmissible selection. This proves interiority
and completes the induction. In particular no comparison of a
child's rate of convergence with its parent's was needed.

## Finishing both theorems

At the root $V_H$ is interior in the zero hyperplane. This
contradicts any sequence of positive singular passes failing
either conclusion near the prescribed old points. A positive
strict pass with exterior sites can be brought to a singular pass by increasing
only the exterior coherences proportionally, then recovered by
dephasing. An edge forbids a positive pass with either endpoint
at coherence one. With no exterior sites use the starting
interior property directly, subtracting the small all-minus
eigenvalue times identity. Zero coherences follow by first
dephasing slightly to get a strict pass and then perturbing to
positive coherences, using closedness of the separable cone.
This proves the extension theorem.

For the first theorem the single vertex is immediate. Otherwise
one may restrict to positive singular passes. Exact zeros reduce to proper induced subgraphs by
conditioning. Strict positive failures can be scaled to singular
failures, with bounded scaling along any failing sequence since
a neighbourhood of zero is separable by interiority of identity.
If some coherence tends to zero, take a limit and use all
singular components of the positive support as the initial old
components. At least one exists by factorization of the limiting
signed sum. All required hypotheses hold on proper subgraphs.
The extension theorem gives the contradiction. Smoothness at
positive singular passes follows from the strictly negative
single-site derivatives by strict deletion.

## A finite list and a sharp scale on the face

**Corollary.** Suppose a fixed connected bipartite graph with at
least two sites and all its connected induced subgraphs satisfy the
joint assertion. One finite list of product projectors suffices to
prepare every passing independent-noise state on this graph.
The vectors before normalization can have Gaussian rational
entries.

At any singular pass with positive coherences let $A$ be the
normalized colour transpose and $\gamma$ its smallest positive
eigenvalue. In the trace-one Hermitian space on the support of
$A$, the Hilbert--Schmidt distance to the boundary of the
separable face is between $c_G\gamma$ and $\sqrt2\,\gamma$
for some constant $c_G>0$. The lower ball can itself be prepared
from a fixed finite list. This estimate concerns the fixed support.
When the kernel can move, the [rotation estimate](local-separability.md)
gives a radius at least $c'_G\gamma^{n+1}$ for the local colour
test on $n$ sites.

We give the details because ordinary compactness alone would
miss the approach to higher-dimensional kernels.

First, the ball at the root in the proof above, along a suitable
subsequence, can be prepared from finitely many fixed rational
product directions. At a positive singular limit on the full
graph this follows directly from interiority. Indeed twirls of
product projectors on the transposed hyperplane can be approximated
by twirls with Gaussian rational vectors on the same hyperplane.
On each connected graph the overlap polynomial is irreducible,
with integer coefficients after removing the common normalization.
Smooth zeros are dense, and near such a zero one can solve for
one coordinate after rational approximation of the others.
Transpose back and use a small enclosing simplex. In a strict
interior use unrestricted rational products.

For a limit with zeros, follow the construction. The same argument
works for each initial component. The ordinary tables reached by
the scalar splitting argument can use finite rational families on
their connected components, retaining the required span, since
each connected factor is either strict or interior in its zero
hyperplane. The one-site and two-site projections can likewise
use finitely many rational lifts. For the two-site argument on
a disconnected graph the overlap factors over connected components.
Approximate on one vanishing factor, leaving the other products
unrestricted. In both projections use simplices of projected
points enclosing the requested tops in their interiors. The
one-site calculation needs just finitely many such simplices
on the compact set of ordinary tops.

All remaining operations preserve finite generation along the
subsequence. Indeed the explicit mask columns use Pauli products,
the joins use a fixed map with integer entries, and dressing uses
computational bits and local signs. Products of mixtures on the
separated regions use all combinations of their finite lists.
In choosing $Z_H$ use the ball inside the finitely generated
cone obtained at that step. Only the mixing coefficients have
to vary. This proves the finite-list assertion along a subsequence.

At the root the bound on $\rho_H K_X$ in (2) gives an ordinary
diagonal ball of radius at least a constant times $\rho_H$ in
the zero hyperplane. The dimension and normalization are fixed.
To see that $\gamma=O(\rho_H)$, reverse one sign in $C$
in the formula for $s_H$. The resulting finite sum stays bounded
since the activities and all child factors $f_{H_i}$ are bounded.
This sign reversal gives a positive eigenvalue after multiplying
by $\rho_H$ and normalizing. At a positive singular limit the
ordinary diagonal ball already has radius bounded below.

Enumerate the Gaussian rational product directions, including
their stabilizer orbits. If there were no uniform finite list
and constant for the diagonal ball, for each $m$ choose a
positive singular pass where the first $m$ orbits fail to give
the ball of radius $\gamma/m$ in the diagonal zero hyperplane.
Use unnormalized cones, with centres normalized to trace one.
The subsequence just proved contradicts this choice. Partial
transpose preserves the product form and the Hilbert--Schmidt
norm. Strict positive passes follow by scaling to singularity
and dephasing back, adjoining the finitely many local sign
changes to the list. Limits handle zero coherences since a
finite convex hull of normalized projectors is closed.

Finally choose fixed Gaussian rational product projectors on
the transposed support spanning all Hermitian matrices there.
Such a family exists by the hyperplane dimension formula and
density. The support is fixed by the graph. Let $D$ be the twirl
of their average. The diagonal ball gives a preparation of
$A-b\gamma D$ for some fixed $b>0$. Restoring $b\gamma D$
puts weight at least a fixed multiple of $\gamma$ on every
chosen projector, using the identity term of the twirl. A
bounded right inverse of the spanning map therefore gives the
claimed ball for arbitrary directions on the support. Moving
mass $\gamma$ from a least positive eigenvector to another
support eigenvector reaches the positivity boundary at distance
$\sqrt2\,\gamma$, proving the upper bound. The moving-kernel
estimate follows by taking the support radius proportional to
$\gamma$ in the rotation argument.

## Formalization

Written proof without Lean formalization. The argument uses
ordinary product vectors and does not assert a Pauli preparation
of the squarefree operator.

The [rational check](nested_threshold_check.py) uses two initial
singletons, grows them to components of orders three and two, then
joins them with three further sites. It varies six edges and
uses two orders of the four small scales. For all 128 inputs it
checks the entire transpose spectrum, compares 45,184 flipped sums
with the expansion through the children and reconstructs 131,072
coordinates from (2) and (3). It uses formal triangular bases
of the zero hyperplanes. The existence of separable bases is
proved separately above.

```sh
python3 -B Applications/QuantumChannels/algorithms/nested_threshold_check.py
```
