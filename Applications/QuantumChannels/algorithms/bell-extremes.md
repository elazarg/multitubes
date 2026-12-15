# Which auxiliary neighbourhoods can convex mixing remove?

In [Bell compression](bell-compression.md) each nonzero binary mask
on the controls specifies one possible auxiliary neighbourhood.
There can be exponentially many. We give a rule for discarding
whole families of tests, then show a limitation of this approach.

Fix a nonempty control graph $F$ and its positive coherences $t$. Allow
mixtures of the compressed tables at these same settings. Call a
mask active when $a_d\ne1$, and give it sign $\epsilon_d=\operatorname{sgn}\log a_d$.
Mask addition is symmetric difference.

**Reduction.** It suffices to test tables with the following properties.

* Whenever $d,e,d+e$ are active and distinct, their signs multiply
  to $-1$. In particular the all-minus sector, where every sign
  is positive, needs at most $2^{m-1}$ masks on $m$ controls.
* No such triple, of any signs, can have $d,e$ disjoint with no
  edge of $F$ between them.
* More generally, every fully active binary subspace passes the
  strict sign test (2) below.

Every table is a mixture of these, with no new active mask and
no reversal of an active sign. In particular, when two disjoint
groups of controls are joined to the environment in complicated
ways, the second rule can be applied to any two nonadjacent groups
and their union regardless of the other attachments.

**Limit.** There are bipartite control graphs on $m=2(2^k-1)$
sites for which some tables require all $m^2/4+m$ of their active
masks, even allowing every other mask and every sign in the mixture.
The example uses the signed extension. A physical star gives a
linear lower bound by the same proof. These are exposed points
among the admissible tables at fixed $F,t$. This does not test
whether the corresponding states are separable.

For the physical question, a [separate rigidity argument](bell-rigidity.md)
shows that a single neighbourhood can force the entire table
even if the control noise levels are allowed to vary.

## The feasible set

Use the closed pass condition on the auxiliary graph of Bell
compression. Put $x_d=\log a_d$, $p_d(S)=\mathbf1_{d\cdot S=1}$,
and write
$$
 L_x(S)=\exp\sum_d x_d p_d(S),\qquad
 P_t(y)=\sum_S h_F(S)t_S L_y(S).
$$
The all-minus condition is $P_t(|x|)\ge0$. A pass also requires
the other signs, or equivalently passage up to the first zero
along the control ray. The auxiliary coherence is
$\tanh(|x_d|/2)$. We always use the actual pass condition.

The Bell table is linear in $L_x$, and averaging its entries
over $v$ at fixed $u$ recovers $L_x(u)$. Thus $L_x(0)=1$ fixes
the overall scale, and mixtures can be studied entirely in these
coordinates. The $p_d$ form a basis of the real functions vanishing
at zero by character orthogonality. Hence $L_x$ determines $x$.

The set of passing $x$ is compact. For $i\in d$ the induced edge
test gives $t_i e^{|x_d|}\le1$, and the sign conditions are closed.
Work in a fixed closed orthant, setting all originally inactive
coordinates to zero. Every extreme point of the convex hull of
these $L_x$ is itself one of them, and their extreme points generate
the hull by finite convex combinations. This lets us use small
two-sided perturbations without having to follow a curve to its end.
Zero control coherences in the universal test can be handled by
limits from strictly passing positive settings.

Drop inactive auxiliaries and work separately in each connected
component of the resulting graph. At a pass with positive
coherences all proper induced subgraphs of a connected component
pass strictly. Indeed take a minimal induced zero. On its support
each single sign change from minus to plus strictly increases
the sum, by deletion and minimality. Thus the zero is at all minus
alone. Adding any adjacent vertex would subtract a positive
multiple of a strictly positive flipped sum, an impossibility.
The same increment argument now gives strictness at every other
label of a singular component. Consequently near a singular
component the sole constraint is $P_t(|x|)\ge0$ on that component.
At a strict component containing an active mask, varying that one
$a_d$ gives a line through the point, excluding extremality.
In what follows all sums are on the component in question.

## A test on subspaces

Let $D$ be a binary subspace of masks of dimension at least two
with every nonzero element active. All these masks are in one
component since their sums are active too. The pattern $j(S)$
is the functional $d\mapsto d\cdot S$ on $D$. Write
$$
 U_j=\exp\sum_{d\in D-\{0\}} |x_d|j(d),\qquad
 C_j=\sum_{S:j(S)=j}h_F(S)t_S
             \exp\sum_{d\notin D}|x_d|p_d(S).
$$
The component must be singular at an extreme point, so
$$
                     \sum_j C_j U_j=0.                       \tag{1}
$$
Here $C_0>0$. Indeed take the average over $d\in D$ of the
control sign flips $d$ at this pass, dividing out the common
positive factor from the auxiliaries. Only the unflipped label
can vanish. We claim that extremality forces
$$
             C_j<0 \qquad(j\ne0).                            \tag{2}
$$

First take dimension two. If the three signs multiply to $+1$
they are the values of a character $(-1)^{j_*(d)}$.
The varying factor of $L_x$ at pattern $j$ is then
$U_{j+j_*}/U_{j_*}$. The values of $U_j$ for $j\ne0$ can
move independently in a neighbourhood by the basis property on
the quotient. After permutation and normalization, (1) remains a
linear equation on normalized factors. A small line segment
therefore excludes extremality. This proves the first rule.
For the count, any nonempty subset of masks containing no triple
is disjoint from its translate by any one of its members.

In every dimension the signs left by this rule satisfy
$\epsilon_d=-(-1)^{j_*(d)}$, since $-\epsilon$ extends to a
character by setting its value at zero to one. We can test
extremality using $f_j=1/U_j$ instead. The factors now are
$f_{j+j_*}/f_{j_*}$. Permutation and normalization preserve
segments as sets, with a possible change of mixing probabilities.
Multiplication by the fixed positive exterior factor preserves
mixtures as well.

The local inequality in these coordinates is
$\sum_j C_j/f_j\ge0$, with $f_0=1$. A zero coefficient permits
a straight line. If $C_i>0$ for some $i\ne0$, put $A=C_i/f_i$
and $B=\sum_{C_j<0}|C_j|/f_j>A$ by (1). Multiply $f_i$ by
$1+s$ and every negative-coefficient entry by $1+sA/B$.
The change in the sum is
$$
           \frac{A(1-A/B)s^2}{(1+s)(1+sA/B)} .
$$
Both signs of small $s$ therefore work. This proves (2).

For the second rule take $D$ spanned by the two disjoint masks.
At the auxiliary pass write $z_d$ for the value at control flip
$d$ after division by the common positive auxiliary factor.
Then $4C_{11}U_{11}=z_0-z_d-z_e+z_{d+e}$. This difference is
strictly positive. Flip the two sets one site at a time and
telescope in both indices. Each mixed increment is $4t_i t_j$
times a signed sum on the deletion of $i,j$, up to the same
positive scale, since $ij$ is absent. Strict deletion applies
whatever earlier signs have changed. This contradicts (2).

## When every mask in a subspace is necessary

Here is a converse construction that allows competitors to use
masks **outside** the subspace. Take a connected $F$ at a positive
singular threshold $t^*$ and any nonzero subspace $D$ such that
$$
              C_j(t^*)=\sum_{S:j(S)=j}h_F(S)t^*_S<0
                     \quad(j\ne0).                           \tag{3}
$$
Give each nonzero member of $D$ a small positive log magnitude $y_d$,
zero elsewhere. Choose $t$ by shrinking $t^*$ proportionally to
the nearby threshold with these auxiliaries. This exists by
strict deletion and the implicit function theorem. At zero
auxiliary coherence the labels differing only on the auxiliaries
also vanish, so to check passage use the first-zero argument.
The all-minus sum along the ray stays positive away from the old
endpoint by compactness, and its radial derivative stays negative
near the endpoint. Thus the nearby zero is the first.

**Claim.** For all sufficiently small such magnitudes, $L_{-y}$
is exposed in the convex hull of *all* passing $L_x$ at $F,t$.

First, every passing $x$ tends uniformly to zero as $t\to t^*$.
With auxiliary $d$ alone the condition is
$$
      \tanh(|x_d|/2)\le Z_F(0;t)/Z_F(d;t),
$$
by deletion, and the denominator has a positive limit.

Choose a linear functional $W$ on the $L$ coordinates by prescribing
$W(L_{-y})=0$ and
$$
 W(L_{-y}p_d)=
 \begin{cases}
 -\partial_d P_t(y)&d\in D-\{0\},\\
 0& d\notin D.
 \end{cases}
$$
These prescriptions form a basis and vary continuously. Near the
limit every $-\partial_d P_t$ is strictly positive, since at the
limit it is $Z_F(d;t^*)/2$. Consider
$$
                   B(x)=W(L_x)-P_t(|x|).
$$
For any coordinate outside $D$ its derivative with respect to
magnitude, with either sign, is strictly positive throughout a
small neighbourhood, by the zero prescription and continuity.
Turning off these coordinates can only decrease $B$. Inside $D$,
$W(L_x)$ is strictly increasing in each signed coordinate there.
It therefore suffices to consider $x=-v$ supported on $D$ with
$v\ge0$. Both comparisons are strict whenever they make a change.

For $x=-v$ write $f_j=\exp(-\sum_d v_d j(d))$ and $f^*_j$ for
the values at $v=y$. The function $W(L_{-v})$ is affine in
the nonconstant $f_j$. It agrees in value and first derivatives
at $f^*$ with $P_t(v)=\sum_j C_j(t)/f_j$, by the prescriptions
and invertibility of the change of variables. This latter
function is strictly concave by (3) and continuity. Its tangent
plane lies strictly above it away from $f^*$. Thus $B(x)\ge0$
with equality only at $-y$. At every pass $P_t(|x|)\ge0$,
proving the claim.

## Examples

Let $n=2^k-1$ with $k\ge2$ and take $F=K_{n,n}$ at its uniform
positive threshold. On each side index the vertices by the
nonzero $k$-bit vectors. Take as masks on that side the supports
of all linear forms, and as $D$ the direct sum of the two spaces.
There are $(n+1)^2-1$ nonzero masks. All have size at least two.

Every nonzero form has the same weight. By symmetry the flipped
values at a nonzero form on one side and at nonzero forms on
both sides are constants $p,q$ respectively. We have $q>p>0$
by strict single-site increments. Also $q<2p$ by telescoping
the mixed increments as before, now all strictly negative
because every crossing edge is present. By Fourier inversion
the nonconstant $C_j(t^*)$, multiplied by $(n+1)^2$, are
$$
              (n-1)p-nq,\qquad q-2p
$$
according as one or both parts of $j$ are nonzero. This proves
(3) and the quadratic lower bound. Mixed masks join an auxiliary
to both colours, so this example concerns the signed model.

For a physical example use the star with $n$ leaves and just the
linear forms on its leaves. All nonzero flips have the same positive
value $p$, so every nonconstant coefficient in (3) is $-p/(n+1)$.
This forces $n$ masks at $n+1$ controls. The enlarged graph remains
bipartite. Exposure concerns only the compressed mixture problem.

## Formalization

Written proof without Lean formalization. The [exact checks](bell_extremes_check.py)
test the segment calculations, the mixed increments and the two
families of Fourier projections.
