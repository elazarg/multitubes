# A finite simplex around each threshold

The [integer limit](merged-copies.md) recovers a threshold from
graphs with many copies of each vertex. Can we recover it
exactly at a single finite scale? On a graph with $n$ vertices
the answer uses just $2^n-1$ tables, the least number that
can also give a neighbourhood in the normalized face.

Keep the notation of the integer limit. Thus a positive
threshold $V(t)$ on a connected bipartite graph with an edge
has direction $\alpha$, and $D_m$ is the normalized squarefree
table after merging classes of sizes $m_i$ by computational
parity. Mark any vertex $f$. Primes omit the marked coordinate.

**Theorem.** Put $d=2^n-2$. There are $d+1$ fixed real vectors
$b_j$ of length $n-1$ with the following property. For every
sufficiently large integer $k$, take one count vector per $j$ with
$$
             m_f=k,\qquad
             m'=k\alpha'/\alpha_f+\sqrt{k}\,b_j+O(1) .        \tag{1}
$$
With any bounded rounding errors the resulting $d+1$ tables
are affinely independent and contain $V(t)$ strictly inside
their simplex. In Euclidean stabilizer coordinates this simplex
contains a ball of radius $c k^{-(n-1)}$ around $V(t)$ in
the affine space of identity coefficient one and $\ell=0$,
for a constant $c>0$.

Consequently relative interior in the separable face at this
particular threshold is equivalent to a finite certificate.
It suffices to exhibit $d+1$ such merged tables at any sizes
that surround the point and are fully separable. If relative
interior holds, the tables in (1) eventually give such a
certificate because they all converge to the point. If it
fails, at least one table in each sufficiently large simplex
is entangled, even without any minimality hypothesis on the
graph. This statement concerns the merged tables. Checking
separability before merging is sufficient for certification.

**Proof.** A change of coordinates will keep the simplices from
flattening in the limit.

## How many derivatives are needed?

Take the space of linear functionals $W$ on graph-diagonal
tables vanishing at $V(t)$, modulo $\ell$. Its dimension is $d$.
Write $w$ for the restriction to independent thresholds near
$t$, in the logarithmic coordinates $u'$ of the integer limit.
Every nonzero class has a nonvanishing Taylor term of degree
at most $2(n-1)$.

Indeed, in the coherence variables $v$, write
$Z_G=A-v_f B$ and $W(V(v))=C+v_f D$, where the four
polynomials in $v'$ are multiaffine. Here $B(t')>0$. On
the threshold, the numerator after clearing $B$ is $BC+AD$.
This polynomial has total degree at most $2(n-1)$. It cannot
vanish identically. The polynomial $Z_G$ is irreducible since
a factorization of a multiaffine polynomial partitions the
variables between the factors. After normalizing their constants
to one, any crossing edge would have pair coefficient $+1$
instead of $-1$, impossible by connectivity. Thus $A,B$ are
coprime. Vanishing of $BC+AD$ would give divisibility of
$W(V(v))$ by $Z_G$, hence a constant multiple by multiaffinity.
Division by a nonvanishing analytic function and the invertible
change $v'=\tanh(\exp u')$ preserve order of vanishing.

Choose a basis $W_a$ adapted to order of vanishing. For each
order $r$ take representatives of a basis of the space vanishing
to order at least $r$ modulo that vanishing to order at least
$r+1$. Their leading homogeneous polynomials $p_a$ of degrees
$r_a$ are independent at each degree, with $1\le r_a\le2(n-1)$.

## Fluctuations in the class sizes

Let $H=-g''(u')$ be the positive definite curvature matrix of
the threshold written as $u_f=g(u')$. Let $Y$ be a centred
real Gaussian vector of covariance $H^{-1}$. For each fixed
displacement $b$ in (1),
$$
          k^{r_a/2} W_a(D_m)\ \longrightarrow\
              P_a(b)=\mathbb E\,p_a(H^{-1}b+iY).             \tag{2}
$$
To see this, in the coefficient integral for the
[first correction](merged-copies.md#the-first-correction)
keep the radii at the central threshold. The scaled exponential
now has the additional factor $\exp(-i b^\top y)$ in the
integration variable $y=\sqrt{k}\theta$. The denominator tends,
up to common factors, to the Gaussian transform
$\mathbb E\exp(-i b^\top Y)=\exp(-b^\top H^{-1}b/2)>0$.
The scaled amplitude ratio tends to $p_a(iy)$ and is bounded
by a constant times $\|y\|^{r_a}$ on the scaled patch by
Taylor's theorem. Gaussian domination therefore gives the ratio
$$
 \frac{\mathbb E[p_a(iY)\exp(-i b^\top Y)]}
      {\mathbb E\exp(-i b^\top Y)} .
$$
Inserting $\exp(i z^\top Y)$ in place of $p_a(iY)$ gives
$\exp(z^\top H^{-1}b-z^\top H^{-1}z/2)$. Differentiation at
zero gives (2).

## Why the limiting points surround the origin

The real polynomials $P_a$ are linearly independent by their
highest homogeneous parts $p_a(H^{-1}b)$. Also, for a centred
Gaussian $B_*$ of covariance $H$ independent of $Y$,
$$
                          \mathbb E P_a(B_*)=0 .
$$
Indeed averaging the last exponential over $b=B_*$ cancels
its quadratic term exactly. Thus for every nonzero linear
functional on $\mathbb R^d$, its value on
$P(b)=(P_a(b))_a$ takes both signs. Otherwise a nonzero continuous
polynomial of one sign would have zero Gaussian integral.

Finitely many points suffice. The open sets of unit functionals
positive at individual $P(b)$ cover the sphere. Take a finite
subcover. Its convex hull of image points contains zero in
its interior by separation, and this persists under small
perturbations of the chosen $b$'s. Perturb so that every $d$
image vectors are linearly independent. Each forbidden determinant
is a nonzero polynomial since the image spans, and there are
only finitely many. Choose a minimal convex representation of
zero among these points. Its positive coefficients and affine
independence follow by eliminating any affine dependence.
It uses exactly $d+1$ points since $d$ or fewer would be
linearly dependent.

By (2) the simplices in the scaled coordinates
$(k^{r_a/2}W_a)_a$ converge to this full simplex around zero.
They therefore contain a fixed ball there. The linear part
of the coordinate map on the affine space is invertible and
has norm at most a constant times $k^{n-1}$. Pulling back
the ball proves the assertion. $\square$

## A prescribed finite list of displacements

One can avoid choosing a simplex if extra points are allowed.
Put $s=2n-1$ and take the monic degree-$s$ polynomial orthogonal
to lower powers under the standard real Gaussian. Use
$b=H^{1/2}a$ for every vector $a$ whose entries are roots of
this polynomial. The resulting $(2n-1)^{n-1}$ tables also
contain the asserted ball in their convex hull for all
sufficiently large $k$.

Indeed the polynomial has $s$ distinct real roots, since
multiplying by the product of the linear factors where it
changes sign would otherwise contradict orthogonality.
Interpolation at these roots integrates all polynomials of
degree below $2s$ exactly. Divide by the orthogonal polynomial
and integrate the remainder. The weights are positive by
applying exactness to the squares of the Lagrange polynomials.
Taking products therefore gives a positive average of the
vectors $P(H^{1/2}a)$ equal to zero. They span since a
polynomial of degree below $s$ in each variable vanishing
on the grid is zero, by successive interpolation. The same
ball argument applies.

## An exact example

On the path with centre first, take coherences
$(1/4,1/3,1/3)$. The centre is at threshold since the two
leaf ratios are both two. Take three copies of the centre.
Use the following seven pairs of leaf counts
$$
                (1,1), (1,4), (2,1), (3,5), (4,1), (4,3), (5,3).
$$
The point lies strictly inside the resulting simplex with every
weight above $3/100$. Each enlarged graph is complete bipartite, so even the
operators before merging have [product preparations](squarefree.md).
This illustrates a finite certificate. The proof does not
give a general bound on how large the first working scale
must be.

## Formalization

Written proof without Lean verification. The [rational check](threshold_window_check.py)
builds the seven integer tables and verifies full affine rank
and the strict barycentric inequalities by exact elimination.
