# Full equatorial correlations at zero fidelity

**A local measurement statement.** For three or more qubits let
$\psi$ be any pure state with all computational amplitudes nonzero.
If $\psi$ is not a product, **every sufficiently small vector of all
$2^n$ full $X/Y$ correlations** is attained by a fully separable
density matrix of fidelity zero with $\psi$. If it is a product,
there is an exact linear obstruction. Thus the distinction holds
for almost every choice of local frames, since generically all
amplitudes are nonzero.

Only the full correlations are prescribed. Neither the marginals nor
the trace cost for a large signal are free. A particularly strong
version leaves additional qubits on which one can prescribe arbitrary
operator coefficients. This note classifies every exception even in
that version. It grew from the [even parity projection](coherent-site.md).
The [explicit construction](equatorial-construction.md) gives a
computable positive radius in the full-support case. For connected
graph states on at least three sites the [sharp ball](equatorial-graph.md)
has uniform radius $1/8$ in the sum norm.

## The classification

Let $S$ be a nonempty set of measured qubits and $R$ the other
qubits. Record expectations of all words in $\{X,Y\}^S$ tensored
with all words in $\{1,X,Y,Z\}^R$. Equivalently keep all matrix
blocks joining complementary words on $S$, with their full matrices
on $R$. Call the projection onto if its image on unnormalized
fully separable operators killing $\psi$ is the whole real space.
This is equivalent to the normalized image containing a ball about
zero. Normalize lifts of both signs of a basis and take their convex
hull. The size of the ball can depend on $\psi$ and the axes.

Write the overlap with a product of local columns $(1,x_i)$ on
$S$ and $(1,z_j)$ on $R$ as $f(x,z)$. It is multi-affine. Allow
bit reversals on measured sites, and for a block of measured sites
write $U=\prod_{i\in B}x_i$. All blocks below are disjoint and
nonempty. Coefficients are polynomials of the other variables $z$.
Each displayed capital coefficient is nonzero as a polynomial.
The factors $h$, each pair $(A,B)$, $(C,D)$, and the different
pairs $(A_j,B_j)$ use **disjoint groups of spectator variables**.
Within a pair the two polynomials may share variables.

**Theorem.** The projection is onto except exactly in these cases.

1. $f=h\prod_j(A_j+B_j U_j)$. Measured qubits may be left unused,
   and the product may be empty.
2. Two blocks exhaust $S$, and for a real constant $k\ne1$,
   $$
         f=h(AC+BCU+ADV+k BDUV).                                \tag{1}
   $$
   This includes $k=0$.

In homogeneous coordinates a missing local variable means the
zeroth amplitude is a factor. The formulas concern pure vectors,
not a graph, temperature or noise model.

For instance $f=z+x+y$ is onto with $x,y$ measured. For almost
every fixed spectator column the two-site projection alone fails.
The missing obstruction would have to use the spectator twice.
In contrast $1+zx+wy$ with separate spectator variables fails by
(1).

## The scalar problem

First dispense with spectators. A product projector of nonzero
signal contributes a positive multiple of
$\bigotimes_i(\cos\theta_i,\sin\theta_i)$, where
$x_i=r_i e^{i\theta_i}$ and $r_i>0$. Products with a local zero
amplitude have zero signal. A nonzero real linear functional
nonnegative on all allowed signals is therefore a nonzero
trigonometric polynomial $F$ with frequencies $\{\pm1\}^S$,
nonnegative at every phase of every torus zero of $f$. Such a
functional exists precisely when the cone is not onto, by convex
separation. A convex cone dense in the full space is the full space.

**Edge restriction.** Form the convex hull of the binary exponent
vectors in $f$. On an edge $a,b$ let $d=b-a$. All phases satisfying
$$
                 d\cdot\theta=\arg(-f_a/f_b)                     \tag{2}
$$
are limits of zero phases. Weight the moduli by $t^{w_i}$ for a
linear functional $w$ exposing the edge as maximizers, and choose
positive prefactors making the two terms cancel. Divide by the
largest power of $t$ and let $t$ tend to infinity. Solving in one
coordinate where the two words differ gives actual zeros converging
in the rescaled variables, since the limiting linear coefficient
is nonzero. This is the edge case of the
[phase limit theorem](https://arxiv.org/abs/1106.0096).

If an edge leaves any coordinate unchanged, average over that
free phase in (2). Nonnegativity and zero mean force $F$ to vanish
on the slice. Restrict its Fourier series there. Two distinct
frequencies can coincide only when they differ by $\pm2d$,
since $d$ is primitive. Thus every surviving frequency on the
changed coordinates equals $d$ or $-d$ there. Pairing coefficients
gives a factor $\sin(d\cdot\theta-\arg(-f_a/f_b))$ times a function
of the untouched coordinates. Consequently two such edges must
change identical or disjoint coordinate sets. Indeed flipping all
the signs on the first set preserves nonzero coefficients, which
would break the second restriction on a partial overlap. In case
of strict containment take the smaller set first. Identical
sets require parallel directions and agreeing slices modulo $\pi$.

**Shape of the support.** A segment changing all bits has the
cube centre as its midpoint, so at most one such edge exists.
Handle one or two words by case 1. Otherwise removing this edge,
if present, leaves the polytope graph connected, since the edge
lies on a polygonal face. Reverse bits to make a vertex zero.
The other edges now toggle disjoint blocks, each always in the
same direction up to sign. Along paths from zero all bits in
a block therefore agree. Compress each block to one bit and drop
fixed bits. The resulting polytope has dimension $m$, the number
of blocks, since every axis is an edge direction.

With only axis edges every vertex needs all $m$ neighbours,
so the support is the full box. If a full diagonal edge exists,
choose its ends to be zero and one. No bits were fixed. At each
end there are at least $m-1$ axis edges. These two lists are
disjoint since a functional exposing the diagonal must have
opposite strict signs on their directions in the original axes.
Hence $2(m-1)\le m$. There are at least three words, so $m=2$
and the support is a triangle.

**The coefficients.** Rephase one bit per block. Parallel edge
slices agree modulo $\pi$, so all coefficients can be made real
up to a shared scalar. The functional must be
$$
         F=G(\theta_{\rm fixed})\prod_j\sin(\arg U_j).
$$
If every square face in a full box has determinant zero, the
coefficient ratios in each direction are constant. This is case 1.
Otherwise take a nonsingular square, or the triangle, with local
equation $a+bu+cv+duv=0$. Reverse coordinates if necessary
so $abc\ne0$. Choose a nonreal $u$. Then
$$
           v=-\frac{a+bu}{c+du},\qquad
           \Im v=\frac{(ad-bc)\Im u}{|c+du|^2}.                \tag{3}
$$
One can isolate the face by sending the other block moduli to
zero or infinity and solving for $v$. Any third block phase can
be chosen on either side of zero, contradicting nonnegativity.
Any fixed bit likewise allows a sign change in nonzero $G$.
Thus just two blocks remain, giving (1) with $k=ad/(bc)$.
In this case the dual is exactly one ray by (3).

Conversely, case 1 gives a nonzero functional vanishing at all
allowed phases by taking the product of the corresponding sines
and any first harmonics on fixed sites. In case 2 the sign from
(3) gives a nonnegative functional. This proves the scalar result.

## Keeping the remaining qubits

A functional now gives $F_z$ with each Fourier coefficient a
polynomial of degree at most one in each $z_j$ and separately
in each $\bar z_j$. Conversely every real such expression with
the specified frequencies is an observable of the required form.
This follows by expanding the product projectors. Treat the
barred letters as independent for polynomial identities, since
the real and imaginary parts vary freely. For a nonzero functional
$F_z$ is nonzero for generic $z$. Apply the scalar argument there.

The support of $f$ in the measured letters is fixed generically.
A full box with all minors vanishing identically factors over
$\mathbb C(z)$ as in case 1. For each block reduce its ratio
$B_j/A_j$ to coprime polynomials. The product has primitive
coefficients in $\mathbb C[z]$, so the remaining scalar $h$
is polynomial. Degrees in a spectator add under multiplication
and cannot exceed one. Thus the groups are disjoint.

Otherwise two blocks exhaust $S$. Label three present coefficients
$a,b,c$ as before. The rational function $ad/(bc)$ is generically
real, hence a real constant $k$ by holomorphicity. Include a
missing fourth coefficient as $d=0$. Reduce
$b/a=B/A$ and $c/a=D/C$. Since the scalar dual is a ray, up to
a scalar depending on $z$ the functional is
$$
        \Im(B\bar A e^{i\arg U})\ \Im(D\bar C e^{i\arg V}).       \tag{4}
$$
This scalar is rational by comparing any nonzero Fourier
coefficient. The coefficient list of (4) has no common polynomial
factor. In the first sine the two coefficients are proportional
to $B\bar A$ and $A\bar B$, coprime in the independent letters,
and likewise for the second. All four products occur. Thus the
scalar is polynomial. If both ratios used the same spectator,
some coefficient of (4) would have degree two in its unbarred
letter. This is impossible. Hence the groups are disjoint.
Now $AC,BC,AD$ have gcd one even for $k=0$, so the remaining
scalar $h$ in (1) is polynomial. Again degrees give disjointness.

For sufficiency use the same products of imaginary parts with
the required sign, multiplied by $|h|^2$. The disjointness makes
this a legitimate observable. Homogenize in each spectator,
putting a missing variable's zeroth amplitude into the common
factor. At exceptional columns where a member of a coefficient
pair vanishes the corresponding sine factor is zero. At a zero
of $h$ the entire expression vanishes. This proves nonnegativity
on every allowed product and finishes the classification.

## Consequences

* For full measured support and $|S|\ge3$, failure means that
  $\psi$ is a tensor product across groups containing at most one
  measured site each. With no spectators this is precisely a
  product vector.
* If $\psi$ is genuinely multipartite entangled and at least five
  measured words occur, the projection is onto. A single binomial
  gives at most two words, and two separate factors contradict
  genuine entanglement. In particular if no measured pair has
  perfect correlation or anticorrelation in its local $Z$ outcomes,
  three or more measured sites suffice. Each exceptional form
  would either split the state, fix a bit, or tie two bits.
  If perfect pair correlations are absent in **all** local frames,
  one positive radius works for all frames by compactness. The
  support function of the fixed compact normalized face varies
  continuously with the frame and the test direction.
* For a connected graph state, every three or more measured sites
  work in the graph basis convention (computational coordinates
  for controlled-$Z$). For two sites the projection fails exactly
  on a bridge. Indeed a graph overlap is irreducible by the
  crossing-edge minor across any partition. Case 2 factors the
  conditional polynomial at measured word $00$ across the two
  groups. Each component of the remaining graph must stay in
  one group by the same minor argument, and each site adjacent
  to a measured end changes the corresponding coefficient ratio.
  More explicitly a component factor in $a$ remains irreducible
  and is replaced by a nonproportional sign change in $b$ or $c$
  precisely when that end touches it. Thus no component can touch
  both ends. By connectivity this means a bridge. Conversely a
  bridge gives (1) with $k=-1$, taking the two sides after cutting
  the bridge. For a single measured site a binomial always suffices.

## Formalization

Written proof, without Lean formalization. The exact sparse test
in [equatorial_faces.py](equatorial_faces.py) groups identical
columns of the support after translating a word to zero. This
recovers the blocks in every exceptional support. It tests box
minors by polynomial products and the dependence of a ratio on
a spectator by the two-coefficient determinant in that variable.
No factorization or polytope construction is needed. With $s$
nonzero amplitudes the test uses $O(ns+s^2)$ arithmetic operations
for grouping and box products, and $O(ns^2)$ overall including
spectator dependence. Bit complexity depends on the coefficients.

Run `python3 -B equatorial_faces_check.py`. The independent support
check uses the edges directly. In a minimal subcube a segment from
zero to one fails to be an edge exactly when the other support
words admit a nonnegative combination equal to the all-ones
vector. This is the linear alternative for a strict exposing
functional vanishing on that diagonal. The check enumerates all
65,808 nonempty supports through four sites, including 460 passing
the edge restrictions. It also checks 19,363 graph and measured-set pairs on connected
graphs through five sites against the bridge criterion and verifies
[normalized product certificates](equatorial-construction.md).
