# One variable phase at arbitrary strength

On the four-site path take retained coherences
$(3/8,1/4,1/6,3/8)$. The state fails the colour test. So does
the square obtained by adding a controlled-$Z$ gate across the ends.
Yet a closing gate of angle $\phi$ gives PPT across **every cut**
precisely on the interval
$$
 \frac{165359}{1430784}\le\sin^2(\phi/2)\le\frac{277009}{1430784}.
$$
Here a gate of angle $\phi$ multiplies the amplitude of $11$
by $e^{i\phi}$. The following formula gives the whole interval
without enumerating the spectrum.

## The test

Let $H$ be a bipartite graph with independent phase flips, and
$i,j$ a missing opposite-colour pair. Use controlled-$Z$ gates
on $H$ and the variable gate on $ij$. Require first that both
$H-i$ and $H-j$ pass the colour test. This is necessary because
conditioning on a computational bit removes that vertex up to
local phases.

A zero-coherence site can be removed by conditioning, and components
away from the pair factor out. If an endpoint is removed the preliminary
tests suffice. Otherwise restrict to the component of $H+ij$
containing the pair, with all coherences positive.

Write $B=H-\{i,j\}$ and $I,J$ for the neighbours in $B$ of
$i,j$ respectively. Define
$$
 x=t_i R_I,\qquad y=t_j R_J,\qquad z=t_i t_j R_{I+J},\qquad
 R_D=Z_B(-_D t)/Z_B(t).
$$
Here $+$ denotes symmetric difference and $-_D$ reverses signs on
$D$. Every signed value on $B$ is strictly positive. Indeed each
component of $B$ touches one endpoint and strict deletion applies
in the preliminary test retaining that endpoint. In particular
$x,y,z>0$. The preliminary tests give $x,y\le1$ and
$z\le\min(x,y)$ by using the opposite neighbourhood signs.

**Theorem.** Subject to the preliminary tests, colour PPT and
simultaneous PPT across all cuts are equivalent. Both hold exactly
when
$$
 \frac{(x+y)^2-(1+z)^2}{4xy}\le\sin^2(\phi/2)\le
 \frac{(1-z)^2-(x-y)^2}{4xy}.                                \tag{1}
$$
Intersect with $[0,1]$, allowing the empty set.

## Two determinants

In the stabilizer basis of $H$ the phase perturbation couples each
label only to the label with both endpoint signs reversed. This
follows directly from the [phase identity](phase-response.md)
with $\theta=\phi/4$, which holds at every angle. For fixed signs
$\sigma$ on $B$ evaluate $x,y,z$ at $\sigma t$ on the background,
leaving the endpoint coherences positive. In units of $Z_B(\sigma t)$
divided by the Hilbert space dimension the four original eigenvalues
are
$$
 a=1-x-y+z,\quad b=1+x-y-z,\quad
 c=1-x+y-z,\quad d=1+x+y+z.
$$
The pair $a,d$ gets diagonal entries
$a\cos^2\theta+d\sin^2\theta$ and $d\cos^2\theta+a\sin^2\theta$,
and off-diagonal modulus $|b-c||\sin\theta\cos\theta|$.
Exchange the pairs for the other block. The traces are $2(1\pm z)$
and the determinants are
$$
               ad+4xy\sin^2(\phi/2),\qquad
               bc-4xy\sin^2(\phi/2).
$$
Thus each background label imposes (1) with its own ratios.

## Why one background label suffices

Introduce three positive factors
$$
                 x=uv,\qquad y=uw,\qquad z=vw .
$$
For example $u=\sqrt{xy/z}$. Split $-\log Z_B$ according to
the two parities on $I,J$. The logarithms of $u,v/t_i,w/t_j$
are twice the parts of parities $11,10,01$ respectively.
These series converge absolutely by the [signed logarithm](signed-log.md)
at the strictly passing background. To see convergence directly,
delete one background site. The smaller logarithm converges by
induction and so does the exponential of twice its odd part on
the deleted neighbourhood. Its product with the deleted coherence
is less than one by strict positivity, so the remaining logarithm
series converges as well. Hence all three factors are
largest at the all-minus label. The corresponding upper bounds also
apply on any induced background with restricted neighbourhoods,
since deletion sets variables to zero.

Increase $u$ to its maximum first, then $v,w$ to theirs.
The lower endpoint of (1) increases weakly with $u$ and the
upper decreases weakly, by substitution. At maximal $u$ we have
$z\le x,y\le1$ throughout the remaining increases, since
$v,w\le u$ at their maxima. The derivatives of the two endpoints
with respect to $\log v$ are respectively
$$
                 \pm\frac{1-z^2+x^2-y^2}{4xy}.
$$
The numerator is nonnegative. Exchange $x,y$ for $\log w$.
Also $z\le1$ for every label, so both traces are nonnegative.
The all-minus background therefore gives the most restrictive
interval.

Finally remove gates internal to either side of an arbitrary cut
by local unitaries. The surviving graph splits into two induced
pieces according as the cut agrees or disagrees with the colouring.
If the variable gate disappears, the pieces pass by the preliminary
tests. Otherwise its piece satisfies (1) by the induced-background
comparison, and the other piece passes by deletion. This proves
the theorem.

## Separability and scope

In the [threshold example](phase-response.md) with endpoints at
$1/3$, the interval is $[0,64/207]$. The local theorem also gives
fully separable examples with **both** endpoint angles failing.
Take a sufficiently small fixed nonzero closing phase. The
quadratic response raises the separability threshold above one.
Scale all four coherences up by a sufficiently small common factor
greater than one but below that new threshold. At angle zero the
original threshold has been exceeded, and at $\pi$ the all-minus
value is already strictly negative at scale one. Further dephasing
preserves PPT, so both endpoint states are entangled. The exact
interval theorem itself concerns PPT. It gives no assertion of
full separability throughout the interval at endpoints $3/8$.

## Formalization

Written proof without Lean formalization. The [implementation](phase_interval.py)
uses exact rationals and variable elimination. After the preliminary
tests, one contraction with a neutral table at the variable gate gives
the four numbers $A,Ax,Ay,Az$, where $A=Z_B(t)$. Indeed the joint
marked sum gives $Az$, and the endpoint sums give $Az-Ax,Az-Ay$.
The total is $A-Ax-Ay+Az$. The cost is
$O((n+m)(w+1)2^w)$ arithmetic operations for induced width $w$
including the pair. With NumPy installed, run
`python3 -B phase_interval_check.py`. The [checker](phase_interval_check.py)
compares 302 exact intervals against all background labels and
performs 1,556 dense partial transposes for the colour and other cuts.
