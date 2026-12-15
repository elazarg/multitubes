# When can a qubit be split arbitrarily many times?

Replace a vertex by independent copies with the same neighbours.
The colour test sees only the sum of their hyperbolic angles
$h_i=\operatorname{arctanh} t_i$. Full separability asks for a
different qubit at every copy. How can a single preparation handle
every split of the same total angle?

We give a necessary and sufficient condition on the original graph.
It uses a family of separability inequalities on the deletion of
the vertex. There is no bound on its degree. For $k$ equal angles
one needs only $k-1$ inequalities. Passing that finite test
approximates **all** splits in trace distance at most
$1-(2L/k)/\sinh(2L/k)$, where $L$ is the total angle.
The error is uniform in the number of copies and the rest of the
graph.

## The original state and the test

Set apart one vertex $v$ at coherence $\tanh L$, $0<L<\infty$.
On the remaining graph $H$ write
$$
 V=\prod_{i\in H}(I+t_i K_i^H),\quad T=\prod_{i\sim v} Z_i,
 \qquad E=(V+TVT)/2,\quad D=(V-TVT)/2.
$$
Define
$$
 A(s)=\cosh s\,E+\sinh s\,TE,\qquad
 B(s)=\cosh s\,D+\sinh s\,TD .
$$
Use unnormalized operators. In the $X$ basis on $v$ the original
state, up to scale, is
$$
             W=\begin{pmatrix} A(L)&B(L)\\
                               B(-L)&A(-L)\end{pmatrix}.
$$
Indeed it is $\exp(L X_v T)(E+Z_vD)$. For copies with angles
$h_i>0$ summing to $L$, the same calculation gives just the
following blocks on the $X$ words $\epsilon_i=\pm1$,
$$
     (\epsilon,\epsilon): A(s),\qquad
     (\epsilon,-\epsilon): B(s),\qquad s=\sum_i\epsilon_i h_i .
                                                               \tag{1}
$$
The exponential now uses $\sum_i h_i X_i T$ and the second factor
uses $\prod_i Z_i$ in place of $Z_v$. A zero angle can always be
handled by conditioning on its computational bit. In the bipartite
problem, summing selected copies by parity gives the original
colour test. In detail, signs on the copies replace $L$ by a signed
sum of the $h_i$, so the effective coherence lies between
$-\tanh L$ and $\tanh L$. Both endpoints occur and the signed
tests are affine between them, up to positive scale factors.

Use a positive measure $\mu$ on pure qubit states $p$ and pure
product projectors $R$ on $H$. In the $X$ basis write
$$
 p=\begin{pmatrix}a&c\\ \bar c&b\end{pmatrix},
 \qquad a+b=1,\qquad |c|=\sqrt{ab}.
$$
For $0<\alpha<1$ set $s=(2\alpha-1)L$. Order operators by the
cone of fully separable operators on $H$.

**Theorem.** All finite splits of $L$ are fully separable if and
only if one measure satisfies
$$
 W=\int p\otimes R\,d\mu,\qquad
 A(s)\ \ge_{\rm sep}\ \int a^\alpha b^{1-\alpha} R\,d\mu
                           \quad(0<\alpha<1).                 \tag{2}
$$
For $k$ equal copies the exact test is (2) just at
$\alpha=j/k$, $1\le j<k$. In this finite test a finite measure
with finite support suffices. It is enough to pass the equal-copy
tests for any unbounded sequence of $k$, even with different
preparations.

The logical preparation is a mixture of ordinary products on the
original sites. The extra condition compares diagonal entries with
their weighted geometric interpolation. It permits a surplus on
some products to pay a deficit on others. The
[Bloch cap construction](bloch-caps.md) has no deficit on any
product when $|a-b|\ge\tanh L$ throughout. Indeed the interpolation
of the two endpoint values by a linear combination of $e^s,e^{-s}$
then has concave logarithm, since its squared derivative is at
least its square. This remark applies to the diagonal because
$A(s)$ is exactly that endpoint interpolation.

## Necessity at equal angles

Project the copy register onto its two constant $X$ words, using
them as the logical basis. This recovers $W$. Each pure product on
the copies becomes a rank-one matrix or zero. Include its trace
in the weight, leaving $p$ after normalization. On a term with
nonzero endpoint diagonals, the geometric mean of its diagonal
entries over all words with $j$ pluses equals the geometric
interpolation of its endpoint diagonals at $j/k$. Each local plus
occurs in that fraction of the words. The arithmetic mean dominates
the geometric mean, also when an endpoint is zero. Every word
averaged here has the same target $A(s)$. The excess is a
nonnegative sum of the original $R$, including the terms lost
in the projection. This proves (2) on the grid.

## Reconstructing the phases

The sufficiency argument works at unequal angles, using just the
values $\alpha=\sum_{i:\epsilon_i=1}h_i/L$ of that split.
First take $ab>0$, and write $c=\sqrt{ab}\,e^{i\phi}$.
Use pure factors on the copies with diagonals $a^{h_i/L},b^{h_i/L}$
and upper off-diagonal phase $\phi_i$. Their product has the
desired geometric diagonal on every word. We choose the phases
so that
$$
 \mathbb E\exp(i\textstyle\sum_i\epsilon_i\phi_i)
   =\cos\phi\,\frac{\cosh s}{\cosh L}
      +i\sin\phi\,\frac{\sinh s}{\sinh L}.                    \tag{3}
$$

Here is a recursive choice extending the two-factor phase rule.
Split any list into two nonempty groups of totals $l,r$. Choose
angles $\beta,\gamma$ with sum $\phi$ and with mean of
$e^{i(\beta-\gamma)}$ equal to the right side at $s=l-r$.
The prescribed point lies in the unit disk, so two antipodal
values suffice. Recurse independently inside the groups given
the angles. A single site takes the prescribed angle.

For verification, addition and subtraction give
$$
 \mathbb E[\cos\beta\cos\gamma]
  =\cos\phi\,\cosh l\cosh r/\cosh L,\quad
 -\mathbb E[\sin\beta\sin\gamma]
  =\cos\phi\,\sinh l\sinh r/\cosh L .
$$
The mixed expectations $\mathbb E[\sin\beta\cos\gamma]$ and
$\mathbb E[\cos\beta\sin\gamma]$ are respectively
$\sin\phi$ times $\sinh l\cosh r/\sinh L$ and
$\cosh l\sinh r/\sinh L$. Multiplication of the two conditional
means now gives (3) by the hyperbolic addition laws.

Randomly add $\pi$ to an even subset of the phases, uniformly.
Only diagonal and complementary entries survive by character
orthogonality. For $ab=0$ take just the corresponding constant
word. Integrating against the original $R$ gives every $B(s)$
exactly by (3), since the Hermitian and skew-Hermitian parts of
$B(L)$ scale by the two ratios there. It also gives the endpoint
diagonals. Fill each remaining diagonal separately with the
separable difference from (2) on its product word. This proves
sufficiency. In a finite test all prescribed integrals can be
preserved by a finite convex combination in their joint finite
dimensional space.

## One measure and an error bound

For passing equal-copy tests take a weakly convergent subsequence
of measures as $k\to\infty$. The domain is compact and the total
mass is $\operatorname{tr} W$. For each interior $\alpha$ take
grid points approaching it. The integrands converge uniformly
since both exponents stay bounded away from zero. The separable
cone is closed, proving (2) simultaneously throughout the open
interval.

There is a quantitative version. Between consecutive grid points
the geometric integrand is convex in $s$, taking the actual
diagonal values at the endpoints even for a pole. Thus its
integral is bounded in separable order by the linear interpolation
of $A$ at the two grid points. Put
$\Delta=2L/k$. At fraction $q$ along the cell, with endpoint
values $A_0,A_1$, we have
$$
 A(s)=\frac{\sinh((1-q)\Delta)A_0+\sinh(q\Delta)A_1}{\sinh\Delta}
 \ \ge_{\rm sep}\ \frac{\Delta}{\sinh\Delta}((1-q)A_0+qA_1).
$$
Indeed all $A(s)$ are separable by the same interpolation identity
from $A(-L),A(L)$, and $\sinh x\ge x$ for $x\ge0$.

For any split, multiply every diagonal block of (1) by
$\sinh\Delta/\Delta$, leaving all complementary blocks unchanged.
The construction now works, since the extra diagonal covers all
the interpolation deficits, including the endpoints. After trace
normalization this mixes the desired state with its dephasing in
the copy $X$ basis, with dephased fraction $1-\Delta/\sinh\Delta$.
This bounds the trace distance to full separability as claimed.
The bound is $2L^2/(3k^2)+O_L(k^{-4})$.

Thus a gap of trace distance $\delta>0$ on any split forces failure
of every equal-copy test with $1-\Delta/\sinh\Delta<\delta$.
In the unrestricted problem the smaller graph preparation alone
does not yet supply (2). The theorem specifies exactly which
extra inequalities are needed for one class of copies.

A [sharper interpolation](copy-accuracy.md) replaces the retained
fraction by $1/\cosh(L/k)$. It also yields a relative guarantee
within the independent noise family on both colours.

## A finite reduction at any prescribed distance

Fix $m$ sites on the left. Group the right sites by their
nonempty neighbourhoods $N$ on the left, and put
$L_N=\sum_{i\text{ of type }N}\operatorname{arctanh}t_i$.
Keep the left coherences $r_j$ unchanged. The **equal-copy graph**
uses exactly $k$ sites of coherence $\tanh(L_N/k)$ for each
present type. Its colour test is identical in outcome.

**Corollary.** Suppose the original graph passes the colour
test and its equal-copy state is fully separable. Then the
original state has trace distance to full separability at most
$$
 \frac12\sum_N\left(1-\frac{2L_N/k}{\sinh(2L_N/k)}\right)
                   \sum_{j\in N} r_j
 \ \le\ \frac{m}{3e^2 k^2}.                              \tag{4}
$$
In particular a failure at distance at least $\delta>0$ forces
a passing, entangled example on at most
$m+k(2^m-1)$ sites for **every** integer
$k>\sqrt{m/(3e^2\delta)}$. All its right coherences are equal
within each type. The bound on $k$ does not involve the number
of types or the largest total angle.

**Proof.** First use positive coherences below one. On the target
graph let $\mathcal D_N$ dephase the entire register of type $N$
in the product $X$ basis. Write $p_N=1-(2L_N/k)/\sinh(2L_N/k)$.
Starting from the separable equal-copy state, change one register
at a time to the prescribed split. At its step apply the grid
argument to obtain the new state with the additional channel
$(1-p_N)\mathrm{id}+p_N\mathcal D_N$. Earlier channels act only
on other registers. They apply unchanged to the coefficients
of (1), so the same proof works for the next register. In
particular it never requires inverses of noise channels or
bounds on the success probability of a projection. At the end
the target with all these channels applied is fully separable.

On the target state $\rho$, (1) gives
$\mathcal D_N\rho=(\rho+T_N\rho T_N)/2$, where
$T_N=\prod_{j\in N}Z_j$. Indeed this conjugation fixes $A$ and
negates $B$. Undoing all controlled phases commutes with the
conjugation. The two resulting product inputs differ by sign
reversals of the $r_j$ for $j\in N$. Their trace distance is at
most $\sum_{j\in N}r_j$ by a telescoping sum. Contractivity and
another telescoping sum therefore give the first bound
in (4).

Write $H_j=\sum_{N\ni j} L_N$. Deleting all left sites except
$j$ leaves a passing star, whence $r_j\le e^{-2H_j}$. The
inequality $1-x/\sinh x\le x^2/6$ follows coefficientwise from
$(1-x^2/6)\sinh x\le x$ for $x\ge0$. Now
$$
 \sum_N L_N^2\sum_{j\in N}r_j
 \le\sum_j r_j H_j^2\le m\max_{h\ge0}h^2e^{-2h}=m/e^2 .
$$
This proves the bounds.

Zero coherences can first be deleted and restored by conditioning
on computational bits and applying local signs to the neighbours.
Deletion preserves a separable preparation by measuring in this
basis and correcting the signs. If a coherence is one, the edge
test forces all its neighbours to have zero coherence. Remove
these and then the isolated site. Equivalently, apply the bound
to the reduced graph, forming the types after deletion.

For fixed $m,k$ the hypothesis for all choices of rates is a
finite real algebraic decision problem. One can use one graph
with all nonempty types and set unused rates to zero. The PPT
conditions are polynomial and full separability has a bounded
product decomposition by finite-dimensional convexity. This is
a size reduction, with no claim of an efficient decision method.
No fixed positive distance is yet known to suffice in the
unrestricted conjecture.

## Only the midpoint for a universal implication

There is a shorter target if we can prove a rule for the whole
family, as opposed to a test on one state. The unrestricted
conjecture is equivalent to the following two claims together.

1. It holds on graphs in which no two right sites have identical
   neighbourhoods.
2. On every fully separable input $W$ in this family the midpoint
   inequality (2) is feasible, with the chosen site on the right.

Indeed the second claim is exactly closure under replacing one
right site by two equal copies. Merge every right group first,
using the first claim on the resulting graph. Double every right
site repeatedly, one at a time. This gives the equal-copy states
for arbitrarily large powers of two. Equation (4) and closedness
give separability of the target. The converse uses preservation
of the pass under splitting. For the unrestricted conjecture
one can impose the first claim on graphs without equal
neighbourhoods on either side, since the second claim is universal
and the two colours may be interchanged. To see this, merge a
single equal pair at a time. The doubling implication and (2)
recover each unequal pair in reverse order.

Here is the exact dual of the second claim. Use Hermitian
operators $P,Q,M$ and an arbitrary operator $C$ on $H$.
Write $P_R=\operatorname{tr}(PR)$ and similarly for other
operators. For all pure product projectors $R$ require
$$
 P_R,Q_R,M_R\ge0,\qquad
 2|C_R|\le 2\sqrt{P_R Q_R}+M_R.                              \tag{5}
$$
Then the required conclusion is
$$
 \operatorname{tr}(J W)+\operatorname{tr}(M E)\ge0,\qquad
 J=\begin{pmatrix}P&C\\ C^*&Q\end{pmatrix}.                  \tag{6}
$$
It suffices to take $J$ diagonal in the graph basis of the
original graph and $M$ diagonal in that of $H$ with $TMT=M$.
In particular a violation needs just two real diagonal tables.

For the proof take the cone generated by
$(p\otimes R,\sqrt{ab}R)$ and $(0,R)$, with unit projectors.
It is closed since the generating set is compact and the sum
of the two traces is at least one there. Midpoint feasibility
means $(W,E)$ belongs to this cone. Testing the second generator
requires $M_R\ge0$. On the first generator minimize over the
phase of $c$ to obtain
$aP_R+bQ_R+\sqrt{ab}(M_R-2|C_R|)\ge0$ for all $a,b\ge0$.
This is exactly (5). Separation proves the dual. Conjugate by
the graph generators on the first component and their restrictions
to $H$ on the second. Each local Pauli preserves $\sqrt{ab}$
in the $X$ basis. The cone and $(W,E)$ are invariant, so averaging
gives the asserted diagonals.

A violating pair yields an explicit witness on the doubled graph.
Put $J$ on the two constant $X$ words, $M/2$ on each of the
other two diagonal blocks and zero elsewhere. The arithmetic
mean bound used in necessity proves nonnegativity on every
product. Its expectation is precisely (6) in the units of (1).

## Formalization

Written proof without Lean formalization. The [checks](twin_interpolation_check.py)
reconstruct all matrix blocks and the random phase identities on
unequal splits, and check the grid argument and the witness lift on product terms.
