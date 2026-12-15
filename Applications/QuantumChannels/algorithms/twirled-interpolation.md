# Every averaged preparation passes every partial transpose

A site with a product preparation can be split into copies if a
family of [interpolation remainders](twin-interpolation.md) is fully
separable. Here is what happens when the test on each remainder is
relaxed to positivity under all partial transposes.

**Theorem.** Start with any fully separable independently dephased
bipartite graph state. Choose any pure product preparation and average
the preparation over the graph stabilizers. For every choice of site,
every interior split parameter and every cut of the remaining sites,
the corresponding remainder has positive partial transpose.

One averaging works simultaneously for all these choices, with
no restrictions on local axes, graph size, degree or binary rank.
At the midpoint it follows that a violating [dual pair](twin-interpolation.md#only-the-midpoint-for-a-universal-implication)
requires a second table outside the cone of sums of partial transposes
of positive operators, even allowing a different cut in each summand.
Indeed the pair is nonnegative on the original preparation with its
geometric average. The difference still to be paired is precisely the
remainder. In particular, the [direct rank-two Choi tests](parity-remainder.md#what-the-rank-two-lift-can-detect)
cannot detect such a violation. The same conclusion applies to
several interpolation inequalities tested together with such tables.

We give the proof and then show by a three-site example why averaging
is relevant. The [six-site example](parity-remainder.md) shows why
an averaged preparation can still fail the full test, even if the
remainder is separable across each cut separately.

## Two graph labels per block

Write $t=\tanh L$, $0<t<1$, for the coherence at the chosen site $v$.
On $H=G-v$ let $N$ be its old neighbourhood and put
$$
 T=Z_N,\quad V=\prod_{i\in H}(I+t_i K_i^H),\qquad
 E=(V+TVT)/2,\quad D=(V-TVT)/2.
$$
Here $Z_N$ is a product of Pauli matrices. Drop the trivial case of
an isolate for the moment. The original state times its dimension is
$$
 U=(I+t X_v T)(E+Z_v D)
   =\int (I+xX_v+yY_v+zZ_v)\otimes R\,d\mu ,
$$
with $R$ a unit product projector and the measure already averaged.
Thus $\int R=E$, $\int xR=tTE$ and $\int zR=D$. For
$0<\alpha<1$ set $s=(2\alpha-1)L$ and
$g(x)=(1+x)^\alpha(1-x)^{1-\alpha}$. The operator whose partial
transposes we need is
$$
       R_s=e^{sT}E-\cosh L\int g(x)R\,d\mu.                  \tag{1}
$$
The factor $\cosh L$ converts $U$ to the interpolation normalization.
For an isolate $T=I$ and scalar concavity on each test vector after
partial transpose gives the result directly using $\int xR=tE$.

Fix a partial transpose $\Gamma$ on $H$. Conjugation by any Pauli
string commutes with $\Gamma$ as an operation on matrices. A moment
$\int f(x)R^\Gamma$ for even $f$ commutes with every generator on
$H$. For odd $f$ it changes sign under precisely the generators
at $N$, since their counterparts on $G$ include $Z_v$. Both kinds
commute with $T$ by the generator at $v$. Pair a real graph basis
vector $\psi$ on $H$ with $T\psi$. They are orthogonal since $N$
is nonempty. In these pairs an even moment is a scalar matrix,
an odd moment a scalar times the swap. Indeed the prescribed signs
fix exactly which labels can couple, and commutation with $T$
identifies the two entries. It suffices to test the two vectors
$(\psi\pm T\psi)/\sqrt2$ in each pair.

Write the diagonal of $V^\Gamma$ on the pair as $e+h,e-h$.
Then $E^\Gamma=eI$ there. If $T_1$ is the part of $T$ on the
transposed sites, $(TE)^\Gamma=T T_1 E^\Gamma T_1=dT$ there,
where $d$ is the even average on the pair starting at $T_1\psi$.
The graph input gives the decisive inequality
$$
                          e^2-h^2\le d^2.                    \tag{2}
$$

Indeed the eigenvalues of $V^\Gamma$ are signed partition sums on
the graph of crossing edges. In a stabilizer product each crossing
edge with both ends selected contributes one minus sign.
Partition the vertices according to whether the cut label agrees
with the original bipartite colour. Every crossing edge stays in
one part. Since $N$ has one colour, the supports of $T_1$ and
$T T_1$ lie in opposite parts. Thus the four eigenvalues on
$\psi,T\psi,T_1\psi,TT_1\psi$ are $a_1b_1,a_2b_2,a_2b_1,a_1b_2$ for four
scalar factors. The products
of the first pair and of the second agree. Arithmetic-geometric
mean on the second gives (2).

We may take $e,d>0$. Indeed all the eigenvalues are nonnegative
since $V$ is separable by conditioning on a computational outcome
at $v$. Slightly dephase every site of $H$ by independent random
$Z$ flips, transporting the preparation with it. This preserves
the averaging symmetry and makes all these eigenvalues strictly
positive by mixing all sign labels. Then take a limit in (1).

## The two moments

Compress $R^\Gamma$ to the pair and write its real part as
$$
                m\begin{pmatrix}1+q&n\\n&1-q\end{pmatrix}.
$$
Here $m\ge0$ and $n^2+q^2\le1$ by positivity. Ignore zero
compressions. Use probability $m\,d\mu/e$ and denote expectation
by $\mathbb E$. The law of $(x,n)$ is invariant under
$(x,n)\mapsto(-x,-n)$ by any generator at a neighbour.
The three operator moments above give
$$
       p=\mathbb E[xn]=td/e,\qquad
       \mathbb E[zq]=h/e,\qquad
       \mathbb E\sqrt{1-n^2}\ge |h|/e .
$$
In particular, with $c=\mathbb E\sqrt{1-n^2}$,
$$
                        p^2\ge t^2(1-c^2).                    \tag{3}
$$
At the midpoint Cauchy gives $\mathbb E x^2\ge t^2$ from
$p^2\le\mathbb E x^2\,\mathbb E n^2$ and $\mathbb E n^2\le1-c^2$.
Here $p>0$. By symmetry the two diagonal tests in (1) now both
follow from $\mathbb E\sqrt{1-x^2}\le\sqrt{1-t^2}$.

## Every split ratio

For $-1<u<1$ define
$$
 B=\mathbb E\frac{x^2(1+uxn)}{1-u^2x^2},\qquad
 C=\mathbb E\frac{1-n^2}{1+uxn}.
$$
A weighted Cauchy inequality gives
$$
 (p+uB)^2\le B(1+up+u^2B-C),\qquad C\ge c^2/(1+up).
$$
For the first, the left side squares the expectation of
$x(n+ux)/(1-u^2x^2)$. Use the weight in $B$ and the identity
$$
 \frac{(n+ux)^2}{(1-u^2x^2)(1+uxn)}
 =\frac{1+uxn}{1-u^2x^2}-\frac{1-n^2}{1+uxn}.
$$
Cancel $u^2 B^2$ and use (3) to get
$$
 p^2\le B\frac{1-u^2p^2-c^2}{1+up}
     \le B\frac{p^2(1-u^2t^2)}{t^2(1+up)} .
$$
Consequently for $f_u(x)=(1-x^2)/(1-ux)$, symmetry gives
$$
 \mathbb E[(1+n)f_u(x)]
   = 1+up-(1-u^2)B
   \le \frac{(1-t^2)(1+up)}{1-u^2t^2}.                       \tag{4}
$$
For $1-n$ replace $u$ on the right by $-u$.
The right sides are the values at $\pm p$ of the affine line
interpolating $f_u$ at $-t,t$. This description works even
when $p>t$.

Now average with $u=2w-1$, $w$ of beta law with parameters
$\alpha,1-\alpha$. This replaces $f_u(x)$ by $g(x)$. For
$|x|<1$ substitute $w/(1-w)=y(1+x)/(1-x)$ in the beta integral,
so that the integrand including the density becomes
$g(x)y^{\alpha-1}/(1+y)$ divided by the same beta constant.
At the endpoints both functions vanish. The affine line
for $g$ is $(\cosh s+(x/t)\sinh s)/\cosh L$. Thus
$$
 \cosh L\,e\,\mathbb E[(1\pm n)g(x)]
                 \le e\cosh s\pm d\sinh s.
$$
These are exactly the two tests for (1), proving the theorem.

## Omitting the averaging can give a negative partial transpose

Consider the star with centre $v$ at $t=9/41$ and two leaves
at $r=1/10$. Write $u=r^2$, $E=I+uXX$ and $T=ZZ$ on the
leaves, using juxtaposition here for tensor products. Put
$$
 k=t(1-u)/(1+u),\qquad
 tTE-kE=\sum_{j=X,Y,Z} c_j(I-jj),\qquad
 (c_X,c_Y,c_Z)=(ku,tu,-t).
$$
Take $w_j=|c_j|/(1-k\operatorname{sign} c_j)$.
Use centre poles of sign $\operatorname{sign}c_j$ with leaf
operators $w_j(I-jj)$. The remaining identity coefficient is
$E'=E-\sum w_j(I-jj)$. Give this entire part centre coordinate
$x=k$. This gives exactly the required $X_v$ coefficient.

To supply the remaining $Z_v,Y_v$ coefficients, respectively
$r(XI+IX)$ and $t r(YZ+ZY)$,
use opposite centre coordinates of magnitude $\sqrt{1-k^2}$
along the required axis while keeping $x=k$. Pair their signs
with the word on the leaves. Each word of coefficient $a$
consumes $|a|/\sqrt{1-k^2}$ units of identity in $E'$. There
is room to prepare everything in products since
$$
         u+2\sum_j w_j+2r(1+t)/\sqrt{1-k^2}<1 .
$$
Any remaining mixed centre with coordinate $k$ can be resolved
into pure factors at that coordinate.

Take $M=I+XX+YY+ZZ$, twice the swap, hence positive after
transposing one leaf. Its normalized pairing with $I-jj$ is
zero for all three axes. Consequently
$$
 \frac{\operatorname{tr}(M R_0)}4
   =(1+u)\left(1-\sqrt{(1-k^2)/(1-t^2)}\right)<0.
$$
Thus this preparation gives a remainder with negative partial
transpose. Averaging by $X_v T$ alone preserves the violation.
The full stabilizer average removes it. This example concerns
a particular preparation and has no bearing on separability
of the split star itself.

## Formalization

Written proof without Lean formalization. Run
`python3 -B twirled_interpolation_check.py` with assertions enabled.
The [exact checker](twirled_interpolation_check.py) verifies the
three-site construction, 458,752 graph-label quadruples over all
two-by-three backgrounds at fixed rational rates, and 1,792
rational instances of the scalar kernel inequality. The beta
integral and the general inequalities are proved above.
