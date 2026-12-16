# What survives cancellation of hub contacts?

Use the [repeated-hub problem](hubcost.md). For a selection of hubs
with background contact sets $A_1,\ldots,A_m$, let
$$
 T=A_1\triangle\cdots\triangle A_m,\qquad
 B=H-T,\qquad A(j)=\mathop{\triangle}_{h:j_h=1} A_h .
$$
The hubs can have either colour. The sets $A_h$ can overlap,
and can be large even when $T$ is empty.

Write $V$ for the background operator, normalized to identity
coefficient one, and $V_0$ for the same operator with all
coherences on $T$ set to zero. Write $U_D$ for the Pauli $Z$
string on $D$, $\tau_D$ for conjugation by it, and
$R_D^G=Z_G(-_D t)/Z_G(t)$ for a sign ratio, restricting masks
to the indicated graph. Assume $V$ is interior to the fully
separable cone. For the upper bounds assume the independent-noise
implication on all induced subgraphs of $H$ at all passing
coherences. Thus these bounds can be used on a background
smaller than a first failure.

**Theorem.** If $T$ meets each connected component of $H$ at
most once, the cost of the selected flip obeys
$$
 L\le C(1)\le \prod_h R_{A_h}^H .                                      \tag{1}
$$
In particular, if every subset of hubs has this property then
the closed regions of exponential rates for the two tests agree.
A strict violation for one subset requires a component with at
least two surviving contacts or a failure of the background
hypotheses.

## No surviving contact

For $T=\varnothing$ we have an exact formula without any
background assumption beyond interiority. Put
$$
 g_j=\min\{g: V\le_{\rm sep}g\tau_{A(j)} V\}.
$$
Then
$$
                         C(k)^{1/k}=L=C(1)=\max_j g_j .                   \tag{2}
$$
Indeed $O=V$. Use any decomposition of $V$ into pure products
of weights $v_i>0$, and put $d_{ij}=v_i$ for every word.
This works for all laws simultaneously at the proposed cost.
Conversely put equal mass on one word $j$ and its complement.
This law is balanced and both diagonals are identical. For
each term $\Re v_i\le(d_{ij}+d_{i,\bar j})/2$. Taking the
Hermitian part gives the comparison defining $g_j$. The
fixed-law tensor rule gives the lower bound in every power,
and tensoring the same list gives the upper bound.

The all-minus expectation after colour transpose, applied after
the sign shift, implies $g_j\ge R_{A(j)}^H$. Equality holds for
every word when all induced squarefree operators are separable,
by the [sign comparison](physical-transfer.md#averaging-over-the-formal-sites).
For arbitrary passing independent inputs on certified backgrounds
this gives the rate by maximizing a scalar sign ratio.
With just the induced physical hypothesis,
$g_j\le (R_{A(j)}^H)^2$ by
[successive erasure](independent-split.md#paying-less-than-twice-as-much-for-one-more-contact).
Both $A(j)$ and $A(\bar j)$ give the same mask, hence the
square is bounded by the product in (1) by sign submultiplicativity.
This also shows how any failure of the squared sign comparison
would violate the original conjecture on repeated backgrounds
with two equal hubs, when the mask lies in one colour.

## Paying for the surviving contacts only

Let $q$ be any cost of an expansion on normalized pure products,
$$
 V U_T=\sum_i v_i P_i,\qquad
 \sum_i |v_i|P_i\le_{\rm sep} q V_0.
$$
Write $a=Z_H(t)/Z_B(t)$ and $r=Z_H(-_T t)/Z_B(t)$.
We claim
$$
 C_\lambda\le\frac q a
     \prod_j(R^{B}_{A(j)})^{2\lambda_j},\qquad
 C(1)\le \frac q r\prod_h R^H_{A_h}.                             \tag{3}
$$
First $V\ge_{\rm sep} a V_0$. Erase sites in $T$ one at a time,
interpolating between zero and the colour threshold at that site.
The threshold state is fully separable by hypothesis, and the
coefficient on zero is the ratio of the all-minus sums before
and after erasure. Frozen sites are computational controls and
the ratios telescope. On $B$ use the squared comparison above
at mask $A(j)$, conditioning on the frozen bits of $T$. Thus
$$
 D_j=\tau_{A(j)}V\ge_{\rm sep}
                a (R^B_{A(j)})^{-2}V_0.
$$
Take $d_{ij}=|v_i| G/(R^B_{A(j)})^2$, with
$G=\prod_j(R^B_{A(j)})^{2\lambda_j}$. This gives the first bound.

Balance and sign submultiplicativity give $G\le\prod_h R^B_{A_h}$.
Hence replacing $G$ in the list by $\prod_h R^B_{A_h}$ works
simultaneously for every balanced law, giving a one-copy bound.
In the [signed logarithm](signed-log.md), subtracting the
log ratios on $B$ from those on $H$ retains precisely terms
meeting $T$. Every monomial odd on $T$ is among them and is
odd on at least one $A_h$. Thus
$\prod_h R^H_{A_h}/R^B_{A_h}\ge R_T^H=r/a$, proving (3).

For a singleton $T=\{i\}$ let $u$ be the ratio of its given
coherence to its colour threshold. Then $r=1+u$ and
$V=V_0+u(V_*-V_0)$ with $V_*$ at that threshold.
The first signal $V_0 Z_i$ costs $V_0$ by conditioning on the
computational bit. For the second, take any pure product
preparation of $V_*$. A local factor with entries
$\left(\begin{smallmatrix}b&z\\\bar z&d\end{smallmatrix}\right)$
contributes to $(V_*-V_0)Z_i$ the factor
$\left(\begin{smallmatrix}0&-z\\\bar z&0\end{smallmatrix}\right)$.
It is $i$ times half the difference of the two positive factors
with unchanged diagonals and upper entries $iz,-iz$.
Their absolute cost is the diagonal factor. Summing gives
$q=1+u=r$. Across components the expansions tensor and $r$
multiplies, proving (1).

For larger $T$ a general bound is $q\le\prod_{i\in T}(1+t_i/s_i)$
for any positive coherences $s_i\ge t_i$ on those sites keeping
the rest fixed and passing the colour test. Take a preparation
at $s$ and use the same two local operations on each factor,
scaling the second by $t_i/s_i$. Their sum gives exactly the
dephased local matrix multiplied on the right by $Z_i$.
The product of diagonal costs gives the bound. This costs more
than $r$ in general, so (3) alone does not settle the conjecture.

## Linear dependencies can pay for all the contacts

Assume every induced squarefree operator on $H$ is fully
separable. If every $A_h$ is a binary
linear combination of the others, then **(1) holds for this
selection, without a bound on the size of $T$**.

Indeed one can take $q\le1/a$ by the
[contact estimate](contact-moments.md#how-much-must-be-covered).
For clarity, expand $V$ in the selections $J\subseteq T$.
Each summand $X_J=t_J K_J V_0$ satisfies
$b_J V_0\ge_{\rm sep}\pm X_J$ with $\sum b_J\le1/a$.
To check this even if $T$ has internal edges, scale its
coherences by separate variables $z_i$. Put $b_J$ equal to
the squarefree coefficient at $J$ of $Z_B/Z_H(z)$. The
coefficients are nonnegative by the signed logarithm and the
sum bound follows by evaluation at one. In the same coefficient
of $Z_B V(z)/Z_H(z)$ average the conjugations by $Z$ flips on
$J$ with prescribed parity. Only the empty and full numerator
selections survive, giving the asserted bounds when $J$ is
nonempty. The empty case is immediate. All coefficients before
averaging are separable by the induced squarefree hypothesis and
the [physical averaging argument](physical-transfer.md#averaging-over-the-formal-sites).
Use half the difference of the two prepared operators.
To obtain $X_J U_T$, first condition on the computational bits
of $T-J$ and multiply the coefficients by the corresponding
signs. On each site of $J$ apply the off-diagonal rotation above.
The target there is entirely off-diagonal, and the absolute
cost is the dephasing of the original cost. Thus the cost
remains $b_J V_0$.

Every monomial odd on $T$ must be odd on at least three masks.
Indeed an odd count of one would separate the corresponding
mask from the span of the others. The logarithm proof now gives
$\prod_h (R^H_{A_h}/R^B_{A_h})\ge(r/a)^3$.
We have $r\ge1$ by restoring the sign-reversed sites of $T$
one by one. Each increment is its coherence times a positive
signed sum on the previous graph, divided by $Z_B$. Since
$a\le1$, the one-copy cost is bounded by
$a^{-2}\prod_h R^B_{A_h}\le\prod_h R^H_{A_h}$, as claimed.
For example this works for $A,D,A+D,A+D$, where $+$ denotes
symmetric difference, with arbitrary $A,D$ on one colour.

The [connected zero-sum test](hubsyndrome.md) extends this
argument by deleting dependent masks one at a time. It also
settles some independent masks and characterizes equality when
the test succeeds.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hubxor_check.py` with assertions enabled to check
625 local rotations and 43,904 scalar mask comparisons exactly.
