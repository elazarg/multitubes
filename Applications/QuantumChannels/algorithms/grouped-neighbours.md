# Positive grouped weights can still require entanglement

An exact share of the root diagonal can be negative. Grouping by
just the marked neighbours solves the sign problem when all
marks lie in the closed neighbourhood of the root. The resulting
operator question is harder. We give an eight-qubit obstruction
even for arbitrary local axes.

**Theorem.** On an eight-cycle, require the independent set
$\{0,2,5\}$ to occur together in the zero-pattern partition
expansion. The resulting joint operator is positive, fixed by
every partial transpose, and entangled. Thus the
[joint merge](joint-merge.md) for a set contained in one
colour cannot extend to arbitrary independent sets.

The obstruction concerns a summand. The cycle itself and the
marked graph giving rise to the summand have preparations.
Independent phase noise requires the sum over the patterns.

## Grouping the neighbours

In the [neighbour split](neighbour-sectors.md) let $x$ be
the root, $A$ its neighbours and $U=G-x$. Assume the marks
on $U$ form a set $C\subseteq A$. Give $x$ the bit
$|C|\bmod 2$. Put $L=U-C$, $R=A-C$ and $B=U-A$.
For $T\subseteq C$ put $I=\{x\}\cup T$. On $L\cup I$
delete the edges from $x$ to $T$ to make $I$ independent.
Write $P_D=\partial D\cap L$ for $D\subseteq I$.
Set
$$
 w_T=[z_{C-T}]\frac{H_0^L}{H_C^{U-T}},\qquad
 b_I=2^{-|I|}\sum_{D\subseteq I} r_{P_D}^L r_{P_{I-D}}^L .
$$
Both are nonnegative series on $L$, by restriction and the
signed logarithm. The signed shares satisfy
$$
                 \sum_{S\cap C=T} d_S=[z_R]w_T b_I .           \tag{1}
$$
Here $S$ ranges over subsets of $A$. Indeed, keeping exactly
$T$ on $C$ in the numerator of the share formula amounts
to extracting $z_T$ from $H_R^{L\cup T}$ after reversing
the signs on $R\cup T$. Its two factors then have sign
reversals $R\cup T$ and $T$. Assign each site of $T$ to
one copy. The remaining masks are $R\triangle P_J$ and
$P_{T-J}$ for $J\subseteq T$, which gives $b_I H_0^L$
by symmetry of the two copies. Extracting $z_{C-T}$ from
the reciprocal proves (1).

For the operator calculation keep the variables on $R$
free until the end. In the diagonal $[U]r_A^U F_C^U$
take all terms where $F_C^U$ supplies some variable on
$C$ as smaller replicas with nonnegative weights. The
same calculation as in (1), extracting just $z_C$, leaves
$[L]\sum_T w_T b_I F_0^L$.

On the edited graph let $V_I$ sum $K_Y z_Y$ over
$Y\subseteq L$ such that $I\cup Y$ has even degrees.
The contribution paired with this remaining diagonal is
$$
         [L]\sum_T w_T\left(b_I F_0^L + K_I V_I/H_0^L\right). \tag{2}
$$
Here the generators in (2) are those of the original graph.
Indeed $w_T=0$ unless $|C-T|$ is even by mark parity.
When the parities agree, deleting the edges from $x$ to
$T$ changes the odd degrees of a selection containing $I$
precisely at the marked sites of that selection. The
reciprocal on omitted sites gives $w_T/H_0^L$ as claimed.

## A joint operator on the edited graph

Take the zero pattern on $L\cup I$ on the edited graph.
In numerator and denominator keep just selections meeting
$I$ in all or none of it. Multiply the coefficient of $z_I$
in the quotient by $-(-1)^{|I|}$. This is the signed
contribution from putting $I$ in one partition part.
In edited generators it is
$$
      J_I=b_I F_0^L-(-1)^{|I|}K_I V_I/H_0^L .                  \tag{3}
$$
In fact the denominator is $H_0^L(1+(-1)^{|I|}z_I b_I)$,
by assigning the independent vertices to the two copies.

A product preparation of (3) on each restriction would
suffice for (2). A local conjugation by $Z_x$ can change
the transverse sign. Restoring the deleted edges also
requires only local rotations on this support. In the
diagonal every site of $I$ uses just identity or $Z$.
In the transverse words each uses $X$ before restoration,
since $Y$ sees every site of $I$ evenly. Restoring the edges
changes $X$ to the Pauli $Y$ at sites of odd restored degree
with one common overall sign. Rotations about $Z$ and a
possible sign reversal implement this change. Omitted
qubits are handled by computational conditioning.

## The eight-cycle

Number the sites from zero around the cycle and take
$I=\{0,2,5\}$. This is the edited graph obtained from a
root $5$ joined additionally to $0,2$, with $C=T=\{0,2\}$.
Write $V$ for the full cycle and abbreviate
$M=K_3+K_4$, $N=K_6+K_7$. Direct expansion gives
$$
 J=[V-I]J_I
   =71+36K_1+(24+12K_1)(M+N)+(8+4K_1)MN+4K_I+K_V .            \tag{4}
$$
To check the coefficients, proper even selections on the
cycle are independent. Those avoiding $I$ choose at most
one site of each pair $34,67$ and optionally site $1$.
Those containing $I$ consist just of $I$ itself. Invert
the denominator on $V-I$ using
$H_0^{V-I}=(1-z_1)(1-z_3-z_4)(1-z_6-z_7)$.
The joint denominator adds $z_I(-1+z_{V-I})$.
Thus the diagonal of (4) comes from
$(1-z_{V-I})/(H_0^{V-I})^2$ times the exterior numerator.
The two remaining coefficients follow from $1/H_0^{V-I}$.

All letters in (4) are real $X,Z$ or identity, so every
partial transpose fixes $J$. In the joint generator basis
the first four terms have minimum $3$ at
$K_1=-1$, $M=N=-2$ and are at least $11$ otherwise.
At the minimum $K_V=-K_I$. Thus $J$ is positive and its
kernel consists of the four labels obtained by reversing
an even subset of $I$ from all minus.

## A product inequality on this face

For a product vector orthogonal to the four labels, with
real one-qubit factors, we claim
$$
 \langle (1-K_1)(M+N-2MN)\rangle
        \ \ge\ (12+8\sqrt2)\langle K_V\rangle .               \tag{5}
$$
This suffices. A separable $J$ would admit such a mixture
by averaging over all partial transposes, splitting the
real factors into real pure states and using positivity
at the kernel labels. But on $J$, with trace pairing divided
by $2^8$, the left side is $4(24-12)-8(8-4)=16$ and
the expectation on the right before scaling is $1$.

Write $x_j,z_j$ for the real Bloch coordinates of the
normalized factors, $x_j^2+z_j^2=1$. Measure $Z$ on $I$,
obtaining signs $s=(s_0,s_2,s_5)$ with probability $p_s$.
Set
$$
 \begin{aligned}
 w_s&=1-x_1s_0s_2,\\
 f_s&=1-x_3 z_4 s_2-z_3 x_4 s_5,\\
 g_s&=1-x_6 z_7 s_5-z_6 x_7 s_0 .
 \end{aligned}
$$
All three are nonnegative. Crucially,
$$
                  p_s w_s f_s g_s=p_{-s}w_s f_{-s}g_{-s}.      \tag{6}
$$
To see this, resolve the overlap with the all-minus graph
vector into eight amplitudes by the computational bits on
$I$. The four vanishing overlaps are the even Walsh
coefficients of these amplitudes. Opposite amplitudes
therefore sum to zero. Their squared moduli are proportional
to the two sides of (6). Indeed the conditional graph on
the five remaining sites is a singleton and two edges.
On an edge the all-minus projector has a two-generator
term with two Pauli $Y$ letters, of zero expectation on
a real product. The remaining terms give $f_s/4$ and
$g_s/4$, and the singleton gives $w_s/2$.

Write $D=\langle K_I\rangle$, $W=\langle K_V\rangle$ and
$\lambda=|x_0 x_2 x_5|$. Averaging in (6), or expanding
the all-minus projector with the other three kernel labels,
gives $\sum_s p_s w_s f_s g_s=D-W$. The left side of
(5) is therefore
$$
                 \sum_s p_s w_s(f_s+g_s)-2(D-W).              \tag{7}
$$
If $\lambda=0$ both $D,W$ vanish and (7) is nonnegative.
Otherwise $\sqrt{p_s p_{-s}}=\lambda/8$. Put
$u=z_3z_4$, $v=x_3x_4$, $r=z_6z_7$, $t=x_6x_7$ and
$$
 A_s=\sqrt{f_s f_{-s}}=|u-vs_2s_5|,\qquad
 B_s=\sqrt{g_s g_{-s}}=|r-ts_0s_5|.
$$
For $w_s>0$ and $A_s B_s>0$, (6) gives
$$
 p_s(f_s+g_s)+p_{-s}(f_{-s}+g_{-s})
            =\frac{\lambda}{4}(A_s/B_s+B_s/A_s).
$$
For example $p_s f_s=(\lambda/8) A_s g_{-s}/B_s$.
If one square root vanishes both must vanish by (6),
with opposite zeros in $f,g$. The pair sum is then
$2(p_s+p_{-s})\ge\lambda/2$. Hence the first sum in
(7) is at least $2\lambda$. Since $D-W$ is the uniform
average of $\lambda w_s A_s B_s$ by (6), it is at most
$\lambda$. This proves (5) when $W\le0$.

## The cost of a positive full word

Suppose $W>0$, so $D\ge W>0$. Write
$a=|u|$, $b=|v|$, $c=|r|$, $d=|t|$ and $q=|x_1|$.
Then $D=\lambda ac$, $W=\lambda qbd$. Change the two
uniform signs $s_2s_5,s_0s_5$ by the signs of $uv,rt$
respectively, calling the results $j,k$. Their product
changes by the sign of $x_1$ since $D,W>0$. Thus
$$
 A_s=|a-bj|,\qquad B_s=|c-dk|,\qquad w_s=1-qjk .
$$
The uniform average of $(1-qjk)(a-bj)(c-dk)$ is
$ac-qbd=(D-W)/\lambda$. Taking absolute values of the
last two factors gives the same average by (6). Hence
both opposite-sign cases give nonnegative products.
In fact $a>b$ and $c>d$, since a single vanishing factor
in either case contradicts (6).

In the pair sum bound, split $1-qjk=(1-q)+q(1-jk)$.
The first term uses the lower bound two on a ratio plus
its reciprocal. For the second, average over $j=-k$.
By arithmetic and geometric means the two ratios
$(a+b)/(c-d)$ and $(c+d)/(a-b)$ and their reciprocals
give a lower bound $\rho+1/\rho$ on that average, where
$$
 \rho=\sqrt{\frac{(a+b)(c+d)}{(a-b)(c-d)}}\ge
       \frac{1+y}{1-y},\qquad y=\sqrt{bd/(ac)} .
$$
The inequality follows from $b/a+d/c\ge2y$.
Thus the first sum of (7) is at least
$\lambda(2+4qy^2/(1-y^2))$. Since $a+b,c+d\le1$ by
Cauchy--Schwarz, $ac\le(1+y)^{-2}$. Dividing (7) by
$W$ gives the lower bound
$$
 2+\frac{2(1-ac)}{qbd}+\frac{4}{ac(1-y^2)}
 \ \ge\ 4+\frac4y+4\frac{1+y}{1-y}\ \ge\ 12+8\sqrt2 .
$$
The last minimum occurs at $y=\sqrt2-1$. This proves (5).

## Equality

The constant in (5) is sharp. Put $y=\sqrt2-1$,
$a=(1+y)/2$, $b=(1-y)/2$, $l=\sqrt{ab}$.
Give sites $0,1,2$ Bloch coordinates $(x,z)=(1,0)$,
sites $3,4,6,7$ coordinates $(\sqrt b,\sqrt a)$, and
site $5$ coordinates $(y,2l)$. Only $s_0=-s_2$ contributes
in the weighted sums. There $f_sg_s=1-2ls_5$ and
$f_s+g_s=2-2ls_5$. Consequently
$$
 \sum_s p_s w_s f_s g_s=1-4l^2=y^2=D-W .
$$
The sum minus $D-W$ is a positive multiple of the sum of
the four squared overlaps. This follows by expanding the
four projectors and averaging, which keeps exactly the
selections containing all or none of $I$. Real factors
kill every word with a Pauli $Y$ letter. Thus this product
is on the required face. In (7) it gives $1-y^2$, while
$W=yb^2$. The ratio is $12+8\sqrt2$.

The [exact repair](piece-log.md) supplies two missing stabilizer
words from the same marked replica. It also gives a matching
lower bound for additions of standard two-term columns when
the repaired operator must have a Pauli preparation.

## Formalization

Written proof without Lean formalization. Run
`python3 -B grouped_neighbours_check.py` with assertions enabled.
The [checker](grouped_neighbours_check.py) reconstructs (4)
by joint division and verifies all 256 eigenvalues, the
kernel, both sides of the separation and the scalar equality
calculation. It tests (1) and (2) on all 3,425 choices of root
and nonempty subset of its neighbours on two-connected
bipartite representatives through eight vertices. It finds
4,345 negative individual shares, verifies 158,008 grouped
coefficients and compares 783,904 operator coordinates.
