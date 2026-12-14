# Keeping formal copies at a fixed noise level

Suppose several sites have the same neighbourhood $N$. We want
to set some of their variables to actual coherences while keeping
others formal. A formal variable lets us recover a coefficient
and choose separately what to do with its diagonal. This is
useful when the site will later be split between two endpoints.

Leave all contacts formal.
Use the notation of the [pair proof](pair-doubling.md), with $T$ now the product of $Z$ on all of $N$.
Assume the constant and linear coefficients before copying
have coefficientwise Pauli preparations, with axis groups
$P_X,P_Y,P_Z$ of the linear coefficient satisfying
$RP_X\ge A$. All other fixed sites lie in the colour
of the copies. There is no degree bound in this implication.

**Theorem.** In the [one-copy construction](squarefree-split.md#one-step)
let the fixed copies have coherences $t_i\in[0,1)$ and put
$$
 t=\tanh\left(\sum_i\operatorname{arctanh}t_i\right).
$$
If $t\ge(3-\sqrt5)/2$, any number of further copies may stay
formal. Every squarefree coefficient in the remaining variables
of the graph quotient has a Pauli product preparation.

On five terminals start with one representative per type.
For each type independently one may keep a single representative
formal, fix all copies, or keep any number formal if the fixed
copies of that type meet the bound. Indeed after each step the
coefficients have Pauli preparations and all fixed sites are
in one colour. The even-part bound in the proof of
[successive splitting](squarefree-split.md) therefore applies
at the next representative.

## One consequence for independent noise

In the [sixth-terminal construction](physical-transfer.md)
suppose $|A\setminus D|\le1$ but other sites of type
$A\triangle D$ occur. At any positive singular pass where
these sites have combined coherence at least $(3-\sqrt5)/2$,
the resulting state is fully separable and the local
equivalence holds, provided we added one terminal and
the resulting graph is two-connected. Here the five-terminal starting graph
may have arbitrary multiplicities. To see this, merge the two
neighbours of the new terminal. Fix the other classes first, then use the theorem
on the repeated type leaving the merged site formal. This
supplies the two coefficients for the averaging proof, with
all original terminals formal. The strict saving is unchanged.

The [physical cost comparison](physical-twins.md) removes the
coherence bound for this application. The coefficient question
at small combined coherence remains open.

## Splitting a positive formal degree

Write $h=\sum_i\operatorname{arctanh}t_i$. Give each formal
copy a squarefree variable and let $q$ be their sum. Put
$$
 L(u)=(\cosh u-R\sinh u)^{-1},\quad G=(1-tR)^{-1},\quad
 R'=(R-t)G.
$$
Then
$$
 L(h+q)=\frac{G}{\cosh h}
                  \frac{1}{\cosh q-R'\sinh q}.
$$
The copy quotient is $L(h+q)$ times the product of
$\cosh x_i+X_i T\sinh x_i$ times $A+(\prod_i Z_i)D$.
Here $x_i$ is the hyperbolic angle or the formal variable.
At formal degree zero use the fixed-copy construction,
conditioning on the omitted bits. Its only required estimate
is $G(P_X-tA)=P_X+tG(RP_X-A)\ge0$. Work at full degree on
$m\ge1$ formal labels, since omitted labels can again be
restored by conditioning.

Use the [odd-copy proof](squarefree-twins.md#separating-the-copies)
for each choice of selected labels. For an odd selection use
the $Y$ group. For an even selection the required operator
is $D$ times the scalar weight, up to the indicated Pauli
string and sign. The $Z$ group supplies $RD$, so we would
divide the weight by $R$. This division is harmless whenever
$j\ge1$ formal labels are unselected. Indeed the scalar then
contains $L^{(j)}(h)$ and $L^{(j)}(h)/R$ has nonnegative
coefficients. For the odd derivatives at zero use
$$
 L_{\rm odd}(u)/R=\frac{\sinh u}{1-(R^2-1)\sinh^2 u}.
$$
For positive even orders use
$$
 L_{\rm even}(u)/R=\cosh u\left(R^{-1}
 +(R-R^{-1})\sum_{k\ge1}(R^2-1)^{k-1}\sinh^{2k}u\right).
$$
Since $R^{-1}=R(-_N z)$, the difference is nonnegative, and
the $k=1$ term with the first term gives at least $R$ at
each positive even derivative. Taylor translation to $h$
is valid since each formal coefficient of
$L(u)=e^u/(1-(R-1)e^u\sinh u)$ is entire.

The identity costs in the two groups are $P_Y$ and $P_Z$
respectively times $m![q^m] (L(h+q)\sinh(h+q))$, since
$L\cosh=1+RL\sinh$. Thus if we preserve the total costs
the rest of the proof is unchanged. In particular the diagonal
calculation uses $RP_X-A$, $P_X\pm TA$ and scalar series
nonnegative in both sums of angles on the two signs of a word.
Those series remain nonnegative after fixing angles.

Group the exceptional even selections with all formal labels
selected. Their total signal is $bGD$ where $b=t$ for odd $m$
and $b=1$ for even $m$. For odd $m$ pair this family with
even selections omitting just one prescribed formal label.
For even $m$ omit just two prescribed labels instead. The
total identity budget of the paired families is $K P_Z$, with
$$
 K=\begin{cases}
 G(t+R')/R=(1-t^2)G^2,&m\text{ odd},\\
 2G(R')^2/R,&m\text{ even}.
 \end{cases}
$$
Indeed the first two derivatives of the last factor of $L(h+q)$
are $R'$ and $2(R')^2-1$. Within either family all fixed-label
weights are proportional to products of hyperbolic sines and
cosines. Thus we may distribute a preparation in those same
proportions.

It suffices to give a linear map $U$ with
$$
           U(RD)=bGD,\qquad 0\le U\le K                       \tag{1}
$$
where $K$ acts by multiplication and both $U,K-U$ must
preserve coefficientwise preparations. Apply them to
$P_Z\pm RD$. The second map supplies exactly the other
family's signal, since the two signals sum to $KRD$.

## The parity calculation

We have $R'/R=1+tG(R-R^{-1})\ge1$ and $R'\ge1$.
Thus in either case $K\ge K_0=(1-t^2)G^2=G(1+tR')$.
Indeed the even case gives at least $2GR'$.
For $t\ge1/2$ simply multiply by $bG/R$.
Indeed $G/R=R^{-1}+tG$ is nonnegative by expanding in $R-1$
and using $R^{-1}=R(-_N z)$. In $tG$ the coefficient of
$R-1$ is $(t/(1-t))^2\ge1$. For odd $m$ the complementary
multiplier is $GR'/R$. For even $m$ it is
$G(2(R')^2-1)/R$, nonnegative by the derivative argument.

For smaller $t$ put $w=\tfrac12\log R$,
$u=t/(1-t)$, $s=\sinh^2 w$, $\lambda=4u(1+u)$.
The [signed logarithm](signed-log.md) makes $w$ nonnegative
coefficientwise and odd under reversal on $N$. Write
$D=e^w D_0$. Then $D_0$ is odd, since the numerator of
$D$ is odd and the remaining denominator is the symmetric
geometric mean of the two signed denominators. Consequently
the odd and even parts of $RD$ are $D_0\cosh 3w$ and
$D_0\sinh 3w$. The matching parts of $GD$ are
$$
        (1+u)D_0\frac{\cosh w}{1-\lambda s},\qquad
        (1+u)(1+2u)D_0\frac{\sinh w}{1-\lambda s}.
$$
Thus define $U$ by multiplying odd and even contact degrees
respectively by
$$
 \frac{b(1+u)}{(1-\lambda s)(1+4s)},\qquad
 \frac{b(1+u)(1+2u)}{(1-\lambda s)(3+4s)} .                   \tag{2}
$$
The triple-angle formulas prove the identity in (1).
The hypothesis is exactly $\lambda\ge4$. Pairing consecutive
terms in the alternating geometric expansions shows that the
two series are nonnegative and bounded above by their
respective constants times $(1-\lambda s)^{-1}$. Since
$0<u<1$, both constants are at most $1+2u$.

Finally the even part of $K_0$ is
$$
 (1+2u)\frac{1+(4u^2-4u)s+8u^2s^2}{(1-\lambda s)^2}
               \ge\frac{1+2u}{1-\lambda s}.
$$
The difference has numerator $(1+2u)8u^2(s+s^2)$.
Keeping odd or even coefficients is positive, and $K$ itself
is nonnegative. This proves (1) and the theorem. $\square$

For $0<t<(3-\sqrt5)/2$ the first multiplier of (2) has
negative linear coefficient in $s$. Already on three contacts
the top triple selection forces its constant and the remaining
single selections require this correction. This limits the
parity multipliers used here. The unrestricted separability
question stays open.

## Formalization

Written proof without Lean verification. The [exact check](mixed_copies_check.py)
works directly in the variable $w$ through order 16. It checks
all formal counts from one to ten at each of six rational fixed
levels, including $191/500$ just above the bound. It compares
the two allocations with the derivatives of $L$ and tests the
coefficient signs and the equality of the two identity costs.

```sh
python3 -B Applications/QuantumChannels/algorithms/mixed_copies_check.py
```
