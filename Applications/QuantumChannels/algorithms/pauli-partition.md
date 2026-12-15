# When do Pauli axes suffice for a separable graph state?

Suppose we know how to prepare a state by mixing products of
single-qubit states. Can we use just the six eigenstates of
$X,Y,Z$ at each site? We study this question on a complete
bipartite graph. Start with independent dephasing at the
separability threshold. Subtract one other independently
dephased state, leaving a correlated remainder. The answer
turns on a subset product, even though finding the original
thermal threshold takes only a few scalar products.

**Theorem.** For the rational inputs defined below, deciding
whether the remainder is a nonnegative mixture of products of
Pauli eigenstates is coNP-complete under polynomial-time many-one
reductions. Hardness holds with three vertices opposite the
distinguished site, even on fully separable instances for which a
single specified product with three tilted axes, averaged over
the graph stabilizers, suffices in addition to Pauli products. On every hard instance that fails
the Pauli test, three tilted sites in some product are necessary.
With at most two opposite vertices the decision takes linearly
many arithmetic operations. For arbitrary sizes the largest
removable weight admits a polynomial-time additive approximation.

## The family

Take the complete bipartite graph with sides $L,R$, both nonempty,
and $j\in L$. Let $K_i=X_i\prod_{k\sim i}Z_k$ and write $K_S$
for products. Use positive rational coherences $t_i<1$ given
in binary. The independent thermal operator is
$V=\prod_i(I+t_i K_i)$, with trace equal to the dimension.
Write $t=t_j$, $U=L-\{j\}$ and consider
$$
 W=V-\mu(I+K_j)\prod_{i\in U}(I+t_iK_i),\qquad 0\le\mu<1 .
$$
The second preparation before scaling turns off the coherences
on $R$ and sets the one at $j$ to one. Measuring $R$ in the
computational basis leaves a product up to known local signs.
Use rational $\mu$. It is the actual weight removed, including
the scale factor in the [isolated-centre problem](thermal-reserve.md).

For a side $C$ and signs $z$ let $E_C(z),O_C(z)$ be the even
and odd parts of $\prod_{i\in C}(1+t_i z_i)$ under $z\mapsto-z$.
Omit the argument at all plus. Put
$$
 P=E_R,\quad Q=O_R,\quad
 D_0=\prod_{i\in U}(1-t_i),\qquad B=\prod_{i\in U}\frac{1+t_i}{1-t_i}.
$$
Require the threshold equation
$$
             P(1-t)=Q(1+t)B .
$$
Indeed partial transposition on one colour multiplies a
stabilizer product by minus one exactly when both selected
counts are odd. Each selected edge contributes one sign.
Thus the eigenvalue at all negative generator signs after
transposition is $P(E_L-O_L)-Q(E_L+O_L)$, zero by this
equation. Full separability of $V$ follows below. Increasing
$t$ makes that eigenvalue negative, impossible for a mixture
of products. All input conditions are checkable in polynomial
time. One may reject inputs outside this family.

## The cost of a sign word

For a sign word $z$ on $L$ fix $z_j=1$ and put
$$
 D=\prod_{i\in U}(1+t_i z_i),\qquad
 d=D/D_0=\prod_{i\in U:z_i=1}\frac{1+t_i}{1-t_i}.
$$
Write $[x]_+=\max(x,0)$. The exact limit on $\mu$ is the
minimum over these subset products of
$$
 h(d)=\frac P2\left(1+t-\frac{1-t}{d}\right)
      -\frac{P-1}{2}\left[1+t-\frac{(1-t)B}{d^2}\right]_+ .
$$
In particular one violating subset certifies failure.

Here is a proof using the [parity cost formula](colour-reserve.md).
Split the stabilizer products $K_S K_T$, with $S\subseteq L$
and $T\subseteq R$, by the parities of $|S|,|T|$. The even-even
products use only $X$ and identity. Their value on $X$ signs
$z,w$ is $E_L(z)E_R(w)-\mu D$. The other three classes require
the following payments from this diagonal. Their exact costs are
$$
\begin{array}{ll}
 \text{odd-even} & |O_L(z)-\mu D|+(P-1)|O_L(z)|,\\
 \text{even-odd} & E_L |O_R(w)|,\\
 \text{odd-odd} & O_L Q .
\end{array}
$$
Both the diagonal and payments are unchanged on reversing all
left signs, which justifies the convention at $j$.

To see exactness, average each Pauli product over conjugation by
the stabilizer group. This leaves $W$ unchanged in sum and keeps
only stabilizer strings in each product, since the generators
specify a joint basis with one-dimensional eigenspaces. Strings
in a surviving column commute at every site. Odd-odd strings
use a full word of $Y,Z$ on both sides, so no other nonidentity
string can share their column. Each costs its absolute coefficient
at identity. For odd-even, the right word of $Y,Z$ fixes $T$,
and only left even strings with empty right selection can share
the column besides the odd-even strings at that $T$. In fact the
latter use at least one left $X$, excluding the even-odd class.
Hence at each left $X$ word one must pay the absolute value of
the coefficient of the full right word. This is attainable by
adding that even function of the left signs, giving a positive
operator diagonal in a Pauli product basis. The $T=\varnothing$
coefficient includes the subtraction. The same reasoning with
sides exchanged gives the even-odd payment. Any surplus is
diagonal in the all-$X$ basis. This proves necessity and
sufficiency, including for the coefficient changes used below.

For fixed $z$ the worst right signs can be taken all positive.
Indeed $E_R(w)-|O_R(w)|\ge P-Q$ by the product formula,
$E_L(z)\le E_L$ and $|O_R(w)|\le Q$. Put $A=E_L(z)$,
$C=O_L(z)$ and $F=(1-t)D_0$. At $\mu=0$ the surplus at that
word is $P(A-|C|-F)\ge0$ by the threshold equation and the
product formula on the left. At general $\mu$ the loss is
$2[\mu D-[C]_+]_+$. Thus the limit is
$$
 \frac{P(A-|C|-F)+2[C]_+}{2D}=h(d),
$$
using $A+C=(1+t)D$ and $A-C=(1-t)D_0 B/d$.

For at most two right vertices $2(P-1)\le Q$. On the branch
where the positive part is active, the derivative of $h$ has
the sign of $Pd-2(P-1)B$, nonnegative since $QB<P$.
The other branch is increasing. Only $d=1$ needs checking.

## A partition hidden in three opposite vertices

Reduce from the complement of
[PARTITION](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf#page=13).
Take positive integers $a_i$ of sum $M$, one per vertex of $U$.
Set
$$
 \delta=10^{-10}/M^2,\qquad b_i=1+\delta a_i,\qquad
 t_i=\frac{b_i^2-1}{b_i^2+1},\qquad H=\prod_i b_i .
$$
Thus $B=H^2$. On $R$ take coherences $1/2,1/2,v$, choosing
$$
 P=\frac{2H}{2H-1},\qquad v=P-5/4,\qquad Q=1+5v/4,
 \qquad t=\frac{P-QB}{P+QB}.
$$
The even and odd products are indeed $P,Q$. Since
$1<H\le\exp(\delta M)<1+10^{-9}$, these parameters are
physical and close to $P=2,v=3/4,t=1/63$. The positive part
is active throughout $1\le d\le B$. Completing the square gives
$$
 h(d)=h_*+J(1/d-1/H)^2,\qquad
 J=\frac{(P-1)(1-t)B}{2},\qquad
 h_*=\frac{1+t-(P-1)(1-t)}{2}.
$$
The choice of the third coherence placed the minimum exactly
at the geometric mean of the extreme subset products. Take
$\mu=h_*+J\delta^2/4$. All these rationals have polynomial
bit length.

For the subset of sum $m$ the quantity $1/d-1/H$ differs from
$\delta(M-2m)$ by less than $\delta/4$. Indeed for any list
of nonnegative increments of total $s\le2\delta M$, the
reciprocal of the product of one plus each increment lies
between $1-s$ and $1-s+s^2$, by comparison with $e^{-s}$
and $1/(1+s)$. Apply this to the subset twice and the full
list once, with error at most $5\delta^2 M^2$. Consequently
$h(d)<\mu$ exactly for balanced subsets. The Pauli test passes
exactly when the partition instance has no solution.

## Every output has a product preparation

One small correction works for every input of the reduction.
Let $a,b$ denote the two right sites of coherence $1/2$. Set
$$
 T=I+\frac{-K_j+3K_j K_a+3K_j K_b+3K_j K_a K_b}{8}.
$$
This is a separable operator. On the three-site star take pure
states with Bloch vectors $(-1/2,\sqrt3/2,0)$ at $j$ and
$(0,\sqrt3/2,1/2)$ at both leaves. Average over the star
stabilizers and multiply by eight. The four strings are
$XZZ,YYZ,YZY,-XYY$ in that order, and all other nonidentity
expectations vanish. To use the ambient generators, tensor
with identities elsewhere and condition on the outside
computational bits, applying the local $Z$ signs they prescribe.

Take $\eta=1/1000$. We claim $W-\eta T$ passes the Pauli test.
Uniformly in $z_j=1$, the reduction has
$$
 |C-1/63|<10^{-6},\qquad |\mu D-1/63|<10^{-6}.
$$
For instance $B<1+3\cdot10^{-9}$ gives
$|P-2|<3\cdot10^{-9}$, $|Q-31/16|<4\cdot10^{-9}$,
$|t-1/63|<10^{-7}$ and $|\mu-t|<10^{-8}$ by substitution.
Both $D$ and the product with reversed signs on $U$ lie in
$[1/B,B]$, giving the displayed estimates.

The empty right word in the odd-even payment now has positive
coefficient $C-\mu D+\eta/8$. The word at $\{a,b\}$ has
positive coefficient $C/4-3\eta/8$. The two affected odd-odd
coefficients remain positive at $t/2-3\eta/8$. Relative to
$V$, the combined payments thus change by
$$
              -\mu D+\eta/8-3\eta/8-6\eta/8=-\mu D-\eta .
$$
This is exactly the change in the diagonal at every word.
The original surplus survives. Adding $\eta T$ back gives the
claimed preparation, whether or not a balanced subset exists.
The hardness concerns the axes allowed in a preparation of a
correlated state. The independent thermal state itself always
has a Pauli preparation in this family.

Three tilted axes are also necessary in some product whenever
the Pauli test fails. Here is the [two-site argument](tilted-columns.md).
Pin all but two factors of a pure product to Pauli eigenstates.
Only stabilizers agreeing with those axes or identity on the
pinned sites can have nonzero expectation. Their restrictions
to the two free sites commute, since the pinned letters commute
locally. If the restrictions share local axes, dephasing the
two sites in those axes preserves every required expectation.
Otherwise two words conflict at both sites. Up to local changes
of Pauli axes they are $XX,ZZ$, so the only possible nonidentity
restrictions are $XX,YY,ZZ$ up to sign. For Bloch vectors $u,v$
the sum of the three absolute correlations is at most one by
Cauchy--Schwarz. Mix matched or opposite Pauli outcomes for
each correlation with that absolute weight, using the maximally
mixed state for the balance. This preserves the stabilizer
expectations and hence the averaged product. Apply this replacement
term by term to any preparation with at most two tilted sites per
product.

## Approximation

When $P\ge2$ the active branch is decreasing throughout
$[1,B]$, and the other branch is increasing. Their switch
can only be a maximum, so testing both endpoints suffices.
When $P<2$ use $y=1/d$. The absolute slope of $h(1/y)$ is at
most three since $(P-1)B\le QB<P$. Here $P-Q\le1$ follows
from the product formula. At each site multiply the current
list of $y$ values by either one or $(1-t_i)/(1+t_i)$ and
retain a single actual value per interval of width
$\epsilon/(3\max(1,|U|))$ in $[0,1]$. Starting at one, every
attainable value stays within the number of steps times this
width of some retained value, since each multiplier is at most
one. Taking the smallest final cost overestimates the exact
minimum by at most $\epsilon$. The list size and the bit cost
are polynomial in the input length and $1/\epsilon$.

## Formalization

Written proof without Lean formalization. Run
`python3 -B pauli_partition_check.py` with assertions enabled.
The [checker](pauli_partition_check.py) tests 18,942 subsets in
461 integer instances, comparing each price with exact balance.
On the 55 instances with at most three integers it reconstructs
all four parity classes before and after the tilted correction
and compares every surplus. It also checks the approximation
against enumeration at 48 settings.
