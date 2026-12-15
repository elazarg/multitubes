# Which local magnitudes can stay fixed?

At a positive separability threshold, the kernel of the colour
transpose prescribes three weighted second moments at each
qubit. Can one choose the magnitudes of the Bloch coordinates
once and randomize only their signs? On a forest one may do
this simultaneously on any independent set. Already on
$K_{2,n}$ with equal left coherences the answer depends on the noise levels. There is an
exact finite transportation test, allowing arbitrary correlations
between signs and arbitrary preparations of the two remaining
qubits. It works at every positive threshold exactly for $n\le4$.
With common right coherence one row decides the test at every size.

This concerns a restriction on preparations. The
[complete bipartite states](complete-bipartite.md) themselves
are fully separable whenever they pass the colour test.

## The forced moments

Use the unnormalized state $V=\prod_i(I+t_iK_i)$ with
$K_i=X_i\prod_{j\sim i}Z_j$. Assume a connected bipartite graph
with an edge, $0<t_i<1$, at a singular colour pass. Suppose
$V$ has a pure product decomposition. Transpose its factors on
one colour and let $\psi$ be the unit graph basis vector with
all generator signs negative, in the kernel of the transpose.
Every transposed product is orthogonal to $\psi$.

Fix $i$ and put $t=t_i$, $q=(1-t)/(1+t)$. On each term let
$c_i$ be the squared norm after contracting $\psi$ against
all the transposed factors except $i$, using unit kets.
Then the averages of the original squared Bloch coordinates
with the decomposition weights multiplied by $c_i$ and renormalized
are
$$
                   (t,\ t q,\ q).                             \tag{1}
$$
Indeed the remaining vector is perpendicular to the pure factor
at $i$. The squared overlaps of the product with
$X_i\psi,Y_i\psi,Z_i\psi$ are therefore $c_i$ times
$1-x^2,1-y^2,1-z^2$, respectively, since transposition only
changes the sign of $y$. By the [signed spectrum](thermal-reserve.md)
these three vectors reverse generator signs on $N_i$,
$N_i\cup\{i\}$ and $\{i\}$. Write $B=Z_{G-i}(N_i)>0$.
Deletion gives $Z_{G-i}=t B$, so their eigenvalues are
$(1-t^2)B,(1+t^2)B,2tB$. Half the sum is the total weight
$(1+t)B$, proving (1).

Consequently any fixed magnitudes must be the square roots
in (1). On a tree, allocate coherences to the ends of every
edge so the product at each vertex is its coherence and the two
ends of each edge are $v,(1-v)/(1+v)$. To see this, strip a
leaf at coherence $v$ and divide its neighbour's coherence by
$(1-v)/(1+v)$. Summing over the leaf in the all-minus test
gives precisely this update and the positive factor $1-v$.
Every sign test of the reduced tree is inherited by leaving the
leaf minus, so the updated rates are at most one. Stop at the last
edge, which is at equality.

Group all edges incident to each designated vertex into a star.
Independence makes the groups edge-disjoint. Each star is at
threshold by the allocation. Use the
[one-qubit construction](bloch-caps.md#removing-a-qubit-from-an-arbitrary-graph)
with the centre removed. Its remaining marked graph is a union
of singletons, so the construction works and the centre has
exactly the prescribed magnitudes. Prepare leftover edges
separately. At every shared vertex identify the occurrences by
keeping only the constant computational words. This local map
multiplies coherences and preserves all the edge phases, as is
seen on each matrix entry. Designated vertices occur only once.
For a strictly passing tree, raise the coherence at one
undesignated vertex until the first singular pass. This happens
before one by the edge test. Dephase that qubit back after
preparation, leaving all designated magnitudes untouched.
Treat components separately. An isolate can use independent
signs with the prescribed magnitudes and mean $(t,0,0)$.

## An exact sign test

Take $K_{2,n}$ with arbitrary right coherences $0<t_j<1$ and
equal left coherences $s$ at the singular pass. Put
$$
 q_j=\frac{1-t_j}{1+t_j},\qquad
 u=\prod_j q_j=\frac{2s}{1+s^2},\qquad
 \delta=\frac{1-s^2}{1+s^2}=\sqrt{1-u^2}.
$$
For sign words $\ell,\eta\in\{\pm1\}^n$ define
$$
 L_\ell=\sum_j\ell_j\operatorname{arctanh}\sqrt{t_j},
 \qquad \theta_\eta=\sum_j\eta_j\arctan\sqrt{t_j}.
$$

**Theorem.** A fully separable preparation with fixed magnitudes
on every right qubit exists if and only if two uniform sign
words admit a coupling such that for every $\ell$,
$$
 \mathbb E\left[\sqrt{1-\frac{\cos^2\theta_\eta}{\cosh^2 L_\ell}}
                    \ \middle|\ \ell\right]\le\delta .         \tag{2}
$$
This is a linear program. Identical costs can be grouped by
$|L_\ell|$ and $|\cos\theta_\eta|$, distributing mass uniformly
within each class. For common right coherence at most $n+1$
classes on each side suffice.

### Why a coupling appears

Use the physical state before transposition. Take the left basis
$0\pm=(00\pm11)/\sqrt2$, $1\pm=(01\pm10)/\sqrt2$, grouped by
the eigenvalue of $X\otimes X$. The left input
$(I+sX)^{\otimes2}$ has blocks
$$
 \begin{pmatrix}1+s^2&2s\\2s&1+s^2\end{pmatrix},
 \qquad (1-s^2)I .
$$
The controlled phases tensor each entry of parity row $i$ and
column $k$ with $\bigotimes_j Z^i(I+t_jX)Z^k$.

Conjugation by each right generator $X_j Z_1 Z_2$ (indices
$1,2$ on the left) preserves the target. Use it to make each
right $z$ coordinate positive, then average over all these
conjugations. The right factors before averaging now have form
$$
       I+\ell_j\sqrt{t_j} X+\eta_j\sqrt{t_j q_j}Y+\sqrt{q_j}Z .
$$
Absorb positive scalars into a separable two-qubit operator
$M_{\ell\eta}$ on the left. Averaging also over left exchange and
$X\otimes X$ preserves the target and allows us to take its
blocks as
$$
       \begin{pmatrix}a&c\\\bar c&b\end{pmatrix},
       \qquad \operatorname{diag}(d,e).
$$
Exchange negates only $1-$. Conversely such separable operators
give a preparation whenever the averaged entries agree.

On either diagonal parity entry the right factors after averaging
are $I+\ell_j\sqrt{t_j} X$. On the upper off-diagonal they are
$\sqrt{q_j}(Z+\eta_j\sqrt{t_j}Y)$. The corresponding target
factors are $I+(-1)^i t_j X$ and $Z-i t_jY$. The two sign
choices are linearly independent in each local expansion.
Comparing their tensor coefficients gives, with
$C=(1+s^2)2^{-n}\prod_j\sqrt{1-t_j}$,
$$
 \sum_\eta(a,b,d,e)_{\ell\eta}
   = C(e^{L_\ell},e^{-L_\ell},\delta e^{L_\ell},\delta e^{-L_\ell}),
 \qquad \sum_\ell c_{\ell\eta}= C e^{-i\theta_\eta}.         \tag{3}
$$
Here $1\pm\sqrt t=\sqrt{1-t}\,e^{\pm\operatorname{arctanh}\sqrt t}$
and the off-diagonal magnitude uses $2s=(1+s^2)u$.

Positivity now exhausts every inequality in
$$
 2^n C=\sum_\eta\left|\sum_\ell c_{\ell\eta}\right|
 \le\sum_{\ell,\eta}|c|\le\sum_{\ell,\eta}\sqrt{ab}
 \le\sum_\ell\sqrt{\sum_\eta a\sum_\eta b}=2^n C .
$$
Equality in the triangle and Cauchy inequalities forces, writing
$L=L_\ell,\theta=\theta_\eta$,
$$
        (a,b,c)=w_{\ell\eta}(e^L,e^{-L},e^{-i\theta}),
$$
where the nonnegative weights have every row and column sum
equal to $C$. Divide by $2^n C$ to get the coupling.

### Completing the two-qubit operators

Partial transpose of $M$ on the second qubit gives two blocks.
Their diagonals are $(a+b\pm(d-e))/2$ and $(d+e\pm(a-b))/2$,
with off-diagonal magnitudes $|\Re c|,|\Im c|$, respectively.
Thus by the [two-qubit PPT theorem](https://arxiv.org/abs/quant-ph/9605038)
the remaining conditions on nonnegative $d,e$ are
$$
 |d-e|\le 2wR,\qquad d+e\ge2wR,\qquad
 R=\sqrt{\sinh^2 L+\sin^2\theta}.
$$
Summing the latter bound along a row gives (2).
Conversely choose
$$
 d-e=2w\delta\sinh L,\qquad
 d+e=2w(R+\delta\cosh L-\mathbb E[R\mid\ell]).
$$
These meet both bounds, are consistent with $d,e\ge0$ and give
exactly the remaining row sums in (3). This proves the theorem.

## How many rows need special treatment?

Call a row demanding if $u\cosh^2 L>1$. At most half the rows
are demanding, since
$$
 u\mathbb E\sinh^2 L=(1-u)/2,
 \qquad \mathbb E\cos^2\theta=(1+u)/2 .
$$
These follow by multiplying the individual double-angle means.
Match any fraction $p\le1/2$ of the rows to distinct columns
satisfying $u\cosh L\le|\cos\theta|$. If this covers the
demanding rows we are done. On the remaining columns the mean of
$\cos^2\theta$ is at least $((1+u)/2-p)/(1-p)\ge u$.
Use the independent uniform coupling of the remaining rows and
columns and apply Jensen to the square root in (2).

Averaging can be essential. For $n=3,t_j=1/3$ the all-plus
column has $\cos\theta=0$. No pointwise test on occupied
entries would allow it.

### Four arbitrary rates

Pad to four rates with zeros if necessary, ignoring the dummy
signs in the resulting coupling. Sort
$x_j=\sqrt{t_j}$ in decreasing order, and put
$\gamma_j=\operatorname{arctanh}x_j$. Except for the two
constant rows and the two rows flipping just the last sign
from a constant, $|L|\le\gamma_1+\gamma_2$ by this ordering.
These other rows are undemanding since
$(1+x_1x_2)^2\le(1+t_1)(1+t_2)$.

Every column with two signs of each kind works even for the
largest row. Label its two pairs of like signs $a,b$ and $c,d$.
Put $P=x_a x_b$, $Q=x_c x_d$, $R=(x_a+x_b)(x_c+x_d)$,
$U=\prod(1+t_i)$ and $V=\prod(1-t_i)$. Expansion gives
$$
 A=\sqrt V\cosh L_+=1+PQ+R+P+Q,\quad
 B=\sqrt U\cos\theta=1+PQ+R-P-Q .
$$
Now
$$
 \frac{A-B}{A+B}\le\frac{P+Q}{1+PQ}
 \le\tanh\left(\tfrac12\sum_i\operatorname{arctanh}t_i\right)
 =\frac{1-\sqrt u}{1+\sqrt u}.
$$
The middle bound follows from arithmetic-geometric mean and
convexity of $\operatorname{arctanh}$ on nonnegative arguments.
Thus $B\ge\sqrt u A$, as required. Use four distinct such
columns for the four exceptions and average the rest.

### A scalar test at every size for common right coherence

**Corollary.** Put $t_j=t$, $q=(1-t)/(1+t)$,
$\gamma=\operatorname{arctanh}\sqrt t$, $\beta=\arctan\sqrt t$.
A fixed-magnitude preparation exists exactly when
$$
 q^n\cosh(n\gamma)\le
        \max_{0\le j\le n}|\cos((n-2j)\beta)| .                \tag{4}
$$
Thus a single necessary row test is sufficient.

**Proof.** Necessity follows from (2) at the all-plus row. Take
$n\ge5$, the smaller cases being settled above. Write $u=q^n$.
Rows with $|\sum_i\ell_i|\le n/2$ are undemanding since
$u\cosh^2(n\gamma/2)\le(1+u)/2$.
The number of rows outside this range is
$$
 h=2\sum_{j=0}^{r}\binom{n}{j},\qquad r=\lfloor(n-1)/4\rfloor.
$$
There are at least $h$ central columns, meaning those with
$|\sum_i\eta_i|$ minimal. For $5\le n\le8$ the two counts
are respectively $(12,14,16,18)$ and $(20,20,70,70)$.
For $n\ge9$ the successive downward binomial ratios are at
most $1/3$ up to $r$, so $h\le3\binom{n}{r}$. Already
$\binom{n}{r+2}/\binom{n}{r}\ge(3r+1)3r/((r+1)(r+2))\ge3$
and $r+2\le\lfloor n/2\rfloor$.

Assign the two extreme rows to an antipodal pair of maximizing
columns, unless no row is demanding, in which case simply average.
For every other demanding row a central column suffices, because
$$
 u\cosh((n-2)\gamma)
 \le 1/\cosh(2\gamma)=q\le\cos\beta .
$$
There are enough such columns even if the first two were central.
Average the remaining entries as above. $\square$

For each $n>4$ and small common $t>0$, the left side of (4) is
$1+(n^2/2-2n)t+O_n(t^2)>1$. Thus four is sharp for a guarantee
at all rates. At fixed $t$ the preparation exists for every $n$
if $\gamma\le-\log q$, equivalently $1+t^2\le2\sqrt t$.
Indeed $u^2\cosh^2(n\gamma)\le(1+u^2)^2/4\le(1+u)/2$,
so independent uniform signs suffice by Jensen. Otherwise the
left side of (4) tends to infinity and all sufficiently large
$n$ fail.

## Formalization

Written proof without Lean formalization. The
[checks](axis_coupling_check.py) reconstruct the density matrix
and test each conditional two-qubit partial transpose.
