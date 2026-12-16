# Full separability under repetition with several shared qubits

Fix a set of qubits, called hubs. Keep the hubs once and take
$k$ identical copies of everything else. How fast must the hub
coherences decay to obtain full separability?

A one-copy variational formula gives the exact exponential rates.
It works for arbitrary local axes. Even on a star, averaging two
choices of its probability parameter can strictly increase the cost.
The main issue is to make all these choices work simultaneously.
We use feedback from the preceding copies to choose the preparation
of the next one.

The [cancellation bounds](hubxor.md) give the exact cost when
the contacts cancel, and a sufficient condition using linear
dependencies when they do not.

The [exclusive contact test](hubcontacts.md) gives a component
criterion for strict savings on joint flips. With nonadjacent
hubs such savings determine the [leading constants](hub-limit.md)
as well, with explicit finite-copy bounds.

## One pair of words

Consider $m\ge1$ hubs. Label their computational basis by
$J=\{0,1\}^m$. The background consists of finitely many other qubits.
Write $\mathcal S$ for the fully separable cone on the background,
and $\le_{\rm sep}$ for its order. Fix interior elements $D_j$ of
$\mathcal S$ and a nonzero complex matrix $O$ of the same size.
For $k$ repetitions let $C(k)$ be the least $C$ making
$$
 C\sum_j |j\rangle\langle j|\otimes D_j^{\otimes k}
   + |0^m\rangle\langle1^m|\otimes O^{\otimes k}
   + \text{adjoint of the off-diagonal term}                     \tag{1}
$$
fully separable over **all individual qubits**.

Call a probability $\lambda$ on $J$ balanced if each bit has
marginal $1/2$. Define $C_\lambda$ as the least $C$ allowing
$$
 O=\sum_i v_i P_i,\qquad
 \sum_i d_{ij}P_i\le_{\rm sep} C D_j,\qquad
 |v_i|\le\prod_j d_{ij}^{\lambda_j}.                         \tag{2}
$$
Here $P_i$ are trace-one pure background product projectors, $v_i$ are
complex, $d_{ij}\ge0$, and zero exponents are ignored. The list is
finite but unrestricted. For fixed $\lambda$ this is a convex
cone problem with a continuum of possible product directions.

**Theorem.** The exponential cost is
$$
                 \lim_{k\to\infty} C(k)^{1/k}
                     =\sup_{\lambda\ {\rm balanced}} C_\lambda.      \tag{3}
$$
With one hub there is just one law and $C(k)=C_\lambda^k$, as
in the [shared-qubit rule](marked-capacity.md).

### Why balance appears

For $k=1$, (1) is equivalent to a *single* list in (2) satisfying
the last inequality for **every** balanced law. Indeed each pure
product on the hubs has diagonals of product form, whose geometric
mean under any balanced law is the magnitude of the indicated
off-diagonal entry. Terms contributing nothing to this entry can
be discarded, leaving their diagonals available.

Conversely, for a nonzero $v_i$, all $d_{ij}$ are positive by
the uniform law. We seek real $a_1,\ldots,a_m$ with
$$
 \log |v_i|+\sum_l a_l(2j_l-1)\le\log d_{ij}\quad(j\in J).
$$
The linear alternative gives exactly the balanced inequalities,
by normalizing any nonzero nonnegative combination killing all
the coefficients of the $a_l$. Exponentiating the left side gives
diagonals of a product of rank-one factors. Choose phases with
the required off-diagonal entry, and average over local diagonal
phases of total angle zero. Only the diagonals and this pair
survive, since a difference of two binary words must be constant
across all bits to survive the average. Uniform third roots of
unity on the first $m-1$ phases with the last determined suffice.
All unused diagonals have product preparations. The same
argument applies to the background of $k$ copies.

### A single law tensorizes exactly

For a fixed law the cost in (2) multiplies under tensor products
of data with the same $J$, pairing like-indexed diagonals.
Tensor the two lists for the upper bound. Here tensor products of
interior diagonals are interior, since each dominates a positive
multiple of identity in separable order. For the lower bound,
a dual certificate consists of real linear forms $W_j$
nonnegative on $\mathcal S$, and a complex linear form $Y$ on
matrices, satisfying
$$
 \sum_j W_j(D_j)=1,\qquad
 |Y(P)|\le\prod_{j:\lambda_j>0}
       (W_j(P)/\lambda_j)^{\lambda_j}                         \tag{4}
$$
for every pure product $P$. Its value is $|Y(O)|$.
Indeed on an individual term the required bound is
$\Re(vY(P))\le\sum_j d_j W_j(P)$ for all permitted $v,d$.
Optimizing phases and applying the sharp weighted arithmetic and
geometric mean inequality gives (4), including zeros by limits.

There is no gap. Include unused diagonals as terms with $v=0$.
The cone of lists is closed, since normalizing the sum of diagonal
traces to one gives the convex hull of a compact set of single
terms. Its cost is finite since products span the matrix space
over the complex numbers and the $D_j$ are interior. Separating
a point at any smaller positive cost gives the stated dual after
rescaling. Its normalization is possible because nonzero diagonal
forms have positive total evaluation, and vanishing of all these
forms forces $Y=0$. The cost is positive since bounded diagonal
traces bound the sum of the $|v_i|$.

For a positive dual value put $a_j=W_j(D_j)$, necessarily
positive when $\lambda_j>0$. Replace $W_j$ on those indices
by $\lambda_j W_j/a_j$ and drop all zero-weight forms.
This can only increase the right side of (4), since
$\prod_{j:\lambda_j>0}(a_j/\lambda_j)^{\lambda_j}\le\sum_j a_j=1$.
Thus we may use unit-cost forms $U_j=W_j/a_j$ with
$U_j(D_j)=1$ and bound $|Y(P)|\le\prod_j U_j(P)^{\lambda_j}$
on the positive-weight indices. Tensor $Y$ and tensor corresponding
$U_j$ separately. Normalization and the bound both persist since
every product splits across the two backgrounds. This proves
multiplication and the lower bound in (3).

### Choosing the law as we go

Write $L=\sup C_\lambda$, finite since a single list can pay
for all laws by putting $d_j=|v|$ and taking a large enough cost.
Fix $k\ge2$ and take $\delta=1/\sqrt k$. For each balanced law
start with a list of cost at most $L$, dropping zero signals.
If a term has any $d_j>|v|/\delta$, replace all its weights by
$|v|$. For every other term raise weights below $\delta |v|$
to that value. The geometric bound persists. Put
$T=\sum_j\operatorname{tr}D_j$, and choose $A>0$ with
$P\le_{\rm sep} A D_j$ for every normalized product and $j$
by interiority and compactness. The replaced terms have total
$\sum |v|\le\delta L T$, by charging each such signal to a
large weight. All signals together have sum of magnitudes at
most $LT$ by the weighted arithmetic mean. The modified list
therefore costs at most $B=L(1+2AT\delta)$. Its vectors
$x_j=\log(d_j/|v|)$ satisfy
$\lambda\cdot x\ge0$ and $\|x\|_2\le M=\sqrt{|J|}\log(1/\delta)$.

Build a tree of depth $k$. At a node choose a list for the current
law $\lambda_s$, starting from the uniform law. Each term of
the list creates a child. On that child set $\lambda_{s+1}$
to the Euclidean projection of $\lambda_s-\eta x_s$ onto the
balanced laws, with $\eta=1/(M\sqrt k)$. For every balanced
$\mu$, expansion of the squared distance to $\mu$ before
projection and summation along a path gives
$$
 \sum_{s=1}^k (\lambda_s-\mu)\cdot x_s
 \le \frac{\|\lambda_1-\mu\|^2}{2\eta}
      +\frac{\eta k M^2}{2}\le 2M\sqrt k .
$$
Thus every path has $\mu\cdot\sum_s x_s\ge-2M\sqrt k$
for **every** balanced law.

Tensor the terms along each path and sum over leaves. The signal
is exactly $O^{\otimes k}$ by induction from the leaves, since
every node resolves the same $O$. Each diagonal sum costs at most
$B^k D_j^{\otimes k}$ in separable order by the same induction,
using the fact that tensor products preserve this order on positive
inputs. Multiplying the final diagonal weights by
$\exp(2M\sqrt k)$ makes every path satisfy the simultaneous
test. Thus
$$
 L^k\le C(k)\le L^k\exp\big((2AT+\sqrt{|J|}\log k)\sqrt k\big).
$$
Taking roots proves (3).

## Independent phase noise

Fix a bipartite graph on the hubs and a background $H$, allowing
edges within either part consistent with the colouring. Repeat
$H$ with the same internal edges, hub contacts and independent
noise each time, without edges between copies. Use nonnegative
coherences at most one throughout. Assume the
background graph state $V$ is interior to the fully separable
cone. For a hub word $j$ let $T_j$ multiply Pauli $Z$ on those
background sites adjacent to an odd number of its one bits.
For each nonempty set $S$ of hubs use (3) on $m=|S|$ bits,
extending words by zero outside $S$, with
$$
 D_j=T_jVT_j,\qquad O=V T_{\mathbf{1}_S}.
$$
Call the answer $L_S$. Put $t_h(k)=e^{-k b_h}$, $b_h\ge0$.

* Full separability for arbitrarily large $k$ requires
  $\sum_{h\in S} b_h\ge\log L_S$ for every nonempty $S$.
* Strict inequalities for all such $S$ imply full separability
  for all sufficiently large $k$. Thus the weak inequalities
  describe the closure of the achievable exponents.

Indeed the block for words $a,b$ differing on $S$ is, up to
normalization and a sign from hub edges,
$e^{-k\sum_{h\in S}b_h}(T_a V T_b)^{\otimes k}$. Fix bits
outside $S$ by projection, swap bits locally to start at zero
and conjugate each copy by $T_a$. The sign can be absorbed
in a local phase. The phase average above isolates that pair,
proving necessity. For sufficiency build each unordered pair
separately. Its diagonal fractions cost at most
$e^{-k\sum_{h\in S} b_h}C_S(k)$ on the subcube it uses, where
$C_S(k)$ denotes (1) for those data. These tend to zero and
there are only finitely many pairs. Fill the unused diagonals.

The colour-PPT exponents have a simpler description. Put
$r_h=Z_H(-_{N(h)}t)/Z_H(t)$ in the
[signed logarithm notation](signed-log.md). The corresponding
closed region is just $b_h\ge\log r_h$ for every hub.
Necessity follows by retaining only that hub. For sufficiency
under strict inequalities, divide every signed sum by its
positive background factor. Each nonempty hub selection $S$
has absolute contribution bounded by
$e^{-k\sum_{h\in S}b_h}(\prod_{h\in S}r_h)^k$. Indeed the
signed logarithm bounds the absolute ratio at any signs by its
all-minus ratio, and odd parity on a sum of masks requires odd
parity on at least one. Thus the nonconstant terms vanish.

Consequently any $L_S>\prod_{h\in S}r_h$ would give independent
inputs passing the colour test and failing full separability for
all sufficiently large $k$. The singleton case already contains
the unrestricted conjecture by the
[smallest-counterexample argument](marked-capacity.md).
The formula gives additional ways to look for witnesses. It does
not decide general equality or feasibility at the limiting rates.

## Complementary words suffice

For the graph data in the preceding section the supremum in (3)
can be restricted to laws with $\lambda_j=\lambda_{\bar j}$,
where $\bar j$ complements every bit in $S$. Such laws automatically
have balanced marginals. Equivalently optimize over ordinary
probabilities on the $2^{m-1}$ unordered pairs of opposite words.

Here is a dual proof. Put $T=T_{\mathbf{1}_S}$. Use unit-cost forms
as above, filling in unused indices with arbitrary unit-cost
nonnegative forms. Choose the phase of $Y$ so that $Y(O)$ is real
and positive. For each background stabilizer $K$, average the dual
under
$$
 U_j(P)\mapsto U_j(KPK),\qquad
 Y(P)\mapsto\chi(K)Y(KPK),\qquad KTK=\chi(K)T .
$$
The bound persists by concavity of the weighted geometric mean.
The objective and normalizations persist since $KOK=\chi(K)O$
and $K$ commutes with every $D_j$. Thus $Y$ is supported on the
Pauli basis elements $K T$ up to phase. All these matrices are real.
Average also with entrywise conjugation, using
$Y'(P)=\overline{Y(\bar P)}$ and $U'_j(P)=U_j(\bar P)$.
Now $Y(KT)$ is real. Since $(KT)^*=T(KT)T$, expansion of a
Hermitian $P$ in this orthogonal basis gives
$Y(TPT)=\overline{Y(P)}$.

Apply the dual bound both to $P$ and to $TPT$ and take their
geometric mean. For each $j$ combine the two factors for
$U_j(P)$ and $U_{\bar j}(TPT)$ by weighted arithmetic mean,
in proportions $\lambda_j,\lambda_{\bar j}$, ignoring zero sums.
The resulting linear form still has unit cost on $D_j$, because
$T D_j T=D_{\bar j}$. This gives the same objective at the
symmetrized law, proving the reduction.

## A star calculation

Let the background consist of one qubit of coherence $t\in(0,1)$
touching an odd number $m$ of hubs, and flip all hubs. In the
$X$ basis, up to common scale, write $R=(1+t)/(1-t)$,
$$
 D_{\rm even}=\operatorname{diag}(R,1),\qquad
 D_{\rm odd}=\operatorname{diag}(1,R),\qquad
 O=\begin{pmatrix}0&R\\1&0\end{pmatrix}.
$$
If $p$ is the probability of even parity, then
$$
                    C_\lambda=R^{1-|p-1/2|}.
$$
To bound the upper-right entry in (2), split the exponents
$\lambda_j$ between the two diagonal coordinates, half of the
total on each. Give as much as possible to the smaller entries
of $D_j$, leaving mass $|p-1/2|$ on the larger entries. Since
$|P_{01}|=\sqrt{P_{00}P_{11}}$, Hölder's inequality bounds
the entry by $C R^{|p-1/2|}$.

For equality take rank-one matrices with diagonal
$(\sqrt R,1/\sqrt R)$ if $p\ge1/2$, reversed otherwise,
and upper-right entry $e^{i\theta}$. Use a distribution invariant
under $\theta\mapsto\theta+\pi$ with mean $e^{-2i\theta}$
equal to $1/R$, supported on the four quarter turns. Give them
signal coefficient $R e^{-i\theta}$ and diagonal weights $C\sqrt R$
on the majority parity, $C/\sqrt R$ on the other, all multiplied
by their probabilities. Normalize the rank-one factors by
absorbing their traces into the weights. This gives (2) at the
claimed cost. For $m\ge3$ the uniform laws on the two parity
classes are balanced. Each costs $\sqrt R$, but their midpoint
costs $R$.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hubcost_check.py` with assertions enabled for exact
checks of 21,844 phase coefficients, 672 star laws and 66,066 paths in the
adaptive choice of laws on a two-bit example.
