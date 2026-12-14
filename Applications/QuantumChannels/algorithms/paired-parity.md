# What goes wrong when we repeat an edge split

The [paired term](stationary-edges.md) keeps just the joint selection
of two endpoints. One might keep splitting until only single sites
remain. We give two tests of this idea. A single split on a square
requires tilted axes and admits an exact product formula. Repeated
splits on twelve qubits can give an entangled summand even with
arbitrary axes available.

## A group of controls

Start with a bipartite graph $H$ at a strictly passing positive
input. Attach an independent set $P$ of one or more controls,
preserving bipartiteness. Each site of $N\subseteq H$ receives
exactly one edge to a control, and there are no other attachments.
Write $K$ for the generators of the enlarged graph. Put
$$
 U=K_P=X_P Z_N,\qquad
 r=Z_H/Z_H(N),\qquad T=V_H(I+rU).
 \tag{1}
$$
Here $Z_N$ in a Pauli string means a product of Pauli matrices.
In the noise on $P$ only the total parity has nonzero bias $r$,
with all proper nonempty moments zero. For two controls $i,j$ of opposite colours
this gives the paired term up to local phase gates. Indeed with
the edge $ij$ present, $K_i K_j=Y_i Y_j Z_N$. Rotations about
$Z$ send both $Y$ factors to $X$ and leave all old generators
unchanged.

**Lemma.** The table (1) is PPT across every cut. Its colour
transpose vanishes on each graph label with old signs all minus
and control signs of product $-1$.

**Proof.** For the signs in the spectrum, collapse all controls
to one formal vertex with neighbours $N$ and coherence $r$.
The resulting graph $J$ need not be bipartite. All its signed
sums are nonnegative. Indeed for any old flip set $B$ we have
$$
 Z_H(B\triangle N)/Z_H(B)\le Z_H(N)/Z_H .
$$
To see this, expand $-\log Z_H$ at zero. In the logarithm
of the right side retain twice the terms of odd parity on
$N$. On the left each retained term also receives its sign
from $B$. The coefficients are nonnegative and the series
converges absolutely at a strict pass by the [deletion proof](signed-log.md).
Thus $Z_H(B)\pm r Z_H(B\triangle N)\ge0$.

All induced sums on $J$ are therefore nonnegative by averaging.
By the [simplex proof](squarefree.md), the signed sums remain
nonnegative on every spanning subgraph of $J$. For any physical
cut retain the old edges crossing it and just those formal
edges whose actual attachments cross it. These are exactly the
transpose signs in (1), with the formal sign given by the product
of the control signs. The colour cut keeps all edges, giving
the stated zeros. $\square$

## Repeating the split

Suppose $v$ is isolated in $H[N]$. Put $B=H-v$,
$A=N-\{v\}$ and $D=N_H(v)$. In the collapsed graph the edge
from the formal vertex to $v$ has disjoint remaining neighbour
sets $A,D$. Use the three terms of the edge decomposition with
background $B$, generators $U,K_v$ and coherences $r,t_v$.
The weights sum to one since $Z_H-r Z_H(N)=0$.
Keeping only $U$ gives (1) on $B$ with contacts $A$, dressed
at the omitted site. Keeping only $K_v$ gives the ordinary
threshold on $H$ obtained by increasing $t_v$, dressed at $P$.
Keeping their product adds $v$ to the controls and gives (1)
on $B$ with contacts $A\cup D$. The internal edge from $v$
to its control disappears by the two local rotations above.

Thus the process can stop with edges between contacts. If
$H$ splits into components, their ratios $r$ multiply. One can
prepare the components separately with copies of $P$ and join
the copies of each control by the local map
$|0\rangle\langle 00|+|1\rangle\langle 11|$. This keeps exactly
matching selections and multiplies the diagonal signs. Conversely,
a sufficient construction for arbitrary attachments would prepare
one private control per contact, then join the controls as needed.
An unused control can be included by averaging opposite signs of
$r$ paired with the two $X$ eigenstates. A local $Z$ on any
existing control reverses the sign.

## A square needs tilted axes

**Theorem.** For the square $i,j,b,a,i$ the paired term on $ij$
at every positive strict background on $a,b$ is fully separable.
It has no decomposition into Pauli eigenstate products.

**Proof.** Keep the edge $ij$ in the physical graph. Let $x=t_a$,
$y=t_b$, $q_s=(1-s)/(1+s)$ and
$r=(1-x-y-xy)/(1+x+y-xy)$. The paired term is
$V_{\{a,b\}}(I+rK_i K_j)$. On the colour-transposed side take
a product of pure states with Bloch vectors
$$
 \begin{array}{c|rrr}
 & X & Y & Z \\ \hline
 a&\sqrt{x}&\sqrt{x q_x}&\sqrt{q_x}\\
 b&\sqrt{y}&-\sqrt{y q_y}&\sqrt{q_y}\\
 i&\sqrt{x r}&\sqrt{r/q_y}&\sqrt{x/q_y}\\
 j&\sqrt{y r}&-\sqrt{r/q_x}&\sqrt{y/q_x}
 \end{array}
$$
The rows have norm one, using $r=(q_y-x)/(1+x q_y)$
and its counterpart. Transpose back and average over the
stabilizer group and conjugation by $Z_i Z_j$. In order $a,b,ab,ij,ija,ijb,ijab$, the surviving
nonidentity expectations are
$$
 (X_a Z_i Z_b, X_b Z_j Z_a,-Y_aY_b Z_i Z_j,-Y_iY_j Z_a Z_b,
 -Y_aY_j X_i,-Y_bY_i X_j,X_i X_j X_a X_b),
$$
which give $(x,y,xy,r,rx,ry,rxy)$ using the entries of the array. This prepares the normalized table.

For the converse the two zero labels after colour transpose
have old signs minus and endpoint signs equal. Any product in
a preparation on this side has zero overlap with both.
A Pauli product contributing to the full string must use $X$
everywhere. In the average of the two zero projectors only
masks selecting both or neither endpoint survive. Of these
only identity and the full string use just $I,X$. Both have
positive signs. Hence each contributing Pauli product gives
full expectation $-1$, whereas the state requires $rxy>0$.
$\square$

## Private leaves can force entanglement

**Theorem.** Let $H$ be a six-cycle $0,1,\ldots,5,0$ with
chord $03$. Give each old site its own control leaf and take
$N=V(H)$. For every positive strict background, (1) is
entangled despite passing every partial transpose.

**Proof.** Work on the colour-transposed side. In the average
of the zero graph projectors from the lemma, only empty and
full control selections survive. The coefficient of the full
Pauli string $K_{H\cup P}^{\Gamma}$ relative to the identity
is $+1$, since there are thirteen edges, six old minus signs
and control sign product $-1$.

Consider a pure product orthogonal to all these graph vectors.
We show that its expectation of $K_{H\cup P}^{\Gamma}$ is
either zero or $-1$. Assume it is nonzero. Every local factor
then has both computational entries nonzero, since the string
flips every bit. Each leaf has nonzero $Y$ expectation, so
its ratio $q_i$ of second to first entry is nonreal.

Let $g$ be the normalized graph vector on $H$ with all generator
signs plus. Write $D_i=\operatorname{diag}(1,d_i)$ with $d_i$
the negative of the old local ratio, absorbing the old minus
sign. Write $L$ for the normalized one-qubit Hadamard matrix.
The overlaps with the zero labels are, up to common nonzero
scale, the odd Fourier coefficients on the leaf bits of
$$
 w=\left(\bigotimes_i \operatorname{diag}(1,q_i)L D_i\right)g .
$$
Indeed the matching edges supply the Hadamard signs and the
negative leaf labels supply the Fourier character. Thus $w$
is invariant under simultaneous complementation of all bits.
Conjugating this symmetry back gives
$$
 g=\left(\bigotimes_i M_i\right)g,\qquad
 M_i=D_i^{-1}L\begin{pmatrix}0&q_i\\1/q_i&0\end{pmatrix}L D_i .
$$
Each $M_i$ has determinant $-1$ and nonzero off-diagonal entries.

We need two small support facts about $g$. Its one- and two-site
marginals are maximally mixed. On the closed neighbourhood of
each degree-two site $i$ the only nonidentity stabilizer supported
there is its generator. To check both, a mask $S$ has support
$S\cup\{j:|N_H(j)\cap S|\text{ is odd}\}$. Of the 63 nonempty
masks, those with support size at most three are
$1,2,4,5,02,13,04,35$ in digit notation. All have size-three
support, and the last four miss the list of closed neighbourhoods.

In fact each $M_i$ is unitary. Write $M_i=U_i e^{A_i}$ in polar
form, with $A_i$ traceless Hermitian, and put $A=\sum_i A_i$
on the separate sites. The convex function
$f(s)=\langle g|e^{2sA}|g\rangle$ has $f(1)=f(0)$ by the symmetry
and $f'(0)=0$ by the single-site marginals. It is constant on
$[0,1]$. But $f''(0)=2\sum_i\operatorname{tr}(A_i^2)$ by the
two-site marginals, so all $A_i$ vanish.

The symmetry now preserves each reduced state on a degree-two
closed neighbourhood. It must preserve its single stabilizer
string, so every neighbour $j$ satisfies $M_j Z M_j^\dagger=\pm Z$.
These neighbours cover the graph. Since $M_j$ is not diagonal,
it is antidiagonal, forcing $q_j+1/q_j=0$. Every leaf is
therefore a $Y$ eigenstate.

Return to the averaged zero projector. With no leaf selected,
compatibility with the leaf axes forces every old site unselected.
With every leaf selected it forces every old site selected.
Thus its zero expectation says exactly
$1+\langle K_{H\cup P}^{\Gamma}\rangle=0$, as claimed.
Yet the transposed normalized table requires expectation
$r\prod_{i\in H}t_i>0$. No fully separable preparation exists.
$\square$

## Reaching the obstruction

The obstruction really occurs under repeated splitting. Add a
path through the leaves in order $0$ through $5$. Keep the
background fixed, give the last five leaves sufficiently small
positive coherences to preserve strictness and increase the first
to its threshold. Split at the first path edge and keep the
paired term. At each step the next leaf is isolated among
the contacts, which otherwise consist of the old sites of
the preceding leaves. Keep the joint selection until all six
leaves have joined. Every branch taken has positive weight.
The starting independent state is separable by the
[twelve-site result](squarefree.md). The entanglement occurs
in a correlated summand. The example leaves open whether one
split always suffices.

## Larger examples

The same obstruction works on every bipartite background $H$
with an odd number of edges, minimum degree at least two,
girth at least five and a degree-two neighbour at every site.
Again use one private leaf per site. The full-string sign in
the averaged zero projector is $(-1)^{e(H)+2|H|+1}=1$.
No stabilizer can have support of size at most two. A singleton
generator already has support at least three. In a pair, adjacent
sites have distinct exterior neighbours by absence of triangles,
and nonadjacent sites cannot share all their neighbours by absence
of four-cycles. On the closed neighbourhood of a degree-two site,
selecting either neighbour exposes an exterior site that cannot
cancel, again by the girth bound. This proves both support facts,
and the rest of the symmetry proof applies unchanged. For example,
add a chord to an even cycle so that the two arcs between its
ends both have odd length at least five.

## Formalization

Written proofs without Lean verification.

The [exact check](paired_parity_check.py) verifies the product
formula on all 363 positive strict square backgrounds with
denominator 32, the two support facts and every transpose spectrum
for the private leaves with old coherences $1/16$. In this case
$r=40991/90079$. Of 2,048 cuts up to complementation, only the
colour cut has zeros, exactly 32.

```sh
python3 -B Applications/QuantumChannels/algorithms/paired_parity_check.py
```
