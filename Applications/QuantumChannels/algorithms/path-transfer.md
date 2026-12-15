# Which graphs admit an extension from an arbitrary slice?

The [matching construction](matching-controls.md) takes the
all-minus slice on a set of controls and reconstructs the whole
spectrum. It even works if we replace that slice by arbitrary
nonnegative data. On a three-site path this freedom introduces
entanglement.

**Theorem.** Let $F$ be bipartite. At every strict pass the
extension operator $W_F$ is positive under every partial transpose
of its parties (individual controls and one party holding all
auxiliary leaves). It is separable over these parties at **every**
strict pass if and only if $F$ is a matching with possible isolates.
Already on a three-site path with all three coherences $1/5$ it
is entangled. The failure persists on an open set.

The [three-control theorem](three-controls.md) proves separability
for every physical input with that same path outside a joint
party, even with unequal rates and arbitrary attachments. Thus
the extension from arbitrary data asks for strictly more.

## The partial transposes

Write $m=|F|$, $K$ for the generators on $F$ with a private leaf
at each site, $S$ for a set of controls and $T$ for a set of
leaves identified with their controls. In the graph basis give
the leaves minus bits $u$ and the controls plus bits $b$. The
eigenvalues and stabilizer coefficients of $W_F$ are
$$
 w(u,b)=2^{-m}\sum_y\chi_u(y)\frac{Z_F(y+b)}{Z_F(y)},\qquad
 [K_S K_{T,\rm leaf}]W_F=
  \frac{(-1)^{e_F(S)}t_S\chi_S(T)}{2^m Z_F(T)} .
$$
Here $Z_F(y)$ has plus signs on $y$, addition is XOR and
$\chi_u(y)=(-1)^{|u\cap y|}$. The second equality follows by
Fourier inversion. Transpose a set $D$ of controls and put
$R=V(F)-D$. It suffices to consider these transposes by taking
complements. Crossing edges cancel their signs. The new
eigenvalues are the Fourier coefficients in $y$ of
$$
 \frac{Z_{F[D]}(b_D) Z_{F[R]}(y_R+b_R)}{Z_F(y)}.
$$
The first factor is positive by averaging. The logarithm of
the remaining ratio has nonnegative Fourier coefficients.
Indeed in the [convergent signed logarithm](signed-log.md)
the terms supported on $R$ have identical coefficients before
the sign change, so the difference keeps zero or twice each
coefficient. All other terms occur only from the denominator.
Exponentiating preserves Fourier nonnegativity by convolution.

## A necessary matrix inequality for arbitrary products

We give a small certificate of entanglement using two copies of
each control vector. It tests arbitrary complex axes and permits
any state on the leaf register.

Denote the four real Pauli representatives by
$P_0=I,P_1=X,P_2=Z,P_3=XZ$, and their tensor words by $P_s$.
The graph vector at $(0,0)$ is maximally entangled across controls
versus leaves, since the crossing adjacency is the identity.
A unitary on the leaves takes it to the standard maximally
entangled vector. The word $s_i=u_i+2v_i$ acting on the controls
gives the label $(u,b)$ with $b=v+M_F u$ for adjacency $M_F$.
Thus for a pure product across the parties the diagonal entries
in word order are, up to a common positive factor,
$$
 d_s=|l_s|^2,\qquad l_s=h^*P_s p,\qquad p=\bigotimes_i p_i ,
$$
for some leaf vector $h$. Transposing a real Pauli word changes
at most an overall sign.

For unit control vectors form the Gram matrix $G$ of
$$
 v_s=(-1)^{|u|+|v|} l_s P_s p .
$$
It has diagonal $d$. The vectors sum to zero over the four
letters at each site with all other letters fixed. This is the
one-qubit identity
$$
 \sum_{j=0}^3 (1,-1,-1,1)_j (r^*P_j a)P_j a=0
$$
by direct multiplication, using the product form of $p$.
Let $D$ be the tensor power of the matrix with columns
$e_0-e_3,e_1-e_3,e_2-e_3$. Hence the range of $G$ is contained
in the range of $D$.

Let $C$ be the tensor power of the four-by-four commutation sign
matrix (minus for distinct nonidentity letters and plus otherwise).
Then $C\circ G$ is also positive semidefinite, with $\circ$
denoting entrywise multiplication. Indeed replace the second
$p$ in $v_s$ by $\bar p$, leaving $l_s$ unchanged. The overlap
from the second vector is conjugated. Since $P_s^T P_t$ is
symmetric or skew according to the parity of $Y$ letters in the
product, this multiplies the entry by the commutation sign and
the individual transpose signs of $P_s,P_t$. The latter are
removed by diagonal conjugation.

Consequently a real vector $c$ and symmetric matrix $L$ satisfying
$$
 L\succeq0,\qquad D^T(\operatorname{diag}c-C\circ L)D\succeq0    \tag{1}
$$
give $c\cdot d\ge0$. Indeed the contributions are the traces
against $G$ of $\operatorname{diag}c-C\circ L$ and against
$C\circ G$ of $L$. The conclusion survives arbitrary mixing.

## The path certificate

Order the three sites along the path, and use lexicographic
order on the 64 words. The [integer data](path_transfer_certificate.txt)
give $c$ in the first row followed by the lower triangle of $L$.
For these data both matrices in (1) are positive definite, of
orders 64 and 27. The [checker](path_transfer_check.py) checks
every leading principal minor by fraction-free elimination.
At $t_i=1/5$ the smallest signed sum is $44/125$. In word order,
$$
 c\cdot w=-63683357/174783<0 .
$$
This proves entanglement without a numerical tolerance.

Every nonmatching bipartite graph contains an induced three-site
path. Give its other vertices coherence zero. In (1) of the
[extension formula](matching-controls.md) only zero auxiliary
bits survive outside the path and the outside control signs
are uniform. Projecting those controls onto computational zeros
removes the incident gates, leaving the path operator times a
leaf factor. This local operation preserves separability if it
holds. Hence the larger operator is entangled too. The input is
strict, so continuity and closedness give an open neighbourhood
containing strictly positive inputs.

## How far is the path example from physical slices?

Fix any ambient bipartite graph inducing this path on three sites,
with the three rates $1/5$ and arbitrary rates elsewhere. Let
$H$ denote the other vertices and $M$ the adjacency from the path
to $H$. At any strict pass put
$$
 q_z=Z_G(x+Mz,0),\qquad v_z=Z_H(x+Mz),\qquad
 g_u=2^{-3}\sum_y \chi_u(y)/Z_F(y).
$$
Fixing a selection on $H$ gives $v=g*q$ by Fourier inversion.
The eight entries count multiplicity even when $M$ has a kernel.
We claim that each $q_z$ is at most four fifths of their sum.

Take the first endpoint and the centre, denoted by bits 1 and 2.
Write $R_i=Z_H(Me_i)/Z_H(0)$, using $e_i$ for the corresponding
singleton. By the signed logarithm $v_0/v_{e_i}\le R_i$.
Deleting the last endpoint from the ambient graph gives
$1-(R_1+R_2)/5-Z_H(Me_1+Me_2)/(25Z_H(0))\ge0$.
Thus $5(v_{e_1}+v_{e_2})\ge4v_0$ by the harmonic mean bound.
In terms of $q$, the coefficient at zero in this nonnegative
difference is less than $-3/2$ and every other coefficient is
less than six, by the eight rational entries checked below.
This gives the claimed bound, also at a singular pass by continuity.

In fact on the translated tables $w(u+z,b)$ the least witness
value over $z\ne0$ is $418338370279/233044$. Thus this witness
is nonnegative on every mixture weighted by a physical slice
$q_z$, despite separating the arbitrary unit mass. The next
theorem goes further by preparing the actual state.

## Formalization

Written proof and exact integer and rational checks without
Lean formalization. Run `python3 -B path_transfer_check.py` here.
The checker also verifies all eight partial transposes on the
path by direct stabilizer signs and checks the slice bounds.
