# Which one-qubit states survive expansion?

One can replace a vertex by many qubits and still work with just
four local operators if one controls the axes in the preparation.
There is an exact answer to which inputs are safe under every
nested union and join. Two equal copies already force the answer.
A second use of the same calculation removes one qubit from the
unrestricted problem, at the price of leaving the graph-diagonal
family.

For independent copies, a [geometric interpolation test](twin-interpolation.md)
allows different terms of a preparation to compensate one another.
It gives a necessary and sufficient criterion for all splits.

## The input region

Use unnormalized operators. Take a bipartite graph $H$ with
nonempty marks $N$ in one colour, positive coherences and a
strict colour pass. Write $V=\prod_i(I+t_i K_i)$ and
$T=\prod_{i\in N}Z_i$. Put
$$
 A=(V+TVT)/2,\qquad D=(V-TVT)/2,\qquad
 u=\frac{Z_H(N)-Z_H}{Z_H(N)+Z_H},
$$
where $Z_H$ is the all-minus colour-transpose eigenvalue and
$Z_H(N)$ reverses the marked signs. Thus $0<u<1$ by the signed
logarithm. Use $\sigma_x,\sigma_y,\sigma_z$ for ordinary Pauli
matrices and $\rho(x,y,z)=I+x\sigma_x+y\sigma_y+z\sigma_z$.
The linear map for expanding a site of coherence $u$ is
$$
 \Phi_H(\rho(x,y,z))=A+xD/u+y\,iDT/u+zTA.                    \tag{1}
$$
On a single mark it is the identity. It sends $I+u\sigma_x$
to $V$. Moreover left or right multiplication by $\sigma_z$
intertwines with multiplication by $T$ on the corresponding
side, as one checks on the four matrices. Consequently the map
implements substitution even in the presence of exterior
controlled-Z gates, with the marks taking the place of the
original site.

Write $\mathcal B_u$ for the convex hull of the pure states with
$|x|\ge u$. Equivalently it is the part of the Bloch ball with
$y^2+z^2\le1-u^2$. Fixing $y,z$ gives the segment joining the
two pure endpoints.

**Theorem.** For a marked expression built by unions and joins,
$\Phi_H$ takes $\mathcal B_u$ into mixtures of products with
each factor in $\mathcal B_{t_i}$. For fixed $u$ this is the
largest region of one-qubit states with fully separable outputs
for every such expression. Outside it two equally coherent
independent marks give a negative partial transpose.

Thus on a core with a product preparation using these regions
one may substitute expressions at any sites simultaneously,
without degree restrictions. The restriction on the input
preparation matters. The ordinary Pauli $Z$ eigenstates lie
outside every region with $u>0$.

**Proof.** Use induction from a leaf. Denote the children's
effective coherences by $u,v$ and the parent's by $w$.
It suffices to decompose the two-qubit output obtained by using
single sites at $u,v$ and a pure input with $|x|\ge w$.
Indeed applying the two child maps to this output gives the
parent output by the intertwining identities, which also apply
to the parity projections $(I\pm T)/2$.

### Union

Set $a=\operatorname{arctanh}u$, $b=\operatorname{arctanh}v$,
$L=a+b$, so $w=\tanh L$. Use the $\sigma_x$ basis on both
qubits. Up to the factor $1/(\cosh a\cosh b)$ the output has
just diagonal and antidiagonal entries. In the row of signs
$\epsilon,\eta$ put $s=\epsilon a+\eta b$. The two entries are
$$
 d(s)=\cosh s+(x/w)\sinh s,\qquad
 f(s)=z\cosh s+i(y/w)\sinh s.                                \tag{2}
$$
This follows from (1) since $T$ exchanges opposite rows.
For $|x|=1$ the diagonal alone suffices. Otherwise put
$C=\cosh L\sqrt{1-x^2}$ and $k=\operatorname{arctanh}(x)/L$.
Then
$$
               d(s)\ge C e^{ks},\qquad |f(s)|\le C .
$$
Indeed $\log d$ is concave since $d^2-(d')^2=1-x^2/w^2\le0$.
The first bound interpolates its endpoint values. The modulus
is largest at the endpoints, where purity gives equality.

Take positive rank-one factors in this basis with diagonals
$e^{ka},e^{-ka}$ and $e^{kb},e^{-kb}$ and upper off-diagonals
$e^{i\alpha},e^{i\beta}$, respectively. Their normalized first
Bloch coordinates have magnitudes at least $u,v$ since $|k|\ge1$.
Multiply their product by $C$. Adding $\pi$ to both phases with
probability one half erases all entries except the diagonal and
antidiagonal. Choose $\alpha+\beta,\alpha-\beta$ independently
so the mean unit phases are $f(L)/C,f(a-b)/C$. Each mean in
the disk needs only two phases. This produces the whole
antidiagonal and leaves a nonnegative diagonal remainder.

For necessity take $a=b=L/2$ and any input. Transposing one
qubit moves $f(L)$ to the middle pair, with both diagonal entries
one. Thus $1\ge |f(L)|^2=(z^2+y^2)/(1-w^2)$ is necessary.

### Join

Connect every mark of the first child to every mark of the
second, retaining the first marks. Put $b=(1-v)/(1+v)$,
so $u=bw$. Start with the edge
$$
 E=I\otimes I+b\,\sigma_x\otimes\sigma_z+
 v\,\sigma_z\otimes\sigma_x+bv\,\sigma_y\otimes\sigma_y .
$$
On the first qubit apply the diagonal filter with entries
$\sqrt{1+z},(x+iy)/\sqrt{1+z}$, multiplying on the right by
its adjoint. This gives (1) for the joined pair. Indeed the
filter sends $\sigma_x$ to $x\sigma_x+y\sigma_y$ and
$\sigma_y$ to $x\sigma_y-y\sigma_x$, and mixes $I,\sigma_z$
with off-diagonal coefficient $z$.

It suffices to choose a random real unit vector $(f,g,l)$ of
mean zero and covariance $\operatorname{diag}(b,bv,v)$ with
$$
             |l|\ge v,\qquad |xf-yg|\ge u(1+zl).             \tag{3}
$$
The mean of $\rho(f,g,l)\otimes\rho(l,g,f)$ is then $E$.
The second state meets its bound, and the filtered first state
has normalized first coordinate $(xf-yg)/(1+zl)$.

Here is the choice. Put $c=b^2(1+v)$ and let $p,-n$ be the
roots of $1-l^2=c(1+zl)^2$, with $p,n>0$. Both magnitudes
are below one and
$$
             pn=\frac{1-c}{1+cz^2}\ge v
$$
since $c(1+v)=(1-v)^2\le1-v$. Use $l=p,-v/p$ with
probabilities giving mean zero. Thus $|l|\ge v$, its second
moment is $v$ and $1-l^2\ge c(1+zl)^2$.

Conditionally take $(f,g)=\sqrt{1-l^2}(\cos\theta,\sin\theta)$.
Choose the doubled angle on the unit circle so that
$$
 \mathbb E e^{2i\theta}=b,\qquad
 (x\cos\theta-y\sin\theta)^2=(x^2+v y^2)/(1+v)
$$
at each outcome for the second equality. Indeed the squared
projection is affine in the coordinates of the doubled angle
and has the indicated value at $(b,0)$. The chord through
that point on its level line gives the required two outcomes.
Randomize the overall sign. The conditional covariance of the
unit direction is $\operatorname{diag}(1,v)/(1+v)$, giving
the required moments after averaging. Finally
$$
 (xf-yg)^2\ge c(1+zl)^2 w^2/(1+v)=u^2(1+zl)^2 .
$$
This proves (3) and completes the induction. $\square$

## Removing a qubit from an arbitrary graph

Take a connected bipartite graph at a positive singular colour
pass. Remove any vertex of coherence $v$ with nonempty
neighbourhood $N$, obtaining $H$. Use (1) with these marks.
Strict deletion applies to $H$, and $Z_H-v Z_H(N)=0$ gives
$u=(1-v)/(1+v)$. Consider the single operator
$$
             W=\Phi_H(\rho(\sqrt u,\sqrt{uv},\sqrt v)).        \tag{4}
$$

**Theorem.** Full separability of (4) suffices for full
separability of the original state. For every graph in this
construction, (4) is separable across each individual cut.
Only the inherited colour cut, up to complementation, gives
a singular transpose and its kernel is simple. Here the empty
cut is included, so the inherited cut may itself be empty.

**Proof.** Give the three square roots independent random signs
and call the resulting coordinates $x,y,z$. Since $u+uv+v=1$
they describe pure states. Their products with the reversed
coordinates on a second qubit average to the edge $E$ above
with $b=u$. Applying $\Phi_H$ on the first qubit gives exactly
the original state in unnormalized units. All eight first
outputs are equivalent for separability. Complex conjugation
reverses $y$, conjugation by $T$ reverses $x,y$, and conjugation
by a marked stabilizer generator reverses $y,z$. This proves
sufficiency. A preparation in the regions of the first theorem
would preserve those regions also on the restored qubit since
$\sqrt v\ge v$.

We prove the cut assertion for any input in $\mathcal B_u$,
then check strictness for (4). First consider a strict graph
$J$ with marks in one colour and effective coherence $r$ as in
(1). Across its colour cut $\Phi_J$ even takes the entire Bloch
ball to separable outputs. To see this set $s=(1-r)/(1+r)$.
The operator
$$
              A+D/r=(V-sTVT)/(1-s)
$$
has a positive colour transpose. Indeed its eigenvalues after
transposition are proportional to $Z_J(B)-s Z_J(B+N)$ for
sign flip sets $B$, where $+$ is symmetric difference. The
ratio $Z_J(B+N)/Z_J(B)$ is largest at $B=0$ by the nonnegative
coefficients of the signed logarithm. Equivalently attach one
more control at coherence $s$ and use its threshold.

This inverse scaling acts only on the marked colour before
the graph gates. Its input there is positive. In fact in the
$\sigma_x$ basis its eigenvalues are proportional to
$Z_{J_0}(B)-s Z_{J_0}(B+N)$ for $J_0$ obtained by deleting
the opposite colour. These are nonnegative by averaging over
the deleted signs. The commuting controls theorem now gives
separability across this cut, with individual controls on the
opposite colour. The pure output of (1) is obtained by applying
the filter of the join proof to marked parity, a local operation
on the marked side. This follows by using the two parity sectors
in place of the two computational bits. Use a limit for the
exceptional pole. Convexity gives the assertion for mixed inputs.

Now fix any cut of $H$ and undo the gates inside its two sides.
They are local to the parties and commute with $T$. The crossing
graph $F$ splits according to whether the cut agrees with the
original colouring at each vertex. This gives two groups,
each with its marks on just one side, with the two marked sides
opposite. Unmarked groups contribute independent strict factors.
Write $r$ for the effective coherence on $F$. Then $r\le u$,
strictly if any edge was lost. Indeed the graph obtained by
restoring the removed vertex with all its contacts but omitting
those edges still passes at $v$, strictly after any deletion.
For this strictness a single deleted edge increases the
all-minus sum by twice the product of its endpoint coherences
times a strictly positive signed sum on the remaining graph.
All signs pass by edge deletion, and strictness persists under
further deletions.

Replace the logical input by $(rx/u,ry/u,z)$, which belongs to
$\mathcal B_r$ and gives the same formula on $F$. With one
marked group the colour argument applies directly. With two,
use the two-qubit union construction with their respective
effective coherences. It yields separable inputs for the two
group maps, which give cut-separable outputs by the preceding
argument. Undoing the reduction proves the cut assertion.

For strictness, the map on a group followed by transposition
on its unmarked colour is completely positive. It takes a
logical matrix to the entrywise block product with the positive
transpose of $A+D/r$ in the two marked parity sectors, where
$r$ here denotes the group's parameter. Explicitly, for parity
projections $P_i$ the output for matrix $M$ is
$\sum_{ij}M_{ij}P_i(A+D/r)^\Gamma P_j$. This is a compression
of a tensor product. Its value at identity is positive definite
by strictness for $V$ and $TVT$. Transposing the marked colour
instead amounts to transposing the output of this map, or
equivalently transposing the logical input since the blocks
are real.

If $r<u$ on $F$, the rescaled input of (4) is positive definite.
It dominates a positive multiple of identity and the remaining
positive part still has cut-positive output for a sufficiently
small multiple, since $|rx/u|>r$. The identity output is positive
definite after the cut transpose by strictness on $F$. If $r=u$
and both groups are marked, the logical pair in (2) has strictly
positive partial transpose. Indeed $d(s)d(-s)$ strictly decreases
with $|s|$, and $|f(s)|$ strictly increases, with equality
$d(L)d(-L)=|f(L)|^2$. Transposition exchanges the two
antidiagonal magnitudes. The group maps preserve strictness
by the compression argument, with one logical transpose.

Finally, if no edge was lost and there is just one marked group,
the cut is the inherited one since every component of $H$
contains a mark. The filter is invertible and the eigenvalues
before filtering are proportional to $Z_H(B)-v Z_H(B+N)$.
Only $B=0$ vanishes by simplicity at the original threshold.
This proves the theorem. $\square$

It therefore suffices to prepare one such operator for one
choice of vertex on each candidate graph. Zero coherences give
classical sites and a strict pass follows by local dephasing
from a threshold. The operator generally has entries outside
the graph-diagonal basis, so induction on the original
conjecture alone does not apply.

An [obstruction to independent filtering](independent-filters.md)
shows that on two equally coherent marks the groups of controls
handled jointly can have to grow linearly in size.

## Formalization

Written proof without Lean formalization. The [numerical checks](cap_check.py)
use NumPy to reconstruct 972 local decompositions, then check the
eight sign choices together and every transpose spectrum of (4)
at eleven small thresholds. The proof uses the
[expression rules](rank-one.md), the [cut theorem](cut-preparation.md),
[edge deletion](odd-parity.md) and the [signed logarithm](signed-log.md).
