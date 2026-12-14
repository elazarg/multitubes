# An unbounded gap between copying a diagonal and using it

The [sharp comparison](diagonal-weights.md) controls the whole
diagonal of $M_w$. A preparation needs to copy only the part
used by transverse terms. How much can this distinction matter?

**Theorem.** For every finite bound there is a bipartite graph,
a mark $f$ and a split of its contacts for which both prices
exceed the bound for **every** decreasing weight function giving
a fully separable $M_w$. This holds with minimum degree three.
Yet the same split admits a Pauli preparation with transverse
cost factor one. With positive singleton weights, $M_w$ has
only the colour cut singular and its kernel is simple.

Consequently the two symmetric weight choices fail in general,
even allowing arbitrary axes. In particular one singular cut with
a simple kernel does not ensure full separability of these operators.
The examples join blocks at $f$. The
[chain limit](chain-limit.md) extends the obstruction to a
single two-connected block. The [exact transverse price](transverse-price.md)
obeys a different rule under joining.

## Raising the degrees

First we need a two-connected example where the empty-set choice
$C$ is entangled and every contact has degree at least three.
Start with the [eight-qubit example](shared-branches.md), writing
$f$ for $v$. Keep $a,f,x_1,x_2$. Replace each of the four sites
$b$ between $f$ and $x_i$ by a star $U$ with $m\ge2$ leaves $T$.
Connect each leaf to both $f$ and $x_i$. The new graph $B$ is
two-connected. Deletion of a star centre or leaf leaves both
ends connected, deletion of $x_i$ leaves its stars attached to
$f$, and after deletion of $a$ or $f$ all remaining sites still
reach the other endpoint. All contacts of $f$ now have degree
three. With $m=3$ every site has degree at least three.

We compress each star to the old qubit $b$. Let $\psi$ be the
real all-minus graph vector of the internal star and let
$Z_T=\prod_{t\in T}Z_t$ in Pauli notation. Use the real isometry
$$
 V|{-}\rangle=\psi,\qquad V|{+}\rangle=Z_T\psi
$$
on the $X$ basis. The vectors are orthogonal since their graph
labels differ. Transpose the leaves, compress by $V^\dagger$,
then transpose the output $b$. Each step preserves full separability
on the surviving parties, since the entire star gives one output.

Consider the 36 null tests used in the eight-qubit proof. They
remain zero after compression. Indeed pulling a test back replaces
each switch of $b$ by switching the whole star, and a plus
label at $b$ by plus labels on all leaves. This follows since
$Z_T V=V Z_b$, so the gates to the two exterior sites intertwine,
and since full transposition through a real isometry commutes
with compression. The two transpositions in the map leave just
the leaves transposed at an unswitched $b$ and just the centre
at a switched $b$. The [matching component rule](mark-choice.md)
now applies. Each star at $x_i$ is a matching component and
at least one of its two stars stays on the same switch as $x_i$.

The correlation in the eight-qubit proof is still nonzero.
Each of its four terms selects all four exterior generators and
one $b$ on each branch. For a selection $S$ inside a star the
compressed stabilizer acquires the sign
$h_S(-1)^{|S\cap T|}$, with $h_S=(-1)^{|S|+e_U(S)}$, and selects
$b$ exactly for odd $|S\cap T|$. Indeed leaf transposition counts
the internal edges and the crossing edges to the exterior.
The latter signs cancel on transposing the output. Each internal
generator acts by $-1$ on $\psi$ and reverses this sign on
$Z_T\psi$ exactly at the leaves. These statements give the
claimed sign and the exterior generators pass through unchanged.

All omitted sites lie inside stars, so the reciprocal coefficients
factor. For either prescribed parity $p$ the contribution of a
single star is
$$
 \sum_{|S\cap T|\equiv p\pmod 2}
     h_S(-1)^p b_U(U-S)
     =\tfrac12[z_U]R_T^U=4^m/2 .
$$
The two parity sums agree by reciprocal convolution. For the last
equality, putting $l=\prod_{t\in T}(1+2z_t)$ and writing $y$ for
the centre variable gives $R_T^U=l+y(l^2-1)$ by deletion.
Thus each term has coefficient $(4^m/2)^4$. The vanishing
correlation argument for the 36 tests contradicts full separability.
It follows that $C$ on $B$ is entangled.

## Removing whole pieces exactly

Join two graphs at their mark $f$, with no other intersections
or edges between them. Let $H_1,H_2$ be the pieces after deleting
$f$, and $N_1,N_2$ their respective contact sets. We claim that
a map preserving full separability takes the joined $M_w$ to
$$
           [z_{H_2}]R_{N_2}^{H_2}\ \cdot M_{w|_{N_1}}
$$
on the first piece, where the restricted weights use no contact
of the second. The factor is strictly positive when each component
of $H_2$ meets $N_2$.

Transpose the colour of $N_2$ inside $H_2$. Let $\phi$ be the
all-minus graph vector on $H_2$. Apply the map with single
operator
$$
       L=\sum_{t=0}^1 |t\rangle\langle t|_f
                     \otimes\langle\phi| Z_{N_2}^t .
$$
This consumes $f,H_2$ and returns one qubit at $f$, so again
a fully separable input stays fully separable.

On a stabilizer selecting $U\subseteq H_2$ and with mark bit $p$,
the multiplier on erasing $U$ is
$h_U(-1)^{p|U\cap N_2|}$. Indeed transposition gives the edge
sign including the edges to $f$. At input bit $t$, the sign
from $Z_f$ in the generators of $U$ cancels the generator sign
changes on $Z_{N_2}^t\phi$. The mark flip takes this vector to
$Z_{N_2}^{t\oplus p}\phi$, leaving the all-minus factor
$(-1)^{|U|}$.

For $p=0$, each nonempty coefficient of the quotient on $H_2$
therefore gives zero by reciprocal convolution. Its weight is
constant across the stabilizers of that coefficient. Only the
empty coefficient survives, and the scalar ratio supplies the
whole second piece. For $p=1$ the quotient itself gives the same
ratio by the extra sign on $N_2$. This proves the claim.

## The gap

For the fixed graph $B$ there is a $\delta>0$ such that every
fully separable $M_w$ satisfies
$$
                     \sum_{j\in N_B(f)} w(\{j\})\ge\delta .
$$
Otherwise monotonicity forces every nonempty weight to tend to
zero along a sequence, contradicting entanglement of $C$ by
closedness of the fully separable cone.

Join $2q$ copies of $B$ at $f$. Put all contacts of the first
$q$ copies on one side and the rest on the other. Removing all
but one copy as above gives the lower bound on each copy separately.
Each price is therefore at least $1+q\delta$. This applies even
if the weights are chosen after the split is known.

Positive singleton weights still leave only the colour cut
singular. For the empty-set operator, the two terms in each
eigenvalue are products of the corresponding diagonal and
transverse evaluations on the pieces, with the mark sign used
once. By the signed comparison each piece has a strictly positive
diagonal evaluation at least as large as the nonnegative transverse
one. Equality in the product requires equality on every piece.
The singleton and lost-edge tests of the weighted comparison
then apply inside each piece, since the other pieces supply
strictly positive full sign ratios. This leaves only the all-minus
colour label.

Finally $B$ itself has squarefree Pauli preparations. When
$m=2$, only $f,x_1,x_2$ have degree above two on their side, so
apply the [three-site theorem](three-extra.md). The leaves of each
star share a neighbourhood of size three, so the
[two-representative theorem](squarefree-twins.md) handles all
larger $m$. Join these preparations at $f$, first averaging each
under its own $K_f$. The transverse cost multiplies over pieces
because any computational factor kills the flip at $f$. Each
cost is invariant under its entire contact shift and bounded
by its full diagonal. Our split shifts whole pieces only, and
$R_A R_D=R_N$ by disjointness of the pieces. Thus the product
cost meets the [transverse test](incidence-split.md) with factor
one. The obstruction concerns copying the whole weighted diagonal.
The original graph states satisfy the colour criterion.

## Formalization

Written proof without Lean formalization. With SciPy installed run
`python3 -B joined_weights_check.py` with assertions enabled. The
[checker](joined_weights_check.py) compresses 65,536 coefficients
of the sixteen-site example by direct squarefree division. It checks
the resulting 72 zeros, positivity on every cut and the correlation
16,384 in stabilizer coefficients. It tests the map removing whole
pieces on 2,592 coefficients with individual basis weights. The
existence proof for $\delta$ gives no numerical size threshold.
