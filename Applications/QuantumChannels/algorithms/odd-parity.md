# Edge deletion, parity and the limits of a one-site reduction

**Theorem.** Undo any set of controlled-Z gates on a graph. This
maps its [squarefree simplex](squarefree.md) into that of the remaining
graph. The simplex consists of states positive under every partial
transpose even for graphs that are not bipartite.

Consequently a colour-PPT input on a bipartite graph stays colour-PPT
on **every subgraph**, at the same retained coherences. On a connected
graph with all coherences positive, even a singular pass becomes strict
as soon as one edge or vertex is removed.

We will use a more precise comparison to study the
[degree-three test](degree-three.md). Its odd part passes every
partial-transpose test at **any** degree. At degree four it can
nevertheless lie outside the cone of Pauli products. The example
is a six-cycle with a chord and a pendant edge. Its original graph
state at passing noise levels has a full product preparation.
Even the odd operator itself is fully separable, as we show by
using one additional product orbit outside the Pauli axes.

By keeping just enough edges to preserve local incompatibility,
one can [reproduce every product of five stabilizer generators](wedge.md)
with a single fully separable state throughout the simplex.

## Monotonicity under edge deletion

Work modulo the squares of the variables. Write $g_G=-\log Z_G$.
For a spanning subgraph $D\subseteq G$ we have
$$
                 0\le g_D\le g_G .                              \tag{1}
$$
The first inequality is the [signed logarithm](signed-log.md).
For a single removed edge $ij$ put $U=G-\{i,j\}$, and let $M$
be the symmetric difference of the two neighbourhoods in $U$.
Only selections containing both endpoints change sign. Thus
$$
 g_G-g_{G-ij}=\log\frac{Z_{G-ij}}{Z_G}
     =2z_i z_j\frac{Z_U(-_M z)}{Z_U(z)}\ge0 .
$$
The factor $z_i z_j$ permits us to set both variables to zero
in the denominator. The sign ratio has nonnegative logarithm.

In particular every signed ratio $Z_D(\sigma z)/Z_G(z)$ is
nonnegative coefficientwise, by taking logarithms. With $D$ the
crossing edges of a cut these coefficients are the eigenvalues of
the transposed simplex operators, including positivity on the
trivial cut. To see the simplex inclusion, conjugate the graph
quotient by the product of the removed gates. The generators
become those of $D$, so the result is
$$
                     (Z_D/Z_G) F_D .
$$
Extracting any squarefree coefficient gives a nonnegative
combination of the new simplex operators. Normalization by trace
gives convex weights. This operation on correlated states is a
unitary conjugation. No locality of the removed gates is assumed.

For independent noise it gives the same coherences on $D$.
Vertex deletions are also permitted by averaging generator signs.
For strictness, recall that on a connected graph passing at positive
coherences every proper induced signed sum is strictly positive.
For one removed edge the all-minus sum increases by
$2t_i t_j Z_U(-_M t)>0$. This is the minimum signed sum on the
new graph. A strict pass persists under further deletions by the
same formula and averaging. Thus a weak closing phase can
[raise the threshold](phase-response.md) even though a complete
closing gate strictly lowers it when both endpoints are in the
connected graph.

## A comparison with an independent set

Let $N$ be a nonempty independent set in $H$, let $B=H-N$,
and take any spanning subgraph $D$ of $H$. For any sign vector
$\sigma$ put
$$
 q=Z_D(\sigma z)/Z_H,\qquad q_0=q|_{z_N=0},\qquad
 R=Z_H(-_N z)/Z_H .
$$
Here restriction sets every variable in $N$ to zero.
We claim the sharper bound
$$
                         0\le q\le Rq_0.                         \tag{2}
$$

Write $b=Z_B/Z_H$ and $D_B=D[B]$. Both $b$ and $q_0$ are
nonnegative by logarithm comparison. We have
$$
 q=q_0 b\frac{Z_D(\sigma z)}{Z_{D_B}(\sigma z)}.
$$
In the last quotient the coefficient in the $N$ variables of a
selection $T\subseteq N$ is a sign times the sign ratio on $D_B$
for the odd neighbourhood of $T$, evaluated at $\sigma z$.
Its absolute coefficients are bounded by the same ratio at $z$.
This is exactly the coefficient obtained from $Z_D(-_N z)/Z_{D_B}$.

Now restore missing edges from $N$ to $B$ one at a time.
For a new edge $ij$ with $i\in N$, the change in
$b Z_D(-_N z)/Z_{D_B}$ is
$$
            2z_i z_j\, b\, Z_{D-\{i,j\}}(\eta z)/Z_{D_B}
$$
for some signs $\eta$. This is nonnegative. Indeed, in the
logarithm after the monomial factor, terms on supports meeting
$N$ are nonnegative by (1) applied to $H$ and $D-\{i,j\}$.
On supports missing $N$, $\log b$ vanishes and the comparison
is between $D_B$ and $D_B-j$. Absent vertices can equivalently
be handled by setting their variables to zero.

Finally restore the edges within $B$. For each $T$ the odd
neighbourhood is now fixed. The logarithm of its sign ratio
retains twice the corresponding odd terms of $g_{D_B}$,
so (1) again gives monotonicity. The final series is
$b Z_H(-_N z)/Z_B=R$, proving (2).

## Two operators at a marked vertex

Add a vertex $v$ with neighbours $N$ and put $P=K_v$. Use the
generators of the enlarged graph in
$F=\prod_{i\in H}(I+z_i K_i)/Z_H$. Set $F_0=F|_{z_N=0}$
and let $F_{\rm odd}$ retain the stabilizers selecting an odd
number of neighbours. Define
$$
 \mathcal C=R F_0+P F,\qquad
 \mathcal Y=\tfrac12(R-1) F_0+P F_{\rm odd}.                    \tag{3}
$$
In the [degree-three test](degree-three.md), extracting the full
neighbour coefficient of the second operator gives precisely (1)
of that note. The first operator would give a still simpler
induction if it had Pauli preparations. Indeed
$$
             [z_v]F_{H+v}=\mathcal C+R(F-F_0),
$$
and the last term uses only coefficients on smaller graphs.

**Both series are coefficientwise PPT across every cut.** Take
$D$ to be the crossing subgraph on $H$. At a given stabilizer
label, $F_0$ after transposition has eigenvalue $q_0$ from (2).
In the $P F$ term the extra crossing edges incident to $v$
simply change signs on some sites of $N$. The eigenvalue is
therefore $\pm q$ with the same $q_0$. This proves the claim
for $\mathcal C$. For $P F_{\rm odd}$ the eigenvalue is
$\pm(q-q')/2$, where $q'$ reverses all signs on $N$ in $q$.
Both ratios lie between zero and $Rq_0$. They coincide in terms
missing $N$, so their absolute difference coefficientwise is at
most $(R-1)q_0$. This proves the second assertion.

## An exact obstruction

Take $H$ to be the path $b,x,a,y,c$ in that order and join $v$
to $a,b,c$. Let $C$ be the full coefficient of $\mathcal C$.
Define a linear functional on Pauli strings by zero outside the
stabilizer group up to sign, and on stabilizers by
$$
 W(K_S)=(-1)^{b+x+y+v+bx+ay+cy+bv+abcxy},                      \tag{4}
$$
where the letters in the exponent are membership bits in $S$.
It is nonnegative on every product of Pauli eigenprojectors.
Indeed on any subgroup with common local axes these signs form
a character. This can be checked by the 484 compatible ordered
pairs of masks in the six-site graph. Explicitly, for adjacency
matrix $M$ over the binary field, substitute each $s,t$ satisfying
$s\land Mt=t\land Ms$ in (4). The exponents for $s,t$ add
modulo two to the one for $s+t$. On a product projector the
stabilizers with nonzero expectation form just such a subgroup,
and their expectations are a character too. The sum of the
product of two characters is zero or the subgroup order.

The diagonal part $[z_H]R F_0$ has coefficients $232,40,40,8$
at $I,K_x,K_y,K_{xy}$ and zero elsewhere. Its value under $W$
is $160$. The other part has value
$$
             \sum_{S\subseteq H} b_H(H-S) W(P K_S)=-162 ,
$$
where $b_H$ denotes the reciprocal coefficients of $Z_H$.
Thus $W(C)=-2$. This obstruction uses Pauli axes. It makes
no assertion about arbitrary one-qubit pure states.

Now attach a leaf $l$ to $v$, so that $v$ has degree four.
The full coefficient of $\mathcal Y$ on this enlarged graph,
conditioned on $Y_v=+1$, is exactly $C$ with a local change
of axes at the old centre. Indeed on deleting $v$ the new leaf
is isolated, so the ratio becomes $(1+2z_l)R$ and the diagonal
part is unchanged after extraction. For $S\subseteq H$ of even
neighbour parity the new selection contains $l$ and
$K_v K_l=Y_vY_l Z_N$. For odd neighbour parity it omits $l$
and $K_v$ carries the extra $Z_l$. After fixing $Y_v=+1$
these rules send the old central $X$ to $Y_l$ and the old $Y$
to $Z_l$, preserving all signs. A Pauli product preparation would
survive conditioning, contradicting (4).

The failure concerns a proposed decomposition. The original
seven-site graph is certified by the block theorem. The
degree-three odd operator remains open for arbitrary backgrounds.

## One additional product restores separability

**Theorem.** The six-site operator $C$ and the seven-site odd
operator just constructed are both fully separable. For $C$, a
single product orbit outside the Pauli axes suffices. Its total
coefficient is 12 in an operator with identity coefficient 232.

Number the sites $a,b,c,x,y,v$ by bits $1,2,4,8,16,32$.
Use the following unit Bloch vectors in $X,Y,Z$ coordinates.
$$
 \begin{aligned}
 a &: (0,-1,0),&
 b,c &: (1,0,\sqrt2)/\sqrt3,\\
 x,y &: (1,1,0)/\sqrt2,&
 v &: (-\sqrt3,-1,0)/2.
 \end{aligned}
$$
Twirl the product of $I+r_X X+r_Y Y+r_Z Z$ at these sites by
the stabilizer group, obtaining a separable operator $D$.
Its coefficient at $K_s$ is the product of the indicated Bloch
coordinates with the Pauli sign. To compute the sign write
$K_s=(-1)^{e(s)} X^s Z^{Ms}$ and use $XZ=-iY$ at common bits.
For $12D$ the only nonzero entries are
$$
 \begin{array}{c|rrrrrrrrrrrr}
 s&0&13&19&24&40&42&48&52&57&59&61&63\\\hline
 &12&-4&-4&4&-6&2&-6&2&-3&3&3&1 .
 \end{array}
$$
In particular $W(12D)=-2$. The remaining terms all have
zero pairing with the witness.

Here is a certificate for $C-12D$. A row $(w;s_1,\ldots,s_k)$
denotes $w\prod_j(I+\operatorname{sgn}(s_j)K_{|s_j|})$.
Take the following rows once.
$$
 \begin{gathered}
 (15;24,-40),\ (12;56),\ (1;62),\ (35;8,16,32),\\
 (9;38),\ (9;33),\ (1;39).
 \end{gathered}
$$
Take the following rows and also their reflections exchanging
$b,c$ and $x,y$ simultaneously.
$$
 \begin{gathered}
 (1;42),\ (3;3,41),\ (1;3,45),\ (3;-5,-48),\ (1;-5,-50),\\
 (2;46),\ (1;8,52),\ (23;8,-16,32),\ (4;8,36),\\
 (23;34),\ (2;13,-48),\ (2;13,52),\ (3;35).
 \end{gathered}
$$
Within each row the masks satisfy the local commutation test
above. Expanding by binary addition gives the four diagonal
coefficients and the 32 transverse coefficients of $C$ after
adding $12D$. The identity check is $82+2\cdot69+12=232$.
This proves full separability.

For the seven-site operator, the $Y_v=-1$ block is conjugate
to the $+1$ block by $X_l$, by invariance under $K_l=X_l Z_v$.
There is no off-diagonal block in the $Y_v$ basis. Thus the
same preparation works after the indicated local change of axes.

On adding more three-edge paths between the endpoints of the
central edge, [exponentially many coefficients](branch-parity.md)
obstruct Pauli preparations. Even two arbitrary axes per product
cannot suffice.

## A sufficient test at every size

The leaf argument applies to **every** graph with a marked
vertex $v$ and a nonempty neighbourhood. Adding a leaf at $v$
turns its $\mathcal C$ into the two conditional blocks of the
new $\mathcal Y$ up to local Clifford conjugations. It follows
that full separability of all the odd operators with a leaf at
the mark would imply the unrestricted bipartite conjecture.

Indeed this would give the full coefficient of $\mathcal C$ on
every marked graph. In the remainder $R(F-F_0)$ of (3), only
coefficients of $F$ with some neighbour variable present survive.
Each is a smaller squarefree vertex, with the omitted sites
conditioned in the computational basis. The coefficients of $R$
are nonnegative. Induction thus gives all $Q_G$ and the simplex
expansion handles independent noise. The general condition is [false](shared-branches.md), even with
arbitrary axes. On an eight-qubit graph the first operator is
entangled, and adjoining a leaf gives an entangled odd operator
on nine qubits. The argument would still work if every nontrivial
connected graph had at least one mark with separable first operator.

## Formalization

Written proof with exact finite checks, without Lean formalization.
Run `python3 -B odd_parity_check.py` with assertions enabled.
The [checker](odd_parity_check.py) verifies 258,436 coefficients
of (2) through four sites, the character and negative pairing
in (4), and the complete stabilizer correspondence under the
leaf conditioning, including local commutation. It checks all
64 coefficients of the new certificate by computing the signs
and squared magnitudes directly from the Bloch vectors, verifying
all 33 Pauli columns and comparing the total with (3).
