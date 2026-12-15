# A bad preparation of a good state

The [interpolation criterion](twin-interpolation.md) asks for **one**
product preparation that works after a vertex is split. Could we
use an arbitrary Pauli preparation of the original state? Even on
six qubits the choice matters. The obstruction survives every
bipartite test on the midpoint remainder.

* For any preparation using the $X$ poles and the equator perpendicular
  to $X$ at the copied site, after parity averaging, every interpolation
  remainder is positive under every partial transpose. There is
  a quantitative lower bound, also at singular inputs.
* On six qubits with positive coherences one Pauli preparation
  leaves a midpoint remainder entangled over individual qubits,
  even though **every** remainder is separable across **every**
  cut. Another Pauli preparation works for every split.
* The same separation holds at a connected positive singular
  threshold on eight qubits. The proof keeps track of one
  coefficient in the earlier substitution theorem.

Thus even at the threshold the split states themselves are fully
separable. The distinction matters for attempts to prove the
unrestricted conjecture by lifting a preparation or by testing the
remainder with positive maps.

For arbitrary axes the [stabilizer averaging theorem](twirled-interpolation.md)
proves positivity under all partial transposes after a larger symmetry
average. The first result here uses just two terms in the average
and gives a quantitative margin.

## The partial-transpose bound

Let $v$ have coherence $t=\tanh L$ with $0<t<1$, neighbourhood $N$
and $T=\prod_{i\in N} Z_i$. On $H=G-v$ put
$$
 V=\prod_{i\in H}(I+t_i K_i^H),\qquad E=(V+TVT)/2.
$$
Use the normalization $U=\prod_{i\in G}(I+t_i K_i^G)$.
Its identity and $X$ coefficients on $v$ are $E$ and $tTE$.
Thus $W=\cosh L\,U$ in the interpolation criterion. Throughout,
a product preparation may use unnormalized positive weights.

Suppose $U$ has a preparation by pure products whose local factor
at $v$ is an $X$ eigenstate or has zero $X$ expectation. Collect
the poles in the form
$$
             I_v\otimes P+X_v\otimes tTE.
$$
Then $P\pm tTE$ and $E-P$ are fully separable. Average with
conjugation by $X_v T$, which fixes $U$ and makes $P$ commute
with $T$. The poles contribute zero to the geometric interpolation
at interior parameters. The other terms have equal diagonals in the
$X$ basis. Thus, for $|s|<L$, the remainder is
$$
 R_s=\cosh s\, E+\sinh s\, TE - \cosh L\,(E-P).
$$
In particular $R_0/\cosh L=P-\delta E$ with
$\delta=1-\sqrt{1-t^2}$. The chosen preparation works at the
midpoint exactly when this difference is fully separable.

**Theorem.** For every partial transpose $\Gamma$ on $H$,
$$
 P^\Gamma\succeq t^2 E^\Gamma,\qquad
 R_s^\Gamma\succeq
 \frac{\cosh(L-|s|)-1}{\cosh L}\, E^\Gamma .                 \tag{1}
$$

**Proof.** Write $T=T_1 T_2$ with $T_1$ on the transposed
sites, and put $D=T_1 E^\Gamma T_1$. All of $P^\Gamma,E^\Gamma,D$
commute with $T$, and $(TE)^\Gamma=T D$ by reversal of the
transposed factors. Positivity of $(P\pm tTE)^\Gamma$ on the
two parity sectors gives $P^\Gamma\succeq tD$. The same holds
with $E$ in place of $P$, since $E-P$ is separable. Conjugating
the latter inequality by $T_1$ gives $D\succeq t E^\Gamma$.
Hence the first assertion. For the second, combine the odd term
with the first bound before eliminating $D$.
$$
 R_s^\Gamma\succeq
 (\sinh L-|\sinh s|)D-(\cosh L-\cosh s)E^\Gamma .
$$
Substitute $D\succeq t E^\Gamma$ and use hyperbolic subtraction.

In particular the [physical substitution condition](physical-substitution.md#what-a-preparation-must-supply)
$P-t^2 E\ge_{\rm sep}0$ is automatic in the weaker order defined
by positivity under all partial transposes. The proof uses the
form of the two local coefficients and the product preparation.
It does not use a bound on rank or degree.

**A sufficient condition for every ratio.** Let $\mathcal C$ be
the fully separable cone or the separable cone for any fixed cut.
If $P-t^2E\in\mathcal C$, then $R_s\in\mathcal C$ for every $s$.
Indeed write $u=|s|$ and use
$$
 R_s=\frac{\sinh u}{t}(P+\operatorname{sign}(s)tTE)
 +\left(\cosh L-\frac{\sinh u}{t}\right)(P-t^2 E)
 +\frac{\cosh(L-u)-1}{\cosh L} E .                           \tag{2}
$$
All three scalar coefficients are nonnegative. This turns one
cone membership test into an entire family of certificates.

## What the rank-two lift can detect

There are two connections to [Lifting Rank-Two Choi Bounds to
$r$-Positive Maps](https://github.com/elazarg/rank-r/blob/dbc84b2160a254e9c6d080973469760ca0867849/paper/rank-r.tex).
Use the unnormalized Choi convention, with
$\beta_2(\Phi)=\frac12\sup_z\langle z,J(\Phi)z\rangle$ over unit
vectors of Schmidt rank at most two.

First, across a cut of binary rank $b$ a pure graph state has
$d=2^b$ equal nonzero Schmidt coefficients. Indeed remove gates
within the parties. The remaining amplitude matrix has rows
proportional to binary characters, with $d$ distinct characters
each repeated equally often. If $J(\Phi)$ is this unit graph
projector then $\beta_2(\Phi)=\min(2,d)/(2d)$, by projecting onto
a two-dimensional Schmidt subspace on one side. For a square
Choi convention the smaller party can be padded by zeros.

Second, the [parity projection identity](twin-interpolation.md#where-can-entanglement-appear-after-a-split)
decomposes $R_s$ into projectors of Schmidt rank at most two
on every cut simultaneously. For $J(\Phi)\succeq0$ and a vector $w$ with nonzero
Schmidt coefficients $a,b$ on one cut,
$$
 \langle w,J(\Phi)^\Gamma w\rangle\ge-2ab\,\beta_2(\Phi).
$$
Indeed the only negative eigenvalue of the partially transposed
projector is $-ab$ with a Schmidt-rank-two eigenvector. For
$w=(I\pm T)(u\otimes v)/2$ with unit factors on the two sides,
$$
 2ab=\tfrac12\sqrt{(1-\langle u,T_1u\rangle^2)
                        (1-\langle v,T_2v\rangle^2)} .
$$
This follows by expanding in the two local parity sectors, and
uses unnormalized $w$. In the pole and equator case (1) removes
the entire potential negative contribution after averaging.

In fact the second witness table $M$ of the midpoint dual cannot
detect a failure for such an input if
$$
              M=\sum_A B_A^{\Gamma_A},\qquad B_A\succeq0.    \tag{3}
$$
The original preparation already gives
$\operatorname{tr}(JW)+\operatorname{tr}(M\cosh L(E-P))\ge0$
by the product constraints in the dual. Equation (1) supplies
$\operatorname{tr}(MR_0)\ge0$. This applies even if the cuts in
(3) differ. It excludes the direct Choi tests from both lifts
in the linked paper. In the Choi matrix of $\Phi\circ\tau$ the
input partial transpose recovers $J(\Phi)\succeq0$. The plain
correction contributes identity. The protected correction gives
$I-\mathrm{Swap}/r$ after that transpose, also positive for
$r\ge1$. This exclusion concerns using these matrices directly
as $M$. The general amplification theorem is not needed
for it. A different conversion to a multipartite witness could
still be useful.

## Four commuting signs

Take sites $0,1,2,3,4,5$ with $v=0$ and edges
$01,02,13,23,15,25,34$. On the last five sites define
$$
 A=Z_1 Z_2=T,\quad B=X_3 Z_4,\quad C=-Y_1Y_2,\quad
 D=Z_3 X_4 X_5,\qquad F=AB+BC+CD-DA .
$$
They commute globally. Consecutive letters in cyclic order
commute at each site. In the graph $H$ we have $AB=K_3$,
$AC=K_1K_2$ and $AD=K_4K_5$. Thus $F$ is graph diagonal
and commutes with $T$. It is traceless and $F^2=4I$ by the
four scalar signs. Write $\langle R,S\rangle=\operatorname{tr}(RS)/2^{|H|}$
using the Hilbert space dimension.

The witness $M=I-F$ is nonnegative on individual products.
Indeed the expectations $a,c$ of $A,C$ satisfy $|a|+|c|\le1$
by Cauchy on the two Bloch vectors. The same holds for $b,d$
using sites 3 and 4, with an extra factor of modulus at most
one at site 5. The two pairs have disjoint supports, so
$|\langle F\rangle|\le (|a|+|c|)(|b|+|d|)\le1$ on products.

In contrast $I+F/2$ has normalized witness value $-1$, yet is
separable across every cut. Use the following table according
to how the cut splits the pairs.
$$
\begin{array}{c|ccc}
 & S & U_+ & U_- \\ \hline
 1,2\text{ together} & AC & AB & -AD \\
 3,4\text{ together} & BD & BC & AB \\
 \text{both pairs split} & ABCD & AB & BC
\end{array}
$$
In every row $F=(I+S)U_++(I-S)U_-$. On the indicated cut the
restrictions of $S$ commute with those of each $U_\pm$ separately
on both parties. In the last row the two local anticommutations
on each party cancel. Thus
$\sum_{\pm}(I\pm S)(I+U_\pm)/2=I+F/2$ is separable on that cut.

The operator $B_*=2I+F/2$ lies on the witness hyperplane.
Crucially, $B_*\pm T$ are both sums of Pauli products. Put
$(L_0,L_1,L_2,L_3)=(A,B,C,D)$ cyclically,
$e=(1,1,1,-1)$ and $s=(1,-1,1,-1)$. Then
$$
 B_*\pm T=\tfrac12\sum_{i=0}^3
       (I\pm s_i L_i)(I+e_i L_i L_{i+1}).                     \tag{4}
$$
Each term is positive in a product basis. The linear terms
cancel except at $A$.

## Two preparations at the same positive input

Take $t=9/41$, so $\delta=1/41$, and all five other coherences
$\epsilon=1/4096$. First prepare $I+t X_0 T$. Assign
$P=t B_*$ to the $X_0$ poles using (4), and assign the rest to
the equator. This costs $4t$ units of identity in total before
filling with plain identity. Indeed the pole part costs $2t$,
and cancelling its unwanted $tF/2$ costs $2t$ via four signed
Pauli terms. A term $I\pm K$ for a Pauli word is diagonal in
a product Pauli basis. Whenever site 0 has identity there,
use a balanced pair of $Z_0$ eigenstates.

Now add each remaining stabilizer signal $t_S K_S$ with its
own identity cost $t_S$. There is room since
$$
 4t+(1+t)u<1,\qquad u=(1+\epsilon)^5-1 .
$$
The new pole coefficient is $P=tB_*+\eta I$, where $\eta$
is the sum of the additional costs using $X_0$. In particular
$0\le\eta\le tu$. Each of those words selects 0 and an even
number of its neighbours. By the stabilizer expansion
$\langle M,E\rangle=1-\epsilon+\epsilon^2-\epsilon^3-\epsilon^4$.
It follows that
$$
 \langle M,P-\delta E\rangle=\eta-\delta\langle M,E\rangle<0.
$$
For the stronger subtraction,
$$
 P-t^2 E=t(I+F/2)+(t-t^2+\eta)I-t^2(E-I).
$$
The last two terms together are fully separable by the same
Pauli cost bound, since $t-t^2+\eta\ge t^2 u$.
Thus every cut separately admits a preparation of every remainder
by (2).

For a successful preparation simply pay $t$ for $I+X_0 T$
instead of using (4). The pole table becomes $(t+\eta)I$,
and the same last two terms now constitute the whole difference.
This gives full separability for all split ratios by (2).
In particular seeing negativity on the bad remainder does not
supply a violating pair $(J,M)$.

## A connected singular example

Add edges $56,67$, give site 6 coherence $\epsilon$, and write
$C_0$ for the six-site graph above. Put $g=Z_{C_0}$ and
$h=Z_{C_0}(\{5\})$, with the all-minus signs and the indicated
flip. Choose
$$
                    t_7=(g-\epsilon h)/(g+\epsilon h).
$$
Deleting site 6 in the signed polynomial gives
$(1-t_7)g-\epsilon(1+t_7)h=0$. The exact check below verifies
$0<t_7<1$ and strict positivity of all 255 other signs.

Use the [substitution theorem](substitution.md#seven-local-generators)
with just site 0 designated for substitution. Its degree is two
and all induced squarefree certificates are available by
the [small graph theorem](thirteen-sites.md). In its
notation evaluate $p_0,d_0,x_0,y_0$ at $I,X,Z,Y$ and retain
$b_0$ as a formal variable. The polynomial at the physical
coherences is
$$
                         U-b_0\otimes t^2E .
$$
The extra term comes from even neighbour parity with 0 unselected.
In every subcollection of the positive coefficient expansion (3)
of that theorem, write the result as $U'-b_0\otimes J$. Its
physical preparation at $b_0=0$ has pole table $P'$ satisfying
$$
                         P'-J\ge_{\rm sep}0.                 \tag{5}
$$
Indeed the allowed local generators are $b_0,I-b_0\pm X,I\pm Z,
I\pm Y$. Only the second group supplies poles. Its negative
$b_0$ coefficient is exactly their mass, while the first group
adds a separable correction.

Separate the three indices supported on site 7 with exponent one
and site 0 with exponent $0,1,2$ respectively, zero elsewhere.
Write $C_7=I+K_7$. The unweighted coefficients are
$$
          C_7,\qquad C_7(I+K_0),\qquad C_7(I+K_0-b_0)
$$
with identities at 0 understood. Indeed these two sites are
nonadjacent, so the restricted denominator is
$(1-z_0)(1-z_7)$. The three weights are
$$
 a=t_7 Z_{G-7},\qquad ta,\qquad w=t^2t_7 Z_{G-\{0,7\}} .
$$
The three terms together give
$$
 p C_7 (I+t'X_0 T)-w b_0\otimes C_7,\qquad
 p=a+ta+w,\quad t'=(ta+w)/p .
$$
The exact checks give $p>0.997$, $0<t'<1/4$ and $3(1-p)<\delta p$.
We will replace the preparation of just this physical part.

Extend $D$ by replacing $X_5$ by $X_5 Z_6$ and extend $F,B_*,M$
accordingly. This is just a local sign change at 5 conditional
on the computational bit of site 6. The extended $M$ remains
graph diagonal on the deletion of 0, commutes with $T$ and is
nonnegative on products by the same Bloch bound. Its norm is three.

Resolve $I+K_7=I+X_7Z_6$ by that same computational bit and the
matching $X_7$ sign. Conditional on this bit, use (4) with the
corresponding sign at 5 and $t'$ in place of $t$. In either sector
the sign change cancels in the sum preparing $I+t'X_0T$. The pole
coefficient of this part is $pt'(I+K_7)B_*$ with the extended $B_*$.
It has zero pairing with the extended witness in each sector.
The identity coefficient $p(I+K_7)$ pairs to $p$. The interpolation
still uses the original $\delta$, determined by site 0 of the whole
state.

For any Pauli preparation of the remaining summands the pole
coefficient is positive with normalized trace at most $1-p$, and
the identity coefficient is fully separable. Thus
$$
                 \langle M,P-\delta E\rangle
                 \le 3(1-p)-\delta p<0 .
$$
The witness is invariant under stabilizer averaging, which
therefore preserves this violation.

## Keeping separability on all cuts at the threshold

Choose the preparation in (5) for the untouched part. It supplies
$$
           P_{\rm rest}-(t^2 E-wC_7)\ge_{\rm sep}0 .
$$
For the replacement the corresponding difference is
$$
 pt' C_7 B_*-wC_7 = pt'C_7(I+F/2)+(pt'-w)C_7 .
$$
It is separable across every cut by the conditional construction
at sites 6 and 7 and the three-row table. Thus $P-t^2 E$ is
separable across every cut, as claimed. Keeping the original
three terms instead gives a fully separable difference by (5).
This proves full separability of every split directly. The two
preparations can both be averaged over the graph stabilizers
since the required cones are invariant under local Pauli actions.

The [contact moment bound](contact-moments.md) supplies a
preparation defeating the four-word witness even on certified
cores of unbounded degree. Its Pauli words are transverse at
at most two neighbours in these examples.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B parity_remainder_check.py` with NumPy and assertions
enabled. The [checker](parity_remainder_check.py) uses integer
matrices and rational arithmetic. It checks the signs in (4),
the three cut decompositions and their local commutations, the
six-site witness, all threshold signs, the eight-site coefficient
expansion with cap two at site 0 and the strict inequalities.
The Choi comparison uses only the definitions in the linked source.
