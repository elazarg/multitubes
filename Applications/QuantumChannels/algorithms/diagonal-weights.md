# How much of the diagonal can a split afford?

At one extreme the [marked operator](odd-parity.md) removes so
much of the diagonal that it can become entangled. At the other
extreme the entire squarefree operator can cost too much when a
vertex is split. Here we compute the sharp universal cost of any
decreasing choice of diagonal weights. The answer for a given
side of a split is the sum of the weights on subsets of its
private contacts.

## The operator

Mark $f$ in a bipartite graph $G$, set $H=G-f$, $N=N_G(f)$,
and write $R_T=Z_H(-_T z)/Z_H$. Let $F$ be the squarefree quotient
on $H$, and use a hat to dress its generators in $G$.
Let $w$ on subsets of $N$ be nonnegative and decreasing under
inclusion, with $w(\varnothing)=1$. Write
$$
 F_w=\sum_{S\subseteq H} w(S\cap N) z_S [z_S]F,\qquad
 M_w=[z_H]\big(R_N\widehat F_w+K_f\widehat F\big).
$$
Thus constant weight one gives $Q_G$, retaining only the empty
set gives $C$, and zeroing exactly the sets containing $i$
gives the [oriented edge](oriented-edge.md) $E_{f,i}$.

Assume that the induced squarefree operators on $H$ have product
preparations. If $M_w$ has one too then so does $Q_G$. Indeed
$[z_H]R_N(\widehat F-\widehat F_w)$ uses nonnegative weights and
can be prepared with $f$ in the computational basis.

## A sharp price

Split $N=A\triangle D$, allowing arbitrary overlap. Put
$P=A\setminus D$ and $\tau_A=\operatorname{Ad}(\prod_{j\in A}Z_j)$.
Use coefficientwise order in the cone of fully separable operators,
or the Pauli product cone if the given preparations on $H$ are Pauli.

**Theorem.** The smallest constant uniform over backgrounds in
the following comparison is
$$
 \tau_A(R_N F_w)\ \le_{\rm sep}\ \Lambda_w(P) R_A R_D F,
 \qquad \Lambda_w(P)=\sum_{J\subseteq P} w(J).
$$
Sharpness already holds at full degree on a star.

First slice $R_A$ by the exact intersection of a monomial with
$P$, writing $R_A[J]$ for the part with intersection $J$. The
key scalar statement is
$$
                    R_N R_A[J]\le R_A R_D
                    \quad(J\subseteq P).
$$
When $P$ is empty this follows from $N\subseteq D$ and
[monotonicity in the mask](three-extra.md). Otherwise delete
$i\in P$. On $H-i$ use primes for restricted ratios and put
$r=R'_{N_H(i)}$ and $r_T=r(-_T z)$. Deletion gives
$$
 R_T=R'_T\big(1+z_i(r-(-1)^{\mathbf1_{i\in T}}r_T)\big).
$$
In the target the multiplier of $z_i$ after factoring out
$R'_A R'_D$ is $2r+r_A-r_D$. On the left the corresponding
multiplier after factoring out $R'_N R'_A[J-i]$ is $r+r_A$
if $i\in J$ and $r+r_N$ otherwise. Here the slice on the smaller
graph is taken on $P-i$. Only one factor can supply $i$.
Both multipliers are nonnegative and bounded by the target.
For the first this uses $r-r_D\ge0$. For the second, at a
monomial of $r$ with signs $a,d$ on $A,D$, the difference has
multiplier $(1+a)(1-d)$. The constant in $z_i$ is zero on the
left if $i\in J$, and otherwise uses the same smaller comparison.
This proves the scalar statement by induction.

Now $\tau_A F=R_A F(-_A z)$. In a product using $z_U$ from
$R_A$ and $z_V$ from the signed quotient, the weight is
$w((U\cup V)\cap N)\le w(U\cap P)$. Since the unsigned quotient
has product preparations, removing its sign and increasing the
weight gives a cone upper bound. Thus
$$
 \tau_A(R_N F_w)\le_{\rm sep}
     \sum_{J\subseteq P}w(J) R_N R_A[J] F
     \le_{\rm sep}\Lambda_w(P) R_A R_D F.
$$

For sharpness take $H$ edgeless on $N$ with $A,D$ disjoint.
In the all-minus $X$ word on $H$, the full coefficient of
$R_A R_D F$ evaluates to $2^{|N|}$. In the shifted expression
only quotient selections $J\subseteq P$ survive. Each gives
$2^{|J|}$ from the quotient and $2^{|N|-|J|}$ from the ratio,
times $w(J)$. This proves equality of the required constant.
Additional common contacts, if prescribed, can be included as
isolates and omitted from the tested coefficient.

## From the comparison to products

In the [degree-two reduction](path-reduction.md), let $G$ here
be the smaller graph with merged site $f$ and let $A,D$ be the
two contact sets before merging. In addition to the preparations
on $H$ and $M_w$, assume the graph obtained by deleting the
degree-two site has the required induced preparations. Then it
suffices that
$$
      \min\{\Lambda_w(A\setminus D),\Lambda_w(D\setminus A)\}\le2 .
$$
This works with arbitrary one-qubit product axes.

Indeed choose the smaller price, say on $A$. In the negative
parity sector of the path proof, the logical operator is $Q_G$
up to local signs. Put the computational remainder $Q_G-M_w$
directly on its words. Lift only $M_w$, copying its diagonal
by flipping the physical bit on the $A$ side. The two diagonal
blocks of $M_w$ are the full coefficients of $R_N F_w$ and its
$\tau_N$ conjugate. Relative to the positive-sector background
at either destination word, the copied block therefore has shift
$A$. The comparison pays for it within $2R_A R_D F$. The lift
on arbitrary projectors follows by [diagonal filtering](mark-choice.md#induction-with-arbitrary-axes).
Interchanging the two physical bits realizes the other price.

With Pauli preparations the same choice of preparation works
for all splits obeying the displayed bound. Average the preparation
of $M_w$ with its conjugate by $K_f$. Its transverse cost, the
$f=0$ entry of terms using $X_f$ or $Y_f$, is then invariant
under $\tau_N$ and bounded by the full diagonal used above.
The computational remainder costs nothing. Hence either shift
bounds the same cost, as required by the
[simultaneous split test](three-extra.md).

## Choosing the weights

* If $w(J)=\mathbf1_{J\cap S=\varnothing}$, the price on $P$ is
  $2^{|P-S|}$. Thus one can leave one private contact uncovered
  on either side. In particular a single oriented edge at a mark
  of degree four pays for every split. In a two-against-two
  split choose the side containing the removed contact.
* For $d=|N|\ge2$ put $k=\lfloor d/2\rfloor$. Keep weight
  $1/k$ on every singleton and zero on larger sets. The price
  is $1+|P|/k$, at most two on the smaller private side.
  This is the largest common singleton weight compatible with
  this bound for every split, since both private sides of a
  balanced split have at least $k$ sites.
* Alternatively use $w(J)=t^{|J|}$ with
  $t=2^{1/k}-1$. This keeps every diagonal coefficient at
  positive weight. The price is $(1+t)^{|P|}$.

Whenever all singleton weights are positive and $G$ is
two-connected, $M_w$ has only the colour cut singular, with
a simple kernel. Indeed it is $C$ plus a nonnegative sum of
dressed induced operators. At a null label, no contact can
switch because each singleton contact occurs with positive
weight by connectivity after its deletion. A lost edge must
join a contact $i$ to some $j$ outside $N$ by the
[cut classification](mark-choice.md). Take $i,j$ together with
all components of $H-\{i,j\}$ missing $N$. This connected set
meets $N$ just at $i$ and occurs with positive weight since all
remaining components meet $N$. Its transpose is strictly positive
on losing $ij$, a contradiction. Hence no vertex switches, since
$H$ is connected. The all-minus colour label survives every
nonempty induced term.

## The remaining test

The [incidence step](incidence-split.md) already handles a mark
with a leaf or degree-two neighbour using smaller instances.
With a certificate for the whole graph, constant weight one handles
degree at most three. This suggests testing the weighted condition
at marks of degree at least four with all neighbours of degree
at least three. The [joined examples](joined-weights.md) rule
out that general strategy. They leave open the actual simultaneous
transverse bound, which can be much smaller.

## Formalization

Written proof without Lean formalization. With SciPy installed,
run `python3 -B diagonal_weights_check.py` with assertions enabled.
The [checker](diagonal_weights_check.py) compares the scalar
slices on every labelled bipartite background with four contact
sites and two opposite sites, including overlapping masks.
All 10,240,000 integer comparisons pass. It also constructs the
operator with singleton weights $1/k$ at all 431 marks of the
two-connected bipartite blocks through eight vertices. It checks
11,533,312 eigenvalues and verifies rational Pauli product
certificates for every mark, using the same exact reconstruction
as the oriented-edge test. This includes the mark at which $C$
is entangled. The finite check concerns individual two-connected blocks.
