# All subgraphs of $K_{4,n}$

Take four qubits on the left. On the right put any number of qubits
and connect each to any subset of the four. Allow independent phase
flips with a different probability at every site.

**Theorem.** For this family, a positive partial transpose (PPT) on
the left is equivalent to full separability. The [squarefree operator](squarefree.md)
of every induced subgraph has a nonnegative integer expansion in locally
commuting Pauli columns. This proves the colour test, gives a linear
arithmetic sampler and extends to graphs assembled at cut vertices
as in [Result 49](../../../RESULTS.md#result-49).

**Cut consequence.** In an arbitrary graph state with the same noise,
PPT on any cut with at most four sites on one side is equivalent to
separability across that cut. Remove the controlled-Z gates within
each side. They commute with the noise and are local unitaries for
the cut. The remaining graph is a subgraph of $K_{4,n}$, so the
theorem gives a fully separable preparation. Restoring the gates
preserves separability across the cut.

There are eleven possible neighbourhoods in a two-connected block,
six pairs, four triples and the full set. A single rule handles all
eleven simultaneously. The verifier takes no template data. Its finite
calculation covers arbitrary multiplicities, including zero.

Two facts make the proof work. A recurrence confines all possible
negative coefficients to low degrees. A site adjacent to all four
terminals looks like a site adjacent to a particular pair when only
that pair is retained. We use this observation to [exchange two
neighbourhoods](#exchanging-two-neighbourhoods) in a signed column.
The extra freedom is essential. Two eleven-site examples [rule out
every decomposition with positive leading signs](#why-the-leading-sign-matters).

## The reduction for any number of terminals

Fix the left vertices and a list of right neighbourhoods $D$. Use
[normalized triangular inversion](squarefree-rank3.md) with a fixed column
on each support $T$. Mark the sites of $S$. Suppose $g(T,S)$ uses only the
terminal labels and, per right class, two counts up to zero, odd or positive
even. These count marks and extra sites of $T$ separately. The proof below
gives a finite sufficient test for all multiplicities under this hypothesis.

Fix the marked terminals $M$ and the marked right counts. Let $F$ be
the unmarked terminals. Use squarefree variables $z_i$ on $F$ and
exponential generating variables $x_D$ for the **unmarked** right counts.
For $B\subseteq F$ the coefficient of $z_B\prod_D x_D^{n_D}/n_D!$ is
the coordinate of $P_S$ in $Q$ on the marks, the terminals in $B$ and those
right sites. Call the resulting series $C$. Put $y_D=\exp(x_D)-1$ and
write $(-z)_B=(-1)^{|B|}z_B$. Then $C=N/P$ where

$$
 P=\sum_{B\subseteq F}(-z)_B\prod_{D:\ |B\cap D|\text{ odd}}(1+y_D)^2,
$$

$$
 N=\sum_{U\subseteq F}(-z)_U\sum_{j\in\{0,1,2\}^{\mathcal D}}
 g_U(j)\prod_D L_{j_D}(y_D,w_D),\qquad w_D=(-1)^{1+|D\cap U|},
$$

$$
 (L_0,L_1,L_2)=(1+y,\ w(y+y^2/2),\ y^2/2).
$$

Here $\mathcal D$ is the class list and $g_U$ uses the extra terminals $U$
and extra right profile $j$. Indeed the squarefree coordinate formula is
the quotient of the signed inverse series by $Z$ on unmarked sites.
Labelled subset convolution becomes multiplication of exponential series
by the binomial theorem. In the denominator each class contributes
$\exp(w_D x_D)$ for the selected terminals. Multiply both numerator and
denominator by $\prod_D\exp(x_D)$. In the numerator the three factors
before multiplication were $1$, $w\sinh x$ and $\cosh x-1$. This proves
the formulas.

**Only degrees 0, 1 and 2 per variable need checking.** First $-\log P$
has nonnegative coefficients in $z,y$. Start with no right classes,
when $P=\prod_i(1-z_i)$. To add a class set $P_0=P|_{y_D=0}$ and let
$P_0^*$ negate the terminal variables in $D$. Then

$$
 P=P_0(1-(2y_D+y_D^2)R),\qquad R=(P_0^*/P_0-1)/2.
$$

In $\log(P_0^*/P_0)$ the previous nonnegative coefficients are multiplied
by zero or two. Thus $R$ has nonnegative coefficients, proving the
logarithm assertion by induction. Since $N$ has degree at most two in
$y_D$, for $k>2$ we have

$$
 [y_D^k]C=R\left(2[y_D^{k-1}]C+[y_D^{k-2}]C\right).
$$

Induct on total degree, checking the low degrees for **all** terminal
subsets. Substitution of $\exp(x_D)-1$ preserves positivity. The integer
coordinates follow from unit triangularity. The argument checks a
stronger property than positivity of the original coordinates.

**Deleting a forced terminal.** An extra set $U$ meets each neighbourhood
with right marks evenly. Every retained mark has even degree into the
discarded sites at each step. If no allowed $U$ contains $i\in F$, then
$N$ is independent of $z_i$. Hence $C=C|_{z_i=0}\, P|_{z_i=0}/P$ and the
ratio is nonnegative by the logarithm argument. This reduces to fewer
terminals. If two classes project to the same set, add their marked counts
and replace their common variable by $(1+y_1)(1+y_2)-1$, since the
exponential variables add. Isolated sites factor out. The empty mark
gives $C=1$ by $g(T,\varnothing)=1$.

**Computing the low degrees.** To extract $z_F$ sum over $U$ and partitions
$\pi$ of $F\setminus U$ with factor $(-1)^{|F|+|\pi|}|\pi|!$. These are
the ordered blocks in the geometric series for $1/P$. For each class put
$d=1+2\#\{B\in\pi:|B\cap D|\text{ odd}\}$. Contract the index $j_D$ against

$$
 \begin{pmatrix}
 2&0&0\\
 2d&2w_D&0\\
 d(d-1)&(2d-1)w_D&1
 \end{pmatrix}.
$$

The rows are twice the first three coefficients of $(1+y)^{d-1}L_j$.
The calculation therefore scales the answer by $2^{|\mathcal D|}$.
If a class is isolated in $T$, sum its columns at once, using the first
column with $d$ replaced by $d+w_D$.

**Removing redundant degrees.** If all four terminals are marked, then
$U$ and the partition are empty. In each class containing a mark the
inverse vanishes whenever there is also an extra site, since the two
twins would have to separate while retaining their common neighbours.
The whole axis therefore contributes $1+y_D$. Its three coefficients
are $(1,1,0)$, so we need only calculate the degree-zero slice. None
of the corrections below touches such a coordinate.

## How the certificate specifies columns

Project each right neighbourhood onto the terminals in the support.
Multiply over components. Isolates use ordinary columns. Right leaves
follow their parent on every side. For the inverse, each leaf
in the larger support must agree with its parent on marking. Once
this is checked it may be removed.
After removing leaves, two nontrivial components can only be two disjoint
pairs of terminals with their respective common neighbours.

On a connected remainder let $a$ be its active terminals, $t$ the set of
projected classes present and $o$ those of odd multiplicity. A set of
classes is encoded by the sum of $2^D$ over its masks $D$. Each cut side
$(x,y)$ selects terminals $x$ and entire classes $y$. The sign $h_T$ is
$(-1)^{|a|+p}$ where $p$ counts even-degree classes in $o$.
The function `choose` in the [verifier](squarefree_four.cpp)
returns either the ordinary column or one proper split. The inverse
multipliers on the chosen side and its complement are $1$ and $h_T$.
Encode terminals by bits 1, 2, 4, 8. Use the same rule on every induced
support. There are no graph-specific exceptions.

For example, on four active terminals let $E$ be the even-degree
classes of positive even size and $P$ the even-degree classes of odd
size. If $E$ is nonempty the usual choice is to separate the first
class of $E$ from the rest. The rule first tries two alternatives.
If $P$ consists of a single pair, try a terminal mask in $E$ meeting
that pair, taking the pair class and the triples meeting the mask
oddly on its side. Accept only a cut with even crossing degrees.
If there are just three classes, two in $P$ and their symmetric
difference in $E$ of size two, use that difference as the terminal
mask and take all right sites. In particular the first alternative
never treats the full neighbourhood as the odd pair.

The verifier checks the character $\xi$ obtained by multiplying each proper
nonempty multiplier by $-h_T$, with $\xi(0)=1$ and $\xi(T)=h_T$.
It checks closure, the character law, zero sum, even crossing degrees and
vanishing of the polar form of $h$ on every pair of sides. Hence $h\xi$
gives valid signed locally commuting columns. Inversion sums the multipliers
times the smaller inverse on sides retaining every mark. Equal projected
neighbourhoods stay together while incident to a retained terminal. Once
isolated their inverse is one. Thus both counts per class really do need
only presence and parity. These same counts suffice to sample by the
[linear scan](squarefree.md). For fewer than four terminals the default
rule respects increasing relabelling, and all nonempty neighbourhoods,
including singletons, are tested together.

## Correcting low coefficients

The recurrence gives more than a finite positivity test. The factor $R$
has zero constant term in the terminal variables. Thus if all proper
terminal projections have nonnegative coefficients, **every coefficient
with any degree above two is already nonnegative**, regardless of what
happens at lower degrees on the full terminal set. Only the low degrees
need repairs. We check all neighbourhoods on up to three terminals by
the original test, then use three corrections on four.

Use the basis $1,y,y^2/2$ for the low degrees. Transforming back to
multiplicity $n$ gives respectively the indicator of zero, the indicator
of positive $n$, and the number of nonempty even subsets of $n$ sites.
In particular a nonnegative integral combination in this basis stays
nonnegative and integral. The three coefficients are integral themselves,
since they are the value at zero, the value at one and the difference
of the values at two and one. The verifier checks the corresponding
divisibility along all axes together.

**Terminal signs.** A column on a terminal set $M$ is
$P_M=\prod_{i\in M}(I+K_i)$. For a deficit $d$ at $M$ use $2d$ copies
at a parent $M\setminus\{i\}$ to make

$$
 d(2P_{M\setminus\{i\}}-P_M)=d(I-K_i)P_{M\setminus\{i\}}.
$$

These are signed locally commuting columns. The verifier does this
separately at each low degree, in decreasing mask order, using a parent
with the largest remaining coefficient. It charges the stars and exchanges below first. This is also why the test only needs control of the low degrees
on the full terminal set.

**Overlapping stars.** Consider the three terminals of a triple class
and a nonempty set $H$ of sites from that class. If the coordinate of
this star has a deficit, use the pair of its two lowest terminal bits.
The verifier checks that the pair class is available. We give the
construction with triple 7 and pair 3. Relabel for the other triples.

Let $A$ be the pair of mask 3. For each $H$ choose every subset $B$
of class 3 with $|B|\equiv |H|\pmod2$. Set $D=\{4\}\cup H$,
$S=A\cup D$, $X=A\cup B$. Use copies of

$$
 R_{H,B}=(I-K_S)(I-(-1)^{|B|}K_X).
$$

The two factors commute locally. On the shared terminals the neighbour
parities agree. At sites of $H$ and $B$ the other generator selects
both neighbours in $A$, and the terminal of bit 4 has no neighbour
in $B$. Write $q$ for the number of copies per choice. It depends
only on the class sizes outside classes 3 and 7. We determine it
from the deficit below.

To verify the cost of subtracting these columns, use
$P_D=I+K_D$, $P_S=I+K_S$ and $P_{D\cup J}=P_DP_J$ for $J\subseteq B$.
For odd $B$ we have $P_X=I+K_X$, and for nonempty even $B$ we have
$P_X=(I-K_A)(I-K_B)$. Thus for odd $B$ the new column equals

$$
 P_X-P_S+I+(I-P_D)K_B.
$$

For even $B$ it equals

$$
 2I-\mathbf1_{B\ne\varnothing}P_X-P_A+P_{\{1\}}+P_{\{2\}}-P_S+(P_D-2I)K_B.
$$

Expand $K_B=\sum_{J\subseteq B}(-1)^{|B|-|J|}P_J$. The constant
terms cancel. Charge all positive terms and retain the credit for
$-P_S$. Dropping other credits only strengthens the test.

In the following table $p_r,e_r$ count odd and even subsets of the
**unmarked** sites of class $r$ at the coordinate in that row. Include
the empty even subset. Write $c_r=1$ for
the constant function of the count and $f_r=e_r-c_r$. In the low
basis these four functions have vectors $p=(0,1,1)$, $e=(1,1,1)$,
$c=(1,1,0)$ and $f=(0,0,1)$. Each charge is multiplied by $q$.

| Coordinate | Charge |
|---|---|
| $P_S$ | $-p_3c_7$ |
| $P_{\{1\}}, P_{\{2\}}$ separately | $e_3 f_7$ |
| $P_X$ for odd $B$ | $c_3p_7$ |
| $P_J$ for odd $J$ in class 3 | $e_3p_7+2p_3 f_7$ |
| $P_{D\cup J}$ for even $J$, including empty | $p_3c_7$ for odd $H$, $e_3c_7$ for even $H$ |

Indeed a fixed $J$ extends to $B$ by an odd or even subset of its
complement. For $P_S$ the credit at even $H$ is actually $e_3 c_7$,
and $e_3-p_3$ has nonnegative coefficients.

**Choosing the multiplicity.** The credit $p_3c_7$ has a one precisely
at degree pairs $(i,j)\in\{1,2\}\times\{0,1\}$. Fix the low degrees
$\alpha$ of every other class. Let $v_{\epsilon,i,j,\alpha}$ be the
original star coordinate in the low basis, with marked parity
$\epsilon$ for $H$. Take

$$
 q_\alpha=\max\left(0,\max_{\epsilon,i,j}(-v_{\epsilon,i,j,\alpha})\right)
$$

over those four degree pairs and both parities. The function $q$ is the
sum of these coefficients times the corresponding low basis products
on the external classes. It is a nonnegative integer at every choice
of multiplicities. This takes the maximum **before** substituting the
class sizes. In particular $q$ remains a fixed sum of products, which
matters for the sampler.

With one site in each of the eleven classes the four triples all
give $q=21$. Triples 7 and 11 both use pair 3, so the test must cover
their combined cost on that pair.

## Exchanging two neighbourhoods

The remaining difficulty comes from sites adjacent to all four terminals.
Keep just a pair of terminals $A$ of mask $a$. A universal site and a
site of class $a$ now look identical. In the ambient graph their
stabilizers differ, but the two common neighbours make the following
exchange possible.

Write $u=15$, and let $c=15-a$ be the complementary pair. Choose

* an odd subset $H$ of the universal class and an odd subset $B$ of class $a$,
* any subset $L$ of sites in the two triple classes meeting $A$ once,
* an even subset $J$ of class $c$, possibly empty.

Put $S=A\cup L\cup H$ and $X=A\cup L\cup B$. Use the signed column

$$
 W_{H,B,L,J}=P_J(I-K_S)(I+K_X).
$$

Here $P_J=\prod_{i\in J}(I+K_i)$. No site of $J$ touches $A$.
The two other generators commute locally. On $A$ their neighbour
parities coincide because both exchanged sets are odd. At sites of $L$
they select the same terminal. At sites of $H$ or $B$ the other
generator selects both neighbours in $A$. Their product is $K_{H\cup B}$.

In either support the two terminals have an odd number of common
neighbours and the sites of $L$ are leaves. The rule uses
$P_S=I+K_S$ and $P_X=I+K_X$. The sites of $J$ are isolated on either
support. Since all right sites alone form an independent set,

$$
 W_{H,B,L,J}=P_{X\cup J}-P_{S\cup J}
  +\sum_{\varnothing\ne T\subseteq H\cup B}(-1)^{|T|+1}P_{T\cup J}.
$$

Indeed $I-K_{H\cup B}$ has zero constant term in the $P$
basis because $|H\cup B|$ is even. The exchange repairs the coordinate
at $S\cup J$ at a cost of one copy at $X\cup J$ and one at each odd
$T$ with $J$ attached. Discard the credits for even $T$.

**Aggregating the exchanges.** Fix the classes $\mathcal L$ represented
in $L$ and the parity of the selected count in each. Fix also whether
$J$ is empty or positive even. Use the same multiplicity per choice for
all selections with these data and the same external counts. External
classes are those outside $\{a,u\}\cup\mathcal L$. In class $c$ count
only the sites outside $J$, which stays marked in every term.

Use the vectors $p,e,c_r,f$ from the star calculation, with $c_r$
denoting the constant one function on axis $r$. Put

$$
 C_L=\prod_{r\in\mathcal L}c_r,\qquad
 D_L=\prod_{r\in\mathcal L}
 \begin{cases}p_r&\text{odd selection},\\f_r&\text{positive even selection} .\end{cases}
$$

Per unit multiplicity the signed charges at a fixed coordinate are

| Coordinate | Charge |
|---|---|
| $P_{S\cup J}$ | $-p_a c_u C_L$ |
| $P_{X\cup J}$ | $p_u c_a C_L$ |
| $P_{T\cup J}$, odd intersection with $H$ and even with $B$ | $e_u p_a D_L$ |
| $P_{T\cup J}$, even intersection with $H$ and odd with $B$ | $p_u e_a D_L$ |

For the first row only $B$ is free, and for the second only $H$ is
free. In the third row the fixed part of $T$ in the universal class
extends to $H$ by an even subset of the unmarked sites. Its part in
class $a$ extends to $B$ by an odd subset. The fourth row reverses
those parities. In both rows $L$ has disappeared, so all its choices
must be counted, giving $D_L$.

For each external low multi-index take the maximum of zero and the
deficit at $P_{S\cup J}$ over all internal degrees. This defines the
multiplicity in the low basis, exactly as for the stars. Any deficit
outside the credit would fail the residual check. There are at most
$6\cdot3^2\cdot2=108$ profiles of this kind. All charges are still
quadratic per class. The verifier sums them with the star charges,
then applies the terminal sign reversals and checks every residual.

## Why the leading sign matters

The lists $3,5,6,7,9,11,l$ for $l=12,15$, with one site per class,
already require leaving a natural cone. For a column $P(W,\chi)$ let $T$ be the union of
all supports in $W$. Even allowing arbitrary nonnegative real weights
and arbitrarily many columns with the same $T$, one cannot expand $Q$
using only columns with $T\in W$ and $\chi(T)=1$.

Here is a dual certificate. Order the four terminals first, then the
seven right sites by increasing mask. Number bits from zero. Write
$p_U$ for the coefficient of $K_U$ in an operator. To
$\sum_U h_U p_U$ add the coefficients on the plus list and subtract
those on the minus list.

| List | Shared indices | Additional for 12 | Additional for 15 |
|---|---|---|---|
| Plus | 135, 255, 663, 671 | 1455 | 1487 |
| Minus | 143, 247, 743, 751 | 1503, 1983 | 1471, 2015 |

The resulting functional has value $-1$ on $Q$. The first sum
vanishes by reciprocal convolution. On every locally commuting
column the first sum is nonnegative, being the all-minus eigenvalue
after colour transposition. For columns with the prescribed leading
sign, local commutation with $K_T$ places $W$ inside the even-cut
space of $T$. Its entire space commutes locally. Average over all
extensions of the character to this space. All extensions retain
the prescribed leading sign. Thus one need only check full spaces
meeting the two lists. The direct checker tests the 29 characters
for each graph by enumerating masks of even weight on $T$. The
functional is nonnegative on all of them.

This separates two certificate classes for fully separable operators.
The new columns $R_{H,B}$ can omit the union from the group when
$B$ is nonempty. A failed search limited to positive leading signs
cannot establish entanglement.

## Sampling

Use the [simplex expansion](squarefree.md) to choose an induced
support $U$ with weight $t_U Z_{G-U}(t)b(U)$. With the four terminal
bits fixed, $Z_{G-U}$ factors over right sites. The partition sum for
$b(U)$ is a fixed sum of products of powers $d^{n_D}$, by taking
the numerator one before extraction. These permit prefix sampling by
a bounded matrix product.

Conditional on $U$ draw a column by its multiplicity divided by $b(U)$.
The original signed coordinates are fixed sums of products of powers
by the three parity sums per class. The extra multiplicities and
terminal sign changes are also finite sums of products of powers.
To subtract the exact expansion of $R_{H,B}$, sum over $H,B,J$
with $J\subseteq B$, using the two displayed identities. For the
exchanges sum over $H,B,L,J$ and $T\subseteq H\cup B$ with the sign
in the exchange identity, including the credits for even $T$. The parity,
emptiness and subset conditions require only finitely many bits.
For a fixed requested coordinate one checks equality to its support
site by site. All these sums therefore admit the same prefix scan,
with the new column choices included separately. Only final prefix
masses need be nonnegative. There are boundedly many choices of
terminal bits. Sampling a product preparation still takes linear
arithmetic time with exact biased coins.

## Carrying repairs to more terminals

The next case raises a difficulty even before the size of the table
becomes an issue. For five terminals the recurrence can refer to
a four-terminal coordinate **before** its repair. That coordinate
can be negative. Here is a way to propagate the repairs that preserves
the quadratic numerator. It works for any number of terminals.

**Lemma.** Use consistent triangular columns on all terminal subsets,
with the count dependence in the reduction above. On a terminal set
$A$ suppose we have a sum of extra locally commuting columns with
nonnegative integer multiplicities for every labelled set of right
sites. For each fixed mark $S$ with $M\subseteq A$, let $D_{A,S}(y)$
be their aggregate charge in the triangular basis, or a coefficientwise
upper bound on it. The series counts unmarked right sites as in $C$.
Suppose it has degree at most two in each variable. These columns can
be extended to all terminal supersets so that subtracting the charges
preserves the quadratic numerator property. Consequently it suffices
to check the low residuals on every terminal set after all extensions.

**Proof.** Write $P_B$ for the denominator restricted to terminal
variables in $B$ in this paragraph. On a larger terminal set choose
any subset of right sites for the original construction on $A$.
Use its stabilizers in the ambient graph. On omitted sites they act
only by $I,Z$, so local commutation persists. Weight each choice by
the coefficient for the remaining terminals and right sites in

$$
 H_B(z,y)=\frac{P_B(z,0)}{P_B(z,y)}
 =\frac{\prod_{i\in B}(1-z_i)}{P_B(z,y)},\qquad B=F\setminus A .
$$

More precisely, take the squarefree monomial of the added terminals
and the exponential coefficient of the omitted right sites after
$y=e^x-1$. The logarithm of $H_B$ keeps exactly the terms of
$-\log P_B$ involving a right variable. Thus $H_B$ is nonnegative
coefficientwise. Its exponential coefficients are integers by the
geometric expansion of the reciprocal and labelled convolution.

Only choices retaining every mark can charge $S$. Consistency of the
basis and labelled convolution therefore give the charge bound
$z_{A\setminus M}D_{A,S}H_B$, or zero when $M\not\subseteq A$.
Multiplying by $P_F$ kills every term of $P_F$ involving a terminal
of $A\setminus M$ by squarefreeness. Hence

$$
 P_F z_{A\setminus M}D_{A,S}H_B
 =z_{A\setminus M}D_{A,S}\prod_{i\in B}(1-z_i).
$$

This is still quadratic in each right variable. Sum over the
original constructions on all $A$. The same recurrence now applies
to the residual lower bound, including all repairs on its proper
projections. This proves the lemma.

For one added terminal $i$ the multiplier simplifies to

$$
 [z_i]H_{\{i\}}=\prod_{D\ni i}(1+y_D)^2-1 .
$$

Thus an omitted nonempty set of $r$ right sites gives $2^r$ copies
if all of them touch $i$, and zero otherwise. Omitting no sites
gives zero. In particular an isolated added terminal costs nothing.

**Application to five terminals.** Start with neighbourhoods of size
at least two. A consistent triangular rule exists. On at most four
active terminals use the verified rule, preserving terminal order.
On a larger connected remainder use an ordinary column if $h_T=-1$.
Otherwise split off any even-degree class of positive even size if
available. Failing that, reduce every class to one or two sites
according to parity. This preserves connectivity and $h_T$. The
[cycle-space argument](squarefree.md) gives a nontrivial even cut.
The only doubled classes have odd degree, so their twins must be on
the same side. Restore the deleted pairs on that side, preserving
even crossing degrees. Fix all choices on the reduced data.

Dropping one terminal can merge classes and create leaves.
Merging uses the substitution above, preserving degree at most two
in each original variable. The four-terminal repairs, including
terminal signs, have quadratic charges. We explain why leaves preserve
that property.

Consider a class of leaves at terminal $i$, with $t=1+y$ for its
unmarked sites. If a leaf is marked and $i$ is not, deletion of $i$
is forced, so three terminals suffice. Otherwise the original
coordinate is the leaf-free coordinate times $t$ if $i$ is marked
and $t^2$ if it is unmarked. Indeed, in the first case no extra
leaf can occur in the inverse. In the second, unmarked leaves can be
stripped. Their three $L_j$ sum to $t^2$ when $i\in U$ and to one
otherwise. Thus $z_i$ becomes $t^2z_i$ in both $N$ and $P$, giving
the asserted factor.

For each correcting column choose every subset $L$ of the leaves
and adjoin $L$ to a stabilizer index just when it contains $i$.
This is linear over the binary field. At $i$ it adds $|L|$ times
the local flip bit to the phase bit, preserving local commutation.
On the leaves there is only one local axis per site. The map sends
each basis column to its prescribed extension since leaves follow
their parent. For a marked parent exactly one choice gives the
prescribed marked leaves. For an unmarked parent all choices give
the same coordinate with no marked leaves. This reproduces the
factors $t,t^2$ and never charges a forced deletion. Repeat for
each leaf class.

Thus the four-terminal construction supplies the required projection
repairs for a five-terminal test. The five-terminal low residuals
are **open**. There are $26$ possible classes of size at least two,
giving $3^{26}$ low degrees even before the marks are chosen.

## Formalization

Written proof and finite integer calculation. No Lean formalization.
Run in this directory with a C++17 compiler, Python 3 and NumPy.

```sh
g++ -std=c++17 -O3 -Wall -Wextra squarefree_four.cpp -o /tmp/squarefree_four
/tmp/squarefree_four
/tmp/squarefree_four --audit | python3 -B squarefree_four_check.py
```

The four-terminal run checks 1,296,651,593 scaled coefficients and
makes 131,584 terminal sign reversals. The three projection runs
check another 5,199,453 coefficients without corrections.

The full calculation uses one ordinary column or one split on each
connected support. At most one proper side retains a nonempty mark,
so $|g|\le1$. For a class $D$ meeting the active terminals,
$d\le 2|D|-1$ in the transform. For a class missing them, the
adjusted $d$ is at most $2|D|$ and only the first column contributes.
Thus all absolute row sums are at most $\max(4,2|D|(2|D|-1))$,
where the linear row can reach four for a singleton. Absolute
partition weights sum to at most 150 over all $U,\pi$. The verifier
checks their product bound before using signed 64-bit arrays. It
reserves a factor $3^5$ for the direct audit or doubling in a sign
reversal. Each of the four stars and 108 exchange profiles charges
a fixed coordinate by at most $3\cdot256\cdot2048$ in absolute value
after scaling. The bound $q_\alpha\le256$ is checked directly.

The [cross-check](squarefree_four_check.py) expands the actual signed
groups and checks reciprocal convolution on eight graphs. It compares
102,400 coordinates of the uncorrected table with direct elimination
on seven of them. The eighth graph has a class of size three, allowing
a marked even subset and an extra site in that class. It checks
the resulting 8,192 coordinates directly, including exchanges with
marked isolates. A separate test attaches two leaves to the eleven-site example
containing class 15. It checks the predicted factors on all 8,192
additional coordinates and verifies the resulting signed groups.
The checker also verifies both separating functionals and recounts
the low coefficients using binary row spans. A terminal is forced
out exactly when its coordinate vector belongs to the span of the
marked neighbourhoods restricted to the free terminals.
