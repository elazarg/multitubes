# Four terminals and a finite test for repeated neighbourhoods

Take four vertices as one colour of a bipartite block. Record the **distinct**
neighbourhoods in the other colour. Each is a subset of the four terminals of
size at least two. Its multiplicity is arbitrary and the sites sharing a
neighbourhood can have different noise levels.

**Theorem.** The [squarefree operator](squarefree.md) has a nonnegative integer
expansion in locally commuting Pauli columns whenever these neighbourhoods
fit in a row of the [certificate](squarefree_four.txt) after relabelling the
terminals. Each line beginning with `T` gives a row. The numbers are subset
masks on terminal bits 1, 2, 4, 8. Subsets of rows are allowed. Each induced
support has a certificate. Consequently the colour partial transpose
decides full separability and the linear arithmetic sampler applies.

This covers **any eight** distinct neighbourhoods. It also covers
**all six pairs and all four triples together**. Thus a block with four
vertices on one side and maximum degree three on the other always passes
this structural test. A block outside these rows must have at least
thirteen sites and a site adjacent to all four terminals.

Two eleven-site examples [require more than columns with a positive
leading sign](#why-the-leading-sign-matters). The construction for
those examples works with arbitrary repetitions.

| Number of types | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Covered by these rows | 11 | 55 | 165 | 330 | 462 | 462 | 330 | 165 | 10 | 1 | 0 |
| Possible | 11 | 55 | 165 | 330 | 462 | 462 | 330 | 165 | 55 | 11 | 1 |

The table gives a sufficient test for [Result 49](../../../RESULTS.md#result-49).
The ten-class row covers all lists omitting mask 15. Eleven more rows,
up to relabelling, cover all eight-element lists containing 15.
Two redundant seven-class rows allow direct testing of the obstructions
below. At size nine there are five remaining cases up to relabelling.
Describe the two missing neighbourhoods. Two missing pairs can intersect
or be disjoint. A missing pair can be contained in a missing triple or
meet it once. Two missing triples give the last case.

The
[earlier five-neighbourhood calculation](https://github.com/elazarg/multitubes/blob/104567952bd67633347ce93a77b3eb5445bd67ed/Applications/QuantumChannels/algorithms/squarefree-four.md)
gives the stronger single-basis property on its templates.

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
follow their parent on every side. An inverse entry is zero if they
disagree with their parent on marking, and otherwise they may be removed.
After removing leaves, two nontrivial components can only be two disjoint
pairs of terminals with their respective common neighbours.

On a connected remainder let $a$ be its active terminals, $t$ the set of
projected classes present and $o$ those of odd multiplicity. A set of
classes is encoded by the sum of $2^D$ over its masks $D$. Each cut side
$(x,y)$ selects terminals $x$ and entire classes $y$. The sign $h_T$ is
$(-1)^{|a|+p}$ where $p$ counts even-degree classes in $o$.
The [verifier](squarefree_four.cpp) function `choose` gives a default
ordinary column or a split. It favours separating a whole even-degree
class of even multiplicity. The certificate replaces this choice for
specified four-terminal supports in its current row.

The template with all six pairs and all four triples needs **no listed
exceptions**. There is one useful detail in its split rule. Suppose
the even-degree classes present are exactly two disjoint pairs, one
with odd multiplicity, the other with positive even multiplicity.
Separate the entire even-multiplicity class from the rest. Its members
have two crossing edges each, and each terminal has an even number of
crossing edges. This works in the presence of any of the four triple
classes. The same rule is used throughout this template, including on
induced supports.

* A line `t o x y` specifies a split with inverse multiplier one on
  the indicated side and $h_T$ on its complement. Two zeros for the
  side specify an ordinary column.
* A line `t o x y c u v f` gives two generators besides the full support,
  with inverse multipliers $c,f$. Their sum has multiplier $-h_Tcf$.
  Complementing multiplies each by $h_T$.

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
the original test, then use the following two corrections on four.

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
with the largest remaining coefficient. It charges the next construction
first. This is also why the test only needs control of the low degrees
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

Compute every triple's correction from the original coordinates and
add their charges before testing the residual. For example, with one
site in each of the ten pair and triple classes the four triples all
give $q=13$. The triples 7 and 11 both use pair 3, so the test must
cover their combined cost on that pair. The verifier checks every
residual, including degrees outside the credit and every shared row.
Every charge involves all four terminals in the ambient graph. On a
proper terminal projection use the original unmodified columns. The high coefficients stay
unchanged because these charges are quadratic per class.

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
with $J\subseteq B$, using the two displayed identities. The parity,
emptiness and subset conditions require only finitely many bits.
For a fixed requested coordinate one checks equality to its support
site by site. All these sums therefore admit the same prefix scan,
with the new column choices included separately. Only final prefix
masses need be nonnegative. There are boundedly many choices of
terminal bits. Sampling a product preparation still takes linear
arithmetic time with exact biased coins.

## Formalization

Written proof and finite integer calculation. No Lean formalization.
Run in this directory with a C++17 compiler, Python 3 and NumPy.

```sh
g++ -std=c++17 -O3 -Wall -Wextra squarefree_four.cpp -o /tmp/squarefree_four
/tmp/squarefree_four
/tmp/squarefree_four --audit | python3 -B squarefree_four_check.py
```

The test checks 424,494,343 scaled coefficients with 57,618 terminal
sign reversals. Absolute partition weights sum to at most 150 over
all $U,\pi$. A split keeps at most one proper side for a nonempty
mark and an eight-side space at most three. The latter occurs only
with all four terminals. Retaining all four removes at least one class.
Thus $|g|\le3^s$ for $s$ classes, or one if only splits and ordinary
columns occur. At the transform input the verifier checks the sharper
bound 32 for up to eight axes and one for more. It bounds the absolute
row sum for class $D$ by $(2|D|+1)(2|D|+2)$ and checks the product
bound before using signed 64-bit arrays. It reserves a factor of three
for evaluation or sign reversal. At most four triples charge a single
coordinate, each by at most $3\cdot256\cdot1024$ after scaling, since
the verifier checks $q_\alpha\le256$. It leaves room to double the
combined charge as well.

The [cross-check](squarefree_four_check.py) expands one graph per template,
compares 65,536 coordinates with direct elimination and checks both dual
certificates. It also verifies 16,384 coordinates on two graphs doubling
both classes 3 and 7. It checks the actual signed groups and reciprocal
convolution and enumerates coverage under all terminal permutations.
Only the final cuts enter the proof. Finding them used a constraint
solver guided by negative coefficients.
