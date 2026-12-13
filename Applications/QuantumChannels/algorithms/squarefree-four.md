# Four terminals and a finite test for repeated neighbourhoods

Take four vertices as one colour of a bipartite block. Record the **distinct**
neighbourhoods in the other colour. Each is a subset of the four terminals of
size at least two. Its multiplicity is arbitrary and the sites sharing a
neighbourhood can have different noise levels.

**Theorem.** The [squarefree operator](squarefree.md) has a nonnegative integer
expansion in locally commuting Pauli columns whenever these neighbourhoods
fit in a row of the [certificate](squarefree_four.txt) after relabelling the
terminals. Each line beginning with `T` gives a row. The numbers are subset
masks on terminal bits 1, 2, 4, 8. Subsets of rows are allowed. One basis
works on every induced support. Consequently the colour partial transpose
decides full separability and the linear arithmetic sampler applies.

This covers every choice of at most **five** distinct neighbourhoods.
There are also large families with more. All six pairs can occur together.
All four triples can coexist with the four pairs of a cycle or the three
pairs of a star. All triples and the full set can coexist with any one pair.
Here is the complete count for nonempty sets of labelled neighbourhoods.

| Number of types | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Covered by these rows | 11 | 55 | 165 | 330 | 462 | 324 | 28 | 3 | 0 | 0 | 0 |
| Possible | 11 | 55 | 165 | 330 | 462 | 462 | 330 | 165 | 55 | 11 | 1 |

This is a sufficient test. For example the six masks 3, 5, 7, 9, 10, 12
remain outside the table. Other parts of [Result 49](../../../RESULTS.md#result-49)
can still apply to particular multiplicities.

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

## Formalization

Written proof and finite integer calculation. No Lean formalization.
Run in this directory with a C++17 compiler, Python 3 and NumPy.

```sh
g++ -std=c++17 -O3 -Wall -Wextra squarefree_four.cpp -o /tmp/squarefree_four
/tmp/squarefree_four
/tmp/squarefree_four --audit | python3 -B squarefree_four_check.py
```

The test checks 84,264,120 scaled coefficients. Each matrix row has
absolute sum at most 90. Absolute partition weights sum to at most 150
over all $U,\pi$. A split keeps at most one side for a nonempty mark and
an eight-side space at most three proper sides. The latter occurs only
with four active terminals on templates of size at most six. Retaining
all four removes at least one class. Thus $|g|\le3^6$ on these templates
and $|g|\le1$ on larger ones. Both $150\cdot90^8$ and
$3\cdot150\cdot90^6\cdot3^6$ fit in signed 64 bits. The extra factor
three covers evaluating an example with one doubled class.

The [cross-check](squarefree_four_check.py) expands one graph per template,
doubling the first class on templates of size at most six. It compares
44,032 coordinates with direct elimination, checks the signed stabilizer
groups and reciprocal convolution and enumerates coverage under all
terminal permutations. The search for the cuts used trial choices and
backtracking. Only the final cuts enter the proof.
