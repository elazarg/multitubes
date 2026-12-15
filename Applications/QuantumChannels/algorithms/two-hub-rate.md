# The exact growth rate with two shared vertices

The [chain argument](chain-limit.md) leaves an asymptotic question.
Could a transverse price grow exponentially on a graph built from
many small pieces? With two shared vertices the answer for any
given piece reduces to two ordinary linear programs on that piece.
The test is exact even if the shared vertices have opposite colours.

Let $G$ be bipartite and let $f,g$ be the shared vertices, with
$f$ marked. They may be adjacent. Call the components $B_i$ of
$G-\{f,g\}$ branches and assume there is at least one.
Each must meet both neighbourhoods. We assume that on each
$B_i+g$, with its given edges, all induced squarefree operators
have Pauli preparations. No preparation on a graph containing
$f$ is assumed.

## Two local prices

On a single branch $B$ write $A,D$ for the neighbours of $f,g$
respectively. Use $F=F_B$ and write $s=R_D$. For every subset
$J$ of the colour opposite $f$ set
$$
 X_J=R_J R_{A+J},\qquad M_J=\tau_J[z_B]X_J sF .
$$
Here $+$ denotes symmetric difference. Use the
[transverse linear program](transverse-price.md) on the branch
with one new mark. In both programs the allowances are $M_J$.
The two choices of the mark's neighbours and required flip
coefficients are
$$
\begin{array}{c|cc}
 \text{price}&\text{neighbours}&\text{flip vector}\\ \hline
 \alpha&A&[z_B]sF\\
 \beta&A+D&[z_B]F .
\end{array}
$$
A flip vector lists coefficients in the stabilizers on $B$,
using the same labels for the stabilizers selecting the new mark.
In the second row the auxiliary graph need not be bipartite.
The Pauli columns and their characters are defined exactly as
before. Only the background $B$ needs a two-colouring.

**Theorem.** Put $P=\max\{\prod_i\alpha_i,\prod_i\beta_i\}$.
For any one designated branch there is a finite constant $C$
depending only on that branch with
$$
                    P/4\le p(G,f)\le C P .
$$
In particular for $k$ identical branches,
$$
           \lim_{k\to\infty}p(G_k,f)^{1/k}=\max\{\alpha,\beta\}.
$$
The price stays bounded if both local programs pass at factor
one. Otherwise it grows exponentially.

The numbers are finite. The coefficient $[z_B]X_Js$ is positive
since $X_J\ge R_A$ and $B$ is connected. Thus $M_J$ contains
a positive multiple of identity with a Pauli remainder by
induced certification. Identity is interior in these coordinates,
since $I\pm K_t$ have Pauli preparations for every nonempty $t$.
Either sign of each individual flip can also be supplied with
identity cost by using one stabilizer. Moreover $\alpha\ge1$ by the colour
evaluation at $J=\varnothing$, now with the same factor $s$
in the required flip and the available diagonal.

## What a computational word leaves

For this calculation allow $B$ to be the disjoint union of the
branches and use the same symbols for unions of masks. Put
$H=G-f$ and $N=N_G(f)$. Give $g$ variable $u$ and let $U$
be its stabilizer on $H$. Use a hat for the dressing by $Z_g$.
The relevant quotient is
$$
             F_H=(1+u(s+U))\widehat F .
$$
Thus the flip at $f$ splits into two vectors according as $g$
is unselected or selected. They are exactly the products of
the first and second rows of the table.

Write $T$ for an allowed mask on $H$, $J=T-g$, and $e,e'$
for the signs at $g$ in $T,N+T$, respectively, with membership
giving minus. Write $X=X_J$. By deletion,
$$
 R_T^H R_{N+T}^H=X+u\Delta,\qquad
 \Delta=X\big(2s-e s(-_Jz)-e's(-_{A+J}z)\big).
$$
Both $X,\Delta$ are nonnegative. The allowance at $g=0$ is
$\tau_J[z_B](Xs+\Delta)F$. For $T=J$ it is at most $4M_J$
in the Pauli order. Indeed $e=1$, $X s(-_Jz)=R_{A+J}R_{J+D}$
is nonnegative, and $X s(-_{A+J}z)\le Xs$.

Take a feasible preparation on the full graph. Fix $g=0$ to
obtain the first local problem on the union. Alternatively
identify the computational bits of $f,g$ by the map taking
$|00\rangle,|11\rangle$ to $|0\rangle,|1\rangle$ and killing
the other words. This gives the second problem. The edge $fg$,
if present, leaves a local $Z$ sign which we undo. The two
controls of any common contact cancel. Both maps preserve Pauli
products up to scale, and use exactly the same zero-bit diagonal.
Twirl and discard any unused terms. The paired columns factor
over disjoint branches, and both the targets and the allowances
are products. The primal and dual tensor arguments for the block
rule therefore give the two products of prices exactly. They
require no colour assumption on the auxiliary mark. This proves
the lower bound.

## A uniform amount of diagonal

There is a $\delta>0$ depending only on one designated branch
such that the allowance on $H$ dominates
$$
       \delta\sum_{l=0}^1 |l\rangle\langle l|_g
                       \otimes \tau_D^l M_J
$$
in the Pauli order, for every mask simultaneously.

First, the part from $X(s+U)\widehat F$ before the sign shift
is in the cone. This follows from certification of $H$ and its
induced graphs by joining at $g$. On the rest we only need the
scalar $\Delta$. On each monomial supplied by $s$, the multiplier
in parentheses is $2-e\sigma_J-e'\sigma_{A+J}$ with the two
monomial signs $\sigma$. Fix the selections in $s$ outside the
designated branch. These change $e,e'$ to two effective signs.
It suffices on that one branch to have a positive full scalar
coefficient of $\Delta$ for all four sign choices.

For effective signs $(+,+)$, retain a monomial of $s$ odd on
$A$. The multiplier is then two. Choose a shortest path between
$A$ and $D$, allowing a single vertex in their intersection.
Absorb into the path every remaining component missing both sets.
This connected set meets each mask exactly once, so it contributes
to $\log s$. In each remaining component partition into connected
sets rooted at its sites of $A\cup D$, one root per set. Assign
roots in $A$ to $R_A$ and the others to $s$. To ensure odd parity
on $A$ it is important that all further roots in $A$ go to $R_A$.
The logarithm is strictly positive on the required connected
sets and $X\ge R_A$. For any other pair of effective signs take
the constant in $s$ and the full coefficient of $X$.

Consequently each of these four operators on the designated
branch contains a positive multiple of identity with Pauli
remainder. Each dominates $\delta M_J$ for a common $\delta>0$
by finiteness of the masks and interiority of identity. For the
other branches all fixed scalar selections multiply induced
Pauli preparations. Summing the comparisons over these selections
and conditioning on the bit at $g$ proves the claim.

## Lifting the two local solutions

Use product solutions on the union. For the first row put $g$
on its two computational words with the corresponding sign
changes. At word $l$ this costs at most
$(\prod_i\alpha_i)\tau_D^l M_J$.

For the second row take a paired column $(a,b)$ at the mark
with contacts $A+D$. Split the flip coset by the parity of
intersection with $D$. Each nonempty half is a coset of the
diagonal subgroup restricted to even intersection with $D$.
Its diagonal is $(a+\tau_D a)/2$. Use this group on the original
graph with both $f,g$ selected in the flip coset and neither
in the diagonal group. Local commutation on $B$ is unchanged.
On the two shared sites the flip axes are fixed, since both
parities on $A,D$ are fixed. All diagonal labels meet both
sets evenly. The character restricts under this identification,
so these are Pauli columns with exactly the required flip signs.
Together they cost at most $a+\tau_D a$ on either word at $g$.

The second solution's total diagonal is invariant under
$\tau_{A+D}$. Its $\tau_D$ shift is therefore its $\tau_A$
shift, paid at the same price since $\tau_A M_{J+A}=M_J$.
The two rows together cost at most $3P$ times the computational
sum above without $\delta$. Taking $C=3/\delta$ proves the theorem.

For an explicit choice, write $\Delta_J^{++}$ for the scalar
on the designated branch with both effective signs positive.
It has the smallest full coefficient since $X s(-_Jz)$ and
$X s(-_{A+J}z)$ are sign-ratio products. One may take
$$
 C=3\max_J\frac{\lVert M_J\rVert_1}{[z_B]\Delta_J^{++}},
$$
where the norm sums absolute stabilizer coefficients. Indeed
$\lVert M_J\rVert_1 I-M_J$ is a positive sum of single-string
columns $I\pm K_t$.

## The unrestricted test with just one extra path

It suffices for the unrestricted transverse conjecture to prove
$\alpha\le1$ in the following special case. Start with a connected
background $H$ and a mark $f$ with neighbours $A$, such that
$H+f$ is two-connected and all induced graphs of $H$ have Pauli
preparations. Choose any one vertex $j$ of $H$ of the colour of
$f$. Append a path of $2m$ edges from $j$ to $g$, forming a
branch $B$ from $H$ and the $2m-1$ internal vertices. The last
internal vertex is the sole member of $D$. It suffices that the
test pass for arbitrarily large $m$ at one such $j$ per graph.

Indeed, if any price exceeded one, a smallest failure would be
of the indicated form by the block rule. Use the
[chain contraction](chain-limit.md) with singleton cells on
the path at $j$. The graph $B+g$ has the required certificates
by gluing edges to $H$. In the first local program the common multiplier
$s$ on the flip and allowances gives exactly the far-end ratio.
Restrict to masks on $H$ and contract. The resulting targets are
those of the original price, both multiplied before extraction by
$$
             Z_H(z_j\leftarrow(1-1/m)z_j)/Z_H(z).
$$
This tends to one. Feasibility at factor one is closed since
it is membership in a finitely generated cone. This contradicts
the failure. Conversely universal factor one gives the first
local program simply by multiplying the original coefficientwise
bounds on $B+f$ by $s$.

Thus in the exponential alternative we may also demand just two
shared vertices, of the same colour, with the second attached
to each copy by a path at a single site. The resulting graph
is two-connected for at least two copies. The path attachments
introduce vertices of degree two and leave $g$ as a cut vertex
after deleting $f$. The three-vertex alternative avoids both
features.

For two shared vertices of the same colour, a branch with
outerplanar $B$ always passes both tests. The [outerplanar
theorem](outerplanar.md) applies to either auxiliary mark.
Multiply the first set of bounds by $s$. In the second use
$R_J R_{A+D+J}\le X_Js$. If the merged mark is isolated, the
same bound follows by sign comparison. Hence even arbitrarily
large such branches have bounded price when repeated.

## Bounded pieces

**Corollary.** For arbitrary mixtures of branches of order at
most six, $p(G,f)\le267/2$, regardless of the number of branches
and the colours of the two shared sites.

Indeed $B+g$ has order at most seven. The factor-one certificates
through seven vertices and the block rule handle $B+g$, and
likewise $B+f$ for the first program after multiplication by $s$.
For shared sites of the same colour the merged mark is bipartite
and the preceding comparison applies as well. For opposite colours
we check the second program directly on all 767 branch types,
including all masks $J$. The merged contact set can now meet
both colours. In particular, invariance under its sign shift
does not justify omitting the mask $A+J$ when $J$ was checked.

For completeness enumerate the two ordered colour sizes summing
to at most six. On each side take at least one vertex, except
for the singleton branch. Enumerate sorted columns of the binary
adjacency matrix, keeping connected graphs and minimizing the
sorted columns under row permutations. Choose nonempty $A,D$
on the prescribed sides and minimize the ordered pair under
the remaining colour-preserving automorphisms. This gives 1,147
same-colour and 767 opposite-colour types. The optional edge
between the two shared vertices has no effect on the programs.
On each type the explicit constant above is at most $267/2$,
checked by integer arithmetic. This bound still allows a price
above one on a particular graph.

For opposite-colour endpoints a [separate test](edge-replacement.md)
certifies the squarefree operator itself for any number of
branches through six vertices. It also lets a single such
branch be removed in the presence of an arbitrary remainder.

The [same-colour replacement rule](same-colour.md)
allows any bipartite piece of order at most eight in place
of a two-edge path with an internal site of degree two.

## Formalization

Written proof without Lean formalization. With SciPy installed run
`python3 -B transverse_price_check.py` and
`python3 -B two_hub_rate_check.py` with assertions enabled.
The [branch checker](two_hub_rate_check.py) uses the same rational
reconstruction as the [transverse checker](transverse_price_check.py).
It checks 4,752,248 stabilizer coefficients by direct division,
including both possible edge choices for opposite colours.
It also checks 13,389 column restrictions and lifts through four
branch vertices, as well as both linear programs in that range.
The counts by order are

| Order | Same colour | Opposite colours |
| ---: | ---: | ---: |
| 1 | 1 | 0 |
| 2 | 1 | 1 |
| 3 | 6 | 4 |
| 4 | 28 | 19 |
| 5 | 155 | 104 |
| 6 | 956 | 639 |
