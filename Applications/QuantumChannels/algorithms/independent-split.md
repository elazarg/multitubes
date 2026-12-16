# Removing one degree-two site at a physical threshold

Suppose a qubit $v$ has just two neighbours $a,b$. They have
the same colour, so joining them by an edge would leave the
bipartite setting. Instead we will sometimes replace them by
a single qubit. The price of separating it again is a comparison
between two states on the remaining sites.

**Theorem.** In a smallest failure of the colour test for full
separability under independent noise, no degree-two site $v$
can have neighbours satisfying
$$
                 N(a)\subseteq N(b),\qquad \deg a\le6 .
$$
If $N(a)=N(b)$ there is no degree bound.
The same holds for a smallest failure of the
[joint global and local assertion](nested-thresholds.md).
In either statement one can replace the degree bound by requiring
that after discarding at most two contacts of $a$, each
component of $G-\{v,a,b\}$ contains at most three remaining
contacts of $a$.

For example, start with any subgraph of $K_{5,n}$. Among the
$n$ sites choose disjoint pairs with nested neighbourhoods.
Give each pair any number of new private common neighbours.
The global and local conclusions hold for this
graph and all its induced subgraphs. Both colour classes can grow
and the new degree-two sites need not be adjacent to one another.

A [coefficient averaging argument](physical-transfer.md) handles
some incomparable neighbourhoods and permits different choices
on different components.

With fixed background coherences and a sufficiently coherent
degree-two site, a [free logical diagonal](strong-neighbour.md)
allows arbitrary contact sets under separate one-end interior tests.

## Paying for a change of signs

On a strictly passing background $B$ with positive coherences
write $V=\prod_{i\in B}(I+t_i K_i^B)$ and $Z=Z_B(t)$.
Let $Z(A)$ reverse signs on $A$ and $\tau_A$ conjugate by the
product of Pauli $Z$ matrices there. Suppose the independent
global implication holds on every induced subgraph of $B$.
For an independent set $A$ put $r=Z(A)/Z$.

**Lemma.** If $|A|\le3$, then
$$
                       r V-\tau_A V
       \quad\text{is fully separable}.                         \tag{1}
$$
The multiplier is best possible by the all-minus expectation.
The same result holds with the size bound imposed per component.

**Proof.** Work on one component and assume $A$ nonempty. Increase all coherences
on $A$ by a common factor $l>1$ to the first zero, which exists
by the singleton tests. For $S\subseteq A$ call the resulting
table with the sites of $A-S$ set to zero $V_S$, and write
$Z_S$ for its all-minus evaluation. Every
$V_S-(Z_S/Z_\varnothing)V_\varnothing$ is separable. Indeed
at a strict pass interpolate in one positive coherence in $S$
between zero and its first threshold, keeping the background
fixed. The subtracted term vanishes at threshold. Induct on
the number of active contacts, starting with the zero difference.

Interpolate at the original and the reversed settings from
this same box. Since (1) has zero evaluation, the result is
$$
 r V-\tau_A V=\sum_{\varnothing\ne S\subseteq A}
 \frac{r(l-1)^{m-|S|}-(-1)^{|S|}(l+1)^{m-|S|}}{l^m}
      \left(V_S-\frac{Z_S}{Z_\varnothing} V_\varnothing\right),
      \qquad m=|A| .                                           \tag{2}
$$
The empty-set weight need not be positive. Its difference is zero.
Only $m=3$, $|S|=2$ needs a comparison, namely
$r\ge(l+1)/(l-1)$.

Write the normalized signed sum at scale $u$ as
$1-uL+u^2 M-u^3 C$, with positive coefficients $L,M,C$
from singles, pairs and the triple respectively.
We have $lC\le M$. Indeed the coefficient of each selection
is its coherence product times the sign ratio on $B-A$
for the symmetric difference of its neighbourhoods. The
[logarithm](signed-log.md) bounds the triple ratio by a pair
ratio times the remaining single ratio. The single coefficient
times $l$ is at most one by deletion. Now
$$
 l(L+C)-(1+M)=(l^2-1)(M-lC)\ge0
$$
by the threshold equation. This gives the required comparison
since $r=(1+M+L+C)/(1+M-L-C)$. Across components the ratios
multiply and the difference telescopes into separable terms.
$\square$

## Paying less than twice as much for one more contact

For arbitrary $A$, including sets with internal edges, call
$h$ sufficient if $hV-\tau_A V$ is fully separable.
Erase one contact $i$ and put $C=A-\{i\}$,
$u=Z_{B-i}/Z$, $r_0=Z_{B-i}(C)/Z_{B-i}$.
Let $V_0$ erase $i$ and $V_*$ raise it to its threshold.
With $q=1-1/u$ the deletion formula gives
$$
 hV-\tau_A V
  = (1-q) h V_0-(1+q)\tau_C V_0
      +q(hV_*+\tau_C V_*).
$$
The last term uses only separable states, because reversing
$i$ changes the sign of the extrapolation coefficient.
Thus if $h_0$ suffices after erasure, $(2u-1)h_0$ suffices
before it. Moreover
$$
 r=u r_0+t_i Z_{B-i}(C\triangle N_B(i))/Z\ge u r_0.
$$

Two consequences will be useful. First, $r^2$ always suffices,
by induction from the empty mask using $2u-1\le u^2$.
Second, if after erasing at most two contacts (1) applies
to the rest, then
$$
                      \frac{4r^2}{r+1}\quad\text{suffices}.
$$
Indeed each erasure inflates the multiplier relative to
the sign ratio by at most $2-1/u$. For the first use
$2u-1=Z(\{i\})/Z\le r$ by sign monotonicity, so
$2-1/u\le 2r/(r+1)$. For the second use two.

One may also partition $A$ into groups of at most
three and use the product of their individual ratios on $B$.
Indeed if $hV-\tau_E V$ and $kV-\tau_F V$ are separable,
so is $hkV-\tau_{E\triangle F} V$, by scaling the first by $k$
and conjugating the second by $\tau_E$.
Alternatively if all induced squarefree operators of $B$ are
separable, (1) holds at any size. In the
[simplex expansion](squarefree.md) the coefficient of the
operator on $S$ in the difference is
$$
 t_S\big(r Z_{B-S}-(-1)^{|S\cap A|}Z_{B-S}(A-S)\big)\ge0 .
$$
Deletion decreases the sign ratio by the nonnegative logarithm.

## The test at one threshold

Let $G$ be two-connected with $v,a,b$ as above and set
$$
 B=G-\{v,a,b\},\qquad A=N_B(a),\quad D=N_B(b),\quad
 \Delta=A\triangle D .
$$
Assume the global implication on all induced subgraphs of
$H=G-v$ and on $J$ obtained from $B$ by adding one qubit $f$
with contacts $\Delta$, including its induced subgraphs.
For the local conclusion assume the joint assertion on the
connected induced subgraphs in these hypotheses.

At a positive singular pass use the strict background $B$ and set
$$
 r=Z(A)/Z,\quad s=Z(D)/Z,\quad c=Z(\Delta)/Z,\quad
 x=rt_a,\quad y=st_b,\quad z=ct_a t_b,\quad p=t_v .
$$
**Threshold test.** Full separability follows if, for either
$E=A$ or $E=D$,
$$
             hV-\tau_E V\text{ is fully separable},
             \qquad h=1+1/z .                                 \tag{3}
$$
For the local conclusion it suffices to have the comparison
at any strictly smaller multiplier.

To see the theorem, if $A\subseteq D$ then $c\le s$ by sign
monotonicity. Write $\kappa=c/(rs)$, so $z=\kappa xy$
and $\kappa\le1/r$. Strict deletion gives $x,y<1$ and
$x+y<1+z$. Thus $2\sqrt{z/\kappa}<1+z$ and $z<1$, giving
$$
 h>\frac{2(1+\sqrt{1-\kappa})}{\kappa}
    \ge 2r(1+\sqrt{1-1/r})\ge\frac{4r^2}{r+1}.
$$
For the last inequality use $\sqrt{1-1/r}\ge(r-1)/(r+1)$.
If $A=D$, then $c=1$, $s=r$ and $h>r^2$ regardless of size.
Both smaller graphs qualify by minimality. Zero coherences reduce by conditioning, and a strict
pass follows by dephasing from threshold. A smallest failure
is two-connected by [joining](local-separability.md#joining-at-one-site).
For the example, induct on order using the [five-terminal
theorem](squarefree-flow.md) as base. In a two-connected graph
with an added site, use its pair. Its other private common
neighbours are isolated in $B$, leaving at most five original
contacts to consider. In $J$ one deletes $v,a$ and removes the
shared contacts from $b$. Other pairs are untouched. Both smaller
graphs and their induced subgraphs
therefore stay in the construction, with incomplete pairs
giving at most pendant edges or isolates.

## Constructing the state

Put $P=K_v$, $U=K_a/r$, $W=K_b/s$, $T=K_a K_b/c$.
Suppress the common factor $V$ dressed by the generators of
$G$ on $B$. The desired table and its threshold equation are
$$
 (1+pP)(1+xU+yW+zT),\qquad
             1-x-y+z=p(1+x+y+z).
$$
Here $z=\kappa xy$, $0<\kappa=c/(rs)<1$. Indeed every component
of $B$ meets both contact sets by two-connectivity. A shortest
path between them, possibly one vertex, contributes strictly
to $-\log\kappa$ by the signed logarithm.

Choose $F>(1+p)x$, $L>(1+p)y$ on the curve
$1-F-L+\kappa FL=0$ in the open unit square.
The lower bounds are below one by deleting either endpoint.
At the two lower bounds the polynomial equals
$p+(3p+p^2)z>0$, so we may increase both to the first zero.
This gives a passing threshold on $H$ with endpoint coherences
$F/r,L/s$ by the [two-end calculation](independent-paths.md).
Take the following positive combination,
$$
 \begin{aligned}
 &q(1+FU)(1+LW)+(x-qF)(1+U)+(y-qL)(1+W)\\
 &\hspace{20mm}+px(1+PU)+py(1+PW),\qquad q=(1+p)xy/(FL).
 \end{aligned}                                                 \tag{4}
$$
The first three tables condition on the bit of $v$ and use
the two-end or one-end thresholds on $H$. The last two rotate
the single-end preparations as in the [path proof](path-reduction.md).
For instance $K_v K_a=Y_v Y_a Z_b Z_A$ in Pauli notation.
Rotate $Z_v$ and $X_a$ to $Y_v$ and $Y_a$, adjusting the sign
on the computational bit of $b$.

The remainder is exactly
$$
                    p(1+2z+P+z(P-1)T).                        \tag{5}
$$
Indeed (4) uses $(1+p)zT$ and matches all four single-end
selections. The constant follows from zero evaluation.

Fix the $X_v$ eigenvalue $\xi$ and divide (5) by $2p$.
In the $P=-1$ sector the table is $z(1-T)$ and in the
$P=1$ sector it is $1+z$. In computational words $i,j$ of
$a,b$ the background block is $V_{ij}=\tau_A^i\tau_D^j V$.
In the negative sector write $i=j\oplus e$, where
$\xi(-1)^e=-1$. The negative block is precisely $z$ times
the threshold on $J$ with coherence $1/c$ at $f$, using $j$
as its bit. Conjugate the background by $\tau_A^e$ and
reverse the generator sign at $f$. Indeed the flip on the
background is the Pauli string $Z_\Delta$, and the two
diagonals differ by $\tau_\Delta$.

Use the [two-site lift](mark-choice.md#induction-with-arbitrary-axes).
Insert the logical matrix on the negative sector and copy its
diagonal to the positive sector at the same $j$. This preserves
separability. For the all-ones matrix the output is
$I+X_a X_b(I+(-1)^e Z_a Z_b)/2$, an average of two separable
Pauli tables. Filter the second site diagonally for any rank-one
input. The cost on a positive word is now $z V_{i\oplus1,j}$.
Condition (3) with $E=A$ covers this from $(1+z)V_{ij}$,
leaving a separable difference on each word. Copy at fixed $i$
for $E=D$. This proves the test.

## The full span

For a strict saving in (3), the positive-sector remainder
contains a positive multiple of the strict background. This is
interior in the separable diagonal cone by slightly increasing
the coherences and dephasing back. We verify the diagonal span
in the zero hyperplane, which gives the [local conclusion](local-separability.md).

The first term of (4) supplies the zero hyperplane on all
selections omitting $v$, by the joint assertion on the connected
$H$. The last two supply the selections $va,vb$ with arbitrary
background selections, modulo the preceding space. Indeed
$B+a,B+b$ are connected, and the rotations replace the single
endpoint by the pair with $v$ without changing the partition
sign. The positive-sector excess supplies the selections $v$
alone over every background selection by varying the table
multiplying $1+P$.

Finally vary the logical threshold on $J$. Its component at $f$
supplies all coordinates selecting $f$, since the zero
hyperplane there projects onto those coordinates. The other
components are strict and supply their entire spaces.
The lift sends a flip to the negative parity sector only.
After applying the prescribed signs and combining both $\xi$,
a logical generator times a background selection thus gives a
nonzero multiple of $(P-1)T$ times that selection. The diagonal
part, including the copy and the fixed excess, contributes
nothing selecting both endpoints. One can twirl the resulting
variations in the graph basis. They supply exactly the missing
$vab$ coordinates modulo those already spanned. Every variation
used here is two-sided around a separable summand, so its
all-minus value stays zero. This proves interiority. $\square$

## Why three contacts matter

Even allowing arbitrary increases and erasures, holding the
outside coherences fixed in (2) has a sharp limit. Let $B$
be a star with four leaves $A$ and centre coherence $9/11$.
Write $u_i=10t_i$ on the leaves, and $e_j$ for the elementary
symmetric functions of the four $u_i$. For every passing input
with this centre,
$$
                   e_2-7e_3+2800e_4\ge0 .                     \tag{6}
$$
Indeed the star test gives
$\sum_i\operatorname{arctanh}(t_i)\le\operatorname{arctanh}(1/10)$,
so $\sum u_i\le100/99$. If the least $u_i$ is below $1/100$,
the triple on the other three is at most $(100/891)e_2$ by
the arithmetic-harmonic mean inequality, and all remaining
triples total at most $e_2/100$. Otherwise $e_3\le400e_4$.

Read (6) linearly on tables by assigning weight $10^j$ to
each selection of $j$ leaves alone in $e_j$. It vanishes on
the empty-contact background. At $u_i=w=1/1000$ the input
passes strictly. On (1) divided by $r-1$, (6) gives
$$
 6w^2-28w^3\frac{1+6w^2/100+w^4/10000}{4w+4w^3/100}
              +2800w^4<0 .
$$
Thus no positive combination of these fixed-centre differences
works, even allowing unrelated leaf settings in every summand.
The sign comparison itself holds here by the squarefree argument.

The [thermal mixture test](star-gap.md) removes the restriction
that the centre stay fixed, even allowing signed coherences at
every site. It gives examples at one common temperature for every
number of sign changes above three.

## Formalization

Written proof without Lean verification. The [rational
check](independent_split_check.py) verifies the interpolation,
the erasure step, the path decomposition, both parity sectors
and the strict separation in the four-leaf example. It covers
7,008 interpolation coefficients, 1,984 erasures and 2,432 splits.

```sh
python3 -B Applications/QuantumChannels/algorithms/independent_split_check.py
```
