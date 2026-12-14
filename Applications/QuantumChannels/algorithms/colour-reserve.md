# How much can one colour pay?

The [flip construction](flip-components.md) charges for moving
coefficients between compatible strings. If all differences lie
on one colour, the charges commute locally. How much of the
available operator can pay them?

For a graph-diagonal operator $A$ on a bipartite graph with colours
$L,R$, consider
$$
                A-B(K_R),\qquad
 B(K_R)=\sum_{T\subseteq R}\beta_T K_T,\qquad
 B(x)=\sum_{T\subseteq R}\beta_T x_T .                         \tag{1}
$$
In a function argument $K_R$ denotes the family of right generators.
Here $x$ is a word of signs and $x_T$ is their product on $T$.
A withdrawal $B$ is feasible if $B(x)\ge0$ everywhere and the
difference has a Pauli product preparation. Right generators use
only $X$ on the right and $Z$ on the left, so any smaller
nonnegative function is feasible too. Simultaneous charges
$p_D(I-W_D)$ for right subsets $D$ require the function
$$
                  2\sum_{D:\,x_D\ne(-1)^{|D|}}p_D .           \tag{2}
$$

On a complete bipartite graph there is a greatest feasible function
whenever $A$ itself has a Pauli preparation.
For the squarefree operator we can even add arbitrary private leaves
to the left sites. This pays the exponential charge of the overlapping
squares with a factor four to spare. On a six-cycle there is no
greatest function. Three real parameters describe the exact tradeoff.

## The exact cost of one group on any bipartite graph

Expand $A$ in the signed strings $W_{S\cup T}=h_{S\cup T}K_SK_T$,
$S\subseteq L,T\subseteq R$. Let $D(x)$ be its right-only part
at the ordinary right generator signs $x$. Split all coefficients
with $S\ne\varnothing$ among groups of locally commuting strings.
Allow real shares of either sign summing to each given coefficient.
For the shares $q^C_{ST}$ in group $C$ write
$$
 P_C(y,z)=\sum_{S\ne\varnothing,T} q^C_{ST} y_S z_T,\qquad
                   m_C(z)=-\min_y P_C(y,z).                  \tag{3}
$$
Here $y,z$ range over sign words for the signed coordinates.
In particular $z=-x$ since $W_T=(-1)^{|T|}K_T$ on the right.

**Lemma.** A nonnegative $B$ is feasible exactly when there is
a single splitting such that
$$
             \sum_C m_C(-x)\le D(x)-B(x)
                    \quad\text{for all }x.                    \tag{4}
$$
Each group attains its minimum cost simultaneously at all words.

**Proof.** On a locally commuting subgroup the signed strings
multiply by symmetric difference. Their joint eigenvalues are
all characters, since the trace of every nonidentity string is
zero. Each character extends to the whole binary label space,
so the values $y_S z_T$ suffice. A Pauli preparation can be
twirled and grouped by product basis. Within each group positivity
requires at least the stated right-only cost. This proves necessity.

For sufficiency let $U$ be the subgroup spanned by the labels in
one group and $H$ its right-only subgroup. Changing $z$ by a
character trivial on $H$ can be compensated on $U$ by changing
$y$. Indeed the change on $U$ factors through its projection
onto the left labels. Thus the Fourier expansion of $m_C$ uses
only $H$, and all those right strings commute locally with the
group. Adding this function gives a positive operator in the same
product basis by (3). The cost itself is nonnegative by averaging
over $y$. Any unused amount in (4) can be prepared in the right
generator basis. $\square$

This is a finite linear test since each minimum can be replaced
by inequalities for all $y$. Groups in a common product basis
can be merged without increasing any cost. On the all-minus face of the
colour transpose $D(-)+\sum_C P_C(+,+)=0$. Hence $B(-)=0$ and $y=+$
must minimize every $P_C(y,+)$. For independent noise, use
$A=2^{|V|}\rho$ and $B=0$. At a singular passing input the
unrestricted Pauli question is therefore whether the shares of
$h_{S\cup T}t_S t_T$ can satisfy
$$
 \sum_C\max_y\big(P_C(+,+)-P_C(y,z)\big)
 \le \prod_{j\in R}(1-t_j z_j)-\prod_{j\in R}(1-t_j)
                    \quad\text{for every }z .                 \tag{5}
$$
The all-plus inequality enforces the minimizing condition itself.
This reduction separates the known product on the right from
the choice of compatible groups. Existence of such a splitting
at arbitrary order remains open.

## An exact test on a complete bipartite graph

Let $A=\sum_{S\subseteq L,T\subseteq R} a_{ST}K_S K_T$
with arbitrary real coefficients. Use $e,o$ for even and odd
cardinality, so $S:e$ includes the empty set. Define
$$
\begin{aligned}
 H_a(y,x)={}&\sum_{S:e,\,T:e} a_{ST}y_S x_T
                  +\sum_{T:o}a_{\varnothing T} x_T\\
 &-\sum_{T:e}\left|\sum_{S:o}a_{ST}y_S\right|
  -\sum_{S:e,\,S\ne\varnothing}\left|\sum_{T:o}a_{ST}x_T\right|
  -\sum_{S:o,\,T:o}|a_{ST}| .
\end{aligned}                                                 \tag{6}
$$

**Theorem.** On a complete bipartite graph, $A-B(K_R)$ has a
Pauli product preparation exactly when
$$
                  B(x)\le M_a(x):=\min_y H_a(y,x)
                  \quad\text{for every }x.                    \tag{7}
$$
This equivalence allows signed $B$. Setting $B=0$ tests the whole
Pauli cone. When it passes, $M_a$ can be withdrawn in full.

**Proof.** Twirl by the graph stabilizers. Each product of Pauli
eigenprojectors becomes a positive multiple of a sum over a locally
commuting subgroup with character signs. Partition the strings by
selection parities. Even-even uses only $X$ or identity. Odd-even
uses $X$ or identity on the left and a full word of $Y,Z$ on the
right determined by $T$. Even-odd reverses these roles. Odd-odd
uses full words of $Y,Z$ on both sides. These descriptions follow
from the parity of the number of selected neighbours.

An odd-odd string is compatible only with itself and identity,
so it costs its absolute coefficient at identity. A column
containing an odd-even string can contain only odd-even strings
with this same $T$ and even-even strings with empty right selection.
Indeed two different right words disagree at some letter, and an
even-odd string would conflict with a selected left $X$. Thus the
odd-even part for $T$ can use only a left even polynomial as payment.
At left generator signs $y$, the product on $T$ can take either
sign if $T$ is nonempty. For $T$ empty, reversing $y$ reverses
every odd product and preserves the payment. Positivity therefore
requires at least $\left|\sum_{S:o}a_{ST}y_S\right|$. This even
function is itself an admissible payment. Adding it to the strings
gives a positive operator diagonal in a product basis. The same
argument applies to even-odd with $S$ fixed and nonempty.

After the actual payments the unused columns are positive.
Replacing the payments by their minima adds nonnegative even
polynomials. The remainder thus has nonnegative eigenvalues at
joint generator signs $y,x$, exactly (7).

Conversely, after paying the minima, write the remainder as
$D(y,x)+O(x)$, with $D$ even in each word and $O$ odd.
The two signs of $x$ give $D(y,x)\ge |O(x)|$. Use
$D-|O|$ in the all-$X$ basis and $|O|+O$ in the right generator
basis. This proves sufficiency. $\square$

## A common minimizer and private leaves

For the [squarefree operator](squarefree.md) on the complete core
put $a_{ST}=b(V-(S\cup T))$. For $J\subseteq L$ let $a^J$
set the entries with $S\not\subseteq J$ to zero. Then
$$
                         M_{a^J}(x)=H_{a^J}(+,x).              \tag{8}
$$
Moreover the same minimizer works and the value is linear on
nonnegative combinations of these arrays, for each fixed $x$.

At fixed $T$ write the left polynomial as $E(y)+O(y)$ by parity.
It is a nonnegative combination of $\prod_{i\in U}(1+y_i)$,
$U\subseteq J$. Indeed the coefficient of this product is
$$
 [z_{V-(U\cup T)}]\,\frac{\prod_{i\in J-U}(1-z_i)}{Z_G(z)} .
$$
The numerator cancels the singleton contributions on $J-U$ in
the squarefree logarithm. All others are nonnegative by the
[signed logarithm](signed-log.md). Hence $E(y)-|O(y)|$, the smaller
value at $y,-y$, is minimized at a uniform word. Also $E(y)\le E(+)$
and $|O(y)|\le O(+)$. These comparisons minimize
$x_T E(y)-|O(y)|$ at $+$ for either sign of $x_T$. This proves (8).
For fixed retained $S$, the analogous right polynomial is symmetric
and increasing in the number of plus signs. Thus its odd part has
the sign of the majority, allowing zero. All absolute values in (6)
now have common choices of signs, proving linearity. Each restricted
array is prepared by dephasing omitted left sites in the
[complete bipartite certificate](uniform-reserve.md).

Attach a set $P_i$ of private right leaves to each left site $i$.
Let $x$ still denote the signs on the original right sites and $w$
those on the leaves. Put
$$
 g_i(w)=\prod_{j\in P_i}(3+w_j),\quad d_i=2^{|P_i|},\qquad
 c_J(w)=\prod_{i\in J}d_i\prod_{i\notin J}(g_i(w)-d_i).
$$

**Corollary.** The greatest withdrawal from the enlarged squarefree
operator is
$$
                      \sum_{J\subseteq L}c_J(w) M_{a^J}(x).    \tag{9}
$$

**Proof.** The two maps here work on any bipartite core.
By joining an edge at its parent, an entry $a_{ST}K_SK_T$
acquires the factors $1+K_j$ on leaves of selected parents and
$3+K_j$ on all other leaves, with the core generators dressed
on the enlarged graph.

For necessity, fix $w$. On each stabilizer erase the leaves, putting
their selected signs equal to $+1$ for a selected parent and $w_j$
otherwise. This takes Pauli columns to Pauli columns up to a
nonnegative factor. In a locally commuting subgroup, if a parent
is ever selected, the leaf letter is then $Y$ or $Z$. The selection
bit at the leaf must therefore be a fixed multiple of the parent's
bit throughout the subgroup. Removing these leaves changes the
parent's axis consistently on all strings selecting it. If the
parent is never selected it uses only $I,Z$, and the substitution
at its leaves just multiplies by a character. On projection, a
character nontrivial on the kernel sums to zero and any other
descends. The withdrawal evaluates to $B(x,w)$, and the projected
array is $\sum_J c_J(w)a^J$, by expanding $g_i=d_i+(g_i-d_i)$
at unselected parents. Apply (7) and (8).

For sufficiency take a preparation after the greatest withdrawal
on each restricted array. All columns may be taken to omit the
deleted left selections by dephasing. For $i\in J$ replace
$K_i$ by $K_i K_{U_i}$ for every choice $U_i\subseteq P_i$,
summing the resulting preparations over all choices. This preserves
local commutation by the fixed-bit rule just used. It gives the
factor $\prod_{j\in P_i}(1+K_j)$ when $i$ is selected and $d_i$
otherwise. For $i\notin J$ multiply by $g_i(K)-d_i$, a nonnegative
function on the leaf words compatible with every column since
the parent is unselected. Summing gives the required enlarged
operator minus (9). $\square$

## The exponential charge

Return to the [overlapping squares](flip-components.md). After
removing the head $i$ we have two left sites $u,v$, a private leaf
$f$ at $u$, and $m=k+1\ge2$ common neighbours including $g$.
The greatest withdrawal, with $F$ the sign at $f$ and
$C_j=\prod_{\ell\ {\rm common}}(j+x_\ell)$, is
$$
                  (3+F)(2C_5-C_1)-(5+F)4^m .                 \tag{10}
$$
Indeed on the complete core the four polynomials at selections
$\varnothing,u,v,uv$ are $2C_5-C_1,C_3,C_3,C_1$ by reciprocal
extraction. In (6) the last polynomial contributes its even
part minus the absolute odd part, zero since $C_1$ vanishes on
at least one of $x,-x$. Each singleton costs $4^m$ before
attaching the leaf. Formula (9) gives (10).

The exact capacity for $I-K_f K_g$ is $4^m$, even allowing
arbitrary product axes. In fact we need only consider $F x_g=-1$.
For $F=+$ we have $C_1=0$ and $C_5\ge4^m$. For $F=-$ we have
$C_5\ge6\cdot4^{m-1}$ and $C_1=0$ unless all common signs are positive.
In that last case $2(6^m-6\cdot4^{m-1})\ge2^m$ for $m\ge2$.
Thus (10) is at least $2\cdot4^m$ at every charged word.

For the upper bound transpose all common sites, and take the
generator label minus everywhere except at $f$. The transpose
changes each common sign to plus in the singleton terms only.
The four contributions are $8\cdot4^m,-2\cdot4^m,-4\cdot4^m,0$.
The withdrawal has eigenvalue twice its weight, proving the bound
by positivity of the partial transpose. This one term of the
oriented budget can therefore pay four times the forced $4^k$
charge. Other differences may compete for the same weight.

## A six-cycle has no greatest withdrawal

Take three left sites and three right sites with neighbourhoods
$12,13,23$. For the squarefree operator let $a$ be the withdrawal
at the all-plus right word, $b_i$ its value when only right site
$i$ is negative, and $c_i$ its value when only that site is positive.
At all minus it must vanish by the colour transpose.

**Proposition.** A nonnegative withdrawal vanishing at all minus
is feasible exactly when $a\le444$ and there are $0\le p_i\le1$
such that, for distinct $i,j,k$,
$$
           b_i\le256+4(p_j+p_k),\qquad
           c_i\le116-4(p_j+p_k).                               \tag{11}
$$
In particular $b_i$ and $c_i$ can separately reach $264$ and $116$,
but together sum to at most $372$.

**Proof.** For sufficiency it is enough to attain equality at
the eight corners, by convexity and downward closure. Permuting
the three right sites leaves four cases, according to the number
of ones. The [integer certificates](colour_reserve.txt) express
twice each remainder using respectively $54,54,52,51$ Pauli
columns. The [verifier](colour_reserve_check.py) enumerates the
$323$ distinct columns by twirling all choices of local axes and
signs. It checks membership of each certificate term and adds the
columns in stabilizer coordinates. In the data each row gives
hexadecimal bitsets for the positive and negative entries followed
by their multiplicity. The low three bits of a stabilizer index
select left sites and the next three select right sites.

For necessity the same verifier gives seven linear functionals
nonnegative on every column. Their values on the squarefree
operator and the right spectral projectors other than all minus
give, up to permutation,
$$
\begin{gathered}
 a\le444,\quad b_i\le264,\quad c_i\le116,\quad b_i+c_i\le372,\\
 b_i+c_j\le376,\qquad b_i+b_j+c_k\le636,\qquad
 c_i+c_j+b_k\le488 .
\end{gathered}
$$
These imply (11). Indeed a separating objective for the downward
closure of the affine cube can have only nonnegative coefficients.
Remove any common weight on $b_i,c_i$ using their constant sum at
equality. Write $d_i$ for the remaining coefficient of $b_i$ minus
that of $c_i$. Maximizing over the cube chooses $p_k$ by the sign
of $d_i+d_j$. The support function is thus linear in each cone cut
out by $d_i=0$ and $d_i+d_j=0$. The extreme rays are intersections
of two such planes, hence permutations and overall signs of
$(1,0,0),(1,-1,0),(1,1,-1)$. Their bounds are precisely the
remaining inequalities. $\square$

This tradeoff concerns Pauli preparations of a remainder.
It gives no entanglement witness for the original thermal state.

The [thermal budget test](thermal-budget.md) bounds the number
of words needed to exhibit a conflict. Three words can be
indispensable even at uniform coherence.

## Formalization

Written proof with exact integer certificates, without Lean verification.
Run `python3 -B colour_reserve_check.py` in this directory.
The checker tests (3) on all 323 six-cycle columns, also varying
the shares, and (4) on the four certificates. It compares
7,378 word values on complete cores through five sites per side,
and 254 charged words with one through seven common neighbours.
It includes the exceptional single common neighbour, where the
Pauli capacity is two.
