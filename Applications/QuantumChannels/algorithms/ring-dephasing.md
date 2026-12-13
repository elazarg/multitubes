# Closing the chain

Four qubits lie on a ring. Prepare the graph state and retain a fifth
of each qubit's coherence under independent Z dephasing. This state
is fully separable, although no allocation of the available coherence
to separately prepared separable edges can certify it. Join two such
squares at one qubit, retaining the same coherence at each of the
seven vertices. The resulting state is entangled.

We give an exact test for **every even ring** and, by composition,
every bipartite cactus. In a cactus each edge belongs to at most one
simple cycle. Different sites can have different noise levels. The test
uses linearly many arithmetic operations. It produces the exact boundary
even for rational data at equality.

The price of going beyond [forests](forest-dephasing.md) here is a
restriction on the interactions. Each edge applies a controlled-Z gate,
multiplying the amplitude by $-1$ when both bits are on. We do not
assume an arbitrary complex pair factor on a ring.

## The setting and the prior question

On $G=(V,E)$ start from uniform positive amplitudes and apply one
controlled-Z per edge. At vertex $i$ keep a fraction $t_i\in[0,1]$
of the off-diagonal entries in the computational basis. Write
$K_i=X_i\prod_{j\sim i}Z_j$, $K_S=\prod_{i\in S}K_i$ and
$t_S=\prod_{i\in S}t_i$. Conjugating the independent one-site
states by the controlled-Z gates gives

$$
                     2^{|V|}\rho=\sum_{S\subseteq V} t_S K_S .
$$

Here full separability means a mixture of products of one-qubit states.
PPT means that transposing just the sites of one side of the chosen cut
gives a positive semidefinite matrix. Full separability implies PPT
on every cut.

[Kay, *Arboreal Bound Entanglement*, Section III and Appendix C](https://arxiv.org/pdf/1008.2316#page=12)
proves the tree result for thermal graph states and reports checking
the remaining coefficient signs on even rings through 120 vertices.
The paper proposes splitting compatible stabilizer products across an
Eulerian cut. We use the alternating split of a ring and prove the
missing signs by an inequality on disjoint paths. The finite-size
check in that paper is the point of comparison. Priority relative to
all subsequent work has not been established.

## The signed partition sum

For $S\subseteq V$, let $e(S)$ count internal edges. Put

$$
 Z_G=\sum_{S\subseteq V}(-1)^{|S|+e(S)}t_S.
$$

On a bipartite graph use its color cut. Each internal edge of $S$
contributes one transpose sign, since the number of local $Y$ factors
on the transposed side has parity $e(S)$. The joint eigenvalues of
the $K_i$ are all sign strings, by conjugation from the $X_i$.
Thus $2^{|V|}$ times the partial-transpose eigenvalues are precisely
$Z_G$ and all its versions with signs of chosen $t_i$ reversed.
For any other cut, use just its crossing edges, since within-side
gates are local unitaries for that cut.

The following facts also give a fast [general PPT test](#one-pass-for-an-arbitrary-crossing-graph).

* Deleting vertices preserves PPT. Average the two signs at each
  deleted vertex. A vertex with $t_i=0$ can be deleted for the PPT
  test. For separability it is a classical bit. Conditioning on its
  value changes only local phases on the remaining sites.
* At a PPT point the all-minus value $Z_G$ is minimal among sign
  choices. Changing one factor $-t_i$ to $+t_i$ increases the sum by
  $2t_i$ times a sign variant on the deletion graph, with the neighbor
  signs reversed. This is nonnegative. This sign argument is also
  used by Kay.
* On a connected graph with all $t_i>0$, PPT implies **strict**
  positivity of all sign variants on each proper induced subgraph.
  Induct on the size of a connected induced subgraph $H$. If $H$
  has a zero, its all-minus value is zero. All strict induced
  subgraphs of $H$ have strictly positive spectra by induction
  and component factorization. Hence changing any nonempty set of
  signs in $H$ raises the sum strictly. Adjoining a neighboring vertex
  $v$ gives $Z_H-t_v Z_H^{\rm flip}<0$, with the signs at its neighbors
  flipped. This contradicts PPT. The same argument starts at a single
  vertex, with empty sum-of-products equal to one.

In particular, if deleting $v$ leaves a strictly positive spectrum,
testing $Z_G\ge0$ suffices. Increase $t_v$ from zero. Every eigenvalue
is affine in $t_v$. At the first zero the all-minus eigenvalue must
also vanish. It started positive and is negative beyond that point.
This argument avoids assuming that a single sign test would work on
an arbitrary input without the deletion hypothesis.

## Why every passing ring is fully separable

Let $V=A\sqcup B$ be the alternating colors of an even cycle of length
$n\ge4$. Assume PPT on this cut. For nonempty proper $S$ let

$$
 P_S=\prod_{C\text{ component of }G[S]}(I+K_C),\qquad
 R_S=V\setminus (S\cup N(S)).
$$

Take $P_\varnothing=I$. The generators in each product use compatible
one-site Pauli bases. Separate components do not touch, and on sites
outside $S$ they use only $Z$ or the identity. So these positive
operators are diagonal in product bases. Also
$K_A=\prod_{i\in A}X_i$ and similarly for $B$, since each opposite
vertex has two neighbors. Put $\eta=(-1)^{n/2}$. The decomposition is

$$
 \begin{aligned}
  2^n\rho={}& Z_G I+t_V(I-\eta K_A)(I-\eta K_B)\\
    &+\sum_{\varnothing\ne S\subsetneq V}
       \left[t_S Z_{G[R_S]}+
       {\bf1}_{S\subseteq A\ {\rm or}\ S\subseteq B}(-1)^{|S|}t_V\right]P_S .
 \end{aligned}
$$

**Identity.** First include $P_V=I+K_V$. Invert the expansion of
$P_S$ into products indexed by unions of its components. In the
resulting coefficient of $P_S$, one may add any subset $T$ of
$R_S$, with sign $(-1)^{\#\mathrm{components}(G[T])}$. This is
ordinary inclusion–exclusion on components. Indeed for a fixed
superset only whole added components can be kept or discarded, and
their signed sum cancels unless none were added. On a proper induced
subgraph of a ring this sign equals $(-1)^{|T|+e(T)}$. The full ring
itself has one component but positive partition sign. Hence the
identity coefficient is initially $Z_G-2t_V$, and the coefficient
of $P_V$ is $t_V$.

Replace $P_V$ by $(I-\eta K_A)(I-\eta K_B)$. The compensating terms
are $\eta K_A+\eta K_B$. For either color $D$,

$$
                 \eta K_D=\sum_{S\subseteq D}(-1)^{|S|}P_S
$$

by expanding the product of $I-(I+K_i)$. In particular the identity
gets its missing $2t_V$. This gives the displayed formula.

**Signs.** Only odd nonempty $S$ lying in one color require work.
It suffices to prove $Z_{G[R_S]}\ge t_{V\setminus S}$. The remaining
vertices of $R_S$ form separated paths. For each such path $P$
choose its immediately preceding vertex $b$ in cyclic order. These
vertices are distinct, in $N(S)$ and outside $S$. Since at least
three consecutive sites are removed around any chosen vertex of $S$,
adjoining $b$ extends $P$ at one end and does not close a cycle.

Let $G_P$ denote the path sum with the first sign reversed. Writing
$P'$ for the tail after deleting the first vertex $a$ gives
$G_P=Z_{P'}+t_aG_{P'}\ge t_P$ by induction, starting at one for the
empty path. Here each $Z_{P'}$ is nonnegative by PPT. The extended
path obeys $0\le Z_{bP}=Z_P-t_b G_P$, so $Z_P\ge t_b t_P$.
Multiply over the paths. Any unused neighbor coherences are at most
one, giving the required inequality, also when $R_S$ is empty.
Every coefficient is nonnegative. The product-basis expansion proves
full separability. $\square$

## An exact threshold and the cost of closing a path

For a ring use the two-state transfer matrices

$$
 T_i=\begin{pmatrix}1&-t_i\\1&t_i\end{pmatrix},\qquad
 Z_G=\operatorname{tr}\prod_i T_i .
$$

For a path instead take the sum of the first row of the product.
With positive coherences, verify one deletion path by its growing
prefixes. Then slide the path by one vertex at a time. Dropping a
vertex preserves PPT, and adjoining the next one requires just the
new all-minus value if the shorter path is strict. A zero at the end
of a positive path prevents extending it on either side, by the
strictness argument above. In a sliding window the retained shorter
path is a proper subpath of a passing one, so it is strict. After
checking the deletion paths check the ring trace. If a deletion
path has a zero, flipping its two endpoints gives a positive sum,
so that the ring trace is negative. Prefix and suffix products give
linear arithmetic cost. A zero coherence splits the test into paths.

For uniform $t$ the two transfer eigenvalues have sum $1+t$ and
product $2t$. Above $3-2\sqrt2$ they are
$\sqrt{2t}\exp(\pm i\theta)$, $\cos\theta=(1+t)/(2\sqrt{2t})$.
The first zero of the trace is at $\theta=\pi/(2n)$. It gives the
separability threshold because the spectrum starts positive,
the all-minus eigenvalue is minimal up to first loss of positivity,
and reducing $t$ is a local channel. Explicitly, with
$c=\cos(\pi/(2n))$,

$$
                 t_{\rm ring}=(\sqrt2 c-\sqrt{2c^2-1})^2.
$$

This exceeds $3-2\sqrt2$ at every finite size. In contrast the
separable edge allocation of [Result 34](forest-dephasing.md)
requires $uv\le3-2\sqrt2$ per edge. Multiplying over the ring
forces $t\le3-2\sqrt2$. Thus the single-cycle correction really
extends the reach of that construction.

## Which rings stay separable under repetition?

Repeat a positive coherence pattern $t_1,\ldots,t_n$ around a single
cycle of length $kn$, with $n$ even and at least four. Suppose the
original ring passes colour PPT. Put $M=T_1\cdots T_n$ using the
transfer matrices above, $Z=\operatorname{tr}M$ and $D=\det M=2^nt_V$.
The following three statements are equivalent.

1. Every repetition is fully separable.
2. $Z\ge 2\sqrt D$.
3. One can assign two shares to each site, one per incident edge,
   whose product is its coherence, with each edge state separately
   separable.

Indeed the signed sum on the repeated ring is $\operatorname{tr}(M^k)$.
If $0\le Z<2\sqrt D$, the eigenvalues are $\sqrt D e^{\pm i\theta}$
with $0<\theta\le\pi/2$. The first $k$ with $k\theta>\pi/2$ gives
negative trace, proving 1 implies 2. An allocation as in 3 repeats on
every larger ring. Fuse the copies locally by the equality map from
the next section. This gives 1.

For 2 implies 3, write $x_i$ for the outgoing share at $i$ and $t_i/x_i$
for the incoming share. The edge with shares $u,v$ is separable exactly
when $u+v+uv\le1$. Thus the constraints read
$$
 x_i\ge f_i(x_{i-1}),\qquad f_i(x)=t_i(1+x)/(1-x),\qquad x_0=x_n.
$$
All shares must lie strictly between zero and one. By monotonicity
we need a starting value $x$ with $f_n\circ\cdots\circ f_1(x)\le x$,
with all intermediate values in range. This is the closed-walk
inequality of [Gershuni, Observation 2.7(b)](https://arxiv.org/pdf/2612.11522#page=6)
on the feasible domain. Conversely propagate equality up to the last
edge and leave any slack there.

The same matrix implements the update since
$(1,-x)T_i=(1-x)(1,-f_i(x))$.
Write $(a_j,c_j)^T$ for the first column of $M_j=T_1\cdots T_j$
and $M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$.
The entries $a_j,c_j$ are the path sums on the first $j-1$ sites,
the second with the initial sign flipped, both one for $j=1$.
They are positive by strict deletion. As
$a_jc_{j+1}-a_{j+1}c_j=\det M_j>0$, their ratios decrease from one
to $a/c$. Also $Z<a$ by deleting the last site and using strict
positivity of the neighbour-flipped path sum. Since $0<2\sqrt D\le Z<a$,
we may take
$$
 x=(a-d)/(2c)=(a-Z/2)/c\in(0,a/c).
$$
All $a_j-c_jx$ are positive, so each step has a positive denominator
and all its input shares are below one. The row $(1,-x)M=(a-cx,b-dx)$
gives $F(x)=(dx-b)/(a-cx)$. Hence
$$
 F(x)-x=\frac{cx^2-(a-d)x-b}{a-cx}
       =\frac{4D-Z^2}{4c(a-cx)}\le0 .
$$
Since $x_i\ge f_i(x_{i-1})>t_i$, the incoming shares $t_i/x_i$ also lie
in $(0,1)$.
This proves 3 with rational shares for rational data, even at equality.
The [algorithm](ring_dephasing.py) first checks the original ring,
then tests the discriminant and constructs the shares in linear
arithmetic time. The original test matters. For $n=8$ and all $t_i=1$
the trace is $2\sqrt D$ but even a single edge fails PPT.

For the uniform pattern $t_i=1/5$ the square is separable while the
eight-cycle has negative signed sum. Here repetition lengthens a single
ring. Taking tensor powers of a separable state would preserve separability.

## Gluing at one qubit

A bipartite cactus consists of edges and even rings attached through
single vertices. For a block with distinguished port $p$, hold the
other coherences fixed. Its **capacity** is the largest allowed
$t_p$ for PPT. If even zero fails the block is infeasible.

The spectrum for a fixed sign string on the other vertices has two
values, proportional to $a\pm t_p b$. Here $a$ is the deletion sum,
$b$ its version with neighbor signs reversed. As the signs vary,
the two lists are permutations of each other. When deletion passes,
both are nonnegative. Capacity is the least $a/b$ over $b>0$,
which is at most one by equality of the sums. At a shared vertex
the $a$ values multiply across the attached graphs, and the $b$
values multiply too, since fixing the vertex's membership separates
the remaining sums. Taking the minimum over independent sign strings
therefore **multiplies the capacities**.

This is also sufficient for separability. Allocate a copy of the
shared qubit to each piece at its capacity and include an extra
one-qubit state for any remaining attenuation. The assigned coherences
must multiply to the target. At capacity zero and target zero no
extra attenuation is needed. On the shared copies apply the local
linear map sending the all-zero and all-one strings to their common
bit and mixed strings to zero. The entries of the resulting matrix
multiply as required, up to normalization. Products of fully separable
terms remain fully separable. Conversely, if deletion fails in any
piece the whole graph fails, by restriction of the spectrum.

Root the block incidence forest. Each vertex divides its coherence
by the product of the capacities below it before sending the
residual to its parent block. A zero target sends zero, including
when a child capacity vanishes. For an edge with child residual $u$
the capacity is $(1-u)/(1+u)$. For a ring with a positive deletion
path, first test that path. Then the trace is $A-t_p B$, with
$B>0$ the path sum with both endpoint signs flipped. Its root
$A/B$ gives the capacity by the first-zero test, and a singular
path gives capacity zero. A completely dephased child instead
opens the ring into paths. These rules cost linearly many arithmetic
operations in total.

For [two squares sharing an edge](domino-dephasing.md), a different
expansion makes the entire domino an admissible block. The
[general product rule](../../Networks/algorithms/separator-budget.md)
also allows nonzero complex pair blocks in the same tree.

## One pass for an arbitrary crossing graph

For an arbitrary cut of a graph state, test PPT on the bipartite
graph of crossing edges. Here PPT alone is only a necessary condition
for separability. The strictness lemma makes the cost comparable to
evaluating **one** signed partition sum.

Delete zero-coherence vertices and use [bucket elimination](https://ics.uci.edu/~dechter/publications/r76A.pdf)
in any vertex order. At a vertex multiply all incoming tables by the
signed one-vertex weight and the edge factors to later neighbors,
then sum out that vertex. Send the result to its first remaining
boundary vertex. Retain the entire boundary even if entries coincide.

Inspect the output at the all-zero boundary assignment in every
bucket. Require strict positivity if the boundary is nonempty,
and nonnegativity for a closed component. This is necessary and
sufficient for PPT.

Indeed, each table accounts for a connected set of eliminated
vertices, with its full remaining neighborhood as boundary.
Incoming sets are disjoint with no edges between them and each
touches the vertex about to be eliminated. The all-zero entry is
the induced signed sum. Necessity follows from strictness in a
connected component. Conversely, when adding the vertex to the
incoming sets, their spectra are strictly positive by induction
and factorization. The first-zero test proves sufficiency, and a
strictly positive all-minus value gives strict positivity of the
whole spectrum. This proves the induction.

For $n$ vertices, $m$ edges and induced width $w$ the implementation
takes $O((n+m)(w+1)2^w)$ arithmetic operations. These counts do
not include bit costs of rational arithmetic or finding a low-width
order. The width test need not enumerate any eigenvectors.

For dense graphs with low binary cut ranks see the
[two-pass rank algorithm](rank-ppt.md). Two further families where
PPT suffices for full separability are
[parallel paths](theta-dephasing.md) and
[complete bipartite graphs](complete-bipartite.md).

## Formalization

The coefficient proof, repetition criterion, gluing argument and elimination test are
written proofs by Codex. They are not checked in Lean. The stabilizer
spectrum and compatible-product approach follow Kay. The results here
concern the controlled-Z model and the stated classes of graphs,
leaving the general [bipartite separability question](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php)
open.

## Checks

[Ring and cactus solver](ring_dephasing.py) · [General PPT solver](graph_ppt.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/ring_dephasing_check.py
python3 -B Applications/QuantumChannels/algorithms/graph_ppt_check.py
```

The checks use exact rational arithmetic. For small rings they
compare every coefficient of the separable expansion and all
partial-transpose signs. On 256 squares they check the returned edge
shares or exhibit a repetition with negative trace. A nonuniform case
tests equality of the two eigenvalues and both sides of the boundary.
For cacti and general crossing graphs
they compare against explicit spectra, including singular and
zero-coherence cases.
