# One integer certificate for a continuum of noise levels

For a graph with ten qubits, the noise has ten independent real parameters.
Even a very fine grid of tests could miss a narrow region of entanglement.
We can remove the noise parameters from the certificate search altogether.

**Theorem.** Prepare a controlled-Z graph state on a bipartite graph.
At each vertex independently apply Z dephasing, retaining any fraction
$t_i\in[0,1]$ of the coherence. If every block has [at most five independent
cycles](cycle-five.md), has at most **twelve vertices**, is a
[complete bipartite graph minus a matching](crowns.md), has
the [three-terminal construction](squarefree-bundles.md), has
[at most four sites in one colour](squarefree-four.md), or has
[five sites in one colour with every opposite site of degree two](squarefree-pairs.md)
or [one of the other five-terminal families](squarefree-twins.md#five-terminals),
the state is fully separable exactly when the partial transpose on one
color is positive semidefinite (PPT). The three-terminal construction allows internally
disjoint paths between pairs of up to three terminals, plus any
number of additional common neighbours of all three. The graph can be arbitrarily large.
Here blocks are maximal two-connected subgraphs, bridges and isolated vertices.

The [edge replacement theorem](edge-replacement.md) also allows
iterated gluing along edges of bipartite graphs through eight
vertices, followed by arbitrary deletions.

For example, this covers the three-by-three square lattice with open
boundary, the cube, every subgraph of $K_{4,n}$ or
[$K_{5,9}$](squarefree-layers.md) and any number of
these joined at single vertices.
Another [path reduction](hub-reduction.md) covers every block with
one vertex on all its cycles, including a tree with a new vertex
joined to all leaves of one colour.
A [marked path reduction](outerplanar.md) allows any outerplanar
graph after deleting one vertex, including every cactus.
The [simultaneous split proof](incidence-split.md) covers all blocks
where at most one site in a chosen colour has degree above two.
A [mask comparison](three-extra.md) extends this to three such sites.
[Copying one terminal](terminal-copies.md) works at unbounded degree,
for the simplex with one extra site and independent noise with three.
For independent noise the [31-site certificate](squarefree-flow.md)
and [successive splitting](squarefree-split.md) extend the theorem,
sampling and local geometry to **every subgraph of $K_{5,n}$**.
The [independent path rule](independent-paths.md) allows arbitrary
odd subdivisions and parallel odd paths on these graphs.
For [long odd paths](attenuated-paths.md) the original bipartite
graph can be arbitrary. The [packing bound](cycle-packing.md) shows that length at least
$2k+1$ with $4^k\ge3\sqrt r$
suffices on a block with $r$ independent cycles.
One can [keep a spanning forest intact](feedback-paths.md)
if $4^k\ge 2r/\log 2$ on just the remaining $r$ edges.
At suitable internal coherences one can even [keep every edge](physical-paths.md)
and add one three-edge path in parallel on each edge outside the forest.
One may also [add private common neighbours](independent-split.md)
to disjoint pairs with nested neighbourhoods on the $n$-site side
of a subgraph of $K_{5,n}$ under independent noise.
A [separate preparation](rank-one.md) proves the independent-noise
result and local geometry at rank-width one. The [substitution
theorem](substitution.md) permits inserting marked graphs of this
kind at adjacent core vertices of degree at most three.
[Joint substitution](joint-substitution.md) extends this to degree
seven, to junctions meeting each branch in at most three neighbours
and to all opposite sites with at most ten terminals. For repeated
neighbourhoods the whole simplex remains open in general.
The proof uses an exhaustive integer check on 73,723 two-connected graphs
of orders four through twelve. A [separate finite calculation](squarefree-rank3.md)
handles paths of arbitrary lengths, including every bipartite subdivision
of $K_4$. Each certificate is a sum of operators diagonal
in one-qubit product bases.

**Cut version.** On an arbitrary controlled-Z graph, consider any bipartition.
If the graph of crossing edges has only the listed blocks, PPT on
that cut is equivalent to separability across that cut. Indeed, removing
all noncrossing gates is a local unitary on each side and commutes with
the noise. Restoring the gates can entangle qubits within a side. For this
question we can also [merge repeated neighbourhoods](cut-ppt.md)
within each party. The [commuting controls theorem](cut-preparation.md)
proves the cut equivalence without a block or rank restriction.

[Kay's questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php)
concern thermal graph states, a special case with uniform coherence.
The [tree proof and Appendix C](https://arxiv.org/pdf/1008.2316#page=12)
use compatible stabilizers. Our reduction leads to one fixed operator
per graph, with no temperature or dephasing parameters.
The [pair construction](pair-cover.md) certifies this operator
for arbitrarily many terminals when each pair has a dedicated
neighbour. Its separability for unrestricted bipartite graphs
remains open.

At a connected positive-coherence threshold the simplex also gives a
[neighborhood theorem](local-separability.md) for arbitrary perturbations
of the density matrix, with an application to [phase errors](phase-response.md).

## A change of basis

Write $K_i=X_i\prod_{j\sim i}Z_j$ and use subscripts on $K,t,z$ to
denote products over vertex sets. Put $h_S=(-1)^{|S|+e(S)}$, where
$e(S)$ counts induced edges. Form the polynomial
$$
 Z_G(z)=\sum_{S\subseteq V} h_S z_S,\qquad
 b(S)=[z_S]\,\frac1{Z_G(z)} .
$$
The brackets extract the coefficient in the formal series at zero.
We only need squarefree monomials, so we can discard every $z_i^2$.
The numbers $b(S)$ depend only on the induced graph. They are integers
by the recurrence
$$
 b(\varnothing)=1,\qquad
 b(S)=-\sum_{\varnothing\ne A\subseteq S} h_A b(S\setminus A).
$$
They are positive by the [connected expansion](signed-log.md), since
$1/Z_G=\exp(-\log Z_G)$ and all singleton coefficients of $-\log Z_G$
are one.

Define the **squarefree operator** on a graph $H$ with vertex set $T$ by
$$
 Q_H=\sum_{S\subseteq T} b(T\setminus S) K_S
     =[z_T]\frac{\prod_{i\in T}(I+z_iK_i)}{Z_H(z)} .            \tag{1}
$$
Here the generators are those of $H$. Write $\widehat Q_T$ when
using the same coefficients with the generators of the ambient $G$.
This extension preserves full separability. In each computational
basis sector outside $T$, the only changes inside are sign flips
of individual generators, implemented by local Z gates. Equivalently,
tensor with identity outside, condition on the classical outside
bits and apply the corresponding phases. The same block diagonal
description preserves PPT across every cut, since transposition on
outside sites leaves these classical sectors unchanged.

**Reduction.** For every graph with $n$ vertices,
$$
 2^n\rho(t)=\sum_{S\subseteq V} t_S K_S
   =\sum_{T\subseteq V} t_T Z_{G[V\setminus T]}(t)\,\widehat Q_T . \tag{2}
$$
For a fixed $K_S$, the coefficient of $t_{S\cup U}$ with $U$ disjoint
from $S$ on the right is
$\sum_{A\subseteq U} b(A)h_{U\setminus A}=\mathbf1_{U=\varnothing}$.
This proves the identity as a polynomial in ordinary real variables.
No evaluation of an infinite series is required.

For a bipartite graph passing the color test every scalar weight on
the right is nonnegative. Indeed each induced sum is an average of
[signed PPT eigenvalues](ring-dephasing.md#the-signed-partition-sum)
up to normalization. The corresponding probabilities are
$b(T)t_T Z_{G[V\setminus T]}(t)$, by taking the trace.
Thus full separability of the squarefree operators on the induced
graphs suffices, even at a singular threshold.

For a single edge $b(V)=3$ and $Q_G=3I+K_1+K_2+K_1K_2$.
It is the sum of $I+K_S$ over the three nonempty sets.
At a passing input (2) assigns this term probability $3t_1t_2$,
the singleton terms probabilities $t_i(1-t_j)$, and the maximally
mixed state the remaining $1-t_1-t_2-t_1t_2$.

The [two-copy refinement](replica.md) splits each integer table
further, prescribing whether the transverse Pauli at each site
is X or Y. Its kernel is explicit on two-connected graphs.

## A simplex that also covers correlated noise

There is a larger family implicit in (2). Write a graph-diagonal
operator as $2^{-n}\sum_S p_S K_S$ with $p_\varnothing=1$, allowing
correlations between the phase errors. Define one number per subset,
$$
              w_T=\sum_{U\subseteq V\setminus T}h_U p_{T\cup U}.
$$
**Exactly** the vectors with $w_T\ge0$ for every $T$ form the simplex
with vertices $\widehat Q_T/(2^n b(T))$. Indeed,
$$
                 p_S=\sum_{T\supseteq S} b(T\setminus S)w_T
$$
by the same reciprocal convolution. The transform is unit triangular,
and $p_\varnothing=1$ says that the barycentric coordinates $b(T)w_T$
sum to one. For independent dephasing, $p_S=t_S$ gives exactly the
weights of (2).

On bipartite graphs the simplex lies inside the states PPT across
every cut, as proved below. For the block sizes in the theorem every
point in it is fully separable. Neither statement requires the
correlated input to factor. Conversely every point has a physical
realization by correlated Z flips of the pure graph state, since these
flips generate its entire joint eigenbasis.

The extension is strict even on an edge. The vertex $Q_G/12$ has
$p_1=p_2=p_{12}=1/3$, violating independence. As a simplex vertex it
cannot even be a mixture of passing independent inputs. Conversely
the simplex need not capture every separable graph-diagonal state.
On an edge $(I-K_1)/4$ is separable but has $w_{\{1\}}=-1$.

The [merged tables](merged-copies.md) of larger graphs can also
lie outside the convex hull of passing independent inputs on
the original graph. Their asymptotic distance from the separable
face gives a necessary and sufficient test for the unrestricted
global implication.

## What holds at every size

**Every bipartite squarefree operator is positive and PPT across
every cut.** In the joint stabilizer eigenbasis the eigenvalues of
its partial transpose across a cut are
$$
                  [z_V]\frac{Z_F(\sigma z)}{Z_G(z)}
          \qquad(\sigma\in\{\pm1\}^V),                         \tag{3}
$$
where $F$ retains precisely the crossing edges. Each crossing edge
internal to a selected set contributes one minus sign. The same
calculation with the empty cut gives positivity of the operator itself.

Compare the cut with a fixed two-coloring. The vertices whose side
agrees with their color and those whose side disagrees form two sets.
$F$ is the disjoint union of the subgraphs induced on those sets.
Consequently each coefficient of $-\log Z_F$ is either the same as
that of $-\log Z_G$ or zero, according as its support lies within
one set or straddles them. The [nonnegative coefficients](signed-log.md)
therefore make $\log(Z_F(\sigma z)/Z_G(z))$ coefficientwise nonnegative.
Exponentiating proves (3) is nonnegative. On the color cut the all-minus
eigenvalue is zero for every nonempty graph, since the ratio there is one.

In particular a color pass implies a pass on every cut, by (2).
An entangled $Q_G$ would itself give an operator positive under all
partial transposes. Such a finding alone would leave open whether an
actual dephased graph state in (2) is entangled.

The [edge-deletion comparison](odd-parity.md) proves the PPT
assertion even for nonbipartite graphs. Undoing any subset of the
controlled-Z gates maps the simplex into the new graph's simplex.

For connected bipartite graphs the [uniform part](uniform-reserve.md)
of the full vertex leaves a remainder PPT on every cut. Its
product preparation on cycles, complete bipartite graphs and
blocks of order at most twelve yields a local separability test
even at the full vertex itself.

In fact [every simplex point](mixed-cut.md) is separable across
each cut. One can keep one party for each connected component
of the graph induced on either chosen side.

**Blocks suffice even for the squarefree operators.** For disjoint
components (1) factors. Suppose $G$ joins $G_1,G_2$ at a single vertex
$v$. Then
$$
 b_G(U)=b_{G_1}(U\cap V_1)\,b_{G_2}(U\cap V_2).
$$
Without $v$ this follows by independence. With $v$, restrict first
to $U$. Write the two restricted polynomials as $A_i-z_v B_i$.
The joined polynomial is $A_1A_2-z_v B_1B_2$. The coefficient of
$z_v$ in its reciprocal is $(B_1/A_1^2)(B_2/A_2^2)$, proving the
claim by extraction in disjoint remaining variables.

To join the operators, apply the local map
$L=|0\rangle\langle00|+|1\rangle\langle11|$ to the two copies of $v$
in $Q_{G_1}\otimes Q_{G_2}$, with $L^\dagger$ on the right.
On a pair of stabilizers this gives zero when their selections of
$v$ disagree. When the selections agree it gives exactly the joined
stabilizer. In the computational basis a stabilizer flips the selected
bits and contributes the ratio of the graph phases before and after
the flip. Those phases multiply on the two pieces.
The formula for $b$ now gives precisely $Q_G$. The map sends products
to products or zero and hence preserves full separability.

Every two-connected subgraph of an induced graph lies inside a block
of the original. Thus the finite verification below and the joining
argument cover every summand of (2). Conversely full separability
implies PPT, since transposition preserves positive one-site factors.

## A finite certificate and how to find it

The [checker](squarefree_check.py) accepts a list of positive integer
multiplicities and signed subgroups
$$
                    P=\sum_{a\in W}\chi(a)K_a .
$$
Here $W$ is a binary subspace, $\chi$ a character with values $\pm1$,
and every pair of generators must commute **at each site**. The local
Paulis can then be diagonalized in a common product basis. The character
sum equals the product of $I+\chi(a)K_a$ over a basis of $W$, hence
is positive. The checker generates the entire signed group from
independent generators and compares it with the submitted terms.
For masks $a,b$ and adjacency matrix $M$ the local check is the
bitwise equality $a\land Mb=b\land Ma$, with binary matrix operations.
Finally the checker verifies the reciprocal convolution directly on
the summed coefficients, independently of how the search obtained them.

The [search](squarefree.py) first picks a unit triangular basis $P_S$
supported on subsets of $S$. It joins columns on components and blocks
as above. For a remaining block take $I+K_S$ when $h_S=-1$. When
$h_S=1$, try a nontrivial split $S=A\sqcup B$ with even crossing degree
at every vertex, using $(I-h_AK_A)(I-h_BK_B)$. Such a split gives
$h_Ah_B=h_S$ and local commutation.

For completeness, a connected bipartite graph with $h_S=1$ always
has such a split. Its binary cycle space has odd dimension
$e(S)-|S|+1$. The dot product restricted to that space is alternating
because every cycle is even. An alternating form has even rank, so a
nonzero cycle vector lies in the orthogonal complement, the cut space.
This is the desired cut.

Triangular elimination alone sometimes produces negative coordinates.
For a negative coordinate $S$, try supersets $X$ and all characters
of the binary space
$$
 \{A\subseteq X:\text{the cut between } A \text{ and } X\setminus A
                       \text{ has even degree everywhere}\}.
$$
This is the kernel of the binary Laplacian on $X$. Its stabilizers
all use the same local axes as $K_X$ wherever both act nontrivially
inside $X$, and use only Z outside. Take a column with negative
coordinate at $S$ whose positive coordinates are all affordable in
the residual. Subtract it and record it in the answer. Each subtraction
strictly reduces the total negative mass. Either the search succeeds
or it stops inconclusively. The proof uses only successful certificates.

The [induced star formula](control-residual.md#a-product-direction-beyond-the-pauli-axes)
adds columns from arbitrary one-qubit axes. On a correlated
four-cycle family it gives product preparations strictly beyond
the reach of the Pauli search.

Even when all compatible characters are available, a
[saturated column](saturated-columns.md) on each support may
need to depend on the input. A 15-site graph admits such bases
at all passing inputs but has no common basis.

### A limitation at arbitrarily large girth

Consider the rule using products on components, $I+K_T$ on every
connected support of negative sign and one even cut on positive
connected supports, with no joins at articulation sites. Every
choice of cuts can fail on the same graph.

Double two sides of a triangle and replace the five edges with
internally disjoint paths of length $2r$ for odd $r$. The graph
is two-connected of girth $4r$. Let $S$ be the colour containing
the original vertices. Every $K_{S\cup D}$ with $D$ in the other
colour has coefficient one in $Q_G$, by independence of the
remaining sites.

In the inverse expansion into columns, $P_S$ requires even degree
from each site of $S$ into $D$. Indeed ordinary components can
only be retained or dropped, and recursing on one side of an even
cut preserves this parity. The interior sites force the opposite
colour on each path to be taken wholly or omitted. The three
terminals require even incidence. The empty choice gives one.
Either doubled side and each of four triangles yield a single
cycle with isolated vertices of $S$. Its only nontrivial even cut
alternates, giving $(-1)^{|D|}$. Thus the doubled sides contribute
two and the triangles minus four. Taking both doubled sides gives
a connected component of cycle rank two, which the rule cannot
split. Its contribution is zero. The sum is $1+2-4=-1$.

The [order-eight check](squarefree_obstruction_check.py) also
verifies an alternative integer decomposition on the very same
graph. The [rank-three construction](squarefree-rank3.md) repairs the
whole family by using eight terms on the two cycles sharing a site.
A [smaller simplex](weighted-simplex.md) makes even the original
triangular construction work for thermal inputs on the eight-site
example. However, [adding leaves at one site](rooted-weights.md)
forces every admissible edge weight on the original graph back
toward one at the uniform threshold. On three-connected
[graphs of maximum degree five](simplex-groups.md) the triangular
construction can need exponentially many simplex vertices in
a single group even when it prepares the whole state directly.
The general squarefree conjecture remains open.

## Exhaustion and scope

Enumerate the smaller color size $p=2,\ldots,\lfloor n/2\rfloor$.
The opposite vertices give a multiset of $n-p$ neighborhoods in the
first color. Both row and column degrees must be at least two.
Remove duplicates under permutations of the first color and, for equal
sizes, transposition. Sorting neighborhoods already accounts for all
permutations on the other side. A connected bipartite graph has a unique
coloring up to interchange. Keep exactly the graphs connected after
every single deletion. This exhausts two-connected bipartite graphs.

| Order | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Certificates verified | 1 | 1 | 5 | 8 | 42 | 146 | 956 | 6,643 | 65,921 |

An [independent enumeration check](squarefree_nauty_check.py) compared
the full sets of isomorphism classes with [nauty 2.9.3](https://pallini.di.uniroma1.it/).
For each order, generate the two-connected bipartite graphs with
`geng -bC`, canonically label both lists with `labelg` without a
prescribed coloring, reject duplicates and compare the resulting
graph6 strings as sets. All 1,159 classes through order ten agree.

For the two larger orders the [driver](squarefree_blocks.py) compares
that uncoloured enumeration with `genbg` at each colour size, filtering
connected graphs of minimum degree two by explicit vertex deletion.
The comparison uses canonical labels without colours, merging swapped
colourings at equal sizes. The lists agree. Of these graphs 5,715 have
colour sizes five and six, 27,711 have five and seven, and 36,145 have
six and six.

The [C++ verifier](squarefree_blocks.cpp) tries pairs of locally
commuting generators before larger subgroups. It can try cyclic
relabellings and their reversals to change the order of the search.
It verifies each resulting signed table by all pairs of entries,
checking closure, the character identity and the local commutators.
It recomputes signs from edge counts and checks the reciprocal
convolution on the sum. The verification uses signed 64-bit integers.
Each coefficient is checked to be nonnegative and below $2^{48}$,
so the convolution fits even for the separate tests on fifteen sites
with at most $2^{15}$ terms. The build
below also traps signed overflow throughout the search.

The search is exponential. The theorem is uniform in the coherences,
with no restriction on their arithmetic. For larger blocks, (1) asks
a concrete question independent of any noise model parameters. Does
every bipartite $Q_G$ admit a positive sum of locally commuting signed
subgroups? Even a failure of this stronger property would allow other
product bases.

## Unbounded families of squarefree certificates

The [three-terminal proof](squarefree-bundles.md) groups paths with
the same endpoints into a thirteen-entry table. It handles both
arbitrary multiplicities and common neighbours of all three terminals.

For [four terminals](squarefree-four.md) the exponential generating
function for the unmarked multiplicities becomes a quotient of polynomials
of degree at most two per variable after a change of variables. A positive
recurrence reduces every higher degree to fewer terminals. Extra signed
columns correct negative coefficients in low degrees. Two eleven-site
examples provably require leaving the cone of columns with positive
leading sign.

For [five terminals with arbitrary pairs](squarefree-pairs.md), the
multigraph controls the cuts. A degree-three obstruction to retaining
a marked component in a simple cycle reduces the number of rows.
Only sign reversals on isolated sites are needed.

A [different reduction](squarefree-twins.md) uses arbitrary Pauli
eigenprojectors. For any repeated neighbourhood of size at most
three, two representatives suffice to certify every multiplicity.
With five terminals the reduction applies to every right
neighbourhood. In particular we can mix any five neighbourhoods
with arbitrary multiplicities. The proof accounts separately for
diagonal words and strings of Y and Z operators on the copies.

There are also direct analytic proofs for **all bipartite systems of
internally disjoint paths between two terminals**, including every
even cycle, and **every complete bipartite graph**. This strengthens the physical
tests on [cycles](ring-dephasing.md) and [bicliques](complete-bipartite.md)
to the whole simplex. Use those proofs' triangular columns. To compute
any coordinate in $Q_G$, take the corresponding polynomial coordinate in
$2^n\rho(z)$, divide by $Z_G(z)$ and extract $[z_V]$. The change of
basis is independent of $z$. The identity coordinate is zero since
the original identity coordinate is $Z_G$. For a nonempty $S$ first
factor $z_S$, then set its variables to zero and extract on $V\setminus S$.

**Even cycle.** Use the products over components on proper subsets and
the alternating split on the full cycle. The full coefficient is one.
For a nonempty proper $S$ put $H=G-S$ and $R=H-N(S)$. The baseline is
$[z_{V(H)}] Z_R/Z_H$, with correction $(-1)^{|S|}$ only if $S$ lies in
one color. The logarithm of this ratio keeps precisely the monomials of
$-\log Z_H$ meeting $N(S)$. All are nonnegative. For each component
of $H$ its full squarefree monomial has positive coefficient by
[connected support](signed-log.md) and meets $N(S)$. Multiplying these
terms in the exponential proves the baseline is positive. It is an
integer, so it absorbs the possible correction of minus one.

**Parallel paths.** This includes arbitrary numbers of rings sharing
one edge or a longer path. Take the columns and correction formula
(2) in the [parallel path proof](theta-dephasing.md#the-decomposition),
counting a [direct edge](fused-rings.md) as a complete path whenever
both terminals are present. The exceptional case is a positive even
number of complete paths. Put $H=V\setminus S$, $R=H\setminus N(S)$.
Mark all vertices of $S$. Divide the baseline $Z_R$ and corrections
(after cancelling $z_S$) by $Z_H$ and **extract the terminals first**.

For each nondirect path with interior $X_i$ put $Y_i=X_i\cap H$,
$Y'_i=X_i\cap R$, $D_i=Z_{Y'_i}/Z_{Y_i}$. Write $\alpha_i,\beta_i,
\gamma_i$ for the ratios of first-flipped, last-flipped and twice-flipped
sums to $Z_{Y_i}$, reversing only surviving original ends. Use primes
on $Y'_i$. Set a primed ratio to zero if it flips beside an unselected
terminal whose adjacent interior site is selected. This encodes absence
of that terminal in $R$. Take products $D,A,B,C$ of $D_i,\alpha_i,
\beta_i,\gamma_i$, and similarly for primes. Set $s=-1$ for a direct
edge and $+1$ otherwise. With neither terminal marked the baseline is
$$
 D[xy]\frac{1-xA'-yB'+sxyC'}{1-xA-yB+sxyC}
 =D\big((A-A')(B-B')+(AB-sC)-(A'B'-sC')\big)
 \ge D(A-A')(B-B').
$$
Series comparisons are coefficientwise. All ratios are nonnegative
by the [log expansion](signed-log.md), and restricting the variables
only decreases flip ratios. For $s=1$ expand $AB-C$ using the defects
$\alpha_i\beta_i-\gamma_i$. These vanish on broken interiors and
are unchanged by priming on intact ones. For $m$ intact sites the
[path determinant](theta-dephasing.md#estimates-on-one-path) gives
defect $2^{m+1}z_{X_i}/Z_{X_i}^2$. For $s=-1$ use monotonicity
directly. With just the left terminal marked the baseline is
$D(B-B')$, setting $B'=0$ also when a direct edge removes the right
terminal from $R$. Reflect for the other case. Two marked terminals
give $D$. Corrections already contain all unmarked terminals.

If a path has a mark, counting either terminal, each run of $Y_i$
loses a site in $Y'_i$. Thus $[z_{Y_i}]D_i\ge1$ by the same connected
log argument as for cycles. For a prefix $Pj$ of length $k>0$ between
an unmarked terminal and the first mark, the last site $j$ is lost.
The determinant identity gives
$\alpha_i-\alpha'_i=2^k z_{Pj}/(Z_P Z_{Pj})$.
For length zero the difference is one by convention. Thus multiplying
$D_i$ by the increment still gives full coefficient at least one.
The same applies at the right end, simultaneously when the path
has an internal mark since the two runs are disjoint.

Group (2) by the set of complete paths. A complete path costs one
in absolute value by extraction from $z_{Y_i}/Z_{Y_i}$. An incomplete
path with marks contributes $D_i$ times the primed ratios at the
unmarked ends. Indeed the free sites are $Y'_i$ with signs reversed
beside unmarked terminals. A mark adjacent to an unmarked terminal
forbids this option. A wholly marked path precludes all corrections.
On a path without marks the incomplete option must exclude the full
monomial $-z_{X_i}$ from the doubly flipped sum. The two options
together therefore cost at most the full coefficient of
$\gamma_i+2z_{X_i}/Z_{X_i}\le\alpha_i\beta_i$.

When neither terminal is marked, a nonempty set of internally marked
paths must be complete. Expand both product differences using primed
ratios plus increments. Choose increments on exactly that set in
both expansions. The estimates above cover every cost and distinct
sets use distinct terms. With one marked terminal expand the other
end's difference in the same way, since some nondirect path must
be complete. With both marked a correction requires same-color
terminals and no direct edge. Put $d_i=[z_{Y_i}]D_i\ge1$ and
$e_i=(-1)^{|S\cap X_i|}$ if all marks on this path have the terminal
color, zero otherwise. Baseline plus corrections equals
$(\prod_i(d_i+e_i)+\prod_i(d_i-e_i))/2\ge0$ by even parity.


**Complete bipartite graph.** Use the mixed-support split and notation
$E_C,O_C,F_C$ from the [second proof](complete-bipartite.md#a-second-proof-by-splitting-supports).
On mixed supports the only numerator is $z_S$. On nonempty single-color
supports $S\subseteq L$ the only difficult case is odd size. Put
$U=L\setminus S$. After factoring and deleting $S$, the quotient is
$$
 \frac{F_U-(E_R-1)O_U}{F_U F_R-2O_UO_R}
 =\frac{1}{F_R}\left(1+\frac{Y-X}{1-Y}\right),\quad
 X=(E_R-1)O_U/F_U,\quad Y=2O_UO_R/(F_UF_R).
$$
Here $0\le X\le Y$ coefficientwise, since $O_R/F_R$ contains each
nonconstant squarefree even monomial of $E_R-1$ with coefficient at
least one (choose a singleton in $O_R$). The reciprocal of each
$F_C=\prod_{i\in C}(1-z_i)$ has nonnegative coefficients. This proves
the claim on both colors. Consequently these families can be freely
mixed with small blocks in the simplex theorem and the
[neighborhood theorem](local-separability.md).

[Direct checks](squarefree_families_check.py) eliminate in these prescribed
bases on the five even cycles, 36 bicliques and all 48 multisets
of three or more parallel path lengths through order twelve.
The unbounded conclusions use the proofs above.

## Sampling on a tree of blocks

**Algorithm.** Here the cycle-rank case stops at three.
The path reduction at rank four proves existence separately.
Throughout these block classes the test and, on
acceptance, an exact draw of a product of Pauli eigenstates with
mean projector $\rho(t)$ take linear arithmetic time and space in
the number of vertices and edges. We count comparisons and exact
biased coins at unit cost.

First remove zero-coherence vertices. Draw independent fair computational
bits for them and apply the corresponding local Z gates to the neighbours
of each one after sampling the remaining components. All four block
classes pass to induced blocks.

**Test and allocation.** Apply the
[one-vertex capacity rule](../../Networks/algorithms/separator-budget.md)
from the leaves of the block incidence forest. At a joint $v$, write
the two signed sums as $A_i-xB_i$ in its coherence. Both deletions
must be strictly passing by strict deletion. In that case $B_i$ is
a positive signed deletion value. The maximum passing coherence on
piece $i$ is $A_i/B_i$, since starting at zero the first singularity
must occur at the all-minus value. The one-site marginal of the
signed test precludes values above one. The joined maximum is the
product by the polynomial identity above. Give the leaf block its
maximum and divide the requested coherence by that share for the
remainder. Reject a failed strict deletion on the leaf or a request
above one. An invalid deletion on the other side will also fail
the reduced test by strict deletion, so only the leaf needs scanning.

Test strictness by positivity of successive all-minus prefixes. Each
extension starts strictly passing with the new coherence set to zero
and the affine all-minus value detects a first zero. Allow equality
at the last site of the final block. On the path cores scan terminals
first, then links, keeping terminal membership bits and the last
path bit. Multiply by $-t_i$ at selected sites and $-1$ on selected
edges. Deletions force the corresponding bits to zero. This gives
all prefixes in one pass and $B_i$ by another with neighbour signs
reversed. On three terminals scan hubs individually with the terminal
bits fixed. Use the two colour parities on a biclique. If more than
three vertices have degree above two in a three-terminal block, one
of any four of them is a hub. Try the neighbourhood of each candidate
of degree three as the terminal set and check the remaining paths
and hubs by a linear scan. For four terminals choose any order on the
colour of size four. The same scan works on five terminals with
arbitrary opposite neighbourhoods. For the general five-terminal
sampler use [successive splitting](squarefree-split.md#sampling).

**One basis on the path families.** For the three rank-three
cores, restore deleted sites as isolated marks. Each contributes
$I+K_i$ on its own so the desired coefficient is unchanged when taking
its marked term. On a broken link the complete entries vanish. The two
ends lie in separate segments. An unmarked end with a mark in its
segment has the usual pair $(p,q)$. With no mark it has $p=q\ge0$
since presence and absence give the same flip ratio. At a marked end
use $(1,1)$ with the remaining weight in the common scalar. Other runs
have nonnegative full coefficients by log positivity. Thus these are
exactly cases covered by the [generators with completion suppressed](squarefree-rank3.md).

The [bundle product](squarefree-bundles.md) includes these generators.
Deleting hubs only reduces their number. If a terminal is lost, any
remaining hubs between two surviving terminals behave exactly like
additional length-two paths in the column rule.

On parallel paths the same broken links only require the end pairs
$(1,1)$ and $(1,0)$. The first imposes no condition. The second forces
an unmarked terminal absent in the numerator. Without such a condition
use the proof for the surviving paths. With one, no complete path can
occur. The baseline is $Z_R/Z_H$ with the forced terminals also removed
from $R$, still coefficientwise nonnegative by the logarithm argument.
Deleting a terminal outright gives a forest. The biclique columns
restrict directly to every induced subgraph.

**Sampling columns.** For four terminals and the five-terminal pair family use the
[separate sampling argument](squarefree-four.md#sampling) with the
[sign reversal rule](squarefree-pairs.md#sampling) in the latter case. It permits extra signed columns
whose multiplicities depend on the induced support. In the path and
biclique cases, by (2) the coefficients $c_S(t)$ of the
prescribed columns are nonnegative. The columns have equal trace
$2^n$, so these coefficients are probabilities. On path cores compute
prefix masses by summing

$$
 c_S(t)=\sum_{T\supseteq S}t_T h_{T\setminus S}g(T,S)
$$

over all continuations of the prefix. The three site labels are outside
$T$, in $T\setminus S$ and in $S$. Accumulate the factors $t_i$ and
the signs of $h$ locally. Keep terminal labels and record for each
link whether it is complete, which mark colours occur, whether it is
wholly marked and whether an edge joins the two labels inside $T$.
Such an edge forbids an incomplete link. These flags determine the
[normalized inverse](squarefree-rank3.md) $g$ on the three cores.
On parallel paths keep just the presence and parity of the number of
complete links, the union of their mark colours and whether they are
all wholly marked. A core with both marks and nonmarks gives one
exactly for even positive count and a single mark colour, zero
otherwise. All other allowed cases give one. With three terminals
keep these flags per bundle and count the marked and unmarked hubs
in $T$ separately up to zero, odd and positive even. The column
rule and inverse use only this information. For bicliques use
the [colour-parity sampler](complete-bipartite.md).

The scan gives a product of bounded-size matrices with two choices
per position, according to membership in $S$. Store suffix products
of sums of both choices. With the current prefix product this gives
both next masses in constant time. Internal entries can be signed.
Normalize only the final two prefix masses for the next coin.
On small blocks draw $T$ by (2), then a column by multiplicity.

Draw uniformly in the common local axes subject to the generator
signs. Sample outside Z bits first. On path cores each connected
support component leaves at most four parity checks, solved in
linear time. They stay independent on the component by their X masks.
The column has constant positive eigenvalue on the allowed space.

There is a way to glue these draws without rejection. Join one new
block at a time at $v$. For normalized one-qubit inputs $\psi,\phi$
the squared norm after applying $L$ is
$(1+\langle Z\rangle_\psi\langle Z\rangle_\phi)/2$.
Before joining, average the new block over doing nothing and applying
its stabilizer $K_v$. This leaves the block state unchanged. The
two squared norms sum to one, since the stabilizer reverses the
second Z expectation. Choose the branch with probability equal to
its squared norm and normalize the fused product. In the expectation
the normalization cancels the branch probability, giving twice the
unnormalized fusion of the two mixed states. This is exactly the
normalized joined state by the computational basis rule above with
coherences multiplied. A nonzero fusion of Pauli eigenvectors remains
a Pauli eigenvector, since their amplitudes multiply componentwise.
Only the new block and the shared site are touched. This proves
linear cost given the blocks, counting exact biased tosses as single
operations and excluding rational bit costs.

## Formalization

The reduction, simplex, cut, composition and sampling arguments are written proofs by
Codex. The small-block step uses Python integers and C++17 and the cycle-rank
and three-terminal steps use bounded integer arrays in NumPy.
The four-terminal calculation uses a [C++17 verifier](squarefree-four.md#formalization).
The general linear-time
sampler is a written algorithm. There is no Lean verification.

## Checks

```sh
python3 -B Applications/QuantumChannels/algorithms/squarefree_check.py
python3 -B Applications/QuantumChannels/algorithms/squarefree_families_check.py
python3 -B Applications/QuantumChannels/algorithms/squarefree_rank3.py
python3 -B Applications/QuantumChannels/algorithms/squarefree_rank3_check.py
python3 -B Applications/QuantumChannels/algorithms/squarefree_bundles.py
python3 -B Applications/QuantumChannels/algorithms/squarefree_bundles_check.py
# Optional independent comparison with nauty on PATH
python3 -B Applications/QuantumChannels/algorithms/squarefree_nauty_check.py
```

The run includes the empty graph, one vertex and a single edge.
For orders eleven and twelve install nauty with `geng`, `genbg` and
`labelg` on PATH (the prefix `nauty-` is also accepted). Then run

```sh
cd Applications/QuantumChannels/algorithms
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
    squarefree_blocks.cpp -o /tmp/squarefree_blocks
python3 -B squarefree_blocks.py /tmp/squarefree_blocks
```

See also the [five-terminal calculation](squarefree-pairs.md#formalization).
