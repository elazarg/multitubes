# Shortening a path by two sites

Two adjacent degree-two sites can be removed from any bipartite graph. There are two smaller
problems. Delete the path, or shorten it by two edges. At length
three the shortcut **toggles** the edge between the ends. If that
edge is already present, one problem keeps it and the other
deletes it.

**Theorem.** Suppose $G$ is bipartite and $w,a,v,b$ are distinct
consecutive vertices on a path, with $a,v$ of degree two. Put
$J=G-\{a,v\}$. If $J$ and the graph obtained by toggling $wb$
in $J$ have induced [squarefree Pauli certificates](squarefree.md),
so does $G$.

Thus one may replace edges by arbitrary odd paths in a family
certified under **edge and vertex deletion**. The edge-deletion
condition matters in this argument. Repeatedly apply the theorem
to the first two internal sites, using the block rule for any
hanging tails after deletion. Equivalently, induct on the total
number of new sites over all subgraphs of the original graph.
The same proof allows several internally disjoint odd paths
per original edge, with at most one direct edge.

**Corollary.** The colour partial transpose decides full separability
for independent phase flips whenever every block has at most **four
independent cycles**. All induced squarefree operators have Pauli
product preparations. The [local result](local-separability.md)
at a positive singular threshold follows too.

For any fixed cycle rank $r\ge2$ the universal squarefree question
through that rank reduces to blocks on at most $5(r-1)$ vertices.
The reduction does not need a choice of triangular basis on the paths.

The [cycle rank five proof](cycle-five.md) extends this bound to five.
A [direct reduction](independent-paths.md) shortens odd paths
even when only independent inputs on the smaller graphs are known.

The [weighted contraction](attenuated-paths.md) avoids any
assumption on the original bipartite graph when each edge
becomes an odd path of sufficient length.

## A more general local rule

Let $v$ have precisely two neighbours $a,b$. Write
$H=G-v$, $B=H-\{a,b\}$ and let $A,D$ be the neighbours of
$a,b$ in $B$. Write $\Delta=A\triangle D$. Form $J_*$ from $B$
by adding one qubit $f$ with neighbourhood $\Delta$.

Suppose $H,J_*$ have induced squarefree certificates.
Then $G$ has them too if any of $A,D,\Delta$ has size at most one.
More generally, suppose there are no two disjoint connected
vertex sets in $B$ each meeting $A$ oddly and $D$ evenly,
possibly interchanging $a,b$ first. This again suffices. To see
why it includes the preceding cases, each such set must
meet both $A$ and $\Delta$.

In the path theorem $A=\{w\}$, $H$ is $J$ with a pendant
edge and $J_*$ is the toggled graph after renaming $f$ to $b$.
All the hypotheses of the local rule persist on deleting
vertices of $B$. If one of $a,v,b$ is absent use $H$ or
the block rule at a leaf or isolate. We prove the full operator
statement with all three present.

A [shared contact](hub-reduction.md) also permits two contacts
at one end. This settles every graph with a vertex on all cycles.

## The scalar comparison

Work modulo $z_i^2$ for every vertex. Use $\ge_P$ for
coefficientwise order in the cone of sums of products of
one-qubit Pauli eigenprojectors. Write $Z=Z_B$, let $Z^S$
reverse the variable signs in $S$, and let $\tau_S$ conjugate
by $T_S=\prod_{i\in S}Z_i$ in Pauli notation. Put
$$
 F=\prod_{i\in B}(I+z_iK_i^B)/Z,\qquad
 r=Z^A/Z,\quad s=Z^D/Z,\quad c=Z^\Delta/Z,\quad q=2rs-c .
$$
The ratios have nonnegative coefficients by the
[signed logarithm](signed-log.md). We claim
$$
                  2rsF\ \ge_P\ c\tau_A F.                     \tag{1}
$$
Indeed $r F-\tau_A F=r(F(z)-F(-_A z))\ge_P0$ by the
certificates on $B$. For the scalar inequality separate
$-\log Z$ by parity on $A,D$. Write $u,h,k$ for the exponentials
of twice its parts of parities $10,01,11$, respectively.
Then $r=uk$, $s=hk$, $c=uh$. By connected support and
the disjointness hypothesis, $(u-1)^2=0$. Hence
$$
 2rs-cr=hk\big(1+2u(k-1)\big)\ge0 .
$$
This proves (1). In fact (1) alone suffices for the full
operator given the two smaller certificates.

## Accounting for the three generators

Dress $F$ with the generators of $G$ on $B$ and call the
result $F_0$. On the computational bits $i,j$ of $a,b$
it has block $F_{ij}=\tau_A^i\tau_D^j F$.
The three remaining generators are
$$
 P=X_v Z_a Z_b,\qquad U=X_a Z_v T_A,\qquad V=X_b Z_v T_D.
$$
Since
$$
 Z_G/Z=1-z_a r-z_b s+z_a z_b c
             -z_v(1+z_a r+z_b s+z_a z_b c),
$$
the coefficient of $z_v z_a z_b$ in the graph quotient is
$$
 \big(q+8rs+qP+(3+P)(sU+rV)+(1+P)UV\big)F_0 .                 \tag{2}
$$
Scalar terms multiply identity. Take twice
$(q+sU+rV+UV)F_0$ from $H$, conditioning on the bit at $v$.
Also take
$$
 s\big((r+U)+(r+PU)\big)F_0
 +r\big((s+V)+(s+PV)\big)F_0 .
$$
The first bracket starts with the coefficient for $B+a$,
conditioned on the outside bits. For the second term of the
bracket rotate $X_a$ to $Y_a$ about $Z_a$ and $Z_v$ to $Y_v$,
with the additional sign of $Z_b$ fixed by its computational
bit. This works since $PU=Y_vY_aZ_bT_A$, $F_0$ is diagonal
at $a,b$ and the first bracket is diagonal at $b$. Exchange
$a,b$ for the other bracket.

What remains of (2) is
$$
                  (q+2c+qP+(P-1)UV)F_0 .                     \tag{3}
$$
At fixed eigenvalue $x$ of $X_v$, divide by two and group
the bits by the sign of $P=xZ_a Z_b$. The positive sector
is diagonal with entries $2rs F_{ij}$. The negative sector
has diagonal entries $c F_{ij}$ and the flip to the complementary
pair of bits acts on the input block by $-T_\Delta F_{ij}$.

## Returning a logical qubit to two separate sites

Choose $e$ so $x(-1)^e=-1$. Label the negative sector by
$(i,j)=(j\oplus e,j)$. This entire sector is the coefficient
of $z_f$ in the quotient on $J_*$, with conjugation by
$T_A^e$ on $B$ and by $Z_f$ at $f$. Indeed the dressed
background has blocks $F_{j\oplus e,j}$ and the generator
at $f$ before the sign reversal is $X_f T_\Delta$.

For each one-qubit projector at $f$, insert its matrix on
the negative sector and put its diagonal on the positive
sector in the same order of $j$. This map takes every Pauli
eigenprojector to a product mixture. A computational projector
goes to $I_a\otimes |j\rangle\langle j|_b$. For a projector
$(I\pm W)/2$, $W=X,Y$, the image is
$$
 \tfrac12(I\pm X_a W_b\Pi),\qquad
 \Pi=(I+(-1)^e Z_a Z_b)/2 .
$$
This is the average of $(I\pm X_a W_b)/2$ and
$(I\pm(-1)^e X_a W_b Z_a Z_b)/2$. Each Pauli string is
Hermitian and diagonal in a product basis.

Thus on the positive sector the preparation uses
$c F_{i\oplus1,j}$ at $(i,j)$. Conjugating (1) by the local
signs of that block pays for it from $2rs F_{ij}$ and leaves
a product mixture on $B$. Condition on the computational bits
to insert the remainder. Both values of $x$ now give product
preparations, proving (3) and the theorem.

The [choice-of-mark reduction](mark-choice.md#induction-with-arbitrary-axes)
also uses this lift on arbitrary one-qubit projectors. Local
diagonal filtering on the second site reduces it to the $X$ case.

## Four independent cycles

Take a smallest failing full squarefree operator among graphs
with cycle rank at most $r$, counting the sum over components.
By the block rule it is two-connected. It cannot have adjacent
degree-two sites. In the path theorem both smaller graphs have
cycle rank at most the original one, since suppressing the two
sites preserves the rank before cancelling a possible pair of
parallel edges. All their induced subgraphs are smaller too.

If there are $t$ sites of degree above two, suppress the
degree-two sites. A loop would give a cut vertex. In the
resulting multigraph $t\le 2r-2$ by the degree sum, and there
are at most $t+r-1$ links. Each has at most one internal site,
giving $n\le 5(r-1)$. Cycles themselves have already been excluded.

For $r=4$ only $n\ge13$ needs checking by the
[twelve-site result](squarefree.md). Thus $t=6$ and the
multigraph is cubic with nine links. Same-colour links must have
one internal site and opposite-colour links must be direct.
At most two can be direct. If both colours occur on the six
junctions there are at least two direct links by absence of
bridges, and the number has the parity of the smaller colour
class by cubicity. The split must therefore be two against four.

Enumerate loopless cubic multigraphs on six labelled vertices
by choosing the multiset of remaining contacts of the first
unsatisfied vertex. Discard negative degrees. Identify permutations
preserving the two classes, expand each same-colour link once,
and reject repeated direct edges and failures of connectivity
after a vertex deletion. The two-against-four case leaves three
blocks on thirteen sites and the monochromatic case five on
fifteen sites. All eight pass the direct integer verifier.
This proves the corollary by the simplex expansion and gluing.

## Formalization

Written reduction and computer-assisted corollary without Lean
formalization. The [checker](path_reduction_check.py) tests (2)
on 32,768 stabilizer coefficients for 256 labelled cases on seven
vertices, the parity sectors of (3) and the two transverse Pauli
axes. It enumerates the eight residual blocks and calls the
[integer verifier](squarefree_blocks.cpp), which checks the signed
columns and reciprocal convolution. Run with assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all squarefree_blocks.cpp -o /tmp/path_blocks
python3 -B path_reduction_check.py /tmp/path_blocks
```
