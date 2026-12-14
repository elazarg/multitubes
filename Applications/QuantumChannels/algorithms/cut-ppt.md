# A single cut of binary rank at most three

Take any graph state under independent phase flips and split its
qubits into two parties. Let $r$ be the binary rank of the matrix
of crossing edges. This is the rank of **one cut**, distinct from
the width of a [rank decomposition](rank-ppt.md).

**Theorem.** For $r\le3$, positivity under partial transpose (PPT)
on the given cut is equivalent to separability across that cut.
There is no restriction on the size of either party.

At arbitrary rank, both questions reduce exactly to the same two
questions on at most $2^r-1$ sites per party. An [exact algorithm](cut_ppt.py)
decides PPT in $O(n+4^r)$ rational operations with $O(2^r)$ working
rational entries after grouping, in addition to graph processing
and binary elimination. No decomposition tree is needed.

## Equal neighbourhoods

Undo the controlled-Z gates within each party. These commute with
the noise and are local unitaries for the cut. A site with zero
coherence is a classical computational bit controlling local phase
flips on its neighbours. Conditioning on that bit and undoing the
phases gives the smaller graph state. Conversely the original is
a mixture with that classical flag. Thus such sites can be deleted
for either question. Discard isolated sites too.

In each party group sites having the same crossing neighbourhood.
Between two groups the gates form a complete bipartite graph or
there are no gates. Collapse each group $C$ to one qubit with
retained coherence

$$
 \tau_C=\frac{\prod_{i\in C}(1+t_i)-\prod_{i\in C}(1-t_i)}
              {\prod_{i\in C}(1+t_i)+\prod_{i\in C}(1-t_i)}.
$$

Equivalently merge $t,u$ by $(t+u)/(1+tu)$.

**Proof.** For a group numbered $1,\ldots,k$ change computational
coordinates locally within its party,

$$
  (x_1,\ldots,x_k)\longmapsto (p,x_2,\ldots,x_k),
  \qquad p=x_1\oplus\cdots\oplus x_k.
$$

The graph phase between groups depends only on the two parities.
For a phase error $e$ the exponent changes to

$$
 e_1 p+\sum_{j=2}^k(e_j\oplus e_1)x_j \pmod2 .
$$

Thus the remaining qubits are orthogonal X-basis flags for
$e_j\oplus e_1$. Given a flag there are two complementary possible
error words. Write $a,b$ for their original probabilities.
The conditional parity qubit has coherence $(a-b)/(a+b)$.
Groups are independent. Ignore flags of zero probability.

The all-zero flag has positive weight and gives $\tau_C$. Every
other flag gives absolute coherence at most $\tau_C$. For $t_i<1$
the absolute log odds of a complementary pair are at most
$\sum_i \log((1+t_i)/(1-t_i))$, attained by the two constant words.
If some $t_i=1$ the bound is simply one. A sign change is local Z
and reducing the magnitude is extra local dephasing.

The zero flags select the quotient by local projection, which
preserves PPT and separability across the cut. From a passing
quotient, local noise gives every other conditional state. Attach
its product flags and mix with their actual probabilities. This
proves both equivalences. The change of coordinates can entangle
sites within a party, so the conclusion concerns the specified cut.

## Two finite certificates at rank three

Factor the crossing matrix over the binary field as $XY^{\mathsf T}$
with $r$ columns in each factor. After grouping, the row labels on
each side are distinct nonzero binary vectors. The quotient is an
induced subgraph of the bipartite graph $D_r$ whose two colours
are copies of the nonzero vectors, with $x$ joined to $y$ when
$x\cdot y=1$.

For $r\le3$ only $D_3$ and its single-vertex deletions can exceed
twelve vertices. All deletions are isomorphic, since the invertible
maps $x\mapsto Ax$, $y\mapsto A^{-\mathsf T}y$ preserve adjacency
and act transitively on each side, and the sides can be exchanged.
The [two additional checks](squarefree_cut_check.py) verify the
integer squarefree certificates for these graphs. Every smaller
induced graph is covered by the [exhaustive step](squarefree.md).
Consequently a PPT quotient is fully separable. The reduction above
proves the cut theorem.

In particular a smallest independent-noise counterexample to the
fixed-cut assertion would have distinct nonzero neighbourhoods on each side, binary rank
at least four and at least thirteen sites. With five on one side,
[26 opposite sites suffice](#fixing-the-size-of-one-party-instead).
For **full** separability the basis change above does not suffice.
For neighbourhoods of size at most three, or arbitrary right
neighbourhoods on at most five left sites, a
[separate argument](squarefree-twins.md) reduces the Pauli
certificate problem to two representatives per class.

## One graph per rank, even for the thermal conjecture

For every $r\ge1$ the following statements are equivalent.

1. For all bipartite graphs at common coherence and all cuts of
   binary rank at most $r$, PPT implies separability across the cut.
2. The same holds with arbitrary independent coherences.
3. On the single graph $D_r$, with arbitrary independent coherences,
   PPT on its colour cut implies separability across that cut.

The second implies the other two. The third implies the second by
compression and setting unused vertices of $D_r$ to zero coherence.
A lower rank fits by padding labels with zeros.

**Why the first implies the second.** Undo gates within parties
and remove zero-coherence sites. Fix a PPT input with remaining
coherences $t_i>0$. For a small common inverse temperature $s>0$
replace each vertex by $m_i$ independent copies, joining adjacent
classes completely. Give every copy coherence $\tanh s$. The parity
calculation applies to these designated classes even if two classes
have identical neighbourhoods. Their effective coherences are
$u_i=\tanh(m_i s)$. Choose

$$
 m_i=\left\lfloor\operatorname{arctanh}(t_i)/s\right\rfloor
 \quad(t_i<1),\qquad m_i=\lceil s^{-2}\rceil\quad(t_i=1).
$$

For all sufficiently small $s$ these are positive and $u_i\le t_i$
with $u_i\to t_i$. The quotient at $u$ is PPT by further dephasing.
The uniform enlarged graph is PPT by the record argument. Its
crossing matrix repeats rows and columns, preserving rank. Statement
1 makes it separable across the cut. Projecting onto the zero records
gives separability at $u$. The separable set is closed in the fixed
dimension of the quotient, proving the claim at $t$.

Thus if the fixed-cut conjecture fails, thermal counterexamples exist
at **every sufficiently high temperature**, with the graph allowed
to grow. In fact a nontrivial connected PPT counterexample has
$t_i<1$ at all active sites by the edge test. Then fewer than
$\sum_i\operatorname{arctanh}(t_i)/s+1$ copies suffice. This says
nothing about bounded degree. It also does not preserve a bound on
the number of qubits in a party.

## The colouring question also transfers

Fix the number of colours. Consider the following implication on
all properly coloured graphs.

$$
 \text{separable over the colour classes}
 \quad\Longrightarrow\quad
 \text{fully separable}.
$$

The common-coherence and independent-noise versions are equivalent.
Indeed start with a state separable over the colour classes. Delete
zero-coherence sites, using the classical-bit argument in both
directions. Duplicate each remaining vertex within its own colour
as above. The slightly more dephased quotient at $u$ is still separable
over the colours. The other conditional states also have this property.
Attaching their local records, mixing and undoing the parity changes
preserve it, since each group belongs to just one colour. If the
thermal implication holds, the enlarged state is fully separable.

Now the direction of the projection matters. Each copy group projects
to **one** output qubit. On an input product over individual copies
this gives a product over original vertices, possibly of zero weight.
A positive-probability projection of a fully separable enlarged
state therefore leaves a fully separable quotient. Take the limit
as before. This argument does not assert that a fully separable
quotient stays fully separable upon expansion.

The same proof transfers the combined colour-PPT to full-separability
implication for bipartite graphs, at each binary rank bound. A bound
on the rank survives duplication. A bound on a colour size need not.

## Fixing the size of one party instead

With independent noise and at most five left sites, the fixed-cut question is
equivalent to checking a single 31-qubit graph. Take the five sites
and one right site for each of the 26 neighbourhoods of size at
least two. To see sufficiency, merge repeated right sites and take
a smallest counterexample. It has no articulation vertex. Indeed
at a join the maximum passing coherence at the shared site is the
product of the two maxima by the [block calculation](squarefree.md).
Allocate that coherence between the two smaller passing pieces.
The joining map acts within one party and preserves separability
across the cut. Hence a smallest counterexample is two-connected,
and all its right sites have degree at least two. Embed it in the
stated graph by setting unused coherences to zero. This reduction
still leaves a continuum of inputs on that one graph.

The [grouped certificate](squarefree-flow.md) settles this graph
for every input. Thus a smallest counterexample has at least six
sites per party and at least thirteen overall. In fact, after merging
and removing bridges, five remaining sites on one side of each
block suffice. On the crossing graph itself, [successive splitting](squarefree-split.md)
gives full separability when one side has at most five sites, even
before merging.

## Testing at any rank

Work on one connected quotient component with positive coherences.
The [prefix test](rank-ppt.md#why-prefixes-suffice) requires strictly
positive signed sums on proper prefixes and a nonnegative final sum.
Put the left vertices first. Their prefixes are products of $1-t_i$.
Start a table $A$ on the binary $r$-space at the unit mass at zero.
For each left vertex $i$ with row label $x_i$ update simultaneously

$$
 A(k)\gets A(k)-t_i A(k\oplus x_i).
$$

This groups selected subsets by the sum of their labels, with
weight $\prod_{i\text{ selected}}(-t_i)$. For each successive right
vertex $j$ multiply entry $k$ by $1-(-1)^{k\cdot y_j}t_j$. Its two
choices differ by precisely the edge sign from the selected left
vertices. The sum of the table now gives that prefix's signed sum.

Each vertex costs $O(2^r)$ rational operations. Grouping costs
$O(n)$ such operations, and the entire quotient has at most
$2(2^r-1)$ vertices. This proves the claimed bound, excluding
bit costs. The procedure needs no assertion about separability
at rank above three.

## Formalization

Written proof and integer certificates, without Lean formalization.
Compile the [block verifier](squarefree.md#checks) as indicated there.
Run from this directory.

```sh
python3 -B squarefree_cut_check.py /tmp/squarefree_blocks
python3 -B cut_ppt_check.py
```

The first check also tests the flag identity and the extremal sector
on 340 rational inputs. The second compares 1,131 decisions with the
entire partial-transpose spectrum and an independent variable-elimination
solver, then tests an exact threshold on a 100-site complete bipartite
graph.
