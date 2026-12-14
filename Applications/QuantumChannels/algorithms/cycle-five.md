# Five independent cycles

**Theorem.** Every bipartite graph of cycle rank at most five
has a squarefree Pauli preparation on every induced subgraph.
Consequently, for independent phase flips the colour partial
transpose decides full separability if each block has cycle
rank at most five. The [local conclusion](local-separability.md)
at connected positive singular thresholds holds as well.

**Proof.** Take a smallest graph of cycle rank at most five
failing the full squarefree preparation. By the [block rule](squarefree.md)
it is two-connected. It has at least thirteen vertices, and
by the [squarefree path rule](path-reduction.md) it has no
adjacent degree-two sites. By the [three-site theorem](three-extra.md) it has at
least four sites of degree above two in each colour. The sum of
the excesses of the degrees over two is at most eight. Hence
there are exactly four such sites per colour, all of degree three.

Suppress the degree-two sites. The resulting cubic multigraph
has eight vertices and twelve links. It is loopless and survives
deletion of any vertex. Each link between colours is direct and
has multiplicity one. Each link within a colour has one interior
vertex. If $d$ links are direct, the expanded graph has $20-d$
vertices. Thus $d\le7$. Counting the twelve incidences in one
colour shows that $d$ is even, and connectivity gives $d>0$.

Enumerate the multiset of remaining neighbours of the first
vertex of positive residual degree. Recurse on the remaining
degrees, rejecting repeated direct links and negative degrees.
Test connectivity after every single deletion. For $d=2,4,6$
this gives respectively 1,800, 14,184 and 22,896 labelled
multigraphs. Permute the four vertices of each colour and
allow interchange of the two colours. The three counts reduce
to 6, 26 and 35 representatives. Expand the internal links.
The [integer verifier](squarefree_blocks.cpp) certifies all
67 graphs, using additional signed columns on 19 of them.
It checks each character and each local commutator, then the
reciprocal convolution on the sum. This contradicts the
choice of graph. The simplex expansion and joining the spans
give both assertions for arbitrary trees of these blocks. $\square$

In particular every bipartite block of maximum degree three
with at most eight degree-three vertices is covered, however
long the paths between them.

## Formalization

Written proof with a finite verification step, without Lean
formalization. The [enumerator](cycle_five_check.py) checks
that the orbits are disjoint and account for every labelled
input. Build the verifier with space for 18 vertices.

```sh
cd Applications/QuantumChannels/algorithms
g++ -std=c++17 -O3 -Wall -Wextra -Werror -DRANK_FIVE \
    -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
    squarefree_blocks.cpp -o /tmp/five_blocks
python3 -B cycle_five_check.py /tmp/five_blocks
```
