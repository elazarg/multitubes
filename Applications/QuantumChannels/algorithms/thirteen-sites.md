# Every bipartite graph through thirteen sites

**Theorem.** Every bipartite graph with at most thirteen sites
has an integer Pauli certificate for its full
[squarefree operator](squarefree.md). Consequently the full
simplex is separable. For independent phase noise the colour
transpose decides full separability. Both the independent-noise
equivalence and its [local version](local-separability.md) at
connected positive singular thresholds extend to arbitrary
graphs built by joining these bipartite blocks at cut vertices.

There is no sampling of noise parameters here. Each certificate
works for all rates at once, including singular inputs. In
particular a smallest counterexample to the independent-noise
conjecture must be a block with at least fourteen sites.

## Which graphs need checking?

By the twelve-site result and the block rule it suffices to
treat connected thirteen-site graphs of minimum degree two.
At most four terminals on one side are covered by the
[four-terminal theorem](squarefree-four.md). With five terminals,
capping every opposite multiplicity at two leaves at most eight
opposite sites. Apply the [five-terminal calculation](squarefree-layers.md)
and the [two-copy rule](squarefree-twins.md).

This leaves six terminals and seven opposite sites. Generate
connected graphs of minimum degree two with these prescribed
colour sizes using nauty genbg. The sizes differ and connected
graphs have a unique bipartition up to exchange. Here are the
counts and the number of graphs for which the checker used
signed columns beyond its initial triangular basis.

| Opposite neighbourhoods | Graphs verified | Extra columns used |
|---|---:|---:|
| All distinct | 354,375 | 27,937 |
| Some repeated | 351,826 | 31,757 |
| Total | 706,201 | 59,694 |

As a consequence of the distinct case alone, six terminals may
face arbitrarily many opposite vertices with up to seven distinct
neighbourhoods of size at least two. Restore each multiplicity by
the [substitution theorem](joint-substitution.md), then attach
leaves and isolates. This last argument concerns independent noise.
The direct check with repetitions also proves the simplex result
at order thirteen.

## Independent count

The seven opposite neighbourhoods form a multiset on the 57 masks
of size at least two. For each permutation of six terminals, fixed
multisets use a constant multiplicity on each orbit of masks.
For a partition of the terminals allow only masks contained in
a single part. Process the allowed whole orbits successively,
tracking the number of sites used and the six degrees capped at
two. Only final size seven with every degree two counts. Restrict
multiplicities to zero and one to count the distinct case.

Sum over partitions into $k$ parts with weights
$(-1)^{k-1}(k-1)!$. Indeed a family with $c$ connected components
contributes once for each partition of those components. The sum
of weights is $[x](x^c)$ by the falling factorial expansion,
so only connected families survive. The partitions need not
be invariant under the permutation. Average these sums over
permutations by Burnside's lemma. The eleven conjugacy classes
give both counts above independently of graph generation.

## Certificate verification

Use the [partition identity and induced-support cache](squarefree-layers.md#reusing-certificates-across-the-layer)
with six terminals. There are 877 partitions over all subsets.
The sum of absolute partition weights for any one subset is at
most 4,683. The product bound is $4683\cdot13^7<2^{39}$.
Each column must be a signed subgroup with locally commuting
Pauli words and a positive integer multiplicity. Compare the sum
against the partition formula at all 8,192 supports. No relabelling
was needed. On the first 64 graphs in each row additionally
regenerate the signs, check the groups without reusing validation
and check the direct reciprocal convolution on all supports.

## Formalization

Computer-assisted proof without Lean formalization. From this
directory run the [driver](squarefree_six.py) with nauty genbg
on the path, using the [integer checker](squarefree_blocks.cpp).
Without the binary argument it just runs the independent count.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -DSIX_TERMINALS \
  -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
  squarefree_blocks.cpp -o /tmp/squarefree_six
python3 -B squarefree_six.py /tmp/squarefree_six --jobs 3
```
