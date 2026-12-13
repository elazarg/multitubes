# Checking the capped five-terminal graphs

[Two representatives per neighbourhood](squarefree-twins.md) suffice
for the squarefree certificate. Write $m_D$ for the number of right
sites of type $D$ and put
$$
 k=\sum_{|D|\ge 2}\min(2,m_D).
$$
Leaves and isolates are handled by the block argument. In particular
the right side may be much larger than $k$.

**Theorem.** If $k\le10$, PPT on the five terminals is equivalent
to full separability for arbitrary independent dephasing. In particular
this covers every subgraph of $K_{5,10}$. For instance one can take a
pentagon of pairs, one of its edges repeated arbitrarily often,
and four distinct four-element sets. The capped count is ten.

For $k\le7$ use the twelve-site theorem after capping. With at
most five types use the [earlier computation](squarefree-twins.md#formalization).
At ten take just the families with ten distinct types. The other
cases at ten follow from the [one-site split](squarefree-split.md).
The remaining representatives for the certificate test are counted below. Every one has
a verified integer decomposition of its squarefree operator into
locally commuting Pauli columns.

| Capped sites $k$ | 6 types | 7 types | 8 types | 9 types | 10 types | Total |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 29,269 | 40,764 | 14,742 | | | 84,775 |
| 9 | 39,579 | 119,521 | 110,714 | 28,963 | | 298,777 |
| 10 | | | | | 48,469 | 48,469 |

Deleting a right site cannot increase $k$. Deleting a terminal
leaves at most four. Thus we have all induced certificates and
can restore repetitions up to capped count nine. Use the
[simplex](squarefree.md) to pass to all noise levels. When $k=10$
and some type repeats, reduce that one type to one representative.
Now $k=9$, so this graph is certified. Split the chosen representative
last, which proves the independent-noise assertion. This covers
854,939 orbits with six to nine types at $k=10$ in a single step,
using the same degree filter as the table. This last step
also covers $k=11$ with ten types, by splitting from ten distinct
types. A failure must have capped count at least eleven.
A failure of the [fixed-cut implication](cut-ppt.md) with five
sites on one side needs **eleven distinct** nontrivial neighbourhoods,
since for that question we can keep one representative per type.

## The search space

There are 26 possible neighbourhoods of size at least two on five
terminals. Keep only families in which every terminal has degree at
least two. Removing a lower-degree terminal leaves a four-terminal
graph, and we can restore its possible bridge. There are **21,284,415,873**
remaining capped families up to terminal permutations. This counts
families before other reductions such as splitting at articulation
sites. It includes all sizes, even those already settled.

Here are two independent ways to count a layer of fixed $k$ and
number $s$ of distinct types.

* Choose the set of types, then the subset to be doubled. The
  [enumerator](squarefree_layers.py) minimizes the first mask over
  all 120 terminal permutations and the second under the stabilizer
  of the first. The product of the two orbit sizes counts the labelled
  families represented. Before filtering the terminal degrees, the
  sum must equal $\binom{26}s\binom{s}{k-s}$.
* For a permutation of the terminals, each cycle of its action
  on the types has constant multiplicity in a fixed family.
  The [independent count](squarefree_layer_counts.py) adds cycles
  one at a time with multiplicities zero, one and two. It tracks
  $k,s$ and the five terminal degrees capped at two. Retain the
  all-two degree vector and average over permutations by Burnside's
  lemma. Only the seven conjugacy classes need separate evaluations.

## Reusing certificates across the layer

Take a left subset $A$ and a right subset $B$. Write $d_j(\pi)$ for
the number of blocks of a partition $\pi$ of $A$ meeting the
neighbourhood of $j$ oddly. The [block verifier](squarefree_blocks.cpp)
in its five-terminal mode computes the reciprocal coefficients by
$$
 b(A\cup B)=\sum_{\pi\vdash A}(-1)^{|A|+|\pi|}|\pi|!
                     \prod_{j\in B}(1+2d_j(\pi)).
$$
Indeed factor $\prod_{j\in B}(1-z_j)$ out of the signed polynomial.
A selected left block contributes $1+2z_j$ where it meets the
neighbourhood oddly in the squarefree ring. The geometric series
for the reciprocal orders the left blocks, with the displayed sign.
The inverse of the factored product gives the additional one at each
right site. This is the partition calculation used by the sampler.

There are 203 partitions over all subsets of the five terminals.
For each one, successively double the table of products by appending
one right site at a time. Thus the full coefficient table costs
$O(203\cdot 2^k)$ arithmetic operations per graph. This bound
concerns the target coefficients alone. It excludes finding the
signed columns. Absolute partition weights at a fixed left subset
sum to at most 541, and $541\cdot11^{10}<2^{44}$.

Within a batch, sort the families lexicographically. Retain the
triangular column and its inverse on a support if no edge internal
to the support changed. For a left mask $A$ compute the union of the
changes in its rows by a subset recurrence. A support with right
part $B$ needs rebuilding precisely when $B$ meets that union.
Every decision in constructing its column involves only induced
edges, and its inverse uses only smaller supports. The character
and commutator checks are reusable too. All stabilizers in the
column have X masks inside the support, so exterior sites use
only identity or Z. The verifier checks that containment before
caching a column. Additional signed columns are checked afresh.
The total signed coefficients must match the partition formula
on every support of every graph. If a search needs relabelling,
the program resets the cache and uses the direct convolution
test on the relabelled graph.

## Formalization

Written proof and integer computation without Lean formalization.
Build the checker with assertions and signed overflow detection.
Run from this directory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=signed-integer-overflow \
  -fno-sanitize-recover=all squarefree_blocks.cpp -o /tmp/squarefree_blocks
python3 -B squarefree_layer_counts.py
python3 -B squarefree_layers.py /tmp/squarefree_blocks
```

For the first 64 graphs in each of the eight table entries the
driver uses `--audit-five`. It rechecks all groups and independently
tests the signed reciprocal convolution on the summed coefficients,
in addition to the partition calculation. This compares
$64(3\cdot2^{13}+4\cdot2^{14}+2^{15})=7{,}864{,}320$ coefficients.
The driver also checks the orbit totals against the independent
permutation calculation. The proof uses all 432,021 checks.
Some cases also occur in the earlier table for pairs and triples.
