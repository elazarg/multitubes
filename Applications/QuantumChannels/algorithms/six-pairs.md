# Six terminals with pairs and one larger neighbourhood

**Theorem.** On six left sites allow any right neighbourhoods of
size at most two and at most one distinct neighbourhood of size
three or more. All multiplicities are arbitrary. Under independent
phase flips, positivity of the partial transpose on the left is
equivalent to full separability. Passing states admit preparations
over one-qubit Pauli eigenstates. At a connected singular threshold
with positive coherences the same test decides full separability
in a neighbourhood among arbitrary states.

For instance, one can take the incidence graph of any multigraph
on six vertices and add any number of sites adjacent to all six.
The largest core before repetitions has sixteen right sites. The
key issue is that deleting a terminal can create a repeated pair
even if the initial core has no repetitions.

The [simultaneous split proof](incidence-split.md) removes the
six-terminal restriction for a single larger site. Joint substitution
then allows repetitions through ten terminals or when the larger
neighbourhood has at most seven vertices.

The [mask comparison](three-extra.md) now permits three distinct
larger neighbourhoods with arbitrary repetitions on six terminals.

## Deletions

Keep one right site for each distinct neighbourhood of size at
least two. We show that every induced subgraph of this core has
a squarefree Pauli certificate. This proves the theorem by
[joint substitution](joint-substitution.md), using unions on
the right to restore multiplicities and attaching leaves and
isolates by the [block rule](squarefree.md). The induced certificates
also allow arbitrary marked expressions at the right sites.

With four or fewer terminals use the
[four-terminal theorem](squarefree-four.md). With five, discard
leaves and isolates. There is at most one site in addition to the
distinct pairs. Up to nine right sites the
[five-terminal calculation](squarefree-layers.md) includes
repeated neighbourhoods. From ten sites on, at least nine of the
ten pairs have dedicated sites. The [one-missing-pair theorem](missing-pair.md)
applies even if the additional site repeats a pair.

With six terminals decompose into blocks. A block is induced on
its vertices, so those with fewer terminals are covered above.
Use the [twelve-site calculation](squarefree.md) for up to six
right sites. A two-connected block using all six terminals and
more right sites has distinct pairs and possibly one larger site.
It is one of the cases below.

## Block certificates

Fix the larger site to be absent or adjacent to the first
$h=3,4,5,6$ terminals. For each choice take all fifteen-bit masks
of pairs modulo terminal permutations preserving the larger site.
The orbits must be disjoint and exhaust all $2^{15}$ masks for
each choice. Retain blocks of order above twelve by checking
connectivity after each single deletion. Every remaining right
site has a surviving neighbour, so reachability among the left
sites suffices.

| Right sites | Blocks | Grouped | Direct |
|---:|---:|---:|---:|
| 7 | 134 | 22 | 112 |
| 8 | 298 | 177 | 121 |
| 9 | 421 | 354 | 67 |
| 10 | 408 | 394 | 14 |
| 11 | 291 | 291 | 0 |
| 12 | 165 | 165 | 0 |
| 13 | 75 | 75 | 0 |
| 14 | 27 | 27 | 0 |
| 15 | 10 | 10 | 0 |
| 16 | 4 | 4 | 0 |
| Total | 1,833 | 1,519 | 314 |

The [grouped calculation](squarefree-flow.md#the-calculation)
works verbatim with 64 left masks and up to 203 partitions per
mask. Its sign, transfer and local commutation identities are
independent of the number of terminals. Success of the allocation
is checked on each graph. For the remaining 314 blocks use the
[direct calculation](squarefree.md#a-finite-certificate-and-how-to-find-it)
on at most sixteen vertices. Check positive weights, subgroup closure,
the signs, local commutation, and the reciprocal convolution of the
summed coefficients on every subset. All 314 pass in their original
order, with 146 using additional columns.

This gives all the required induced certificates. It leaves open
six-terminal cores with several larger neighbourhoods in general.

## Formalization

Computer-assisted proof without Lean formalization. Run the
[orbit enumeration](six_pairs_check.py) with assertions enabled
on a BMI2 machine. The [grouped checker](squarefree_flow.cpp)
uses signed 128-bit coefficients in six-terminal mode. Both it
and the [direct checker](squarefree_blocks.cpp) run with fatal
signed overflow checks.

```sh
flags="-std=c++17 -O3 -mbmi2 -Wall -Wextra -Werror -fsanitize=signed-integer-overflow -fno-sanitize-recover=all"
g++ $flags -DFLOW_SIX squarefree_flow.cpp -o /tmp/flow6
g++ $flags squarefree_blocks.cpp -o /tmp/blocks16
python3 -B six_pairs_check.py /tmp/flow6 /tmp/blocks16
```
