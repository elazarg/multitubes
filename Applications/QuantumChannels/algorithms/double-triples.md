# The whole squarefree simplex through binary rank three

Let the matrix between the two colours of a bipartite graph $G$
have rank at most three over $\mathbb F_2$. Write $K_S$ for its
stabilizer words, $h_S=(-1)^{|S|+e(S)}$, and let
$$
 \rho=2^{-|V|}\sum_{S\subseteq V} p_S K_S,\qquad
 p_\varnothing=1.
$$

**Theorem.** There is a mixture of single-qubit Pauli products
giving $\rho$ whenever
$$
        \sum_{U\subseteq V-T} h_U p_{T\cup U}\ge0
                                      \qquad(T\subseteq V).
$$
Equivalently every induced subgraph of every such graph has a
squarefree Pauli certificate.

This is a statement about correlated phase errors. It places
no bound on the number of physical sites. The
[rank-four result](dot-four.md) already covers independent noise
through rank four. The inequalities here are sufficient for
full separability. They need not hold for all separable inputs
or for all fully PPT correlated inputs.

For a concrete difference, on an edge take $p_1=p_2=p_{12}=1/3$.
Independence would require $p_{12}=1/9$. In fact this is an
extreme point of the simplex and so cannot even be a mixture
of independent inputs passing the colour test. The
[simplex formula](squarefree.md#a-simplex-that-also-covers-correlated-noise)
gives both the extremality and the equivalence of the two
statements in the theorem.

At rank four [a local copying argument](type-payments.md) reduces
the analogous assertion to one 60-site graph and its restrictions.
That larger calculation remains open.

## The 28-site graph

By a rank factorization assign to each vertex a binary triple.
An edge between opposite colours means their dot product is one.
Zero labels give isolates. Replacing a repeated nonzero triple
by two representatives preserves the squarefree property in
both directions by the [neighbour type theorem](neighbour-types.md).
Indeed the opposite neighbours occupy at most four types, one
for each solution to a nonzero linear equation on three bits.
The argument works with classes already restored on the other
side. At every stage all vertices of one label remain twins.

Thus the required graph has two copies of each of the seven
nonzero triples on each side. Check every restriction of it.
An empty graph or a single isolate is immediate. A leaf or
isolate reduces to a smaller restriction by the
[block rule](squarefree.md#what-holds-at-every-size).

## Integer verification

Use the [binary dot product verifier](dot_four.cpp) with
`DOUBLE_TRIPLES` defined. Here is how the calculation differs
from the [rank-four verification](dot-four.md#how-to-find-the-columns).

* Each side uses seven low bits for the first copies and seven
  higher bits for the second copies. An induced set is specified
  up to exchanges of twins by counts in $\{0,1,2\}$. A count
  of one uses the low copy. The two sides still start at bits
  zero and fifteen.
* In addition to twin exchanges act by the 168 invertible
  binary matrices of size three on the left and their inverse
  transposes on the right. The verifier checks these permutations,
  their inverses and adjacency. Reduce the left counts first,
  then the right counts under the stabilizer of the left. For
  graph enumeration also identify the two colour orders.
* For stabilizer words restrict to the linear maps preserving
  both retained count vectors. For each selection multiply its
  count orbit size by two for each doubled label with one
  selected member. This gives the exact number of physical
  labels in its orbit. Check that the sum is $2^{|V|}$.
  Independently count the orbits by Burnside's formula. For
  each linear map multiply $1+n$ over cycles of occupied labels
  with retained count $n$. A fixed selection has constant count
  around each cycle. Average over the stabilizer.
* In the reciprocal calculation remove a nonempty left subset
  with its actual labelled multiplicity, taking the xor of its
  triples. Both copies have the same label, so the right factor
  is still the product of $1+2z_j$ over sites having dot product
  one with that xor. The resulting reciprocal is checked by
  direct convolution through order eleven and by colour exchange
  on all supports.
* On each induced graph the target at a word $T$ is the
  reciprocal coefficient at its complement. Work with totals
  over the word orbits. A column is a signed subgroup of
  stabilizers commuting at every individual qubit, hence a
  positive multiple of a projector diagonal in a product basis.
  The verifier checks local commutation and the sign character,
  eliminates from the top down, then replays the columns from
  the bottom up with nonnegative integer multiplicities. Equality
  of totals suffices since we can average each column over the
  same group of automorphisms.

There are 11,511 nonempty graph representatives of minimum degree
at least two after colour exchange, with 226,294,168 word orbits
in total. Of these graphs 3,478 need extra columns in the chosen
basis. The first search handles 11,323 graphs and the extended
search the other 188. The full 28-site graph has 36,279 word
orbits and reciprocal coefficient 936624742810347116972190529.
No smaller-order graph enumeration is assumed.

## Formalization

Computer-assisted proof without Lean formalization. From this
directory, with assertions and overflow traps enabled, run

```sh
g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra \
  -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
  -DDOUBLE_TRIPLES dot_four.cpp -o /tmp/double_triples
OMP_NUM_THREADS=4 /tmp/double_triples > /tmp/double_triples.out
```

The required exit code is zero and the summary is
`11511 cases, 0 unresolved`. The rows give order, vertex mask,
number of word orbits, number of extra columns, success bit and
zero-based trial. The unflagged build retains the rank-four test.
