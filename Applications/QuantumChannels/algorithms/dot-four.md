# Full separability through binary rank four

**Theorem.** Let the matrix between the colours of a bipartite
graph have rank at most four over $\mathbb F_2$. Under independent
phase flips at arbitrary individual coherences in $[0,1]$,
positivity after transposing one colour is equivalent to full
separability. A preparation by Pauli products suffices.
At connected positive singular thresholds with an edge the test
also decides full separability throughout a neighbourhood of
arbitrary density matrices.

In particular, start with any rank-three graph, choose arbitrary
subsets on opposite sides and toggle every edge of the rectangle
between them. The theorem still applies, since the matrix changes by
one outer product. The subsets can cut across all the old classes
of identical neighbourhoods. Neither the number of changed edges
nor the number of qubits is bounded.

The result uses the [double contact theorem](double-contacts.md).
Recall that the two colours of $D_4$ are the fifteen nonzero binary
vectors of length four with adjacency given by dot product one.
The rank factorization, the degree eight and the four common
neighbours of each pair on one side reduce the proof to the
following finite statement. This reduction restores arbitrary
multiplicities on **both** sides. It also allows arbitrary marked
expressions in place of the labels, which can give larger ranks.

**Finite statement.** Every induced subgraph of $D_4$ has a
squarefree Pauli certificate.

At binary rank three the [doubled graph calculation](double-triples.md)
certifies the entire squarefree simplex, including correlated errors.

## Which coefficients are checked?

Use subsets also as binary indicator vectors, adding by symmetric
difference. For $S$ a set of labels let $e(S)$ count induced edges,
$h(S)=(-1)^{|S|+e(S)}$ and $K_S$ be the product of the graph
stabilizers on $S$. With $z_i^2=0$, write
$$
 Z=\sum_S h(S)z_S,\qquad b(S)=[z_S]1/Z.
$$
By restriction there is one table $b$ for all induced graphs.
On vertex set $V$, a certificate must prepare exactly
$$
                   Q_V=\sum_{T\subseteq V} b(V-T) K_T .
$$
All stabilizers in this display are taken on $V$. We construct
a nonnegative sum of columns. Each column is
$\sum_{T\in L}\chi(T)K_T$ with $L$ a binary subspace, $\chi$
a sign character, and all the stabilizers commuting at every
individual qubit. This is a positive multiple of the projector
onto joint eigenspaces, diagonal in a product of Pauli bases.
Local commutation on labels $S,T$ is the mask equality
$$
               S\cap O(T)=T\cap O(S),
$$
where $O$ gives the sites with an odd number of neighbours in its
argument. Indeed the two local Pauli coordinates are the membership
bit and the odd-neighbour bit. Thus a column supported on a set
remains valid inside every larger induced graph. At the extra sites
only diagonal letters occur.

## One reciprocal for the entire calculation

The group $\mathrm{GL}(4,2)$ of order 20,160 acts on the two label
sets by $A$ and $A^{-\mathsf T}$. This preserves all dot products.
There are 46 orbits of left subsets. For each representative $X$,
keep a polynomial $b_X=[z_X]1/Z$ on the right variables.
If $\lambda(S)$ is the xor of the left labels in $S$, define
$P_x=\prod_{y:\,x\cdot y=1}(1+2z_y)$ on the right. Then
$$
 b_\varnothing=\prod_y(1+z_y),\qquad
 b_X=\sum_{\varnothing\ne S\subseteq X}
             (-1)^{|S|+1}P_{\lambda(S)} b_{X-S}.
$$
Indeed the left coefficient of $Z$ at $S$ divided by that at the
empty set is $(-1)^{|S|}P_{\lambda(S)}$, since
$(1+z_y)/(1-z_y)=1+2z_y$. The display follows by multiplication
with the reciprocal. Store the sixteen products $P_x b_X$ after
each row. To look up a nonrepresentative row, apply a transporter
to its left set and the same group element to the other labels.
The calculation gives
$$
             b(V(D_4))=149530180042639590126475531681.
$$
The verifier also checks the colour exchange symmetry of every entry
up to orbits, and the convolution with $Z$ directly through size eleven.

## Two different symmetry reductions

First enumerate the induced graphs $V$. For each representative left
set reduce the right set by its left stabilizer, meaning the subgroup
fixing the left set as a whole. Keep the smaller of the resulting
mask and the canonical mask of its colour exchange. There are
80,104 classes before exchange. Through thirteen sites use the
[small graph result](thirteen-sites.md). A site of degree zero or one
reduces to a smaller induced graph by the [block rule](squarefree.md).
This leaves the middle column below.

Second fix a remaining $V$ and let $H$ be its setwise stabilizer
in the group without colour exchange. Use the same two-stage
enumeration under $H$ on all $T\subseteq V$. The last column counts
these orbits, summed over $V$. An independent check uses Burnside's
formula $|H|^{-1}\sum_{g\in H}2^{c_V(g)}$, with $c_V(g)$ the number
of permutation cycles on $V$. A fixed subset is a union of cycles.

| Sites | Induced graphs to check | Orbits of stabilizer labels |
|---:|---:|---:|
| 14 | 3,164 | 39,185,212 |
| 15 | 3,847 | 95,486,554 |
| 16 | 4,151 | 203,847,077 |
| 17 | 3,721 | 355,459,686 |
| 18 | 3,017 | 550,003,844 |
| 19 | 2,056 | 700,601,248 |
| 20 | 1,310 | 807,365,584 |
| 21 | 708 | 751,341,360 |
| 22 | 376 | 657,593,504 |
| 23 | 166 | 430,716,480 |
| 24 | 81 | 295,156,740 |
| 25 | 31 | 121,904,144 |
| 26 | 15 | 61,967,280 |
| 27 | 5 | 14,353,432 |
| 28 | 3 | 4,843,456 |
| 29 | 1 | 483,072 |
| 30 | 1 | 80,104 |
| **Total** | **22,653** | **5,090,388,777** |

Store **totals** in these coordinates. The target on an orbit
$\mathcal O$ is $|\mathcal O| b(V-T)$ for any member $T$.
For each column add the signs of its labels in that orbit. This
is exactly the orbit total of the column averaged uniformly over
$H$. The average is a positive mixture of valid columns. Since
the target is invariant, equality of totals gives equality at
every label. This avoids division in the entire search.

## How to find the columns

The [verifier](dot_four.cpp) constructs one triangular column per
label orbit with coefficient one on the representative and all
other entries on proper subsets. It uses the component and
articulation rules of the [small block search](squarefree_blocks.cpp).
On a remaining block $S$ with $h(S)=-1$ use $I+K_S$. For positive
sign split $S$ into two nonempty sets $A,B$ with even crossing
degrees and use
$$
                 (I-h(A)K_A)(I-h(B)K_B).
$$
The binary Laplacian kernel lists the splits. Prefer two positive
signs and within that choice maximize the size of the smaller part.
Precompute and verify these columns only once under the full group,
transporting them to the desired subsets as needed. For the order
comparing the left mask first and then the right, a proper subset
of a representative has strictly smaller canonical label.

Eliminate from the largest label to the smallest. A negative
multiplicity indicates that some other columns are needed. For a
deficit at $S$, try $(I-K_S)(I\pm K_T)$ with locally commuting
labels. The linear equations for $T$ use the displayed mask equality.
The extended search also tries sign characters on spaces of even cuts
of supersets. Express each proposed column in the triangular basis.
Subtract a multiple only when it reduces a deficit without creating
another. There are four trials, numbered from zero. First use just two
generators for repairs. Then allow larger subspaces. Third, exchange
the colours and repeat the extended search. Through eighteen sites a
fourth trial works directly on every subset with the trivial group.
It chooses the numerically largest admissible split mask and processes
deficits in decreasing order of support size. This last trial verifies
all $2^{|V|}$ entries, still implying the same orbit equalities.
For instance the graphs with masks 106695679 and 181439487 each have
26,112 orbits and the direct check tests 131,072 coefficients apiece.

The verification does not require this strategy to work in general.
For each proposed signed list generate its span from independent
labels, checking local commutation with the previous span at each
step. Compare the entire signed span with the sorted input. Replay
the expansion with nonnegative multiplicities in increasing order,
then add the extra columns. The result must agree exactly with the
target on every orbit. The increasing order allows the replay to
reuse the array of multiplicities since all contributions from
a column go to its own or earlier positions.

## Formalization

Computer-assisted proof without Lean formalization. From this
directory run the following, keeping assertions and signed overflow
checks enabled. The main calculation uses signed 128-bit coefficients.

```sh
g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra \
  -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
  dot_four.cpp -o /tmp/dot_four
OMP_NUM_THREADS=4 /tmp/dot_four > /tmp/dot_four_results
python3 -B double_contacts_check.py
```

The calculation was verified in batches, matching the successful
rows against the full list of masks and Burnside counts. The first
search supplied 21,954 certificates, the extended search supplied
686 and a direct replay covered the remaining thirteen. Trial counts
can vary with the ordering of tied candidates.

The default run checks all orders from fourteen to thirty. Each output
row gives the order, representative mask, label orbit count, number of
extra columns, success flag and search trial. The order of the rows
can vary. The program exits unsuccessfully if any case is unresolved.
Use `--list` to print all representative masks with their orders and
Burnside counts. Use `--subset` with distinct masks on standard input
to replay individual cases. For example the full graph is mask
1073741823. Checking it alone would leave all its proper restrictions
to prove.
