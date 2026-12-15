# A full-separability theorem at binary rank three and beyond

Let $M$ be the zero-one matrix between the two colours of a
bipartite graph. The rank here is over $\mathbb F_2$.
At rank three a [fixed-cut calculation](cut-ppt.md#two-finite-certificates-at-rank-three)
certifies the compressed state by products. Restoring every
physical qubit gives the following stronger consequence.

**Theorem.** For $\operatorname{rank}M\le3$, positivity of the
colour transpose decides full separability under independent
phase noise. More generally start with any induced subgraph of
the dot product graph $D_3$. Add up to two extra vertices on
either side or one per side, with arbitrary contacts consistent
with bipartiteness, including the possible edge between them.
Replace every vertex simultaneously by any positive number of
independent copies, with complete joins along the edges.
The conclusion holds at arbitrary individual noise levels.

All these preparations can use Pauli eigenstates. In fact
arbitrary [marked expressions](rank-one.md) can replace the
vertices in place of independent copies. At a positive singular
pass on a connected graph with an edge, the equivalence extends
to an open neighbourhood of density matrices, allowing arbitrary
perturbations.

For instance, changing a single edge of any rank-three graph is
allowed. Merge equal nonzero rows and columns before the change.
Keep the two endpoints of the change apart as extra vertices and
restore the other multiplicities afterwards. A zero row or column
can appear as an endpoint too. Remaining isolates are harmless.
One may even toggle the whole rectangle on any chosen subset of
one row class and any chosen subset of one column class.

The [rank-four theorem](dot-four.md) also permits toggling a
rectangle on arbitrary subsets of the two colours. The two extra
vertices here can attain rank five by adding two rows independent
modulo the old row space.

## Why rank three suffices

In $D_3$ the two sides are copies of the seven nonzero binary
triples with an edge when their dot product is one. Factor
$M=XY^{\mathsf T}$ with three columns in $X,Y$. A zero label
gives an isolate. Repeated row labels in either factor produce
independent copies. Thus the smaller graph is induced in $D_3$.
Conversely $D_3$ has rank three by the unit vectors.

The [integer checks](squarefree_cut_check.py) for $D_3$ and its
single-vertex deletion, together with the smaller graph results,
give all the required induced squarefree certificates. Every
degree in $D_3$ is four. The [degree-seven theorem](joint-substitution.md)
therefore gives the full result at rank three directly, without
the larger enumeration below. For larger ranks a
[quantitative reduction](copy-accuracy.md) still works.

## A simultaneous substitution detail

For the two extra sites on the same side each old degree increases
by at most two and each new degree is at most seven. When the
extra sites are opposite each colour has size at most eight.
In the latter case we need the following detail because both
new sites might have degree eight.

**Lemma.** In a core on at most eight sites per colour with
squarefree Pauli certificates on every induced subgraph,
simultaneous substitution is valid at all sites.

Use the [coefficient induction](substitution.md#a-coefficient-proof)
with the [linear coefficient bound](joint-substitution.md#the-additional-terms).
To make the dependency explicit, the formal degrees are at most
two. Squarefree coefficients use the given certificates. For a
quadratic variable at $v$ the recurrence is
$$
 [z_v^2]F_G=R[z_v]F_G-b_v A,
 \qquad R=Z_{G-v}(-_N z)/Z_{G-v}(z),\quad A=E_N F_{G-v},
$$
where $N$ is the neighbourhood and $E_N$ averages reversal of
the transverse signs on $N$. The linear coefficient uses the
induction hypothesis. Its group with local letter $p_v\pm d_v$
can pay the correction if $R(1+l)F_0\ge A$ in the product cone,
where $F_0$ puts $z_N=0$ and $l$ is the part linear on $N$ of
$Z_{G-v-N}/Z_{G-v}$. This is (12) and (13) of the linear
coefficient argument.

Choose a quadratic variable of degree at most seven first
whenever possible. This case has no restriction on other
exponents. Otherwise choose any remaining quadratic variable
$v$. Its degree is eight, so $N$ is the entire opposite side.
Crucially one can eliminate **all** quadratic neighbour powers
before the ten-terminal estimate is used. Indeed for $i\in N$
put $J=G-v-i$, $D=N_{G-v}(i)$ and $r=Z_J(-_D z)/Z_J$.
After multiplication by $1-z_i r$ the quadratic coefficient
in $z_i$ of the required difference is
$$
 r_i\,\frac{Z_J(-_{D\triangle(N-i)}z)}{Z_J(z)}F_0
       + b_i E_{N-i}E_D F_J,\qquad r_i=[z_i]l.
$$
Both terms are positive by the sign series and lower total
degree. Thus the quadratic coefficient before multiplication is
$r$ times the linear one plus positive terms. Repeat for each
quadratic neighbour. Now the opposite exponents are at most
one, exactly the ordinary-site hypothesis of the ten-terminal
estimate. The ordinary certificates lift by
$p\pm d=(p-b\pm d)+b$. No choice of a single low-degree colour
throughout the induction is necessary. This proves the lemma
and the same finite-support argument gives local stability.

## Verifying the extended cores

Every allowed core is induced in one of the sixteen-site graphs
with both extra sites present and all of $D_3$ retained. Up to
exchanging colours and interchanging the two new labels, their
neighbourhoods in $D_3$ are two seven-bit masks in nonincreasing
order. For each pair take three choices, both sites on one side,
or opposite with and without their mutual edge. Colour exchange
preserves the dot product. This generates $3\cdot128\cdot129/2$
graphs before removing isomorphic repetitions.

Canonicalize and delete one vertex at a time. Each retained
representative has all of its deletions generated, including
deletions from a graph with a leaf or isolate. At each size
send every representative of minimum degree at least two to the
[integer certificate verifier](squarefree_blocks.cpp). For the
others, a leaf or isolate reduces the certificate to smaller
orders by the block rule. The [thirteen-site result](thirteen-sites.md)
covers all remaining sizes.

| Vertices | Isomorphism classes | Minimum degree at least two |
| ---: | ---: | ---: |
| 16 | 417 | 356 |
| 15 | 1,649 | 1,407 |
| 14 | 4,520 | 3,770 |

All 5,533 checks succeeded, 3,008 using additional columns.
The verifier checks the local commutation and signs of the
columns with positive multiplicities, then recomputes the
defining reciprocal convolution on the summed coefficients.
The same calculation uses no sampled noise levels.

## Formalization

Computer-assisted proof without Lean formalization. From this
directory, with nauty's labelg available, run

~~~sh
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
  squarefree_blocks.cpp -o /tmp/dot_blocks
python3 -B squarefree_cut_check.py /tmp/dot_blocks
python3 -B joint_check.py
python3 -B dot_extension_check.py /tmp/dot_blocks
~~~

The [enumerator](dot_extension_check.py) retains original adjacency
lists and uses canonical labels only as keys. The integer verifier
can also be run on independent batches of the generated graphs.
