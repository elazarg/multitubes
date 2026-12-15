# Four individual qubits and one joint party

**Theorem.** Subject any bipartite graph state to independent phase
flips with arbitrary rates. If its colour transpose is positive,
that transpose admits a mixture of products over any four chosen
qubits individually and the remaining qubits jointly. The same
holds if the chosen sites induce a four-vertex graph together
with a disjoint matching and isolates, all kept separate.

The chosen sites may belong to both colours. The statement is
about the transposed state. Transposing back on part of the joint
party need not preserve positivity there, and the mixtures for
different choices of four sites need not agree.

We prove the result for the signed operator of
[Bell compression](bell-compression.md) even with an arbitrary
ambient graph, provided the four chosen sites induce a bipartite
graph. Write $F$ for that graph and call the chosen sites controls.
A disconnected $F$ is a matching with possible isolates, or a
three-site path and one isolate. These are covered by the
[three-control theorem](three-controls.md). The same operation
used there adds a disjoint matching and isolates to any proved
case. First include them in the joint party. Retain its graph
labels with all these extra bits minus, deleting those bits.
The extra vertices have no control neighbours, so the projection
keeps exactly the required slice. The [matching formula](matching-controls.md)
restores it using a map local to the remaining joint party and
its auxiliaries.

## Which graphs must be verified?

For each of the path, star and four-cycle, use the universal
signed graph $J(F)$ with one auxiliary vertex for each of the
15 nonempty control neighbourhoods. The
[auxiliary graph theorem](three-controls.md) reduces the problem
to that graph. It is enough to certify the signed squarefree
operator on every induced graph. In detail, for $n$ sites set
$h(S)=(-1)^{|S|+e(S)}$ and define $b$ by subset convolution
$\sum_{T\subseteq S} h(T)b(S-T)=\mathbf1_{S=\varnothing}$.
The eigenvalues to prepare are
$$
 f(x)=2^{-n}\sum_S h(S)b(V-S)\chi_x(S).
$$
The nonnegative expansion at every pass, conditioning on omitted
sites and the joining identity are given in the
[three-control proof](three-controls.md#three-sites).

After deleting $4-m$ controls, at most $2^{4-m}$ auxiliary sites
can have any given surviving nonempty neighbourhood. Delete
isolates and peel leaves, which can be restored by joining at a
single site. Joining at an auxiliary is local to the joint party.
The remaining graphs have minimum degree two. With fewer than two
controls only forests occur. On four controls list subsets of the
eleven masks of size at least two modulo automorphisms of $F$.
On fewer controls list every allowed multiplicity vector for each
possible surviving control graph, omitting isomorphic choices of
that graph. In particular three surviving controls can have two
copies of each mask. This multiplicity matters.

| Controls | Graphs | Stored certificates | Using tilted products | Bell tables in remaining cases |
|---|---:|---:|---:|---:|
| Four-site path | 1,072 | 36 | 3 | 6,250 |
| Three-leaf star | 468 | 18 | 1 | 3,028 |
| Four-cycle | 372 | 23 | 3 | 2,404 |
| Three-site path | 76 | 4 | 2 | 351 |
| Edge and isolate | 67 | 3 | 3 | 336 |
| Three isolates | 58 | 1 | 0 | 327 |
| Edge | 4 | 4 | 4 | 0 |
| Two isolates | 3 | 3 | 0 | 0 |
| Total | 2,120 | 92 | 16 | 12,696 |

## The stored certificates

For the [small tables](four_controls_small.jsonl) use the
control Pauli cosets of the three-control theorem. Supplement
them with its tilted triangle column after local complementations.
Each step at $i$ toggles the edges among its neighbours. It changes
the plus mask by $x\mapsto x+x_i N(i)$ using the old neighbour
mask, up to a fixed translation. Indeed a quarter turn about X
at $i$ and opposite quarter turns about Z at its neighbours send
the old generator at $i$ to the new one and each neighbouring
generator to the product of its new generator with the one at
$i$, up to signs. Other generators remain unchanged. Single-site
Z corrections remove the translation. These operations preserve
separability over the stated parties. On the resulting triangle
the entries for zero through three plus signs are $0,1,3,4$,
independent of all other labels. Pull back by the recorded
label map. The certificate never depends on a minimality claim
for the tilted columns.

## Integer correction of the larger tables

Apply the orbit theorem to each remaining graph. We need to
write a table $f$ on $m$ four-letter coordinates as a nonnegative
sum of indicators of boxes choosing two letters per coordinate.
The incidence matrix $A$ has $4^m$ rows and $6^m$ columns.
Discard boxes meeting a zero. On these instances there are at
most two zeros, and when there are two they differ in at least
two coordinates.

**Correction lemma.** For positive integer $s$ and nonnegative
integer weights $w$ on the allowed boxes, it suffices that
$$
                   \|sf-Aw\|_1\le 2^m\min_j w_j .
$$
Indeed every positive cell is contained in a three-letter grid
avoiding the zeros. Exclude one letter at a coordinate where
the cell differs from the first zero and one at another coordinate
where it differs from the second. Such distinct choices exist
by the distance condition. Fill in arbitrary exclusions elsewhere
without removing the cell. On a three-letter line,
$$
 2\delta_a=\mathbf1_{ab}+\mathbf1_{ac}-\mathbf1_{bc}.
$$
Tensoring gives a signed expansion of the point mass using only
allowed boxes, each coefficient of magnitude at most $2^{-m}$.
Apply this separately to each residual entry. The inequality
pays for every negative coefficient. Divide by $s$.

The search alternates an affine projection onto $Aw=f$ and a
small positive lower bound, with extrapolation. Floating point
is used only to propose integer weights. The checker verifies
the inequality from scratch in integers, as well as the zero
pattern and that all forbidden weights vanish. There are at most
1,296 weights of at most $10^{14}$ each. The residual norm uses
unbounded integers. No tolerance or convergence assumption enters
the proof.

## Formalization

Computer-assisted proof without Lean formalization. Run the
[verifier](four_controls_check.py) here with Python, NumPy and
assertions enabled. The optional family names are the keys of
`GRAPHS`. The verifier uses exact subset convolution, sign transforms,
and integer tests of every certificate. Each line of the stored
file specifies the graph name, sorted neighbourhood masks, common
denominator, index and numerator pairs for the sorted distinct
Pauli cosets avoiding zero, then tilted terms as numerator,
sequence of local complementations and final triangle. Site
indices start at zero.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B four_controls_check.py
```
