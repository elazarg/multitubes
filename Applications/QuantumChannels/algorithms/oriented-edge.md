# Keeping the diagonal at all but one contact

The [eight-qubit obstruction](shared-branches.md) comes from
removing part of the diagonal in an induction at a vertex $v$.
It uses many simultaneous zeros. We can limit the removal to
one neighbour $i$ of $v$, chosen before looking at any eigenvalues.

Orient the edge from $v$ to $i$. On $L=G-\{v,i\}$ let $A,D$
be the remaining neighbours of $v,i$ respectively. They lie
in opposite colours. Put
$$
 r=R_A^L,\quad s=R_D^L,\quad c=R_{A\cup D}^L,\qquad
 P=K_v,\quad U=K_i,
$$
where $R_J^L=Z_L(-_J z)/Z_L$. Write $F_L$ with the generators
of $G$. The proposed operator and the remainder are
$$
 E_{v,i}=[z_L](rs+c+sP+PU)F_L,\qquad
 Q_G-E_{v,i}=[z_L]r(s+U)F_L .
$$

**Theorem.** In any two-connected bipartite graph, prescribe
any edge. In at least one orientation $E_{v,i}$ has
only the colour cut singular, up to complementation, with a
simple kernel. The only exceptions are an edge with one or more
parallel three-edge paths between its ends, with the direct edge
prescribed. Then each orientation has exactly two singular cuts.

For the unrestricted independent-noise conjecture it suffices
to prove full separability for the operators with just one
singular cut. In fact one successful orientation of one edge
per block outside the exceptional family suffices.

## The reduction

The edge identity follows by extracting $z_v z_i$ with
$Z_G/Z_L=1-z_v r-z_i s-z_v z_i c$. The remainder
uses only squarefree operators on induced subgraphs of $G-v$,
since $(s+U)F_L$ extracts $z_i$ on that graph and $r$ has
nonnegative coefficients. This explains the asymmetry. There
is no term selecting $i$ alone in the edge operator.

Take a smallest failure of full separability for $Q_G$.
It is two-connected by joining at cut vertices and factoring over components. The exceptional
family already has product preparations by
[path shortening](path-reduction.md), so the hypothesis on
one orientation gives a contradiction by the edge identity.
The [simplex expansion](squarefree.md) proves the reduction.

## Which cut can survive?

Write $H=G-v$, $N=A\cup\{i\}$, $R=R_N^H$, and use $F$ for the
quotient on $H$ with the generators of $G$. Write $F_0$ for
its restriction to $z_N=0$. Then
$$
 E_{v,i}=C+[z_H]R\big(F|_{z_i=0}-F_0\big),
 \qquad C=[z_H](RF_0+P F).
$$
In fact $R|_{z_i=0}=r$ and $[z_i]R=rs+c$. The added term is a
nonnegative sum of dressed squarefree operators. It is PPT on
every cut, as is $C$. Therefore a null label of $E_{v,i}$ must
be one of the [null labels of the marked operator](mark-choice.md).
Keep $v$ untransposed and let $W$ denote the switch set relative
to the colour cut. The label is minus except on $W\cap N$.
The colour cut itself always survives, since every nonempty
squarefree operator in the added term vanishes at the all-minus
colour label.

For each $k\in A$ the added term uses $I+K_k$ with strictly
positive weight. Indeed every component of $H-k$ meets $N-k$
by connectivity of $G-k$, so the sign ratio supplies the full
complement. Thus $W$ misses $A$.

Every edge of $L$ must cross. Otherwise by the marked criterion
a lost edge has ends $k\in A$ and $j\notin N$. Take $T$ consisting
of $k,j$ and every component of $H-\{k,j\}$ missing $N$. It omits
$i$, meets $A$ and is connected. The added term uses the dressed
$Q_{G[T]}$ with positive weight since every component left over
meets $N$. Its transpose is strictly positive on this cut by
the [connected squarefree bound](uniform-reserve.md), since it
loses $kj$. This precludes equality.

Each component of $L$ meets $A$ by connectivity of $G-i$.
Thus $W$ is empty or $\{i\}$. In the latter case all labels
on $L$ are minus and all its edges cross, so the added term
vanishes. The second cut survives precisely when it was already
singular for $C$. By the matching component rule this means
that **for every $j\in D$** there is a component $T_j$ of
$G-\{v,j\}$ avoiding $i$ with
$$
            T_j\cap N_G(v)=T_j\cap N_G(j).
$$
Both sets are nonempty. The second kernel label is minus except
at $i$. This finishes the test for one orientation.

## Reversing the edge

Suppose both orientations have a second cut. Choose a component
$T_j$ as above for each $j\in D$, and symmetrically $S_k$ for
each $k\in A$ on deleting $i,k$, avoiding $v$. The sets $T_j$
are disjoint by the matching component argument. So are the $S_k$.

Take $k\in A\cap T_j$ and $j'\in D\cap S_k$. In $G-\{i,k\}$
the vertex $j'$ cannot reach $v$. But every contact in
$A\cap T_{j'}$ supplies a two-edge path from $j'$ to $v$.
Thus $A\cap T_{j'}=\{k\}$, so $j'=j$ by disjointness. Hence
$A\cap T_j=\{k\}$. The only vertex of $T_j$ adjacent to either boundary
vertex $v,j$ is $k$, forcing $T_j=\{k\}$ by connectivity of
$G-k$. The symmetric argument gives $S_k=\{j\}$. Consequently
each pair consists of two degree-two vertices. All neighbours
of the endpoints are accounted for and connectivity leaves
nothing else. Conversely each parallel three-edge path provides
the two required singletons. This proves the exception exactly.

Assume Pauli certificates on all induced subgraphs after deleting
the mark. At a degree-four mark a Pauli preparation of a single
oriented edge then supplies [one preparation for every split](diagonal-weights.md)
of the contacts, with factor two.

The [three-row calculation](edge-copy.md) restores arbitrarily
many copies of other sites of degree at most five, with the
two endpoints still formal.

The [component test](flip-components.md) decides whether
one can reproduce the coefficients selecting the head while
leaving the remaining coefficients free.

## Formalization

Written proof without Lean formalization. With SciPy installed, run
`python3 -B oriented_edge_check.py` with assertions enabled. The
[checker](oriented_edge_check.py) tests the reversal criterion on
35,890 oriented edges through order ten. Through order eight it
checks the edge identity by reciprocal convolution, compares
33,569,792 eigenvalues with the predicted null labels and verifies
rational Pauli product certificates for all 1,234 orientations.
Of these, 181 have a second singular cut. The computation includes
all choices at the mark of the eight-qubit obstruction. It does
not decide full separability at larger orders.
