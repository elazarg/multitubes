# Every squarefree vertex is separable across every cut

**Theorem.** On any graph, every state in the
[squarefree simplex](squarefree.md) is separable across each cut.
If one side $B$ is independent, its qubits may all remain separate.
More generally, we may keep the connected components of $G[B]$
as separate parties. The mixture can depend on the cut.

On a connected bipartite graph with colours $A,B$ and at least
two sites, take a simplex point with $w_\varnothing=0$ and $w_V>0$.
Among all sufficiently close density matrices, colour PPT decides
separability over $A$ and the individual sites of $B$, with the
[local distance formula](cut-preparation.md). This includes the
full vertex itself. The roles of the colours can be exchanged.

A vertex need not have independent noise on either side. We replace
independence by positivity of all mixed differences under deletion
of controls. This gives one preparation using a single auxiliary
qubit per control. The operation on $A$ can couple its qubits, so
full separability remains a separate question.

## Mixed differences

First take a bipartite graph with colours $A,B$ and every control
$j\in B$ adjacent to at least one site of $A$. Write
$M$ for the binary adjacency matrix from $B$ to $A$. Use squarefree
variables and set
$$
 Z_G=\sum_S(-1)^{|S|+e_G(S)}z_S,\qquad
 R_T^G=Z_G(-_T z)/Z_G,\qquad f_G(T)=2^{-|V|}[z_V]R_T^G .
$$
Here $-_T$ reverses signs on $T$. By the stabilizer calculation,
$f_G(T)$ is the eigenvalue of $Q_G^{\Gamma_B}/2^{|V|}$ with
**plus** signs precisely on $T$. We write $f_G(a,b)$ for the
two parts of that label. For $S\subseteq B$ put $G_S=G[A\cup S]$
and
$$
 m_S(a)=\sum_{C\subseteq S}(-1)^{|S-C|} f_{G_C}(a,0).
                                                              \tag{1}
$$
We claim $m_S(a)\ge0$ for every $S,a$.

We prove the stronger inequality
$$
 [z_V] R_T^G\prod_{k\in J}(1-2z_k)\ge0                      \tag{2}
$$
for arbitrary $T\subseteq V$ and $J\subseteq B$. Only controls
in $J$ need a neighbour, and even those may be isolated if in $T$.
Taking $J=S$ on $G_S$ and dividing by its dimension gives (1).

Induct on the number of vertices. Isolated controls factor off,
with coefficient $2(\mathbf1_{k\in T}-\mathbf1_{k\in J})$.
For the rest it suffices at each order to treat $T\subseteq A$.
Indeed, by expanding the changes of sign on the independent set
$T\cap B$,
$$
 R_T^G=\sum_{D\subseteq T\cap B}2^{|D|}z_D
                  R_{(T\cap A)\triangle MD}^{G-D}.             \tag{3}
$$
Fixing a selected control reverses the signs at its neighbours.
After multiplication by $z_D$ all further uses of those controls
vanish. The empty term is the desired reduction and the remaining
terms have smaller order.

Start with one edge at each control. Factoring out
$\prod_{k\in B}(1-z_k)$ from numerator and denominator replaces
each terminal variable $z_i$ in the edgeless ratio on $A$ by
$z_i\prod_{k\sim i}(1+2z_k)$. Extracting all terminal variables
therefore leaves a nonnegative constant times
$\prod_{k\in B}(1+2z_k)$. This proves (2) in the starting graph.

Restore an edge $ij$, with $i\in A$, $j\in B$. Let $H=G-\{i,j\}$
and let $N$ be the union of the remaining neighbours of $i,j$.
The two neighbourhoods are disjoint. Write $\sigma=-_T$. The
increase in $R_T$ is
$$
 2z_i z_j R_{T\cap V(H)}^H
       \big(R_N^H-\sigma_i R_N^H(\sigma z)\big).             \tag{4}
$$
Indeed the denominator decreases by $2z_i z_j Z_H(-_N z)$
and the numerator decreases by the corresponding signed term.
Both endpoint variables then disappear from the other factors.

Fix a partition $A-\{i\}=P\sqcup Q$ of the remaining terminal
variables between the first ratio and the parenthesis. Since
$T\subseteq A$, the parenthesis at $z_Q$ is just the coefficient
of $R_N^H$ times $1-\sigma_i\prod_{q\in Q}\sigma_q$, either
zero or two, independently of all control variables.

Assign each factor $1-2z_k$ for $k\in J-\{j\}$ to a ratio whose
terminal set contains a neighbour of $k$. If its only neighbour
was $i$, assign it to the second ratio, where $k\in N$.
For each allocation of the remaining control variables between
the factors, restrict each ratio to its allocated vertices.
Assigned factors outside that restriction become one. Each
surviving assigned control has a neighbour in its restriction
or is an isolated site in the sign mask. Thus (2) at smaller
order makes both extracted coefficients nonnegative. This proves
the claim on restoring every edge.

## From differences to products

By (3) and inversion of (1),
$$
 f_G(a,b)=\sum_{S\subseteq B}\ \sum_{D\subseteq b-S}
                        m_S(a\triangle MD).                    \tag{5}
$$
In fact (3) first gives a sum over $D\subseteq b$ of
$f_{G-D}(a\triangle MD,0)$, and (1) expands it over $S\subseteq B-D$.

Use the [controlled preparation](cut-preparation.md) on the
transposed side. For each $S$ and $x\subseteq A$ start with the
$X$ projector on $A$ with plus set $x$, weighted by $m_S(x)$.
On an auxiliary and its control use graph-basis projectors of a
single edge. Label them by the auxiliary **minus** bit $u$ and
the control **plus** bit $v$.

* For $j\notin S$ take the sum over $u\le v$. This is the
  identity minus the all-minus graph projector. It is the
  transposed sum of the three Pauli product columns divided by four,
  since the unnormalized edge operator
  has transposed eigenvalues $0,4,4,4$.
* For $j\in S$ take the sum over $u=0$ with either $v$.
  This is $(I+X\otimes Z)/2$.

Both have product preparations. On $A$ and the auxiliaries apply
$$
 L=2^{|B|/2}\sum_{y\in\{0,1\}^A}|y\rangle\langle y|
                   \otimes\langle M^T y| .
$$
On an individual projector this sets the auxiliary bits to $M^Ty$,
producing exactly the graph projector with plus sets
$(x\triangle Mu,v)$. The normalization cancels the auxiliary
amplitudes. Summing gives (5), hence $Q_G^{\Gamma_B}/2^{|V|}$.
Transposing the controls back preserves the product mixture.

Isolates factor. The same argument applies to induced vertices
dressed by the ambient generators, by conditioning on the outside
computational bits. On any graph undo the gates internal to each
side of the cut. By [edge deletion](odd-parity.md) this puts the
state in the simplex of the bipartite crossing graph. Restore the
internal gates separately in $A$ and in each component of $G[B]$.

## A spanning preparation at every full vertex

For connected $G$ we prove that $Q_G^{\Gamma_B}$ has a positive
decomposition into separable diagonal operators spanning the
diagonal hyperplane omitting the all-minus vector. Here the
parties are $A$ and the individual controls. Use induction,
starting with a singleton. Its transposed vertex is $I+X$.

At a cut vertex join two smaller preparations by identifying the
bits there, using the [joining identity](squarefree.md). The real
joining map commutes with transposing both copies when the site
is a control. Graph projector labels combine by adding the two
minus bits at the join modulo two. Every label except all minus
can be obtained from two allowed labels. If a piece has no plus
elsewhere, give it a plus at the join. If both pieces require
this, the target also has a plus there. Otherwise one bit is free.
This proves the spanning assertion under joining.

Otherwise choose a control $j$ with $G-j$ connected. In (5) the
terms with $j\notin S$ are exactly the smaller transposed vertex
divided by its dimension, with one new auxiliary edge attached
by the map above. Indeed $m_S$ depends only on $G_S$, and
substituting the auxiliary bits can be done in either order.
Use the inductive preparation for this smaller vertex. The three
transposed Pauli columns of the edge span its three allowed graph
projectors. The terms containing $j$ in $S$ already have a
separable preparation.

For a target label with some plus outside $j$, use $u=0$ on
the new edge and retain the old label. If the only plus is at
$j$, use $u=1$ and take the neighbours of $j$ as the old plus
set. It is nonempty. Thus the span again contains every required
projector. All operators in the preparation vanish at the missing
label by positivity.

A simplex point with $w_V>0$ contains the full term and
$w_\varnothing=0$ forces the same kernel. The stabilizer twirl
and [moving hyperplane argument](cut-preparation.md#arbitrary-perturbations-of-a-singular-threshold)
now give local equivalence and the nearest-state formula.

## Formalization

Written proof without Lean formalization. Run
`python3 -B mixed_cut_check.py` with assertions enabled in this
directory. The [check](mixed_cut_check.py) computes (1) by direct
division on all restrictions, checks nonnegativity and reconstructs
all 3,060,740 eigenvalues by (5). It covers 12,945 graphs through
eight vertices
with nonempty control neighbourhoods, up to permutation of the controls.
