# Testing a fixed number of stabilizer generators

Let $G$ be any bipartite graph and $K_s$ the product of its
stabilizer generators selected by a binary vector $s$. For a binary
subspace $L$ of selections, write
$$
  \rho_L=2^{-|V|}\sum_{s\in L}\operatorname{tr}(\rho K_s)K_s.
$$
This keeps the joint distribution of those commuting observables
and randomizes all other stabilizer signs. Equivalently average
the graph-diagonal state over local $Z$ flips indexed by $L^\perp$.

**Theorem.** For a state in the [squarefree simplex](squarefree.md),
$\rho_L$ is a mixture of Pauli products whenever $\dim L\le5$.
This includes every independently dephased input passing the
colour test. The five generators can themselves be arbitrary
stabilizer products, each involving arbitrarily many qubits.

Thus a graph-diagonal witness detecting a failure must use selections
spanning at least six binary dimensions. More precisely its edge
vectors defined below must span at least fourteen. Testing the
31 nontrivial products of any five generators together cannot
distinguish the input from a fully separable state. The preparation
can depend on the five generators.

More generally the question for dimension $r$ reduces to graphs
on at most $\max(2,\binom r2)$ sites. For six individual products
we can still reproduce all six expectations if the remaining
ones are left free.

## Keeping the local commutation tests

Write $s_i=u_i x$ on $L$, where $x$ ranges over $r$ binary
coordinates and $u_i$ is a row vector. Label each edge by
$$
  b_{ij}=u_i\wedge u_j,\qquad
  b_{ij}(x,y)=u_i(x)u_j(y)+u_i(y)u_j(x).
$$
Let $d$ be the dimension of the span of these alternating forms,
at most $\binom r2$. At site $i$ the local commutator exponent
of the two stabilizer products is
$$
  w_i(x,y),\qquad w_i=\sum_{j\sim i} b_{ij}.
$$
Indeed the $X$ and $Z$ bits of the first product at $i$ are
$u_i(x)$ and $\sum_{j\sim i}u_j(x)$. Write $W_G$ for the span of
the $w_i$. These are vertex sums, so their span also consists of
the sums of edge labels along cuts.

**Transfer rule.** Take any spanning subgraph $H$ with
$W_G\subseteq W_H$. Undoing the deleted gates leaves a state
in the simplex of $H$ by [edge deletion](odd-parity.md), with
the same coefficients in the new generators. Suppose that state
has a Pauli preparation. Twirling it by the stabilizers of $H$
gives a mixture of [signed subgroups](squarefree.md), each a
character on a locally commuting subgroup, extended by zero.
Indeed for a pure Pauli product only the stabilizers matching its
axes survive. Intersect each subgroup with $L$ and restrict the
character. The surviving words commute site by site also on $G$,
since vanishing of all $w_i$ on $H$ implies vanishing on $G$.
In the original generators the signed subgroup sum divided by
$2^{|V|}$ is positive by character orthogonality and diagonal in
a product of Pauli bases. The mixture is exactly $\rho_L$.

The same rule works whenever the state after undoing the gates
has a Pauli preparation, without the simplex hypothesis.

## Choosing the edges

We give a reduction to blocks of order at most $\max(2,d)$.
Take a largest edge set $F$ independent in both of two binary
column families, the endpoint incidence columns and the $b_e$.
The first independence condition means that $F$ is a forest.
If $|F|=d$, take $H=F$. Every forest edge is a cut, so $W_H$
contains all edge labels.

Otherwise there is a partition $A,B$ of the edges such that
$F\cap A$ spans the incidence columns on $A$ and $F\cap B$
spans the labels on $B$. Take
$$
                     H=A\cup(F\cap B).
$$
Every edge of $F\cap B$ is a bridge in $H$, since its incidence
column is independent of the others even after adding the edges
of $A$. Its label belongs to $W_H$ by summing the vertex forms
on one side of the bridge. Thus $W_H$ contains all labels on $B$
and hence every old vertex sum. Every nontrivial component of
$A$ has at most $|F\cap A|+1\le d$ vertices because $F\cap A$
is a spanning forest there. This proves the reduction. When
$d\le13$ the [thirteen-site theorem](thirteen-sites.md) supplies
the required preparation on all blocks, proving the theorem.

In particular the same argument works beyond the dimension bound
whenever a forest spans the edge labels, or when the components
of $A$ have other available Pauli certificates.

## A finite reduction at every dimension

Fix $r$. Consider the assertion that every projection of dimension
at most $r$ has a Pauli preparation. For either of the following
input families separately, it suffices to prove this assertion on
graphs of order at most $\max(2,\binom r2)$.

* Independently dephased states passing the colour test.
* All points of the squarefree simplex.

In particular at dimension six the only new orders are fourteen
and fifteen. Even there it suffices to check projections with
$d$ at least the order of the block.

To prove this, the transfer rule still works if on $H$ we have
only a preparation of the projection to $L$. We show that we
can work one block at a time on $H$. Project $L$ onto the
coordinates of each piece, obtaining subspaces of dimension at
most $r$. If preparations on the pieces give the right values
on these subspaces, join them using the
[one-site rule](squarefree.md). Stabilizer selections must agree
at the shared vertex, and every global selection has a unique
pair of matching restrictions. Thus the coefficients multiply
on all of $L$, and any extra terms can be erased by averaging
over $L^\perp$. The joining map sends Pauli products to Pauli
products or zero, since it multiplies the two one-qubit amplitude
vectors entry by entry. For disjoint components just take tensor
products.

On the simplex it suffices by convexity to handle a vertex with
active set $T$. Its normalized stabilizer coefficient at $s$ is
zero unless $s\subseteq T$, and otherwise $b(T-s)/b(T)$ with
$b$ the squarefree reciprocal. These coefficients multiply for
the vertices on the pieces with active sets given by restriction
of $T$, by the same one-site rule.

For independent noise one can assume a strict pass by taking a
limit from below. At a shared vertex let $p_1,p_2$ be the two
colour thresholds with the remaining coherences fixed. The joined
threshold is $p_1p_2$ by [multiplication](marked-capacity.md),
so split the actual coherence as a product of two allowed
coherences. Again all coefficients multiply. This proves the
finite reduction in both cases. At fixed size the simplex test
is a finite list of rational linear programs. The independent
test also has finitely many graph and subspace choices, but each
has a continuum of noise levels.

## Why the partition exists

Here is the binary linear case of the matroid intersection argument.
From an edge of $F$ draw an arrow to an outside edge if exchanging
them preserves incidence independence. Draw the reverse arrow if
the exchange preserves label independence. Start at all outside
edges addable to $F$ in the first family and seek an outside edge
addable in the second.

A shortest such path $e_0,f_1,e_1,\ldots,f_k,e_k$ would enlarge
$F$ by replacing the $f_i$ with the $e_i$. Indeed in incidence
coordinates $e_0$ is outside the old span. Every $e_i$ for $i>0$
is in the old span, has coefficient one at $f_i$, and has no
coefficient at an earlier $f_j$ by shortestness. This triangular
matrix proves independence. Reading backwards gives the other
independence. Thus no such path exists at maximum size.

Take $B$ to be the reachable edges and $A$ the rest. Every outside
edge in $A$ is in the old incidence span and uses only edges in
$F\cap A$, since an incoming arrow from $B$ would reach it.
Every outside edge in $B$ is in the old label span and uses only
$F\cap B$ by the outgoing arrows. This proves the partition and
also gives an algorithm starting at the empty forest.

## Six individual words and sparse lists

Suppose we only request the expectations of a list of stabilizer
products. Call a pair incompatible when its Pauli letters
anticommute at some site. A single Pauli mixture reproduces all
the requests whenever either of these conditions holds.

* The edge labels restricted to the entries $b_e(x,y)$ for
  incompatible pairs of requested words have rank at most thirteen.
* There are at most eighteen incompatible pairs.

The second condition covers any six individual words, even if
independent. Thus a detecting graph-diagonal witness needs at
least seven nonidentity terms and at least nineteen incompatible
pairs. These conclusions hold throughout the squarefree simplex.
Here the other expectations may change.

It suffices to retain a subgraph on which all originally
incompatible pairs remain incompatible and which admits a Pauli
preparation after edge deletion. Indeed, in each signed subgroup
of that preparation keep only the span of the requested words it
contains, restricting its character. The retained generators
commute locally on $G$ by the pair condition and so do all their
products. No requested word is gained or lost. For the first
criterion apply the forest and partition argument to the
restricted edge labels. Containment of the spans of vertex sums
on these coordinates gives precisely the required implication
for each pair.

For the second criterion choose one site of incompatibility
$i(x,y)$ per incompatible pair. Impose a binary equation on the
edge retention bits $a_e$ for that pair,
$$
          \sum_{e\ni i(x,y)} a_e b_e(x,y)=1.
$$
Keeping every edge is feasible, so the all-ones right hand side
is in the column span. Express it in a column basis. This uses
at most eighteen edges. Each block with at least fourteen vertices
has cycle rank at most $18-14+1=5$, so the
[five-cycle theorem](cycle-five.md) and the thirteen-site
theorem cover the resulting graph.

## One colour can certify a long list

Choose a spanning subgraph $H$ and any one of its bipartitions
$U,V-U$. Suppose each pair of requested words incompatible on
$G$ has a local conflict somewhere on $U$ in the generators of
$H$. Then a Pauli product mixture on $G$ reproduces the entire
requested list, regardless of its size. In particular for a
pairwise incompatible list $C$ satisfying this condition,
$$
        \sum_{s\in C}|\operatorname{tr}(\rho K_s)|\le1 .
$$
Indeed in a Pauli product only one member of such a list can
have nonzero expectation.

Undo the deleted gates and apply the [mixed difference
preparation](mixed-cut.md). Its individual controls on $U$
can be taken to be Pauli eigenstates, since the auxiliary map
acts only on the grouped side and the auxiliary edges use Pauli
products. Inactive sites of a simplex vertex are computational
bits, so the same statement holds after dressing. For each
product term keep the requested words matching the local axes
on $U$. The other expectations vanish on this term. The retained
words commute locally on $U$, hence their restrictions to the
grouped party commute as operators, since the whole stabilizers
commute. Joint measurement on that party gives a random character
on the span of the retained words, including the signs on $U$.
No discarded word lies in this span, as every product in it
still matches the local axes. By hypothesis all retained words
commute locally on $G$. Each resulting signed subgroup therefore
gives a Pauli preparation on $G$ as before.

For independent noise there is also a simple bound when the
selections on one colour are pairwise disjoint. Write the words
as $(A,B)$ with the $B$ sets pairwise disjoint. Activate each
site $j$ on that colour independently with probability $t_j$.
Require all of $B$ active and all neighbours of $A$ outside $B$
inactive. Its probability is at least $t_A t_B$, since by the
star tests
$$
 t_A\le \prod_{i\in A}\prod_{j\sim i}\frac{1-t_j}{1+t_j}
       \le \prod_{j\in N(A)-B}(1-t_j).
$$
Any incompatible pair has an edge from one $A$ to the other $B$.
Its events are disjoint by the disjointness of the $B$ sets.
This proves the clique bound in that case.
\n## Formalization

Written proof without Lean formalization. Run
`python3 -B wedge_check.py` for exact binary checks of the reduction
and the local commutators on 65,536 labelled two-by-two instances
and 1,000 larger instances. The same run tests the sparse equations.
