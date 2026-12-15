# One cut, with no rank or size restriction

**Theorem.** For an arbitrary controlled-Z graph state under independent
Z dephasing, positive partial transpose on a specified cut is equivalent
to separability across that cut. All rates may differ. This answers
[Kay's fixed-cut question](kay-questions.md). Remove the gates within
each party. On the remaining bipartite graph one may keep every qubit
on one side separate and group the opposite side into a single party.
Either choice works, with possibly different decompositions.

Consequently the colour test on a bipartite graph is equivalent
to separability across **each** bipartition, allowing a different
mixture for each. Indeed a colour pass implies PPT on all cuts by
the [signed comparison](squarefree.md#what-holds-at-every-size).
The existence of a **common** mixture over individual qubits remains open.

A [mixed difference argument](mixed-cut.md) extends the preparation
and local geometry to the squarefree simplex with correlated noise.

The [one-qubit reduction](bloch-caps.md#removing-a-qubit-from-an-arbitrary-graph)
uses the control theorem to prove separability across each cut
after replacing the removed site by a single filter on its neighbours.

## One matrix block is sufficient

Let a system $A$ start in an arbitrary density matrix $D$. Prepare $m$
independent qubits $B_j$ in $\tau_j=(I+t_j X)/2$, $0\le t_j<1$.
Use $B_j$ to control a self-adjoint unitary $W_j$ on $A$. Suppose
the $W_j$ commute. Write $P_a$ for their joint projectors, with
$W_j$ acting by $(-1)^{a_j}$ on sector $a\in\{0,1\}^m$. The
combined unitary is $U=\sum_a P_a\otimes Z^a$. Put
$$
 b_j=\frac{1-t_j}{1+t_j},\qquad
 H=\sum_{a,c}\left(\prod_{j:a_j\ne c_j}b_j^{-1}\right)P_a D P_c.
$$
Then the output is separable over $A,B_1,\ldots,B_m$ if and only if
it is PPT across $A$ versus all the $B_j$, if and only if $H\succeq0$.

**Necessity.** In the $(a,c)$ block, transposition on all controls
reverses $Z^a\tau Z^c$ to $Z^c\tau Z^a$, where $\tau=\bigotimes_j\tau_j$.
Conjugate by $U$ and compress against $|-\rangle^{\otimes m}$.
The result is $H\prod_j(1-t_j)/2^m$, so a PPT output requires
$H\succeq0$. The trace of $H$ is one.

**Sufficiency.** For each control take an auxiliary qubit $C_j$
on the $A$ side. Prepare a two-site graph state with coherences
$b_j,t_j$. It is a mixture of products since, writing $b=b_j,t=t_j$,
$$
  4E_j= b(I+X\otimes Z)+t(I+Z\otimes X)+bt(I+Y\otimes Y),
  \qquad b+t+bt=1 .
$$
Each normalized summand is an equal mixture of the two product
eigenstates with matching signs. Start with $H\otimes\bigotimes_j E_j$
and apply the single linear map on $A$ and all auxiliaries
$$
                  L=2^{m/2}\sum_a P_a\otimes\langle a|.
$$
Take $L$ on the left and its adjoint on the right, leaving controls
alone. This preserves the cone of product mixtures over the stated
parties. Indeed the $C_j$ matrix element of $E_j$ at bits $a_j,c_j$
is $b_j^{a_j\oplus c_j} Z^{a_j}\tau_j Z^{c_j}/2$.
These factors cancel precisely the inverse multipliers in $H$ and
the powers of two in $L$. This gives the desired output with trace
one. The map may be rescaled for postselection.

Allow $t_j=1$ by first dephasing all controls slightly. This commutes
with $U$ and preserves PPT. Take a limit in the closed separable set.
Arbitrary single-qubit inputs also work. Diagonal phases remove
the argument of the off-diagonal entry. Invertible diagonal filters
equalize the populations, commute with $U$, and preserve both tests
in both directions after normalization. A zero population gives
a deterministic control which can be removed.

For the graph take $W_j$ to be the product of Z operators at its
neighbours in $A$. Internal gates commute with the dephasing and
are local to the two parties, so removing and restoring them
preserves the fixed-cut equivalence. Internal gates on $A$ can
be absorbed into $D$. Only independence of the controls is needed
in this proof.

## A faster test at one cut

Remove isolates and inactive sites and [merge twins](cut-ppt.md).
A coherence one with an active neighbour fails already on an edge.
Let $M$ be the binary crossing matrix with $A$ indexing the rows.
For $S\subseteq A$ write $t_S=\prod_{i\in S}t_i$ and
$\partial S=M^T\mathbf1_S$. In the graph case $D$ is a product of
X-diagonal qubits. The computational entry of $H$ between words
differing on $S$ is
$$
              2^{-|A|} t_S\prod_{j\in\partial S}b_j^{-1}.
$$
Thus in the X basis its eigenvalues are proportional to
the signed sums $Z(a,0)$ where the controls all have minus signs,
and the sites of $A$ have plus signs on the mask $a$ and minus elsewhere.
Explicitly the eigenvalue at X-label $\mathbf1+a$ is
$Z(a,0)/(2^{|A|}\prod_j(1-t_j))$. This follows by summing first
over the selected controls.

Only $a\in\operatorname{im}M$ need be tested. For a mask $D$
on one side let $w_D(U)$ be the product of $2t_i/(1-t_i^2)$ on
$U\subseteq D$ and $(1+t_i^2)/(1-t_i^2)$ on $D-U$.
Flipping those signs produces
$$
 Z(a,d)=\sum_{U\subseteq d} w_d(U) Z(a+M\mathbf1_U,0),
 \qquad
 Z(a,0)=\sum_{V\subseteq a} w_a(V) Z(0,M^T\mathbf1_V).
$$
Indeed fixing the selected opposite sites changes a factor $1-et_i$
to $1+et_i$ with $e=\pm1$ the parity of selected neighbours.
Their ratio is $(1+t_i^2+2et_i)/(1-t_i^2)$. Expanding gives both
identities. Apply the first to the terms in the second. This argument
also works at a singular threshold. No division by an eigenvalue occurs.

Factor $M_{ij}=x_i\cdot y_j$ in rank $r$ over the binary field. Form
$$
 F(k)=\prod_i(1-(-1)^{k\cdot x_i}t_i),\qquad
 G(k)=\prod_j(1-(-1)^{k\cdot y_j}t_j).
$$
Let $T$ be the unnormalized Walsh transform. The entries of
$T(G\cdot TF)$ are exactly $2^r Z(a,0)$ for $a_i=k\cdot x_i$.
Indeed $TF$ groups selections on the left by the XOR of their labels,
$G$ sums over right selections and the last transform changes signs.

Compute $F,G$ by the same binary recursion as the Walsh transform.
Store at each label the pair $(1-t,1+t)$ or $(1,1)$ if absent.
For each bit, at addresses differing only in that bit replace
$(a,b),(c,d)$ by $(ac,bd),(ad,bc)$. The pair holds the two products
with opposite overall signs, since a set bit in the output reverses
the sign on the second input. This costs $O(r2^r)$ rational operations.
After linear-cost merging, summed over components the cost is
$O(n+r2^r)$ in addition to graph processing and binary elimination,
using $O(2^r)$ working rational entries after grouping.
The ranks of the components add. This bound concerns arithmetic,
not the bit lengths of intermediate products.

## Arbitrary perturbations of a singular threshold

Suppose the crossing graph is connected on all sites, all levels
positive and the partial transpose singular and positive. Then the
fixed-cut equivalence holds in a neighbourhood of the state among
arbitrary density matrices. With internal gates removed the same
test decides separability over $A,B_1,\ldots,B_m$ locally.

Here are the details needed for the [moving hyperplane proof](local-separability.md#moving-a-hyperplane-of-product-vectors).
Use graph basis labels giving actual minus signs, so the missing
label is all ones. Strict deletion gives positivity at every other
label and $0<t_j<1$. The state $H$ has strictly positive X-basis
weights on every label $a\ne\mathbf1$ and zero at $\mathbf1$.
Each $E_j^\Gamma$ lies in the relative interior of a triangle of
separable operators in the edge basis. The three transposed columns
above are independent, trace one after normalization, and vanish at
the all-minus vector. They therefore span the full three-dimensional
linear space of diagonal operators omitting that vector.

Take the cone generated by applying $L$ to the tensor products of
these columns and the occupied X projectors of $H$. The partial
transpose of the output is a positive combination using every
generator. Transposition here is on the controls, so it commutes
with the map on $A$. In the linear span choose a single allowed
edge eigenprojector on each pair, with auxiliary and control
minus labels $u_j,v_j$ never simultaneously one. The map sends
this product with X label $a$ to a graph-basis projector with
label $(a+Mu,v)$ by substitution of the auxiliary word $M^Tx$ at
computational word $x$. To hit $(p,v)$ with $p\ne\mathbf1$ use
$u=0,a=p$. To hit $(\mathbf1,v)$ with $v\ne\mathbf1$ choose
$u=e_j$ where $v_j=0$ and $a=\mathbf1+Me_j$. This is allowed
since every column is nonzero. Thus the span is the whole diagonal
hyperplane support. A positive combination of all generators is
interior there.

The stabilizer twirl and moving hyperplane argument now apply to
the stated grouping, since the missing graph vector is entangled
across every nontrivial grouping cut. This also gives the local
Hilbert–Schmidt distance to cut separability
$\sqrt{d/(d-1)}\max(0,-\lambda_{\min}(\rho^\Gamma))$ in dimension $d$.
Internal gates preserve the conclusion for the two-party cut.

## Formalization

Written proof, without Lean formalization. Run
`python3 -B cut_preparation_check.py` for direct checks of the compression
and the product construction and a comparison against the prefix test.
Run `python3 -B cut_ppt_check.py` for full spectra, variable elimination
and an exact singular threshold.
Run [the boundary check](cut_boundary_check.py) with
`python3 -B cut_boundary_check.py`. For every connected labelled subgraph
of $K_{3,3}$ it solves for the last coherence at a rational zero,
checks the entire reconstructed spectrum and diagonal span, and tests
every connected double cover obtained by exchanging one edge.
