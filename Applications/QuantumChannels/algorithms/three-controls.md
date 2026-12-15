# Compressing a joint party and separating three arbitrary sites

Choose any three qubits in a bipartite graph state under independent
phase noise. Transpose one colour. If the result is positive, it
is separable over the three individual qubits and a single party
holding all remaining sites. The three qubits can meet both colours
and share neighbours arbitrarily. In particular they can induce a
path, although the [extension from an arbitrary slice](path-transfer.md)
is entangled on that very path.

The argument preserves the physical constraints by compressing
the joint party **before** preparing the state. To keep $m$
qubits separate it replaces any number of other sites by at most
$2^m-1$ auxiliary sites, regardless of how those sites interact.
The compression can introduce triangles. It is useful to state
the result for a signed operator on arbitrary simple graphs.

The [Bell formulation](bell-compression.md) gives an exact
test on $m$ pairs and a polynomial condition for all surroundings.
The [four-control calculation](four-controls.md) uses it to
separate four arbitrary qubits on the transposed side.

## One test graph for each induced graph

Write $K_S$ for the stabilizer product on $S$, and put
$$
 A_G(t)=\sum_S(-1)^{e_G(S)}t_S K_S,\qquad
 Z_G(x)=\sum_S(-1)^{|S|+e_G(S)}t_S\chi_x(S),
 \qquad \chi_x(S)=(-1)^{|x\cap S|}.
$$
The eigenvalues are $Z_G(x)$ with plus signs on $x$. Addition
of masks is XOR. A pass means $A_G(t)\succeq0$ and a strict pass
means positive definiteness. On bipartite graphs $A_G$ is the
unnormalized colour transpose. On other graphs the formula is
a definition without a physical transpose interpretation.

Fix the induced graph $F$ on the $m$ sites $B$ to be kept
separate. Form $J(F)$ by adjoining one site for each nonempty
subset $d$ of $B$, adjacent to exactly $d$, with no edges
among the added sites.

**Compression theorem.** Over arbitrary simple graphs, the
following statements are equivalent.

1. At every pass on any graph inducing $F$, the operator $A_G$
   is separable over the sites of $B$ individually and their
   complement jointly.
2. The same assertion holds on $J(F)$.

For the original bipartite problem the second assertion suffices.
For fixed $F$ it has a bounded number of real parameters and can
in principle be decided by real quantifier elimination. In matrix
dimension $d_0$ at most $d_0^2$ pure products suffice by convexity
in the trace-one hyperplane.

### Compressing the scalar values

Let $H=G-B$ and let $M$ be the adjacency from $B$ to $H$ over
the binary field. Work at a strict pass. By the
[signed logarithm](signed-log.md), for each sign label $x$ on $H$,
$$
 -\log Z_H(x+Mu)=\sum_{d\subseteq B} h_d(x)\chi_d(u),
 \qquad |h_d(x)|\le h_d(0).                                  \tag{1}
$$
Indeed group the convergent series by the image under $M^T$
of each exponent vector modulo two. The sign from $x$ is the
only possible cancellation.

Give site $d\ne0$ of $J(F)$ coherence $r_d=\tanh h_d(0)$.
Keep the coherences on $B$. Choose independent signs $\sigma_d$
with mean $\tanh h_d(x)/r_d$, arbitrary when $r_d=0$. Then
$$
 Z_H(x+Mu)=c_x\,\mathbb E\prod_{d\ne0}(1-\sigma_d r_d\chi_d(u)),
 \qquad c_x=e^{-h_0(x)}\prod_{d\ne0}\cosh h_d(x)>0 .            \tag{2}
$$
Let $M_*$ have rows $d$ and let $y$ be the mask of negative
signs $\sigma_d$. For all $u$ and control labels $b$,
$$
 Z_G(x+Mu,b)=c_x\,\mathbb E Z_{J(F)}(y+M_*u,b).                \tag{3}
$$
To see this, fix a selection $S$ on $B$. Its remaining factor
on the left is $Z_H(x+M(u+S))$. Formula (2) gives precisely
the sum over the independent auxiliary sites on the right.

The compressed input passes strictly. To check this, scale all
original coherences continuously from zero to their final values.
The original input stays strict by averaging signs, so the
coefficients (1) vary continuously. At $x=0$ the signs in (2)
can all be taken positive. Equation (3) therefore keeps the
all-minus value on $J(F)$ strictly positive throughout the path.
Until a first zero it is the smallest signed value by the signed
logarithm. By continuity a first zero would also make it vanish.

### Compressing the operator

Write $|x\rangle_H$ for a graph basis vector of $H$, with
phases fixed by applying its controlled-Z gates to the product
of the indicated X eigenvectors. The full graph vector at
$(x,b)$ is
$$
 2^{-m/2}\sum_z(-1)^{|z|+e_F(z)}\chi_b(z)
                   |x+Mz\rangle_H\otimes|z\rangle_B .          \tag{4}
$$
For each $y$ map $|y+M_*u\rangle$ on the added party to
$|x+Mu\rangle_H$ for every $u$, killing every other basis vector.
This is well defined since the singleton rows make $M_*$
injective. The map need not be an isometry. Applied on both
sides of a density matrix, a local linear map preserves the
cone of product mixtures. By (4) it sends graph projectors on
the chosen orbit to the corresponding graph projectors and
kills all the others.

Average the outputs with weight $c_x/|\ker M|$. By (3) each
desired eigenvalue on the orbit is obtained exactly, since it
has $|\ker M|$ preimages. Sum over representatives of the
cosets of $\operatorname{im}M$. This proves sufficiency, including
when $M$ has deficient rank. Necessity follows by taking $G=J(F)$.
For a singular pass first shrink all coherences uniformly and
then use closedness of the separable cone.

## Three sites

**Theorem.** The compression test passes for every $F$ with at
most three vertices.

If $F$ has maximum degree at most one, use the
[matching construction](matching-controls.md). Its proof uses
only the signed sums, so also applies to arbitrary ambient graphs.
It remains to consider a path and a triangle.

Use the squarefree reciprocal $b(U)=[z_U]1/Z_G(z)$ in formal
variables. The operator to check on each induced graph has
eigenvalues
$$
 f(x)=2^{-n}\sum_S(-1)^{|S|+e_G(S)}\chi_x(S)b(V-S).           \tag{5}
$$
Indeed the [squarefree expansion](squarefree.md) is coefficient
algebra and remains valid after multiplying the coefficient
of every $K_S$ by $(-1)^{e_G(S)}$. Its weights at a pass are
nonnegative by averaging signs. To dress induced terms in the
ambient graph, fix computational bits on omitted sites and apply
the corresponding local signs. Joining two graphs at a control
still works, since the edge counts add and the joining map
acts only on the two copies of that control. This also removes
auxiliary leaves. Isolates factor.

Here are two kinds of separable tables in the graph basis.

* Fix one Pauli on each control. The label shifts generated
  by $Z,X,Y$ at $i$ are respectively $i,N(i),i+N(i)$ in
  singleton notation. The indicator of any coset of the chosen
  shifts gives a positive operator invariant under dephasing
  in each chosen axis. It is therefore a mixture of control
  basis projectors times positive operators on the joint party.
* Choose a triangle. On each of its vertices take the vector
  $(1,-a)$ with $a=-2+\sqrt3$, and elsewhere take $(1,0)$.
  Dephase by averaging stabilizer products. Up to a common
  factor the entries at zero, one, two or three plus signs
  on the triangle are $0,1,3,4$ respectively, independent of
  every other label. Indeed the four amplitudes are
  $1+3a-3a^2-a^3$, $(1+a)(1+a^2)$, $(1-a)(1+a^2)$ and
  $1-3a-3a^2+a^3$. Square and use $a^2+4a+1=0$.

On a triangle alone (5) reads $0,1,2,2$ by number of plus signs.
Use half the second table and half of each indicator pairing
a singleton with its complementary pair. The latter are the
cosets for three Y axes. An edge alone has zero at all minus
and one elsewhere, a sum of half the three pairs among the
nonzero labels. These pairs are cosets from the edge Pauli axes.

Keep all three controls and discard auxiliary leaves. The
remaining masks are a subset of $3,5,6,7$ in ordinary binary
notation with controls $1,2,4$ along the path. For a path the
empty subset is a tree. Mask 3 or 6 alone gives a triangle
with a leaf. The [finite certificate](three_controls_certificate.txt)
supplies nonnegative sums of the two kinds of tables in the
other 13 path cases and all 16 triangle cases. At most seven
sites occur. Every denominator divides 16.

If a control is deleted, remove auxiliary leaves and isolates
again. At most two auxiliaries can touch both surviving controls.
Without a control edge this leaves at most a four-cycle. With
a control edge it leaves an edge, a triangle or two triangles
sharing that edge. The four-cycle and the last graph occur
on the path with mask 5 or 7 alone respectively. There is
only one auxiliary in each of these two certificates, so
they are fully separable and can be relabelled freely.
This covers all induced graphs and proves the theorem.

## More controls at no cost

One may leave a three-site path or triangle and any disjoint
matching and isolates outside the joint party. First put the
matching and isolates into the joint party. In its graph basis
retain only the labels with minus signs on these extra vertices
and erase those bits. By (4) this local map keeps the desired
slice, since the extra vertices have no edges to the triple.
Restore that slice to the full operator by the matching formula.
Its auxiliary map reads only the computational bits of the
remaining joint party, so every control stays separate.

For a bipartite graph use the conclusion on the colour transpose.
When the joint party meets both colours, undoing the transpose
on just part of that party can destroy positivity there.
The result constrains witnesses on the transposed side and
does not assert a common preparation over all physical qubits.

## Formalization

Written proof and integer certificates without Lean formalization.
Run `python3 -B three_controls_check.py`. Each certificate row
contains a bit mask of neighbourhoods, a denominator and pairs
of column index and numerator. The first 13 rows treat paths,
the remaining 16 triangles. Order the distinct Pauli cosets
avoiding zero lexicographically as sorted lists, followed by
triangles in lexicographic order. The [checker](three_controls_check.py)
verifies the tilted column in exact quadratic arithmetic and
checks all 29 sums by Walsh inversion and integer reciprocal
convolution. It uses no optimization package.
