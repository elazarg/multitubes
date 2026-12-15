# Full separability at rank-width one

**Theorem.** Let a bipartite graph have rank-width at most one.
Under independent Z dephasing with arbitrary site coherences, PPT
on one colour is equivalent to full separability over all individual
qubits. A binary expression gives a linear-size preparation by products
of single-qubit Pauli eigenstates. On a connected graph with an edge at
a positive singular input, the equivalence persists under arbitrary
sufficiently small perturbations of the density matrix.

These are the bipartite distance-hereditary graphs, by
[Oum's characterization](https://www.sciencedirect.com/science/article/pii/S0095895605000389).
The proof below uses only the rank definition. The rank is that
of each separator in a decomposition tree. The matrix between
the two colours can have arbitrarily high binary rank.

The [substitution theorem](substitution.md) uses the same operators
to replace adjacent sites of an even cycle or another certified core.

An alternative [Bloch sphere construction](bloch-caps.md)
specifies exactly which one-site inputs admit product preparations
after every expansion and preserves the corresponding restrictions
on all output qubits.

For trees with every vertex replaced by an independent set the
[copying recursion](copy-branches.md) also certifies the full
squarefree simplex.

## Expressions

Start with a single marked vertex. Combine disjoint expressions in
either of two ways.

* **Union.** Add no edges. Keep both sets of marks.
* **Join.** Add all edges between the marked sets. Keep only the
  first set of marks.

The marks lie in one colour, as is seen by choosing the relative
colouring of the children. A connected graph given this way has a
binary decomposition tree in which the adjacency across each
separator has rank at most one over the binary field. Indeed only
marked sites can acquire later neighbours and they acquire identical
ones. Conversely, root such a tree for a connected graph at an edge.
On each proper subtree the sites with neighbours outside all have
the same nonempty exterior neighbourhood and therefore the same
colour. Mark them. If the children interact they do so by a complete
bipartite graph on their marks. At most one child's marks can
have further neighbours because the parent marks have a single
colour. Keep that child first, choosing either at the root.
Without interaction both sets of marks survive. Disconnected graphs
factor, and restricting the decomposition tree to an induced subgraph
cannot increase the ranks.

For example take a path on $m$ sites and replace every site by two
nonadjacent copies, with complete joins between consecutive pairs.
Build from one end, keeping each fresh pair marked. For $m\ge7$
this gives a single two-connected block with both colours of size
at least six, more than twelve vertices and $2m-3$ independent
cycles. It has unbounded colour cut rank as $m$ grows. Indeed
one copy per pair induces a path, whose alternating colour matrix
has a triangular minor of order $\lfloor m/2\rfloor$.

The implementation also accepts an edge list. Remove isolates,
pendant vertices or false twins (two vertices with the same open
neighbourhood) until no vertex remains. At each deletion the smaller
graph inherits the rank bound. Two sibling leaves of a decomposition
tree have equal nonzero exterior rows or at least one zero row.
In the first case bipartiteness makes them false twins. In the
second case one is pendant or isolated. Conversely, on restoration
replace a leaf of the expression by a union for twins or a join
retaining the old vertex for a pendant addition. The edge-list
preprocessing cost is separate from the circuit bound.

## The scalar test

Use positive coherences $t_i$ first. For every subtree sum
$(-1)^{|S|+e(S)}t_S$ over selections of even marked parity and
write this sum as $a$. Write the sum over odd marked parity as
$-au$. Here $e(S)$ counts induced edges and subscripts denote
products. The full sum is $a(1-u)$, an eigenvalue of the colour
partial transpose multiplied by the dimension. On a leaf $a=1$
and $u=t_i$. Combine children $(a,u),(b,v)$ by
$$
 \begin{array}{c|cc}
 &\text{even sum}&\text{new parameter }w\\ \hline
 \text{union}&ab(1+uv)&(u+v)/(1+uv)\\
 \text{join}&ab(1-v)&u(1+v)/(1-v).
 \end{array}
$$
The join contributes a minus sign precisely for two odd selections.
Reject at a join if $u+v+uv>1$, before dividing. The full sum
there is $ab(1-u-v-uv)$. Every passing node has positive even
sum and parameter in $(0,1]$. A rejection is necessary since
averaging exterior signs gives the colour test on any induced
subgraph. Acceptance is sufficient by the following construction.

## The product preparations to carry

Use unnormalized density operators, multiplying by the dimension.
Let $T$ be the product of Pauli Z on the marks. Split the operator
into $A+D$, its even and odd parts under conjugation by $T$.
Write $X=TA$ and $Y=iDT$. All four operators are Hermitian.
In this proof $C\ge0$ means a nonnegative sum of positive Pauli
products over individual sites. Write $C\succeq_{\pm} B$ when both
$C\pm B\ge0$. If $C,C'$ bound $B,B'$ on disjoint sites then
$CC'$ bounds $BB'$ by averaging the two correlated sign choices.
Juxtaposition between children denotes tensor product.

We maintain two operators $P,R$ with
$$
 P\succeq_{\pm} X,\qquad uP\succeq_{\pm}Y,\qquad
 R\succeq_{\pm}D,\qquad
 \delta=uP-R\ge0,\qquad A=P-u\delta.                      \tag{1}
$$
The state is $(1-u)(P+\delta)+(R+D)\ge0$. On a leaf take
$P=I,R=uI$. The three signals are respectively Pauli Z, $u$
times Pauli Y, and $u$ times Pauli X. For the second child use
$B,E,U,V$ in place of $A,D,X,Y$, parameter $v$, bounds $G,S$
and difference $\epsilon=vG-S$. Primes denote the parent.

### Union

Here
$$
 A'=AB+DE,\quad D'=DB+AE,\quad X'=XU-YV,\quad Y'=YU+XV .
$$
Take $P'=(1+uv)PG$. The product rule immediately gives the
bounds for $X',Y'$ since $w(1+uv)=u+v$. Put
$\delta'=(P'-A')/w$ and $R'=wP'-\delta'$.

To check the remaining signs, write $(P,A,D)$ as a sum of
triples $(1,a,d)$ with operator coefficients
$$
 (1,1-u^2,0)\,\frac{\delta}{u}
   +\sum_{s=\pm1}(1,1,su)\,\frac{R+sD}{2u}.
$$
Pair each triple with a triple $(1,b,e)$ of the other child.
For $\alpha=ab+de$ and $q=db+ae$ we need
$$
 \alpha\le 1+uv,\qquad
 \alpha-w|q|\ge (1-w^2)(1+uv)
              =\frac{(1-u^2)(1-v^2)}{1+uv}.
$$
The first inequality follows termwise. The second is equality
when $de>0$ or exactly one of $d,e$ vanishes. For $de<0$ the
surplus is $2\min(u,v)(w-\max(u,v))\ge0$. When both vanish,
$\alpha=(1-u^2)(1-v^2)$ and $q=0$. This gives nonnegative
coefficients for $\delta'$ and both $R'\pm D'$.

### Join

The new gates apply a phase minus one exactly when both marked
computational parities are odd. Conjugating gives
$$
 A'=AB+XE,\quad D'=DU+YV,\quad X'=XB+AE,\quad Y'=YU-DV .
$$
For example the odd-odd term becomes $DT\otimes T_2 E=YV$.
Put $C=(1+v)B$, $P'=A'+u\delta C$ and $\delta'=u\delta C/w=(1-v)\delta B$.
Then
$$
 P'\pm X'=(P\pm X)(B\pm E)+u\delta[C-(B\pm E)]\ge0
$$
since $B\pm E=(1-v)(G+\epsilon)+(S\pm E)$ and
$C-(B\pm E)=(1-v^2)\epsilon+S\mp E$. For the other bounds expand
$$
 P'=(1-v)PG+W,\qquad
 W=(1-v)P\epsilon+(PS+XE)+uv\delta B\ge0 .
$$
Using $w(1-v)=u(1+v)$ gives
$$
 \begin{aligned}
 wP'&=uPG+vRG+wW+v\delta G,\\
 R'=wP'-\delta'&=RG+uvPG+wW+
                  \delta\left(vG+v(1-v)\epsilon\right).
 \end{aligned}
$$
The first two terms on each line bound the two summands of
$Y'$ and $D'$ respectively. This proves (1).

A zero coherence gives a classical computational bit applying
conditional phase flips to its neighbours. Delete these sites,
work on each active component and restore the bits with their
local corrections. Conversely, conditioning on the bits preserves
the colour test, so this treatment is exact.

## Sampling and local stability

The [algorithm](rank_one.py) stores a circuit for $P,\delta$ and
the six signed bounds at each node. It only needs positive
coherences and an expression. Every scalar and circuit update uses
a bounded number of arithmetic operations given the children.
Store traces. At sums draw a term in proportion to its weighted
trace. At products draw independently. Each selected branch visits
at most the two disjoint children with bounded local work. This
gives linear compilation and sampling cost counting arithmetic
and exact biased coins. For rational inputs of at most $b$ bits
per level and a tree of height $d$, the trace weights need at most
$O(n(d+1)(b+1))$ bits each. Indeed a subtree's parameter is a
ratio of signed sums of products on its $m$ sites, hence uses
$O(m(b+1))$ bits by clearing the input denominators. Take a common
denominator using all local factors to a bounded power per node,
since each expanded term uses each node a bounded number of times.
The sum of subtree sizes is at most $n(d+1)$. There are at most
exponentially many terms with bounded local factors, adding $O(n)$
numerator bits.

Suppose the input is positive on a connected graph with an edge,
and the colour transpose is singular and positive. Every proper
node has $u<1$ by [strict deletion](ring-dephasing.md#the-signed-partition-sum).
The root has $w=1$. Thus **the set of product projectors used by
the circuit is identical for all such inputs**. The only scalar
factors that can vanish are fixed by the tree or the root equality.
The formulas for differences above use only nonnegative terms.

Twirl by the graph stabilizers after transposing one colour. The
resulting columns are separable and supported on the complement
of the all-minus graph vector. Their span has dimension $2^n-1$.
Indeed a linear functional on graph-diagonal operators evaluated
on the transposed thermal state gives a multiaffine polynomial $p$
in the levels, in an invertible signed monomial basis. If it vanishes
on every column it vanishes at every positive singular input.
Write the all-minus polynomial as $Z=a-t_i b$ with $a,b$ on the
other sites. For all sufficiently small positive other levels, their
deletion is strictly passing and $0<a/b<1$ by sign monotonicity.
The input with $t_i=a/b$ is a singular pass by the prefix test.
Thus $p$ vanishes identically under this rational substitution.

The polynomial $Z$ is irreducible. Multiaffinity forces disjoint
variable sets in any factorization. After normalizing the constants
to one the coefficient across two different factors is $+1$,
impossible on an edge. Connectivity excludes the factorization.
Consequently $a,b$ are coprime and $Z$ divides $p$. Comparing
individual degrees makes $p$ a constant multiple of $Z$.
This proves the claimed span. Each column has strictly positive
weight, giving a diagonal neighbourhood on that support. The
[twirl and moving hyperplane argument](local-separability.md#moving-a-hyperplane-of-product-vectors)
now proves local equivalence, including arbitrary perturbations.

## Formalization

Written proof without Lean formalization. Run
`python3 -B rank_one_check.py` with assertions enabled. The
[check](rank_one_check.py) expands all output circuits in the Pauli
basis and checks the three signed bounds and the state against
a direct stabilizer calculation. It solves
for the last level at exact singular inputs for all ordered expressions
through five leaves and two nine-site examples. The additional
decisions are compared with a separate cut-rank implementation.
The edge-list sampler also handles zero sites. Exact rational
intermediate weights can be large on a deep tree.
