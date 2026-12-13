# What can counts tell us after dephasing?

Suppose the four pinned counts of a two-port network are
$(1,1,1,4)$. Divide by seven to get a probability distribution.
Two possible coherent preparations have amplitudes

$$
 \frac{1}{\sqrt7}(1,1,1,2),\qquad
 \frac{1}{\sqrt7}(1,1,1,-2).
$$

Independently halve each qubit's off-diagonal entries in the display
basis. The first output is separable. The second remains entangled.
The display probabilities stay exactly the same throughout.

We give a linear-time separability test on forests that explains the
example and gives **sharp bounds when the phases are unknown**. It uses
one real number per remaining vertex. A dense density matrix for $k$
qubits has $4^k$ entries.

## From classical counts to a choice of state

For any nonzero count table $F$ the positive square-root encoding
has amplitudes $\sqrt{F(x)/\sum F}$. Across any cut this pure state
is a product exactly when the table factors. Indeed, a product state
has product probabilities, and conversely positive square roots
preserve a product. Thus [the finest independent partition](../../../RESULTS.md#result-32)
also describes this particular pure state.

That choice of amplitudes is extra information. Uniformly sampling
equilibria gives a classical distribution. Even preparing a uniform
superposition of extensions and discarding a register that records
the entire extension gives a diagonal mixture. Neither procedure
justifies assuming coherent positive amplitudes.

For $0\le t_i\le1$ apply independent dephasing at each qubit. The
channel preserves both populations and multiplies off-diagonal
entries by $t_i$. Equivalently mix the identity channel with complete
Z dephasing in proportions $t_i$ and $1-t_i$. Thus for amplitudes $a$,

$$
 \rho_{xy}=\frac{a(x)\overline{a(y)}}{\sum_z |a(z)|^2}
    \prod_{i:x_i\ne y_i} t_i .
$$

All diagonal observations survive unchanged. Complete dephasing gives
a fully separable mixture even when the classical distribution has
no independent split. We study this specific noise model.

## The forest rule

Fix a bipartition $A|B$ of the qubits. Assume nonzero amplitudes of the form

$$
 a(x)=a_A(x_A)a_B(x_B)\prod_{ij\in E}q_{ij}^{x_i x_j},
 \qquad q_{ij}\in\mathbb C\setminus\{0\}.
$$

Only crossing edges appear in $E$. Factors internal to a side are
arbitrary nonvanishing functions. This includes all nonzero two-bit
amplitude factors on the crossing graph. Dividing out their one-bit
factors leaves the cross ratio $q=a_{00}a_{11}/(a_{01}a_{10})$.

For a leaf of residual coherence $v$ define

$$
 g(q)=\frac{|1-q|^2}{|q|},\qquad
 h=\frac{v\,g(q)}{2(1-v^2)},\qquad
 b(v,q)=\frac1{\sqrt{1+h^2}+h}.
$$

Set $b(1,q)=0$ for $q\ne1$, and $b(v,1)=1$ throughout.

1. Delete trivial edges $q=1$ and edges incident to an initially
   completely dephased vertex.
2. If the remaining graph is a forest, choose any leaf with coherence
   $v$ and let $u$ be its neighbor's coherence.
3. If $u>b(v,q)$ report entanglement. Otherwise delete the leaf and
   replace $u$ by $u/b(v,q)$. Repeat. An edgeless graph passes.

**Theorem.** For this class, the following are equivalent.

* The test passes.
* The partial transpose across $A|B$ is positive semidefinite (PPT).
* The state is separable across $A|B$.

If the entire amplitude graph is a forest with only one-bit local
factors, use its two-coloring as the cut. Passing then characterizes
**full separability**, a mixture of products of individual qubit states.
For a cut with nontrivial internal factors the conclusion only concerns
the two sides. There is no general PPT sufficiency claim in higher dimensions.

## Why the test works

Local invertible diagonal filters on the two sides commute with
dephasing and preserve separability and PPT in both directions.
Remove $a_A,a_B$ this way, ignoring normalization. A site at $t_i=0$
is already a classical label. Conditional on its value, the adjacent
factors become invertible one-bit filters on the other vertices.
Projection onto either value and mixing back prove the deletion rule.

**One leaf.** We may transpose the side containing the leaf, since
switching sides takes the global transpose. Order the partially
transposed matrix in two blocks by the neighbor bit. Write the
smaller partially transposed matrix with the leaf removed as
$\left(\begin{smallmatrix}P&uR\\uR^*&Q\end{smallmatrix}\right)$.
Write $K=\left(\begin{smallmatrix}1&v\\v&1\end{smallmatrix}\right)$
and $D=\operatorname{diag}(1,q)$. Before transposing the leaf the
extra factor in block $(a,b)$ is $D^a K (D^*)^b$. Transposition
makes it $(D^*)^b K D^a$. Apply the block diagonal congruence with
left multipliers $I,(D^*)^{-1}$ on the leaf. The result is

$$
 \begin{pmatrix}
 P\otimes K & uR\otimes L\\
 uR^*\otimes L^* & Q\otimes K
 \end{pmatrix},\qquad L=D^* K D^{-1}.
$$

This congruence is only used to test positivity. It need not be local
to the cut. For $v<1$ whiten both leaf blocks by $K^{-1/2}$. The
matrix $M=K^{-1/2}LK^{-1/2}$ has determinant of modulus one. Direct
multiplication gives

$$
 \operatorname{tr}(K^{-1}L K^{-1}L^*)=2+\frac{v^2 g(q)^2}{(1-v^2)^2}.
$$

Its singular values are $\sigma,1/\sigma$ with
$\sigma-1/\sigma=2h$, hence $\sigma=1/b(v,q)$. Using the two singular
vector bases separately in the two neighbor blocks gives a direct
sum of smaller tests, replacing $u$ by $u\sigma$ and $u/\sigma$.
Only the larger one matters. Shrinking off-diagonal blocks is a
convex mixture of leaving them alone and changing their signs.
If $u\sigma>1$, fixing every other bit to zero gives a negative
two-by-two minor. At $v=1$ with $q\ne1$ and $u>0$ the off-diagonal
block already has a column outside the range of the rank-one $K$
on the two-qubit restriction, precluding positivity. This proves
the PPT recursion, including equality.

**Why PPT suffices here.** On an isolated edge the calculation gives

$$
 (1-u^2)(1-v^2)\ \ge\ uv\,g(q).
$$

By the [two-qubit theorem of the Horodeckis](https://arxiv.org/abs/quant-ph/9605038)
this is equivalent to separability. At each successful removal assign
the edge a two-qubit state with endpoint coherences $v,b(v,q)$.
At each vertex the assigned coherences multiply to its original
coherence, including any unused residual as a one-qubit factor.
An edge deleted because of complete dephasing may use zero at that
endpoint and one at the other, with the zero retained on the vertex.

Take the tensor product of the separable edge states and the remaining
one-qubit factors. At each vertex locally map the all-zero copies to
$|0\rangle$, all-one copies to $|1\rangle$, and mixed strings to zero.
The resulting entries multiply, exactly reproducing $\rho$ up to
normalization. These local operations preserve separability. Restore
the within-side filters. This proves sufficiency and the stronger
full-separability statement for a two-colored forest. The argument
uses the recursive **allocation** of coherence to edges, separately
from the matrix congruence.

## Unknown phases and sharp thresholds

For fixed $r=|q|$, $g(q)=r+r^{-1}-2\cos(\arg q)$ ranges from
$g(r)$ to $g(-r)$. The capacity $b$ decreases with both $g$ and
the incoming coherence. With a fixed forest and known magnitudes,
run the rule twice, retaining the same leaf order and treating
a trivial edge as having capacity one.

* If all negative real choices pass, every choice of phases passes.
* If all positive real choices fail, every choice of phases fails.
* Otherwise the two real choices witness different answers.

This assumes the specified pair factorization of the **amplitudes**.
Higher-order phases invisible in the probabilities can violate it.
For a given edge, conditioning the other bits to zero gives
$r=\sqrt{F_{00}F_{11}/(F_{01}F_{10})}$. The condition $q=1$ can
remove an edge, but $r=1$ alone cannot.

For equal residual coherences $t$ on a single edge the threshold
is $t^2+t\sqrt{g(q)}=1$. In particular at positive real $q\ge1$
it is $t=1/\sqrt q$. In the opening example $g(2)=1/2$ and
$g(-2)=9/2$. At $t=1/2$ the left side of the two-qubit inequality
is $9/16$ while the right sides are $1/8$ and $9/8$. Thus the
classification changes while all counts stay fixed. For exponential
decay $t=e^{-\gamma s}$ with $\gamma>0$, the positive preparation
becomes separable at time $\log(2)/(2\gamma)$ although off-diagonal
entries persist. This is a finite-system separability threshold.

## A threshold for arbitrarily long chains

Put the same interaction $q\ne1$ on every edge of a path, with the
same residual coherence $t$ at every vertex. Let $z$ solve
$1-z^2=z\sqrt{g(q)}$ in $(0,1)$. The two-qubit threshold is $z$.
The threshold for **all finite path lengths** is its square,

$$
 t_* = z^2 =
 \left(\sqrt{1+g(q)/4}+\sqrt{g(q)}/2\right)^{-2}.
$$

For $t\le t_*$ every finite path is fully separable. For $t>t_*$
all sufficiently long paths have negative partial transpose across
the alternating cut. With $q=2$ the thresholds are $1/\sqrt2$ and
$1/2$. At $t=0.6$ a single interacting pair is separable while a
sufficiently long chain is entangled. The choice $q=-1$ gives
$3-2\sqrt2$, the linear cluster case studied by Kay.

To see the difference, eliminate leaves from one end. Starting at
$x_0=t$, iterate $x_{j+1}=t/b(x_j,q)$. An iterate greater than one
means failure. For $t>0$ the sequence is nondecreasing. It survives
arbitrarily many steps precisely when $t\le\max_x x b(x,q)$.
Indeed any $x$ with $t\le x b(x,q)$ bounds the iteration from above.
Conversely an iteration surviving forever has a limit satisfying
$t=x b(x,q)$ by continuity, using $b(1,q)=0$.

For $u=b(x,q)$ the edge equality gives $g(q)xu=(1-x^2)(1-u^2)
\le (1-xu)^2$, with equality in the inequality at $x=u=z$.
Hence the maximum is $z^2$. The same argument on complete rooted trees
with $d$ children per internal vertex gives $\max_x x b(x,q)^d$,
by eliminating one generation at a time. These are thresholds for
families of finite states. They require neither a thermal equilibrium
assumption nor a claim about a singularity in a thermodynamic potential.

### How long must the chain be?

Let $N(t)$ be the shortest entangled path, counting vertices. As
$t$ decreases to $t_*$ from above,

$$
 \boxed{\displaystyle
 N(t)\ \sim\ \frac{\pi}{2}
     \sqrt{\frac{1-t_*^2}{t-t_*}}.}
$$

For example take $q=2$, so the display counts can be realized by
placing a four-state looped chain on each edge, with every positive
level forcing both endpoint ports on. Loop the ports too.
A display with $m$ active edges has $4^m$ extensions and positive
square-root amplitudes proportional to $2^m$.
At $t=0.6$ two and three vertices pass, and four fail. For $t=0.5+10^{-4},0.5+10^{-6},0.5+10^{-8}$ the recursion gives respectively
135, 1,360 and 13,603 vertices.

At the first failing length **every proper reduced state is fully
separable**. Indeed tracing out vertices sums over their common
computational basis values in the row and column. For each assignment,
the remaining graph is a union of shorter paths. Edges incident to
fixed bits give only local filters, and all these shorter path states
are fully separable. Mixing preserves full separability. The full state
has negative partial transpose across the alternating cut. This does
not by itself prove genuine multipartite entanglement in the sense of
excluding mixtures over varying bipartitions.

**Proof of the asymptotic.** Suppress $q$ and put $H(x)=xb(x)$.
Equality in the edge test gives the exact identity

$$
 (1-H(x))^2-gH(x)=(x-b(x))^2 .
$$

The decreasing function $b$ is a smooth involution near its fixed
point $z$, by symmetry of the edge condition, so $b'(z)=-1$.
Expanding the identity at $z$ gives

$$
 t_*-H(x)=a(x-z)^2+O(|x-z|^3),\qquad
 a=\frac4{2(1-t_*)+g}=\frac{4z^2}{1-z^4}.
$$

Write $\epsilon=t-t_*>0$ and $y=x-z$. One step advances by
$(\epsilon+t_*-H(x))/b(x)$. For $|y|\le\delta$ this is
$(\epsilon+a y^2)(1+O(\delta))/z$, uniformly for small $\delta$.
Outside this interval the advance is bounded below by a positive
constant depending on $\delta$, by uniqueness of the maximum.
The initial value tends to $z^2<z$. Monotonicity of the update map
bounds the entry and exit overshoots by $O(\epsilon+\delta^2)$.

On an interior step the relative change in $\epsilon+a y^2$ along
the step is $O(\delta)$ for $\epsilon<\delta^2$, by the step bound.
Thus integrating $z/(\epsilon+a y^2)$ over that step gives
$1+O(\delta)$. Summing, multiplying by $\sqrt\epsilon$ and letting
$\epsilon$ tend to zero gives $\pi z/\sqrt a$ up to relative
$O(\delta)$, since both integration endpoints stay away from zero
for fixed small $\delta$ and have opposite signs. Let $\delta$ tend
to zero. The bounded number of endpoint steps does not affect the
limit. Substituting $a$ gives the formula. This is the classical
[inverse-square-root delay at a saddle-node](https://arxiv.org/abs/0807.1546)
applied to a spatial recursion. The diverging quantity is the length
of a finite chain.

## Prior work

[Yu and Eberly](https://arxiv.org/abs/quant-ph/0305078) distinguish
dephasing from loss of entanglement. [Kay](https://arxiv.org/abs/1008.2316)
studies thermal graph states on trees, including PPT and full separability.
The graph-state interaction $q=-1$ gives the familiar factor
$b(v,-1)=(1-v)/(1+v)$. Here we use a cut-specific singular-value
calculation for arbitrary nonzero complex pair amplitudes and independent
local dephasing. The proof and the phase bounds are by Codex. Priority
for the generalization has not been established.

## Formalization

`QuantumTransport.QubitDephasing.dephaseZ_apply` in
[QubitDephasing](../QuantumTransport/QubitDephasing.lean) verifies the
single-qubit complete dephasing operation. The forest theorem is a
written proof using the two-qubit PPT criterion. It is not checked in Lean.

## Checks

[The solver](forest_dephasing.py) uses linear time and storage in the
input graph in the real arithmetic model. It rejects residual cycles.
Its floating-point comparisons can be unreliable near equality.
[The NumPy check](forest_dephasing_check.py) constructs full complex
density matrices with arbitrary local filters and compares the decision
with the least eigenvalue after partial transpose on 600 seeded instances
with two through six qubits. This tests the PPT calculation directly.
The separability implication rests on the proof.
`first_entangled_path` counts the required steps in constant storage.
The check also compares the scaled lengths with the predicted limiting
constant for four interactions.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B Applications/QuantumChannels/algorithms/forest_dephasing_check.py
```
