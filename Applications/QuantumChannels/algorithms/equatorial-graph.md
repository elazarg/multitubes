# A sharp correlation radius for graph states

**Theorem.** Fix any connected graph state on $n\ge3$ qubits.
Every vector $c$ of full $X/Y$ correlations with
$$
                     \sum_{W\in\{X,Y\}^n}|c_W|\le1/8
$$
is realized by a fully separable density matrix orthogonal to
the graph state. The constant is best possible, already on
the three-site path. The same is true of every graph basis
vector by local sign changes.

The [general construction](equatorial-construction.md) can
give a very small bound even on three qubits. Here the radius
is independent of size in the stated norm. This is not a
coordinatewise bound on a cube. We must realize one coordinate
at a time **with every other full correlation zero**. The
[three free qubits](uniform-extension.md#three-free-qubits)
give one of these coordinates. The work is to realize the rest.

## Two surviving observables

Use the graph state stabilized by $K_i=X_i Z_{N(i)}$.
Let $T=\prod_i K_i$, including its sign. This is the only
stabilizer, up to sign, in the full $X/Y$ list since the
selected generators give exactly the sites flipped.
The list has distinct commutation characters on the stabilizer
group. Indeed two words differ up to phase by a $Z$ string,
and every nonempty such string anticommutes with some $K_i$.

Twirling by the full stabilizer group leaves just $T$. Twirling
by the subgroup commuting with a different word $W$ leaves
just $T$ and $W$, since the subgroup has index two.
These averages preserve full separability and zero fidelity.

## The exceptional coordinate

In the local eigenbases of the factors of $T$ the graph state
is supported on one parity. The opposite parity gives $T=-1$.
Fix all but three outcomes arbitrarily. If any desired-parity
word is missing, take that product for $T=1$. Otherwise the
four remaining amplitudes have equal modulus by stabilizer
character summation. Indeed the diagonal of the stabilizer
projector is uniform on the words satisfying its diagonal
stabilizer equations. By bit flips make the parity even.
Local phases make the four amplitudes equal since one can
prescribe all three pair sums of the phases. Use on each site
$$
                     (\sqrt3,i)/2 .
$$
The constant in the overlap cancels the three terms of weight
two. Each axial expectation is $1/2$, giving $T=1/8$.
Undo the frame choices and twirl.

## Every other coordinate

Measure in the eigenbases of $W$. If the support is incomplete,
a nonidentity stabilizer diagonal in these bases has proper
support, since $W$ is not a stabilizer up to sign. Violating
its equation permits either total parity by choosing an unused
bit. These products have $W=\pm1$ and $T=0$, since one local
axis differs.

Suppose instead all words occur. In this frame, local phases
convert the graph state to another connected graph state. Indeed
the map from stabilizers to flip masks has trivial kernel and is
therefore bijective. Use the singleton flips as generators.
Diagonal local Clifford gates convert each flipping factor to
positive $X$, leaving the other factors diagonal. Commutation
makes the resulting adjacency symmetric. Connectivity follows
from genuine entanglement by the crossing-edge minor. In this
frame $W$ is the product of all $Z$'s. The factors of $T$ are
$Z$ up to sign on agreements and transverse on disagreements.

Choose an edge of this graph and fix all other qubits in the
computational basis. The conditional state on the edge is the
two-site graph state up to local $Z$ signs. After correcting
those signs, take local Bloch vectors
$$
       (x,0,z),\quad (-z,0,-x),\qquad
                 x=1/\sqrt{10},\qquad z=\pm3/\sqrt{10}.
$$
They form a product orthogonal to the conditional vector, since
its stabilizer projector is $(1+XZ+ZX+YY)/4$. The requested
signal is $\pm3/10$.

If two or more axes disagree choose an edge omitting at least
one disagreement. This is possible since the connected graph
has at least two distinct edges. Then $T$ has expectation zero.
For a single disagreement either it is omitted, or we assign
the first vector to it. Now the magnitude of the $T$ expectation
is at most $x^2=1/10$. After the two-observable twirl cancel
this error with a pure $T$ signal of the opposite sign and
magnitude at least $1/8$ from the preceding construction. The
remaining $W$ magnitude is at least
$$
                \frac{3}{10}\frac{1/8}{1/8+1/10}=\frac16.
$$
Both signs are available. Convexity now gives the promised ball.

## Sharpness

On the three-site path $T$ has axes $Y,X,Y$. The only nontrivial
diagonal stabilizer in these bases is $T$, so its positive parity
is fully occupied with equal moduli. For an orthogonal product
with positive $T$ expectation label the preferred local outcomes
zero. Their word has the required parity. The absolute amplitude
ratios satisfy $0\le r_i<1$. Orthogonality gives
$$
                 1\le\sum_{i<j} r_i r_j\le\sum_i r_i^2.
$$
The function $\log((1-x)/(1+x))$ is decreasing and concave on
$[0,1)$. Hence the product of the three biases
$(1-r_i^2)/(1+r_i^2)$ is at most $1/8$. Mixing preserves this
upper bound. This is the same one-coordinate obstruction as in
the [uniform extension proof](uniform-extension.md).

## Formalization

Written proof without Lean formalization. Run
`python3 -B equatorial_graph_check.py`. It checks the two surviving
characters, the support alternatives and the choice of edge for
all 23,936 full words on the 770 connected labelled graphs of
orders three through five. Of the nonexceptional words 11,466
have missing outcomes and 11,700 have full support. It also
checks the pair calculation and path constraint exactly.
