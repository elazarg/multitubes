# When is the product bound exact?

Four Boolean ports have six observed pairs. Prescribe four extensions
at the empty display and each singleton, and 24 per pair. The product
bound says that at least $4^4(6/4)^6=2916$ extensions are needed at
the full display. Can a network achieve exactly that?

Yes. Each pair needs one factor of two from its endpoints. Each
vertex has two such factors to spend. Distributing six factors across
four vertices is possible, even though assigning an entire four-state
private variable to each edge would exhaust the supply after four edges.
The interesting point is **necessity**. Every network attaining the
bound must make its private factors available in this way.

## Statement

Take a connected simple observation graph $G=(V,E)$ on $k\ge3$
ports with $m\ge k$ edges. Prescribe pinned extension counts
$F(\varnothing)=F(i)=t$ and $F(ij)=t n_e$ for $e=ij\in E$,
with integers $1\le t\le n_e$. Leave other proper displays free.
The [graph product bound](pinned-cycles.md) gives

$$
 F(V)\ \ge\ L=t^k\prod_{e\in E}\frac{n_e}{t}.
$$

**Theorem.** Put $h_e=t/\gcd(t,n_e)$. Equality is attainable if and
only if every $W\subseteq V$ satisfies

$$
       \boxed{\displaystyle\prod_{e\in E(W)} h_e \ \mid\ t^{|W|}},
       \qquad E(W)=\{ij\in E:i,j\in W\}.
$$

This includes integrality. Even when $L$ is integral, sparsely
connected extra ports can hide a local obstruction. For instance,
take $t=4,n_e=6$ on a six-vertex clique with five added leaves.
The whole graph has 20 edges on 11 vertices and passes its own
divisibility test. The clique alone needs fifteen factors of two
and has only twelve. Thus equality is impossible.

## Why a network must split the factors

We show there are integers $d_{ie}\ge1$ at the incidences with

$$
      \prod_{e\ni i}d_{ie}\mid t,\qquad
      h_{ij}\mid d_{i,ij}d_{j,ij}.
$$

This implies all the displayed tests by multiplication. When $m=k$
orient the unique cycle consistently and the branches towards it.
Give each edge its entire $h_e$ from its tail. Each vertex pays once.

For $m>k$ remove leaves down to the 2-core. Fixing a leaf $j$ off
retains the other prescribed counts. For its incident edge $ij$,
log-supermodularity gives $F(V)\ge n_{ij}F(V\setminus\{j\})$.
The product bound changes by exactly this factor, so equality descends.
On restoration each leaf pays its own edge demand. We now have
minimum degree two and strictly more edges than vertices. Write $V$ for the remaining
vertex set in the next two steps.

**Each vertex can spare a singleton factor.** Fix any vertex $i$.
We can orient the graph so that all outdegrees are positive and
$i$ has at least two outgoing edges. Delete $i$ temporarily. Each
remaining tree component has at least two edges back to $i$ by the
degree sum. Direct each tree toward one such exit and use that exit
toward $i$. In components containing a cycle, orient toward a directed
cycle as above. Direct all unused edges at $i$ outwards. At degree
at least three this leaves at least $\lceil\deg(i)/2\rceil$ outgoing
edges. At degree two a tree component would use both edges and the
original connected graph would have just one independent cycle.

In the [order insertion proof](pinned-cycles.md#building-the-order),
each hidden point has a label consisting of the marks above it.
At the final stage the empty-label points are inserted as maximal
points. The multiplier $w(S)\ge1$ at each insertion decreases weakly
with the display. Charge $w(ij)$ to $w(j)$ for each edge directed
toward $j$. Each singleton has $\deg(j)-1$ available copies, and
our chosen $i$ has one left over. No insertion increases the ratio
in the product inequality. Equality therefore forces $w(i)=1$.
Repeat the orientation argument for every $i$ at that same insertion.
All edge and full-display multipliers must also be one. Hence we can
discard these points, equivalently fixing them present, without
altering any nonempty count used below.

**Only disjoint private components can pay.** Points labelled $\{i\}$
form a private order $P_i$ with exactly $t$ upsets. Different private
orders are incomparable. Choose a uniform upset $x_i$ independently
in each. Let $w_e(x_i,x_j)$ count compatible choices of points
labelled exactly $\{i,j\}$. It is increasing and at least one, since
all such points may be absent. At display $ij$ the only choices are
these points and the two private upsets. Thus $\mathbb E w_e=n_e/t$.

At the top, realize all edge choices together, omitting points with
any other nonsingleton label. This is legal because a successor's
label is contained in its predecessor's label. By association,

$$
 F(V)\ge t^k\mathbb E\prod_e w_e
       \ge t^k\prod_e\mathbb E w_e=L .
$$

If any two factors had positive covariance, multiplying those two
first and applying association to the rest would give strict inequality.
By the [zero covariance criterion](two-port-scaling.md#mn2--when-monotone-functions-have-zero-covariance)
for increasing functions on uniform upsets, no connected component
of the comparability graph of $P_i$ can influence two different
edge factors. Let $d_{ie}$ be the product of the numbers of upsets
of the components influencing $w_e$ at $i$. Their product divides
$t$. The mean of $w_e$ is an integer sum divided by
$d_{ie}d_{je}$, so its reduced denominator $h_e$ divides that product.
This proves necessity.

## Allocating factors and building the network

For each prime $p\mid t$, an edge needs $v_p(h_e)$ tokens and each
vertex has $v_p(t)$ slots. Match each token to a slot at one of its
two endpoints. The subset tests are exactly the capacitated matching
conditions. Indeed, for any group of tokens take $W$ to be the union
of their endpoints. Their number is bounded by the demand of $E(W)$.
Conversely that demand must fit the slots of $W$.

From a matching take the assigned powers at each incidence as $d_{ie}$,
so $d_{ie}d_{je}=h_e$. Use identity loops everywhere and the following
monotone implications.

* For each port $i$ give it a private chain of size $d_{ie}$ for each
  incident edge and one more of size $t/\prod_e d_{ie}$. Every positive
  level forces the port on.
* For $e=ij$ put $D=d_{ie}d_{je}$. Give an extra chain
  $n_e D/t-D$ positive levels in addition to zero. Its positive
  levels require both ports on and the two corresponding private
  chains at their tops. The number of positive levels is a nonnegative
  integer. When both ports are on this replaces $D$ choices by
  $n_eD/t$. Each edge uses distinct chains, so the gains multiply.
* Make any active port force a separate $t$-state chain to its top.
  This raises the empty count to $t$ without affecting other displays.

The full count is $L$ and every prescribed edge has count $tn_e$.
Any integral surplus at the top can be added by a final chain whose
positive levels force every preceding variable to its top. $\square$

## Algorithm and limits

[The solver](pinned_equality.py) avoids integer factorization. Use a
[coprime basis](https://cr.yp.to/lineartime/dcba-20040404.pdf) for
$t$ and all $h_e$. The elementary implementation splits overlapping
bases $a,b$ into $a/g,b/g,g$ for $g=\gcd(a,b)>1$, dropping units
and adding the two exponent vectors for the common factor. Each
step divides the product of the bases by $g$, so the number of steps
is at most the input bit length for these integers. All primes in one
final base give the same capacity and demand vector up to a common
multiple. Run one matching per base, with the base exponents as
capacities and demands. The total number of tokens is at most
$m\log_2 t$. The decision and divisor certificates take polynomial
time in the bit model. Explicit network tables can be much larger.

`find_allocations` uses augmenting paths. A failed search returns the
reached vertices. Their slots are full of tokens with both endpoints
inside the set, and the unassigned token is internal too. This gives
a directly checkable violation. `equality_by_blocks` gives an alternative
[local test at articulation vertices](separator-budget.md).

For common $n$, [the scale solver](pinned_graph.py) first uses
[Result 33](pinned-cycles.md) and the exact tests for
[doubling](pinned-doubling.md) and [tripling](pinned-tripling.md).
At a candidate $t$ with desired top $td\ge L$, a successful allocation
certifies feasibility including surplus. Failure rules out $t$ if
$td=L$. With slack, failure alone does not decide feasibility. In
particular this theorem does not compute every higher-scale minimum.

## Formalization

The rigidity and realization arguments are written proofs by Codex.
They have not been formalized in Lean. Matching and coprime refinement
are standard algorithms. The reduction from arbitrary network
realizations is the content of the necessity proof.

## Checks

```sh
python3 -B Applications/Networks/algorithms/pinned_equality_check.py
python3 -B Applications/Networks/algorithms/pinned_graph_check.py
```

The checks compare matching to every subset test on small graphs,
exercise heterogeneous counts, verify returned obstructions and
recount constructed witnesses from the Bellman constraints.
