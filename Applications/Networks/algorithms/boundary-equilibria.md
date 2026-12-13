# Preserving every visible equilibrium with the fewest hidden vertices

Two Boolean ports have no edges between them. With zero floors and no other
vertices their only equilibrium is $00$. Add a hidden Boolean identity loop
feeding both ports. The equilibrium set seen at the ports becomes
$\{00,11\}$. In both pieces every request $u$ has least response $u$.
No network on these two ports alone can realize the second behaviour.

This example illustrates two separate questions. What can a surrounding
system observe about **all** equilibria of a piece? How many hidden vertices
does an equivalent piece need? The first question has an answer on arbitrary
complete chains. For finite networks on finite chains the second has an
exact answer and a [minimization algorithm](boundary_minimize.py).

## Every response from two observations

At each vertex $v$ impose
$$
 x_v=b_v\vee I(x)_v,\qquad I(x)_v=\bigvee_{e:w\to v}T_e(x_w).
$$
The fibers are complete chains, each $T_e$ is monotone, and $b$ is the vector
of fixed floors. Write $L(b)$ for the least solution. Ports are named vertices,
$\pi$ reads their values, and $\iota u$ puts requests at the corresponding
vertices with bottom elsewhere, joining requests that share a vertex.

Keep the [boundary closure](boundary-closure.md) $C(u)=\pi L(b\vee\iota u)$
and the set $S$ of port tuples of equilibria at the original floors.
The word *unforced* below means that no extra requests have been imposed.
The fixed floors remain in force.

**Response theorem.** The exact set of port tuples at any request $u$ is
$$
                    R(u)=\{C(u)\vee s:s\in S\}. \tag{1}
$$
Neither continuity nor finiteness of the graph is required.

*Proof.* First work on all vertices with arbitrary extra floors $r$.
Set $l=L(b\vee r)$. The incoming join $I$ preserves binary joins because
each edge map does so on a chain. If $y=b\vee I(y)$, then
$l\vee y=b\vee r\vee I(l\vee y)$.

Conversely, let $x=b\vee r\vee I(x)$. We have $l\le x$. Set $d_v=x_v$
where $x_v>l_v$ and $d_v=\bot$ elsewhere. Since $x=l\vee d$, the equation
gives $x=l\vee I(d)$. Thus $d\le I(d)$. Now $y=L(b\vee d)$ lies between
$d$ and $x$, and $d\le I(d)\le I(y)$ removes the extra floor from its
equation. This makes $y$ an original equilibrium, and $x=l\vee y$.
Take $r=\iota u$ and project to obtain (1).

**Feedback.** Let a surrounding system contribute $u=f(z,w)$ at the shared
ports and impose $w=g(z,w)$ on its private variables. The observed pairs are
precisely those satisfying
$$
               z\in R(f(z,w)),\qquad w=g(z,w).
$$
For a proposed pair, the request is fixed. Equation (1) gives exactly the
existence of an internal extension. No monotonicity assumption on $f,g$ is
needed for this test. Conversely, constant requests with no private variables
recover $S=R(\bot)$ and $C(u)=\min R(u)$. The latter minimum exists because
$C(\bot)$ is the least element of $S$. Thus equality of $(C,S)$ is equivalent
to equality of every observed equilibrium set. Multiplicities of internal
extensions, stability and trajectories are outside the observation.

## Which summaries are possible?

For the rest of the note, use finitely many **distinct** ports and finite
chains. The synthesis and minimization problems allow arbitrary monotone
unary edges, including loops, and arbitrary finite sizes of hidden chains.
The replacement keeps the given port chains.

For a request $e_p a$ supported at $p$ alone, put
$R_{pq}(a)=C(e_p a)_q$. Taking these maps as edges, including the diagonal,
can introduce equilibria because a diagonal response includes the input
itself. Instead use the **strict presentation**, with bottom floors and maps
$$
 D_{pq}(x)=\bigvee\{R_{pq}(a):a\le x,\ (e_p a)_q<R_{pq}(a)\}.
$$
Off the diagonal this is $R_{pq}(x)$. On the diagonal only strict increases
contribute. Let $S_0$ be the unforced equilibria of this graph on the ports.

**Realization criterion.** For a closure operator $C$ and a set of tuples $S$,
the following conditions are necessary and sufficient.

1. $C(z)=\bigvee_p C(e_p z_p)$ for every $z$.
2. $S$ contains $C(\bot)$, is closed under binary joins and consists of
   $C$-closed tuples.
3. $S_0\subseteq S$.

The first condition follows from the single-port theorem. The second follows
by joining fixed points and restricting them to the ports. To see the third,
first note that a tuple is lax for the strict presentation exactly when it
is $C$-closed. Indeed, the omitted contributions at input $z_p$ are already
bounded by the request at the target. The retained contributions are all
bounded by $C(z)$.

For $z\in S_0$, put $x=L(b\vee\iota z)$ in the original piece. Then $\pi x=z$.
Consider any retained contribution $R_{pq}(a)$ with $a\le z_p$. At the least
solution for $e_p a$ the value at $q$ exceeds its requested floor, so it comes
from the original floor or incoming join. Distinct ports ensure that no
request at a different port acts directly as a floor there. Monotonicity
bounds this contribution by $(b\vee I(x))_{i(q)}$, where $i(q)$ is the
vertex named by $q$. Taking the join, the strict equation for $z_q$ supplies
the entire requested floor at $q$. Removing all extra floors leaves $x$
fixed. This establishes necessity. The construction below proves sufficiency.

### A finite test for the forced tuples

Assume conditions 1 and 2. Call $C(e_p a)$ a column, and only consider
$a>C(0)_p$. Then $S_0$ is generated by the baseline and the columns that
occur for two distinct pairs $(p,a)$. Thus condition 3 only requires a
duplicate scan and membership checks in $S$.

If $j$ occurs twice, then $j=u\vee D(j)$ for both witnessing requests $u$.
For distinct ports each coordinate has a witness requesting zero there.
For two levels of one port the lower request is strictly exceeded.
Either way $j=D(j)$.

Conversely let $z=D(z)$. Take the maximal distinct columns among
$C(e_p z_p)$ with $z_p>C(0)_p$. Together with the baseline they generate $z$.
For such a maximal column $j=C(e_p z_p)$ the positive maximum at $p$ has
a retained witness $C(e_q a)_p=z_p$, with $a\le z_q$ and $(e_q a)_p<z_p$.
Thus $a>C(0)_q$ and $j\le C(e_q a)\le C(e_q z_q)$ by idempotence. Maximality
makes all three equal, and the strict inequality distinguishes the two pairs.

## Minimum number of hidden vertices

A **port generator** is a member of $S$ other than its least element that
cannot be expressed as the join of two strictly smaller members. Call it a
**hidden generator** if it differs from every single-port response $C(e_p a)$.
Let $J$ be the set of hidden generators, ordered coordinatewise.

**Minimum theorem.** Among finite realizations of a valid summary, the minimum
number of hidden vertices is the width of $J$, the size of a largest antichain.
The empty set has width zero.

*Lower bound.* By [holonomy generation](../../../Maths/Multitubes/RaisedMajorants.lean),
each equilibrium of a finite network is a finite join of the least equilibrium
and raised majorants $L(b\vee e_v a)$ supported at tight cycle vertices. Each
such majorant is itself an equilibrium. Projection preserves joins. A port
generator must therefore be the projection of one such majorant. If it belongs
to $J$, its base $v$ cannot be a port. At any one vertex the majorants increase
with $a$, so their projections form a chain. Assigning each member of $J$ a
witnessing base covers $J$ by at most one chain per hidden vertex. Each chain
contains at most one member of an antichain.

*Construction.* Start with the strict presentation and the baseline $C(\bot)$
as floor. This floor is redundant since every lax tuple is closed. For each
port generator $j=C(e_p a)$ realized at one port, add a loop at $p$ that
returns $a$ on inputs at least $a$ and bottom otherwise. Partition $J$ into
chains. For each chain $j_1<\cdots<j_r$, add one hidden vertex with levels
$0,\ldots,r$ and an identity loop. At level zero it emits $C(\bot)$ to the
ports. At level $i>0$ it emits $j_i$.

Every $z\in S$ is a join of generators below it and the baseline, by induction
on the finite order. Choose on each hidden chain its greatest output below $z$.
No edge overshoots $z$. Each hidden generator below $z$ is supplied by its
chain. Each single-port generator $C(e_p a)\le z$ is supplied by its loop
at $p$ together with the strict contributions at every coordinate where
the response exceeds the request. Thus every coordinate of $z$ is supported.

Conversely, let $z$ occur at equilibrium. It is closed under $C$ by the strict
edges. Each active extra loop with threshold $a$ has $C(e_p a)\le z$. Join
these full responses, all chosen hidden outputs and the baseline into $m$.
Then $m\in S$ and $m\le z$. The tuple $z$ solves the strict equations with
extra floor $m$, since this floor covers every extra contribution and is
bounded by $z$. By (1), $z=C(m)\vee s_0=m\vee s_0$ for some $s_0\in S_0$.
Conditions 2 and 3 imply $z\in S$. For least responses, every closed tuple
extends by taking the hidden vertices at zero, and every lax extension has
a closed port tuple. Thus the closure is unchanged.

By [Dilworth's theorem, Theorem 5.6.11](https://www.cs.columbia.edu/~cs4205/files/CM5.pdf#page=98)
a partition into width-many chains exists. The disjoint chains and an equally
large antichain certify optimality without searching over graphs.

**Cost of the levels.** The same construction also minimizes the sum over
hidden vertices of the number of levels above bottom. The minimum is $|J|$.
Indeed, one pair $(v,a)$ has only one projected majorant, and a bottom request
cannot give a generator. The construction uses each positive level once.
If every hidden vertex must be Boolean, the minimum number of vertices is
therefore $|J|$, attained by the singleton partition.

**Example.** For the identity closure on two four-level ports, take
$S=\{00,11,22,33\}$. The three nonzero tuples are hidden generators forming a
chain. One four-level hidden identity loop feeding both ports suffices, while
a Boolean-only realization needs three hidden vertices.

## Information and computation

Even when **all** fibers are Boolean and the boundary closure is the identity,
an exact summary may require exponentially many bits in the number of ports.
For $1\le k\le n$, give each $k$-set of ports an independently enabled hidden
identity loop. Its outgoing edges copy the loop value to those ports if enabled
and emit zero otherwise. Taking all loops false makes every port request its own
least response. A $k$-set occurs as an unforced port tuple exactly when its bit
is enabled. Indeed, a nonempty union equal to that set can use no other $k$-set.
Thus any fixed-width exact summary takes at least $\binom nk$ bits, exponential
at $k=\lfloor n/2\rfloor$. For $k\ge2$ the enabled sets are precisely the hidden
generators and form an antichain. This example measures size against the number
of ports. The original graph itself has one hidden vertex per potential bit.

**Direct algorithm.** Given a network with explicitly listed finite levels,
the [solver](boundary_minimize.py) avoids enumerating either the equilibrium
set or the port product.

1. Compute the baseline and the least solution after raising each vertex to
   each positive level in turn. Keep the port tests for $C$. For the generator
   candidates keep only solutions still fixed under the original floors,
   project to the ports, deduplicate and remove the baseline.
2. Discard a candidate if joining the baseline with all strictly smaller
   candidates yields it. This leaves exactly the port generators. The lower
   bound proof guarantees that every port generator was a candidate, and
   every smaller tuple is generated by smaller generators.
3. Remove the single-port responses to form $J$. Match left and right copies
   of $J$ along the strict order. Matched links form chains. Starting at
   unmatched left vertices, traverse unmatched edges forward and matched
   edges back. Take the points whose left copy is reached and whose right
   copy is unreached. They are incomparable since a reached left vertex
   has all its right neighbors reached. With a maximum matching of size $r$,
   there are $|J|-r$ more reached left than reached right vertices. Thus at
   least $|J|-r$ points qualify. The matching gives exactly that many chains,
   so equality follows.
4. Output the network, partition and antichain.

For $N$ total levels and $m$ edges, at most $N+1$ closures are
needed. Each sweep costs $O(m+N)$ elementary operations and each changing
sweep increases at least one level, giving $O(N^2(m+N))$ operations overall
including candidate comparisons and augmenting-path matching. Storage is
$O(N^2)$ beyond the input, including the replacement tables. This counts
explicit levels. A succinct description of a large chain may be much smaller.
The alternate interface checks an explicit pair $(C,S)$ and has to read its
full response table.

## Restricting the size of each hidden chain

Suppose that every replacement vertex outside the ports is allowed at most
$k$ levels **above** bottom, for a fixed $k\ge1$. Each such vertex can witness
at most $k$ different hidden generators, all comparable. Conversely every
partition of $J$ into chains of size at most $k$ gives a realization with
this restriction. Thus the minimum is exactly the smallest number of parts
in such a partition.

For input given as a network with explicit levels, deciding whether at most
$t$ hidden vertices suffice has the following complexity.

* For $k=1$, compare $|J|$ with $t$.
* For $k=2$, a chain partition pairs comparable elements and leaves the other
  elements single. The answer is $|J|$ minus the size of a maximum matching
  in the undirected comparability graph, computable in polynomial time by
  [general graph matching](https://sites.math.washington.edu/~thomas/teaching/m514_web/SchrijverWBookmarks.pdf#page=88).
* For every fixed $k\ge3$, the decision problem is NP-complete even when the
  supplied network is Boolean and its closure is the identity. The unrestricted
  solver above permits arbitrarily many finite levels per hidden vertex.

For the last assertion, the direct algorithm computes $J$ in polynomial
time. A partition into at most $t$ chains of size at most $k$ is a certificate.
For hardness use [Lonc's bounded chain partition theorem](https://link.springer.com/chapter/10.1007/3-540-55121-2_9).
Any finite poset $Q$ can be realized as $J$. Use a Boolean port per element
and one additional port $*$. For each $v\in Q$ add an independent hidden
Boolean identity loop feeding the set
$$
                   A_v=\{*\}\cup\{w:w\le v\}.
$$
All floors are zero. The closure is the identity and the unforced tuples
are unions of these sets. Each $A_v$ is irreducible because a union giving
$A_v$ must include a term containing $v$, and the only such term contained
in $A_v$ is $A_v$ itself. Conversely every nonempty irreducible union is a
single term. Each term has at least two elements, so no single-port request
produces it. Finally $A_v\subseteq A_w$ exactly when $v\le w$. This is a
polynomial reduction preserving both the chain bound and the objective.
The network input matters here. Writing a full closure table for the example
would take exponential space.

## Running the solver and checks

From the repository root, send the two-port example to the solver.

```sh
cd Applications/Networks/algorithms
python3 -B boundary_minimize.py <<'JSON'
{"port_sizes":[2,2],"closure":[[0,0],[0,1],[1,0],[1,1]],"equilibria":[[0,0],[1,1]]}
JSON
```

The closure rows are in lexicographic input order. The result has one hidden
vertex, one chain and the antichain consisting of $11$. Alternatively supply
a network with the visible vertices first. Each edge table lists the image
of each source level, starting at zero.

```sh
python3 -B boundary_minimize.py <<'JSON'
{"ports":2,"network":{"sizes":[2,2,2],"floors":[0,0,0],"edges":[
  {"source":2,"target":2,"table":[0,1]},
  {"source":2,"target":0,"table":[0,1]},
  {"source":2,"target":1,"table":[0,1]}]}}
JSON
python3 -B boundary_equilibria_check.py
python3 -B boundary_minimize_check.py
```

The [response checker](boundary_equilibria_check.py) compared 6,222 requests
on 1,000 pieces and 3,000 contexts with literal enumeration. It also tested
178 join-closed families containing zero with the identity closure. The strict
presentation lost some unforced tuples on 127 random pieces and gained none.
Adding optional vertices recovered every projected equilibrium set tested.

The [minimization checker](boundary_minimize_check.py) tested 29 exhaustive
small summaries, 14 invalid summaries, 1,000 random pieces in feedback contexts
and 1,033 widths by brute force. The repeated-column test also matched
explicit enumeration of the strict equilibria on 1,033 summaries. Direct minimization and the explicit summary
method agreed on all random pieces. The minimum was smaller than the original
hidden count on 751 of them. A separate 64-port test has 32 independent
Boolean pairs, hence $2^{32}$ unforced port tuples. Direct minimization
certifies 32 hidden vertices without enumerating those tuples. The reduction
also recovered all 407 partial orders on one through five labels for which
the natural order is a linear extension.

## Formalization

[Result 25](../../../RESULTS.md#result-25) has the following Lean proofs.

* [RaisedEquilibria](../../../Maths/Multitubes/RaisedEquilibria.lean) proves
  `Maths.Transport.bellman_sup_eq_iff_exists_fixed` on arbitrary graphs.
  [BoundaryEquilibria](../../../Maths/Multitubes/BoundaryEquilibria.lean) proves
  `Maths.Transport.equilibriumResponse_eq_portEquilibria`,
  `Maths.Transport.mem_equilibriumFeedback_iff` and
  `Maths.equilibriumFeedback_eq_iff`.
* [ForcedEquilibria](../../../Maths/Multitubes/ForcedEquilibria.lean) proves
  `Maths.boundaryClosure_strictPresentation` and
  `Maths.Transport.portEquilibria_strictPresentation_subset`.
* [PortGenerators](../../../Maths/Multitubes/PortGenerators.lean) proves
  `Maths.Transport.exists_tightRaisedMajorant_of_isPortGenerator`.
  [HiddenGenerators](../../../Maths/Multitubes/HiddenGenerators.lean) proves
  `Maths.Transport.exists_hiddenGenerator_assignment` and
  `Maths.Transport.finite_ncard_le_hiddenVertices_of_isAntichain_hiddenGenerators`.
* [EquilibriumPresentation](../../../Maths/Multitubes/EquilibriumPresentation.lean)
  and [OptionalChains](../../../Maths/Multitubes/OptionalChains.lean) feed
  [BoundarySynthesis](../../../Maths/Multitubes/BoundarySynthesis.lean).
  `Maths.Transport.isEquilibriumSummary` proves necessity.
  `Maths.IsEquilibriumSummary.realize` proves sufficiency given finite monotone
  lists covering the hidden generators, each starting at the baseline.
  The Lean construction transmits the full response to every eligible single-port
  request. The solver uses the smaller collection of threshold loops described
  above. Both constructions have the same summary.
* [EquilibriumInformation](../../../Maths/Multitubes/EquilibriumInformation.lean)
  proves `Maths.EquilibriumInformation.boundaryClosure_layerTransport` and
  `Maths.EquilibriumInformation.choose_le_of_encoding`.

The repeated-column test, the use of Dilworth's theorem to match the bounds, the count of positive
levels, the algorithm, its operation count and the bounded chain partition
reduction remain written arguments.
The executable checks do not establish correctness for all inputs.

## Related work

[Butkovič, Schneider and Sergeev](https://arxiv.org/abs/1110.4564) describe solutions
of $x=Ax+b$ in max algebra and other semirings using a least solution and an
eigenspace. Formula (1) uses the original unforced equilibria and applies to
arbitrary monotone unary maps on complete chains. For the Boolean setting,
[the survey on disjunctive networks](https://drops.dagstuhl.de/storage/01oasics/oasics-vol090-automata2021/OASIcs.AUTOMATA.2021.1/OASIcs.AUTOMATA.2021.1.pdf)
describes fixed points via the dependency graph. The minimization problem here
asks for preservation under every port request and every feedback context.
[Czédli and Schmidt, Theorem 1](https://doi.org/10.1007/s10474-008-7199-2)
use chains of join-irreducibles to represent semimodular lattices by products
of chains. [Gadouleau, Richard and Fanchon](https://arxiv.org/abs/1412.5310)
study elimination of acyclic sets by substitution. Here single-port responses
supply some generators at no hidden cost, and the optimization permits arbitrary
rewiring. [Counting extensions](boundary-multiplicity.md) is a different
observation problem. The comparison does not establish priority.
