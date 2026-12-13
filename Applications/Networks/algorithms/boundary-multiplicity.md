# Counting internal extensions of visible equilibria

A Boolean port $p$ receives the value of a hidden Boolean switch $h$. The
equations are $p=u\vee h$ and $h=h$, where $u$ is the request at the port.
Feed $p$ back into the switch by replacing the second equation with
$h=h\vee p$. Both networks have the same least response, $C(u)=u$, and the
same unforced displays, $S=\{0,1\}$. Even their unforced extension counts
agree, with one extension per display. At request $u=1$, display $p=1$
has two extensions in the first network and one in the second. The set
summary $(C,S)$ records which displays occur. Counting the internal states
that realize them requires additional data. [Equilibrium sets and minimum
realizations](boundary-equilibria.md)

## The counting response

Take a finite directed network with distinct ports $P$ and a finite chain
$A_v$ at each vertex. Each edge $e:w\to v$ supplies a monotone unary signal
$T_e(x_w)$. Write
$$
 B(x)_v=b_v\vee\bigvee_{e:w\to v} T_e(x_w)
$$
for the original supply, including the fixed floor $b_v$. A request $u$
replaces the equation at port $p$ by $x_p=B(x)_p\vee u_p$. Let $N(u,z)$
count the full solutions with visible tuple $z$.

Fix $z$. Take the extensions $x$ of $z$ which satisfy all hidden equations
and $B(x)_p\le z_p$ at all ports. These are exactly the extensions counted by
$N(z,z)$. Each has **deficit set**
$$
 D_z(x)=\{p\in P:B(x)_p<z_p\}.
$$
The **deficit histogram** $H_z(D)$ counts these extensions with $D_z(x)=D$.
Then for any $u\le z$,
$$
 N(u,z)=\sum_{D\subseteq\{p:u_p=z_p\}} H_z(D). \tag{1}
$$
If $u\not\le z$, the count is zero.

To prove (1), a port equation first requires both the supply and request to
be bounded by the display there. Where the supply equals the display, every
request bounded by it works. At a deficit, the supply lies strictly below
the display, so the maximum reaches it exactly when the request does. The
hidden equations are independent of the request at a fixed display. Thus a
candidate extension is counted exactly when every port in its deficit set
receives its displayed value.

In the switch example at $z=1$, the first network has
$H_1(\varnothing)=H_1(\{p\})=1$. The extension with $h=0$ needs the
request to supply $p=1$. The feedback edge in the second network forces
$h=1$ at this display, leaving only $H_1(\varnothing)=1$.

### Recovering the histogram

Let $P_z=\{p:z_p>\bot_p\}$. All deficit sets are contained in $P_z$.
For each $A\subseteq P_z$, use the request $u^A$ equal to $z$ on $A$ and
bottom elsewhere. By (1), $N(u^A,z)=\sum_{D\subseteq A} H_z(D)$. Therefore
$$
 H_z(A)=N(u^A,z)-\sum_{D\subsetneq A} H_z(D).
$$
Compute the right-hand side in increasing order of $|A|$. This is Möbius
inversion on the Boolean lattice, with the displayed recurrence avoiding
alternating signs. [Rota, *Theory of Möbius Functions*](https://doi.org/10.1007/BF00531932)

The histograms for all displays and the counts for all requests determine
one another. In a feedback context with observed state $w$, request
$u=f(z,w)$ and private equation $w=g(z,w)$, the number of extensions of
the proposed pair is $N(f(z,w),z)$ if its private equation holds, and zero
otherwise. Constant requests already recover all histograms.

## Counting at the request equal to the display

An exact graph characterization applies to $N(z,z)$. Form a directed graph
with one Boolean bit $(v,a)$ for each threshold $a>\bot_v$, representing
$x_v\ge a$. For each network edge $e:w\to v$ and target threshold $(v,a)$,
find the least $t$ with $T_e(t)\ge a$. If $t>\bot_w$, add the arc
$(w,t)\to(v,a)$. If $t=\bot_w$, the target bit is forced by that edge at
every input. When the threshold is unattainable, the edge supplies no bit.
Add descending arcs from each threshold to its preceding positive threshold
on the same chain. At request $z$, let $F$ be the bits forced by constant
signals, original floors, or a port request $z_p$.

In the graph, an active bit must be in $F$ or have an active predecessor.
Every active bit forces all its outgoing neighbors active. The descending
arcs ensure that active thresholds on each vertex form an initial segment.
At a vertex with a positive value, its highest active threshold has no
active descending predecessor. Its support must come from the original
equation, and any bigger original supply would activate a higher threshold.
At a bottom vertex, any positive supply would also activate a threshold.
Thus the Boolean fixed points are in bijection with the original solutions.

Call a strongly connected component **cyclic** if it contains a directed
cycle, including a loop. A Boolean solution consists of all bits reachable
from $F$, together with all bits reachable from its active cyclic
components. To see this, start at any active bit and follow active
predecessors backward until a forced bit or a repeated bit appears.
Conversely, the union of these reachability sets is successor-closed, and
every bit in it is forced or has a predecessor in the union. This extends
the reachability description for disjunctive Boolean networks to a graph
with forced bits and possibly acyclic components.
[Gadouleau, *Dynamical Properties of Disjunctive Boolean Networks*, §3.1.3,
Theorem 11](https://doi.org/10.4230/OASIcs.AUTOMATA.2021.1)

The forbidden bits are $(p,a)$ with $a>z_p$. If any forbidden bit is
reachable from $F$, then $N(z,z)=0$. Otherwise, take the cyclic components
that are outside the reach of $F$ and cannot reach a forbidden bit. Order
these components by reachability, with $K\le K'$ when $K$ can reach $K'$.
Then **$N(z,z)$ is exactly the number of upsets of this poset.** An
extension selects the components in this poset that it activates. The
selection is an upset because activity propagates. Each upset recovers
one extension by taking the union of the bits reachable from $F$ and from
the chosen components. The union avoids forbidden bits, contains every
required port threshold, and activates exactly the chosen components among
those in the poset. The two maps are inverses.

For example, let a hidden identity loop take values $0,1,2$. It lights
Boolean port $p$ at level $1$ or above and Boolean port $q$ at level $2$.
At request and display $(1,0)$ the upper hidden threshold would force the
forbidden bit for $q$. The lower hidden threshold is optional. The two
upsets correspond to hidden levels $0$ and $1$.

## Exact counting is #P-complete

With explicit finite levels and edge tables, a machine can guess one level
at each hidden vertex and check the equations in polynomial time. Using
one encoding per level counts each extension once, so the problem is in
$\#\mathrm{P}$.

For hardness, start with a finite poset $Q$. Use one hidden Boolean vertex
$h_v$ for each $v\in Q$, give it an identity loop, and wire $h_v$ to
$h_w$ whenever $w<v$. Every hidden vertex also feeds a common Boolean port
$p$. Use zero original floors, and ask for $p=1$ at request $u=1$. The
port equation holds for every hidden assignment. The hidden equations hold
exactly when the active hidden vertices form a downset of $Q$. Taking the
maximal elements of a downset is a bijection with antichains, including the
empty set, so the reduction preserves the count exactly.

The hardness already holds when $Q$ has height at most two. Given a
bipartite graph, make each edge a strict comparison from its left side to
its right side. Its independent sets are the antichains of the resulting
poset, and complements of independent sets are vertex covers. Counting
bipartite vertex covers is $\#\mathrm{P}$-complete under polynomial-time
counting reductions. [Provan and Ball, *The Complexity of Counting Cuts and of
Computing the Probability that a Graph is Connected*](https://doi.org/10.1137/0212053)

The Boolean counting reduction has an antecedent in Montoya and Mejía's
Theorem 3.6, which counts fixed points of conjunction networks by the
antichains of their component poset. Complementing all Boolean values
converts conjunctions to disjunctions. The single forced port above places
that counting problem inside the visible-extension model. Fixed-point
counting at specified phenotypes has also been studied for general Boolean
networks. The deficit histogram captures how the extension count at one
display varies over all additive floor requests.
[Montoya and Mejía, *Some Remarks Concerning the Algorithmic Analysis of Gene
Regulatory Networks*](https://doi.org/10.1016/j.entcs.2013.02.006),
[Kabir et al., *Scalable Counting of Minimal Trap Spaces and Fixed Points in
Boolean Networks*, §4](https://doi.org/10.4230/LIPIcs.CP.2025.17)

## Formalization

Lean works with a finite set of candidate states and their port supplies.
For networks, take the candidates to be the extensions of the proposed
display satisfying the hidden equations. The Lean declarations
`Maths.PortMultiplicity.response_eq_zero` and
`Maths.PortMultiplicity.response_eq_sum` prove the counting response,
`Maths.PortMultiplicity.response_mask` proves the subset-sum identity for
masked requests, and `Maths.PortMultiplicity.response_eq_iff` proves that
equality of response functions and equality of histograms are equivalent.
The threshold graph bijection and the counting reduction have written
proofs above. [BoundaryMultiplicity.lean](../../../Maths/Multitubes/BoundaryMultiplicity.lean)

## Checks

Run `python3 -B Applications/Networks/algorithms/boundary_multiplicity_check.py`
from the repository root. The script compares 98,093 request/display counts
and recovers 6,051 histograms on 1,000 seeded random networks and the two
switches. It also checks the cyclic-component bijection at those 6,051
forced displays and recovers the antichain counts of 408 small orders.
[Python check](boundary_multiplicity_check.py)
