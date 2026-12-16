# The exact number of local Pauli settings on a forest

A local Pauli setting chooses $X,Y$ or $Z$ at each site. It
provides all products of the chosen letters on any subsets by
processing the joint outcomes. Write $d(G)$ for the number of
dominating sets, including the whole vertex set. Thus each
vertex outside such a set has a neighbour in it.

**Theorem.** On every forest $G$, the minimum number of local
Pauli settings covering all graph stabilizers is $d(G)$. This
is also the least number for evaluating any operator made of
all these terms with nonzero coefficients. On arbitrary graphs
of cycle rank $\beta$ the minimum lies between $d(G)/3^\beta$
and $d(G)$.

For a connected tree with an edge, fix a positive singular thermal threshold.
All sufficiently close entangled graph-diagonal inputs require
exactly $d(G)$ local Pauli settings for a linear witness of
entanglement over individual sites. The neighbourhood may depend
on the tree. On the [uniform trees](probe-witness.md) with a
fixed attachment and a path of $n$ interior sites, we obtain the
sharp asymptotic number
$$
                \Theta(\rho^n),\qquad
     \rho^3=\rho^2+\rho+1,\qquad \rho=1.83928\ldots .
$$
This last estimate holds at the stated common coherence for
every length, without a further approach to the threshold. It
also holds conditionally for the fixed-attachment family with
a colour margin. The bounds on Pauli settings allow arbitrary
functions of the outcomes within each setting. They do not
apply to arbitrary choices of local axes.

## A matching cover and incompatible family

For a dominating set $F$ use $Z$ outside $F$. At each site of
$F$ take $X$ if its degree inside $F$ is even and $Y$ otherwise.
This setting reads every stabilizer $K_S$ with $S$ a union of
components of $G[F]$. Indeed the binary local Pauli label is
$(s_i,\sum_{j\sim i}s_j)$, with $s$ the indicator of $S$.
For arbitrary $S$, add to it all vertices neither in $S$ nor
adjacent to $S$. The result is dominating and none of the
added sites touches $S$. This proves the upper bound.

Two selections $s,t$ readable in a common setting satisfy
$$
        \sum_{j\sim i}(s_i t_j+t_i s_j)=0 \pmod2
$$
at every site $i$, by local commutation. The edges with nonzero
summand form an even subgraph. In a forest this subgraph is
empty. But for distinct dominating sets, take $i$ with $s_i=1$
and $t_i=0$, interchanging the sets if needed. Some neighbour
$j$ has $t_j=1$, giving a nonzero summand. Thus these stabilizers
need distinct settings. A sum of operators diagonal in given
settings cannot contain any Pauli term outside their union,
by orthogonality of Pauli strings.

More generally, choose a spanning forest. On each of the
$\beta$ remaining edges record the pair of selection bits, replacing
$00$ by $10$. Two dominating sets with the same record have zero
edge determinant on each such edge. If they share a setting, the
even subgraph must therefore lie in the forest, so they coincide.
This gives at most $3^\beta$ dominating sets per setting. This
class size is attained on disjoint squares. On each square take
either alternating pair or all four vertices, using the all-$X$
setting.

At the tree threshold the [local theorem](local-separability.md)
gives relative interior in the separable graph-diagonal face of
zero all-minus value. Thus after stabilizer averaging a supporting
functional is proportional to this evaluation, which uses every
stabilizer. If there were detecting witnesses missing a stabilizer
arbitrarily close to threshold, normalize at identity, average
and pass to a convergent subsequence missing the same term.
All coefficients are bounded by one since $I\pm K_S$ are separable.
The limit would contradict the support assertion. Conversely
any witness can be averaged on graph-diagonal inputs, so the
cover gives the upper bound.

## An exponential lower bound at a fixed temperature

Use the [path notation and coefficient repair](probe-witness.md#repairing-one-coefficient).
First, the upper bound holds even for any fixed attached graph.
A dominating set on the enlarged graph gives a word on sites
$0,\ldots,n+1$ avoiding $000$, as each interior zero needs an
adjacent one. The number of such words is $O(\rho^n)$ by
splitting according to the first one in positions one, two or
three. The choices on all remaining sites cost a fixed factor.

We next exhibit many mutually incompatible forced words. Use
the entire parameter range $0<t\le23/250$ of the uniform examples.
For a selection on sites $0,\ldots,n$ keep the probe bit zero.
As in the [counting argument](probe-witness.md#counting-patterns-at-the-original-common-temperature),
the pattern is forced if
$$
                 C\lambda^l\alpha^{-k_l}\le1
                             \qquad(0\le l\le n+1),          \tag{1}
$$
where $k_l$ counts the ones in the last $l$ positions. Two forced patterns with these
boundary conditions can share a Pauli setting only if all their
path edge determinants vanish. Indeed at each interior site the
two adjacent determinants agree, and at the probe edge the
determinant vanishes because both probe bits are zero.
Consequently it suffices that our patterns restrict to distinct
dominating sets of a common initial subpath.

Assume $n\ge8$. Leave the last eight positions zero and generate
the preceding $n-7$ bits from right to left. Start with a one.
Then append independent blocks $0^{j-1}1$ of lengths
$j=1,2,3$ with probabilities $q^j$, where $q=1/\rho$.
Keep the word if we reach exactly the prescribed length and
(1) always holds. Each retained word has probability $q^{n-8}$.
It starts and ends with one on the initial subpath and has no
three consecutive zeros, so these restrictions are dominating.

The probability of hitting the required length before imposing
(1) is at least $1/2$. Indeed the hitting probabilities for
remaining lengths zero, one and two are $1,q,2q^2$, all at
least $1/2$. Every later value is a convex combination of the
previous three.

During a run of zeros the left side of (1) decreases, so check
it only after ones. After the first one its value is
$C\lambda^8(\lambda/\alpha)<4^{-8}$ since
$C<1/4$, $\lambda<1/4$ and $\lambda/\alpha=2/(1-a)<4$.
The tenth root of this process is a nonnegative supermartingale.
Its conditional mean multiplier satisfies
$$
    \sum_{j=1}^3 q^j (\lambda^j/\alpha)^{1/10}<1 .
$$
Indeed $q<0.5437$, $a<0.117$, and the three tenth roots are
less than $1.086,0.940,0.814$ respectively by raising to the
tenth power and using $\lambda=2a/(1-a^2)$. Substitution gives
the strict bound. Stop at the first violation or after $n$
blocks. The probability of any violation before finishing is
at most $4^{-8/10}<1/3$. Thus at least $1/6$ of the total
probability gives retained words. Every detecting witness
therefore requires at least $\rho^{n-8}/6$ settings.

## How much can cycles save?

Write $p(G)$ for the minimum number of settings covering the stabilizers.
Let $b$ denote the cycle rank. If a dominating set shares a setting with a different
dominating set, it meets every edge of some simple cycle.
Indeed the nonzero determinants contain a cycle, each of whose
edges must meet both selections. Thus all dominating sets which
cover no cycle need separate settings. On a ring of length $m$
the exceptional sets are vertex covers, so
$$
          d(C_m)-O(\varphi^m)\le p(C_m)\le d(C_m),
          \qquad \varphi=(1+\sqrt5)/2 .
$$
This follows by counting binary words with no adjacent zeros,
whose counts obey the Fibonacci recurrence after dropping the
wraparound condition. The number of dominating sets grows at
the strictly larger tribonacci rate, since fixing both ends to
one leaves an arbitrary interior word avoiding $000$.

More generally, on graphs of maximum degree $D\ge2$ and finite
girth $g$,
$$
  1-\frac{p(G)}{d(G)}
  \le(2^b-1)(1-2^{-2D})^{g/(4(1+D^2))}.
$$
Choose a dominating set uniformly. On one fixed simple cycle,
greedily pick edges whose closed endpoint neighbourhoods are
disjoint. Each choice rules out at most $4(1+D^2)$ cycle edges,
since each endpoint has at most $1+D^2$ vertices within distance
two and each such vertex touches at most two cycle edges.
Condition on the set outside one chosen neighbourhood, which
contains at most $2D$ vertices. Omitting both endpoints and
including all their other neighbours gives a valid completion.
Indeed the endpoints each have another cycle neighbour, and
no exterior vertex relies on the two endpoints for domination.
Thus with conditional probability at least $2^{-2D}$ this edge
is uncovered. The other chosen edge events concern only exterior
bits. Iterating and summing over the at most $2^b-1$ simple
cycles proves the bound, since a cycle is determined by its edges
outside the spanning forest. In particular $p(G)/d(G)\to1$ at
bounded degree when $g\to\infty$ and $b=o(g)$.

## Formalization

Written proof without Lean formalization. Run
`python3 -B dominating_settings_check.py` for exact checks of
the covering, incompatibility and path estimates.
