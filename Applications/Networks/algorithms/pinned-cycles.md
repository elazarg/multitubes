# The first cycle changes the scale

Ask for pinned counts at three Boolean ports. Let the count **per
display** with zero, one, two or three active bits be respectively

$$
                         1,\quad 1,\quad n,\quad d
$$

for positive integers $n,d$. If $d<n^2$ no multiple works. Otherwise
the **least multiplier** is

$$
                   \boxed{\left\lceil n^3/d\right\rceil}.
$$

For $n\ge2$ and $d=n^2+1$ every coordinate square has strictly positive
determinant, yet the minimum is $n$. The phenomenon thus persists away
from the independence equalities in [Result 31](pinned-scales.md).
For instance the counts $1,1,5,26$ require five copies. Delete just
one of the three pair observations and scale one suffices.

## A graph of observations

There are $k\ge3$ ports. Write $F(S)$ for the number of extensions
when both request and display are the indicator of $S$. All singleton
counts are positive. Equivalently, in the
[order of cyclic components](two-port-multiplicity.md#one-lattice-for-every-display)
the marks are optional and incomparable. Every display is then possible.
For a connected simple graph $G=(V,E)$ on the ports measure the empty
display, all singletons, the pairs in $E$ and the full display. Edges
here specify **experiments**. They impose no wiring constraint on a
realizing network.

**Product inequality.** For every such network,

$$
 \boxed{\displaystyle
 \prod_{ij\in E} F(ij)
 \ \le\ F(V)\prod_{i\in V} F(i)^{\deg_G(i)-1}.}
 \tag{1}
$$

For a tree, grow it from one edge. Attaching a leaf $j$ at $i$ to
the current vertex set $S$ uses
$F(S)F(ij)\le F(S\cup\{j\})F(i)$ by log-supermodularity. Multiply
these inequalities. This part holds also for arbitrary positive
log-supermodular weights.

For a graph containing a cycle the degrees of the two sides in (1)
are different. We prove the inequality for unit counts of upsets.
The following observation is useful during the proof. Under the uniform
measure on upsets with specified marks, increasing events are positively
associated by the [upset association argument](two-port-scaling.md#mn2--when-monotone-functions-have-zero-covariance).
The forced upper and lower sets simply drop out. Thus the probability
of any increasing event is nondecreasing as the specified display
increases. To change one bit, leave it unspecified and use association
with its membership event. A decreasing event has the reverse property.

### Building the order

For each hidden point $x$, let $T(x)$ consist of marks above it.
Build the induced orders in the following stages, always retaining
the marks and the original comparabilities. At each stage the ratio
of the left side to the right side in (1) is at most one.

1. **The marks and points with $|T(x)|=1$.** Points belonging to
   different singletons are incomparable. A point below a mark cannot
   be above another mark. Consequently these counts are a product
   $F(S)=\prod_{i\in S}a_i$. Both sides are $\prod_i a_i^{\deg(i)}$.

2. **Points with $|T(x)|\ge2$.** Insert them from larger to smaller
   in the order, so each new point is minimal when added. Each old
   upset extends with the point absent. It gets one further extension
   exactly when all strict successors are present. The count multiplier
   $w(S)$ is therefore one plus an increasing event's probability.
   It is nondecreasing in $S$ and equals one unless $T(x)\subseteq S$.
   At most one edge count changes, and its multiplier is at most
   $w(V)$. The singleton counts do not change.

3. **Points with $T(x)=\varnothing$.** This is an upper set. Insert
   its points from smaller to larger, making each new point maximal.
   Now every old upset extends with the point present. An extra choice
   occurs precisely when no strict predecessor is present, so $w(S)$
   is nonincreasing and at least one.

   Choose a spanning tree and one extra edge. Orient its unique cycle
   consistently and all branches toward it. Orient the remaining edges
   arbitrarily. Every vertex has an outgoing edge, hence receives at
   most $\deg(i)-1$ edges. Charge each edge multiplier to its head,
   using $w(ij)\le w(j)$ for $i\to j$. The singleton factors on the
   right cover all these charges. The full-display multiplier is at
   least one.

This proves (1). Reversing the order and complementing each upset
also proves the same inequality for $S\mapsto F(V\setminus S)$.
The argument depends on unweighted extensions. Common rescaling
of a table changes the strength of (1).

## Exact thresholds from the cycle rank

Prescribe $F(\varnothing)=F(i)=1$, $F(ij)=n$ on the observed edges,
and $F(V)=d$. Leave other entries free. A multiplier $t$ scales
**all** prescribed entries together. Set $m=|E|$ and $q=m-k+1$.
The spanning tree and the full graph give the necessary bounds

$$
                  d\ge n^{k-1},\qquad t^q d\ge n^m .
$$

The first is sufficient for some multiplier. At $t=n$ take one private
$n$-state chain per port, with positive levels forcing that port on.
Give all vertices identity loops. Singletons then have $n$ states,
pairs $n^2$ and the top $n^k$. Increase the two extreme counts to
$n$ and $nd$ as described below.

For the **least** multiplier we obtain the following.

| Observation graph | Minimum for $d\ge n^{k-1}$ |
| --- | --- |
| Tree | $1$ |
| One independent cycle | $\lceil n^k/d\rceil$ |
| Any connected graph | The least positive $t$ satisfying $t^q d\ge n^m$ whenever that $t$ divides $n$ |

**Divisor construction.** When $t\mid n$, use private $t$-state chains
as above. On each edge use a further chain of $n/t$ states whose positive
levels force both endpoint marks. At a singleton there are $t$ choices,
at an observed pair $tn$, and at the top $t^k(n/t)^m\le td$.
This includes the tree case with $t=1$.

**One cycle.** Use the orientation in the proof, now with exactly one
outgoing edge per vertex. For each $i\to j$ take an $n$-state chain
with levels starting at zero. A positive level requires $i$ on, and
a level at least $t$ also requires $j$ on. Since $t\le n$ the chain
has one, $t$, or $n$ choices according as its source is off, only its
source is on, or both endpoints are on. Thus singletons have $t$
extensions, observed pairs $nt$, and the top $n^k$. This works for
every $1\le t\le n$ satisfying the bound, with no divisibility assumption.

**Extreme counts.** Both constructions have one all-off extension.
Add a $t$-state chain forced to its top by any active port. To add
$e$ all-on extensions, use a chain on $0,\ldots,e$ whose positive
levels force every older vertex to its top. This increases only the
full-display count and completes the witnesses.

In particular $d=n^{k-1}+1$, $n\ge2$, gives minimum one on a tree
and minimum $n$ once any cycle appears. Indeed for $q\ge1$ even
$t=n-1$ violates the second bound. This is an unbounded jump in the
required **multiplicity** caused by one additional observation. It
does not imply a change of computational complexity class.

## A certificate for nonsymmetric three-port data

Write $a_i=F(i)$, $b_{ij}=F(ij)$ and $c=F(123)$. The lower bound is
the larger of one, the rounded-up ratio

$$
 \frac{b_{12}b_{23}b_{31}}{c\,a_1a_2a_3}
$$

and the corresponding bound on the reversed table. If a cyclic
orientation gives integer lengths $b_{ij}/a_j\ge t a_i$ on each
edge $i\to j$ at this bound $t$, use these lengths in place of $n$
and $ta_i$ in place of the threshold $t$. The top count before
correction is $\prod b_{ij}/\prod a_i\le tc$. The construction
also works on the reversed table by duality. A failure of this
certificate leaves the minimum open. The
[three-port synthesis theorem](pinned-scales.md) still decides
feasibility up to scale, including tables with zeros.

## Formalization

These are written proofs by Codex with executable checks. They have
not been formalized in Lean. The tree proof iterates the classical
four-functions inequality. The extra factor at cycles uses the
finite order model and the insertion argument above. The minimum
at scales [two](pinned-doubling.md) and [three](pinned-tripling.md)
is decided by balanced orientations.
At every scale the [equality test](pinned-equality.md) decides
whether the product bound is attained, even with unequal edge counts.
The general minimum at higher cycle rank and the general three-port
minimum formula remain open.

## Checks

[Triangle certificates](pinned_triangle.py) and
[graph certificates](pinned_graph.py) distinguish infeasibility from
an inconclusive lower bound. The graph solver uses integer binary
search for the bound. The constructors output explicit chain tables
and can therefore take space proportional to the numerical counts.
The scripts replay witnesses against the Bellman equations and test
the inequalities against enumerations of small marked orders.

```sh
python3 -B Applications/Networks/algorithms/pinned_triangle_check.py
python3 -B Applications/Networks/algorithms/pinned_graph_check.py
```
