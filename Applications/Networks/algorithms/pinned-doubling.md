# When doubling fails, balance the orientations

Take four Boolean ports and prescribe pinned counts of one at the
empty display and at each singleton, three at every pair, and 92 at
the all-on display. The four triple counts are free. The
[cycle-rank bound](pinned-cycles.md) allows doubling since
$2^3\cdot92\ge3^6$. Yet doubling supplies only 184 all-on extensions
where **at least 225** are needed. The minimum multiplier is three.

This note computes the exact obstruction at scale two for any connected
simple graph of observed pairs containing a cycle. It reduces a search
over arbitrary hidden orders to an orientation problem on the observed
vertices alone.

## The threshold

Let $n\ge2$. Prescribe the **already doubled** counts
$F(\varnothing)=F(i)=2$ for every vertex and $F(ij)=2n$ for every
observed edge. Write $r=\lfloor n/2\rfloor$, $s=\lceil n/2\rceil$
and $C(h)=r^h+s^h$. Then the smallest possible all-on count is

$$
                  L=\min_{\text{orientations}}\prod_i C(d_i^+),
$$

where $d_i^+$ is the outdegree. Every integer above $L$ is attainable.
For an undoubled target $d$, doubling works precisely when $2d\ge L$.

**Attainment.** Loop every vertex and use one private bit per port,
whose presence forces the port on. For an edge $i\to j$, take an
$s$-state chain with levels starting at zero. Each positive level
forces both ports on. Level $r$ or higher also forces the private bit
of $i$ on. At an active edge this gives $r$ or $s$ choices according
to that bit. At a displayed pair the two private bits and the edge
give $2(r+s)=2n$ extensions. At all-on, summing the independent
private bits gives the product in the formula. A further bit forced
on by any active port raises the empty count from one to two. A
chain whose positive levels force every old vertex to its top can
increase the all-on count by an arbitrary integer.

## Why no hidden order improves the answer

Use the [upset representation](two-port-multiplicity.md#one-lattice-for-every-display).
Singletons are possible, so the marks are incomparable. Label a hidden
point by the set of marks above it. At the empty display only points
with empty label are available, and they form an upper set. Two upsets
mean that this set consists of a single point $x$. First count only
extensions with $x$ present.

At display $i$ let $a_i$ be the resulting count. It is one or two.
If two, the mark $i$ forces $x$, since even its principal upset
must contain $x$. Call these vertices $B$ and the rest $U$. With $x$
fixed present, the points labelled $\{i\}$ contribute one Boolean
choice at $i\in B$ and no choice at $i\in U$. Indeed a nonempty
finite order has at least two upsets, and exactly two only for a
single point.

With the endpoint choices fixed, let $w_{ij}$ count extensions using
the points labelled exactly $\{i,j\}$. This is an increasing function
of the available endpoint bits. The imposed requirements point only
toward the marks, the fixed $x$, or the singleton points. Families
for distinct edges are mutually incomparable. At all-on we may leave
all other hidden points absent, since a successor has a subset of
the label. Consequently

$$
 F(V)\ \ge\ \sum_{z\in\{0,1\}^{B}}\prod_{ij\in E} w_{ij}(z).
$$

* On a $B$–$B$ edge the four weights sum to $2n$ because $x$ is forced.
* On a $B$–$U$ edge the two weights also sum to $2n$.
* On a $U$–$U$ edge the only weight is at least $n$, since turning
  $x$ on injects the extensions omitting $x$ into those containing it.

### Rounding one edge

In the sum above replace one factor at a time. After summing over
other bits, the product of the remaining factors gives an increasing
test on this edge. Thus on a $B$–$U$ edge replacing the weights by
their mean $n$ can only decrease the answer. Use $n$ on $U$–$U$ edges
as well.

On a $B$–$B$ edge write the weights as $a\le b\le c\le d$ by ordering
the two incomparable middle states. If $n$ is even replace all four
by the mean, using association on independent bits. If $n=2r+1$,
replace them by $r,r,r+1,r+1$ in this order. These new weights are
a function of just one endpoint, which we choose as the edge's source.
The replacement decreases the pairing with every increasing test.
Indeed the old weights dominate on each nontrivial upper set,

$$
 d\ge r+1,\quad c+d\ge2r+2,\quad b+d\ge2r+1,\quad
 b+c+d\ge3r+2.
$$

These follow from the order and total $4r+2$. In particular the two
upper halves $a+b,c+d$ cannot be equal, as that would force four
equal entries. The upper-set comparisons suffice by decomposing a
nonnegative increasing test into its superlevel indicators.

After all replacements the lower bound is

$$
                 n^e\prod_{i\in B} C(h_i),
$$

where $e$ counts edges incident to $U$ and $h_i$ is the outdegree
within $B$. Orient every $U$–$B$ edge toward $B$. Within each
connected component of $U$ orient a spanning tree toward a vertex
with such an exit, and orient leftover edges arbitrarily. If $U=V$
orient one cycle consistently and all branches toward it. Thus every
vertex of $U$ has outdegree at least one, and $C(h)\le n^h$ for
$h\ge1$. The cost of this orientation is at most the displayed
bound. This proves optimality.

## Optimization and the gap

Reverse any directed path whose source outdegree exceeds the terminal
outdegree by at least two. The sum of squared outdegrees decreases
by at least two, so polynomially many such searches suffice. This is
the classical [path-reversal method for egalitarian orientations](https://www.jgaa.info/index.php/jgaa/article/view/paper435),
applied here to outdegrees.

For completeness, $C(h+1)^2\le C(h)C(h+2)$ by expansion, so the
increments of $\log C$ are nondecreasing. At termination compare
with any other orientation. The edges that would have to reverse
decompose into directed cycles and unit transfers from vertices
with excess outdegree to vertices with a deficit. Every transfer
has nonnegative change in log cost at the original degrees by the
stopping rule. Subsequent transfers from the same source or to the
same destination only increase that change. Thus the result is optimal.
The algorithm uses no floating-point logarithms.

For the complete four-vertex graph with $n=3$ an optimal outdegree
sequence is $(2,2,1,1)$. It gives $5^2 3^2=225$. More generally
this graph needs $n^2(n^2+1)^2/4$ all-on extensions for odd $n$,
where the previous real-valued lower bound was $n^6/4$. The additive
gap grows without bound. At $n=3,d=92$ the divisor construction
at scale three attains the first remaining candidate.

## Formalization

[CountingRounding](../../../Maths/Multitubes/CountingRounding.lean)
proves the four-weight comparison
`Maths.CountingRounding.rounded_weight_le` and the consecutive
log-convexity inequality `Maths.CountingRounding.two_pow_sum_logConvex`.
The reduction from arbitrary orders, construction and optimization
argument are written proofs by Codex. The general multiplier problem
at scales larger than two remains open.

## Checks

[The solver](pinned_double.py) computes the integer minimum without
building the network. Its optional witness uses explicit chain tables.
[The graph solver](pinned_graph.py) now rejects unattainable lower
bounds of two and tries the next candidate when certified by the
divisor construction.

```sh
python3 -B Applications/Networks/algorithms/pinned_double_check.py
python3 -B Applications/Networks/algorithms/pinned_graph_check.py
```

The first check compares all orientations on every connected cyclic
labelled graph with three to five vertices. Both checks replay
witnesses against the original equations.
