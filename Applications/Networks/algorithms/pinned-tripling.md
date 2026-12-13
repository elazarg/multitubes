# Three states suffice for an orientation theorem

Consider four Boolean ports with a pinned count of one at the empty
display and each singleton, four at each pair, and $d$ at the full
display. The triple counts are free. Tripling all observations works
at $d=192$. At $191$ the least multiplier is four. The
[product inequality](pinned-cycles.md) alone allows three in both cases.

## The threshold

Let the observed pairs form a connected simple graph with a cycle.
Prescribe counts of three at the empty display and every singleton,
and $3n$ at each observed pair, $n\ge3$. Put $n=3q+r$, $0\le r<3$,
and let $c$ be the increasing triple with $3-r$ entries $q$ and
$r$ entries $q+1$. Define $C(h)=\sum_{a=1}^3 c_a^h$.

**Theorem.** The smallest full-display count is

$$
             \min_{\text{orientations}}\prod_i C(d_i^+).
$$

Every larger integer is possible. This uses the same balanced
orientation as [doubling](pinned-doubling.md#optimization-and-the-gap),
since $C$ is log-convex by Cauchy–Schwarz. At four mutually adjacent
ports the balanced outdegrees are $1,1,2,2$. With $n=4$ the minimum
is $4^2\cdot6^2=576$.

**Construction.** Give each port a private chain with three states.
Positive states force the port on. For an edge $i\to j$ add a chain
of size $\max c$. Positive levels require both ports on and level
$q$, when present, requires the private state of $i$ to be in its
top $r$ positions. Loop all vertices. When both endpoints are on
there are $c_a$ choices conditional on the private state $a$ of $i$.
This gives $3n$ at the pair and the claimed product at the top.
A separate three-state chain forced to its top by any active port
sets the empty count. To add surplus use a chain whose positive
levels force every old variable to its top.

## Rounding a three-by-three table

The obstacle is that an edge can depend on both private chains.
Here is the fact that lets us replace that dependence by a choice
of direction. Let $W$ be an increasing positive integer $3\times3$
matrix with sum $3n$ and nonnegative adjacent two-by-two determinants.
One of the two matrices $c_i$ or $c_j$ has no greater pairing with
**any** increasing test matrix than $W$ does.

To prove this, first average each row. This can only decrease the
pairing by the one-dimensional rearrangement inequality. Now it
suffices that the row sums have first entry at most $3c_1$ and last
entry at least $3c_3$. Indeed these are the two upper-tail comparisons
at fixed total, and the row averages of the test are increasing.
The column version is equally good. When $r=0$ either works. For
$r=1$ it suffices that one last margin is at least $n+2$, and for
$r=2$ that one first margin is at most $n-2$. In either case the
other required inequality follows from the mean and integrality.

Suppose both directions fail. For $r=1$ each margin triple has
maximum at most $n+1$, and for $r=2$ each has minimum at least $n-1$.
In either case the only sorted triples are

| Both residues | Only $r=1$ | Only $r=2$ |
| --- | --- | --- |
| $(n,n,n)$ or $(n-1,n,n+1)$ | $(n-2,n+1,n+1)$ | $(n-1,n-1,n+2)$ |

Adjacent row differences are nonnegative and nondecreasing along
the columns. Indeed in a square with entries $a,b$ above $c,d$,
$ad\ge bc$ implies $d-b\ge (b/a)(c-a)\ge c-a$. The column version
also holds.

* Equal row sums force identical rows and hence three column sums
  divisible by three, impossible in the table.
* Row sums $(n-1,n,n+1)$ force both row differences to be $(0,0,1)$.
  The first two column sums would both be divisible by three, also
  impossible. Interchanging the roles rules out both options for
  column sums too.
* Thus both margins have the exceptional type for the residue.
  For $r=1$ the last two rows coincide, as do the last two columns.
  The nonzero row and column differences have form $(x,y,y)$,
  $x\le y$, $x+2y=3$, so both are $(1,1,1)$. The varying square
  has entries $a,a+1$ above $a+1,a+2$, a negative determinant.
* For $r=2$ the first two rows coincide, as do the first two columns.
  The nonzero differences have form $(x,x,y)$ with $2x+y=3$,
  hence $(1,1,1)$ or $(0,0,3)$. Their last-minus-first differences
  are the same mixed difference, so both have the same type.
  The first again gives a negative determinant. In the second all
  entries are $a$ except $a+3$ in the last cell, giving $n=3a+1$.

This proves the rounding claim. The determinant assumption matters.
For example the increasing matrix with rows $(1,1,2),(1,1,2),(2,2,3)$
has sum 15 but neither first margin is at most three.

## Why arbitrary hidden orders obey the threshold

Use the [upset representation](two-port-multiplicity.md#one-lattice-for-every-display).
Label each hidden point by the marks above it. Condition on the event
$E$ that all empty-label points are present. At display $i$ let
$a_i\in\{1,2,3\}$ count the extensions with $E$. These are exactly
the upsets of the order of points labelled $\{i\}$. Each such
point lies strictly below its mark and every hidden successor either
has the same label or is already fixed present by $E$. Such an order
is a chain, since three points would already have four upsets and
two incomparable points also have four.

For $ij$ let $w_{ij}$ count the compatible choices of points labelled
exactly $\{i,j\}$ at fixed private upsets. These factors are increasing
and positive. Their sum is $3n\Pr(E\mid ij)$. By
[conditional association](pinned-cycles.md#a-graph-of-observations),
$\Pr(E\mid ij)\ge\max(a_i,a_j)/3$ since $E$ is increasing.
Indeed, hold $i$ on and every other mark except $j$ off, and use
association of $E$ with membership of $j$. Interchange the two
marks for the other comparison. Thus the mean over independent
uniform endpoint choices is at least
$n/\min(a_i,a_j)$. At the full display we can make all these edge
choices together, omitting every other nonsingleton label.
Consequently
$$
       F(V)\ge\sum_{z\in\prod_i[ a_i ]}\prod_{ij}w_{ij}(z_i,z_j).
$$

Let $B=\{i:a_i=3\}$. A $B$–$B$ edge has total $3n$ and satisfies
the determinant condition. To see this for any adjacent square,
fix all private memberships except the two bits toggled by those
adjacent steps. At the pair display with $E$, the remaining uniform
upsets give the square's four counts. Positive association of the
two bits is precisely the determinant inequality.

Replace the $B$–$B$ factors one by one using the rounding claim,
orienting out of the chosen endpoint. The product of the other
factors summed over all other coordinates is an increasing test.
For any remaining edge oriented $i\to j$ with $i\notin B$, replace
its factor by $n/a_i$. This also cannot increase the sum, by
association on the product of endpoint chains and the mean bound.

To choose these remaining directions, point all edges incident
to just one vertex in $B$ toward $B$. Orient each outside component
toward such an exit along a spanning tree. If $B$ is empty, orient
a cycle consistently and all branches toward it. Give remaining
edges any direction. Thus each outside vertex has outdegree $h\ge1$.
Its contribution after replacement is at least the claimed cost,
because $\lceil n/3\rceil\le n/2\le n/a_i$ gives

$$
         C(h)\le n(\max c)^{h-1}\le a_i(n/a_i)^h .
$$

The vertices of $B$ contribute $C(h)$ exactly. This proves the lower
bound. $\square$

## Where the pattern breaks

At scale four the same balanced prescription can be suboptimal.
For the four-port clique with $n=6$ it gives
$6^2(1^2+1^2+2^2+2^2)^2=3600$.
Splitting a private four-state choice into independent bits gives
[2916](pinned-equality.md), which attains the product bound.
A higher-scale solver has to allow different edges to use
different parts of a private order.

## Formalization

The three-state proof is a written proof by Codex, without Lean
verification. The [two-state note](pinned-doubling.md) describes
the formalized parts of the earlier argument.

## Checks

[Solver](pinned_triple.py) · [Minimum multiplier certificates](pinned_graph.py)

```sh
python3 -B Applications/Networks/algorithms/pinned_triple_check.py
python3 -B Applications/Networks/algorithms/pinned_graph_check.py
```

The tests enumerate positive increasing matrices with the determinant
condition through $n=14$, check all upper-set comparisons, compare
orientations to exhaustive optima and replay the Bellman equations.
