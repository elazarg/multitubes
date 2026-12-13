# Three terminals and arbitrarily many cycles

**Theorem.** Take up to three terminals. Between each pair put any number
of paths with disjoint interiors avoiding the terminals. With three
terminals also allow any number of additional vertices adjacent to all
three, called hubs. Assume the graph is simple and bipartite. The
[squarefree operator](squarefree.md) has a nonnegative integer expansion
in locally commuting Pauli columns, using a single basis on all induced
supports. Consequently the colour partial transpose decides full
separability under independent dephasing.

This proves two cases of [Result 49](../../../RESULTS.md#result-49) of
unbounded cycle rank.

* Every block with at most three vertices of degree above two.
  Suppress degree-two vertices, treating cycles as two parallel paths.
* Every subgraph of $K_{3,n}$ for arbitrary $n$. In each two-connected
  block choose the smaller colour as terminals. Each vertex opposite
  them is internal to a length-two path or is a hub. Bridges and
  isolated vertices already have certificates.

The theorem allows the two constructions simultaneously. The main
reduction works locally on one bundle of paths and can be reused
on other cores. The finite positivity check here uses three terminals.

## Column rule

Use the [notation and inverse recursion for paths](squarefree-rank3.md).
On connected support $T$ let $A$ denote its terminals, $N$ the number
of hubs present, $C$ the bundles with a complete path and $O$ those
with an odd number of complete paths. A path is complete when all
its vertices lie in $T$. For $A\ne\varnothing$ the sign is

$$
 h_T=(-1)^{|A|+|O|+(1+|A|)N}.
$$

Each complete path contributes an odd number of vertices plus edges
after its ends are accounted for. A hanging tree follows its attachment
and has even extra size in this count. Components with no terminal
are ordinary trees.

An ordinary column is $I+K_T$. For a split use both sides of an even
cut and the trivial pair. In the normalized inverse the multiplier
$-h_T\xi(X)$ is one on the specified side $X$ and $h_T$ on its complement.
Thus $\xi(T)=h_T$ and $\xi$ is nontrivial. Multiply over components.

**Without hubs in the support.** Cross whole bundles of complete
paths. For crossed set $F$, require $F\cap O$ empty or the whole
triangle, exactly the terminal parity condition. Bits are constant on
uncrossed paths and alternate along crossed paths.

* For $h_T=1$ split on a feasible cut maximizing the number of crossed
  bundles, breaking ties by smallest mask in bit order 01, 02, 12.
  With one or two occupied bundles there is an even bundle. With
  three odd ones cross all. With one odd among three cross an even
  bundle with like-coloured ends if possible, otherwise both even ones.
* For $h_T=-1$ use an ordinary column unless at least two bundles
  are occupied and all occupied counts are even. Then use every
  feasible side with $\xi(X)=(-1)^{b+|F|}$. For two bundles $b$ is
  the joint terminal bit. For three use bit zero, numbering the
  terminals so that terminal zero has the exceptional colour if any.

**With hubs in the support.** For one terminal use the ordinary
column. For two use the parallel-path rule counting each hub as one
path. For three terminals of necessity all colours agree.

* With at least two occupied bundles all terminal bits agree.
  Use the hub-free rule and keep the hubs with the terminals.
  With no occupied bundles use the ordinary column.
* If only bundle $ij$ is occupied, let $k$ be the third terminal.
  For an even count split across the bundle, specifying the side
  with all terminals and hubs. For an odd count separate $i,j$
  from $k$ and the hubs, specifying the side with $i,j$. Cross
  the bundle precisely for odd $N$. Each hub has crossing degree
  two and the bundle makes the terminal degrees even.

In the all-sides case $\xi$ is a character by linearity and
$\xi(T)=-1$. Complete paths have even aggregate degrees and hub
edges in that case are uncrossed, so the polar form for $h$ vanishes.
All cases therefore give valid columns. The [audit](squarefree_bundles_check.py)
checks these facts for all 130 connected support types.

## A product for parallel paths

Use the [five incomplete entries of a path](squarefree-rank3.md#the-multilinear-form).
Keep two copies of the four complete types, for odd and positive
even counts of complete paths. The types refer only to their union.
They suffice because a cut keeps or discards these paths together
until it crosses all of them. At that step every retained mark must
have the same colour. A partial pattern with both colours cannot contribute.

The parallel product of these thirteen entries is bilinear.

* Multiply corresponding incomplete entries, with the fifth entry
  corresponding to both ends present.
* Combine each completion with the fifth entry on the other side.
  For two completions add parities modulo two. Unmarked is neutral.
  Equal types keep their type. Discard all other combinations.

This simply groups the choices along the paths, so it is associative
and commutative. The empty bundle has five ones and eight zeros.

Embed a path generator $r$ with its complete entries in the odd copy.
After expanding by multilinearity, reorder to group identical generators.
For each distinct generator use the unit or one of these alternatives.

1. Direct edge or completion suppressed. Use $r$. The first occurs
   at most once and the suppressed generators are idempotent.
2. Fifth entry zero. Use $r$ or $r^2$. The completion is periodic
   with period two. The incomplete entries are zero or one unless
   the two end pairs are $(3,1)$ and $(1,0)$ in either order. Then
   the first two entries are three and the excess in higher powers
   is a multiple of the suppressed $(1,1,0,0,0)$.
3. Fifth entry one with completion. Use $r$ or $r^2-r$. In $r^n$
   for $n\ge1$ the completion coefficients are $\pm 2^{n-1}$ and
   $2^{n-1}-1$ by the binomial theorem. Subtract
   $r+(2^{n-1}-1)(r^2-r)$. The incomplete remainder at entry $D$ is
   $e(D)=D^n-D-(2^{n-1}-1)(D^2-D)$. This vanishes at zero and one.
   For $D\ge2$ it equals $D(D-1)\sum_{j=0}^{n-2}(D^j-2^j)\ge0$.
   An unmarked path leaves $e(4)(1,0,1,1,0)$. With one unmarked end
   use the suppressed pair $(1,0)$ there. With two unmarked ends
   the remainder is $(e(9),e(9),e(3),e(3),0)$, covered by suppressed
   pairs since $e(9)\ge2e(3)$.

Every remainder is a nonnegative combination of the idempotents
already available. Multiply the alternatives across generators,
deduplicating up to positive scaling. This gives a finite conic test
on any fixed core whose rule treats the complete paths of each bundle
together and uses only their presence and parity.

## Removing the hub count

In the [terminal partition sum](squarefree-rank3.md#the-multilinear-form)
let $M$ denote marked terminals and $\pi$ the partition of terminals
absent from $T$. Fix the marked hub count up to zero, odd or positive
even. Let $u$ denote the number of unmarked hubs. If $j$ of these
belong to $T$, the normalized inverse takes just three possible values
$g_0,g_1,g_2$ according to the same three cases for $j$. All hubs in
the support stay together until discarded or isolated.

Each included unmarked hub contributes $w=(-1)^{1+|A\setminus M|}$.
Each omitted hub contributes $D=1+2\#\{B\in\pi: |B|\text{ odd}\}$.
The reciprocal gives $1/(1-z)$ and each odd block gives a flip ratio
$(1+z)/(1-z)$. The binomial sum is

$$
 (g_0-g_2)D^u+(g_2+g_1)(D+w)^u/2+(g_2-g_1)(D-w)^u/2 .
$$

Use $0^0=1$. After summing over the terminal choices, twice the target
form is $\sum_b b^u L_b$ with trilinear arrays $L_b$ and integer bases
from zero to eight. List the bases with nonzero arrays in increasing
order $b_1,\ldots,b_s$. On every generator triple check

$$
 \sum_b L_b\,p_j(b)\ge0,\qquad p_j(x)=\prod_{i<j}(x-b_i),\quad 1\le j\le s.
$$

These checks imply positivity for all $u$. Multiplication by $x$ sends
$p_j$ to $p_{j+1}+b_jp_j$, and $p_{s+1}$ vanishes on the bases.
Thus every power is a nonnegative combination on these points.

## Formalization

Written proof with a finite integer calculation. No Lean formalization.
Run from this directory with Python 3 and NumPy.

```sh
python3 -B squarefree_bundles.py
python3 -B squarefree_bundles_check.py
```

The [calculation](squarefree_bundles.py) verifies 4,565,134 nonnegative
entries with like-coloured terminals and 679,106 for the mixed case
without hubs. Before using signed 64-bit arrays it bounds each
contraction by the coefficient absolute sum times the three maximum
generator entry magnitudes. The largest bound is 5,289,581,076,480.

The [direct comparison](squarefree_bundles_check.py) expands 82 graphs
including long paths, repeated paths, mixed colours and up to seven
hubs. All 69,424 coordinates match direct triangular elimination.
It also checks positivity for each induced support and verifies
the signed subgroups and reciprocal convolution on each full graph.
