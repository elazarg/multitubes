# What can the outside learn about a dephased graph?

Take an edge with two terminals $u,v$. In one experiment close a square
around it. The two internal sites retain $1/5$ of their coherence.
In another give each terminal a private leaf retaining $3/10$.
Dephase one terminal completely. In either experiment the remaining
terminal can retain up to $7/13$ before entanglement appears.

Now give **both** terminals coherence $23/100$. The square is fully
separable. The tree is entangled. Their two individual capacities
agree, but the joint cost of retaining coherence differs.

We give an exact description of what has to be remembered at any
number of terminals. Its counterpart for
[assigning integer factors](../../Networks/algorithms/token-boundary.md)
has the same number of entries and a different composition rule.

For two terminals the [comparison theorem](terminal-comparison.md)
also decides universal inclusion with prescribed changes to the
two terminal rates. It suffices to check the empty exterior.

## The profile

Take a bipartite controlled-Z graph state with independent local
Z dephasing. Keep a fixed terminal graph on $B$ and vary the retained
coherences $x_i\in[0,1]$ at its $k$ vertices. The other sites form
the interior $I$ with fixed coherences $t_j$. We ask for positivity
of the partial transpose (PPT) across the two colors. For arbitrary
graphs this is a necessary test for separability. On
[forests](forest-dephasing.md) and [rings sharing an edge](fused-rings.md)
it is also sufficient for full separability.

Put $h_A=(-1)^{|A|+e(A)}$ with $e(A)$ the internal edge count.
For interior sites define
$Z_I(D)=\sum_{T\subseteq I}h_T t_T(-1)^{|T\cap D|}$,
where subscripts on coherences denote products. First assume the
interior is strictly PPT, meaning its partial transpose is positive
definite. Store

$$
 R(A)=Z_I(N_{\rm odd}(A))/Z_I(\varnothing),\qquad A\subseteq B ,
$$

where $N_{\rm odd}(A)$ consists of interior vertices with an odd
number of neighbors in $A$. We always have $R(\varnothing)=1$
and $R(A)\ge1$ by [sign monotonicity](ring-dephasing.md#the-signed-partition-sum).

**Boundary theorem.** The following tests are necessary and sufficient
for PPT at $x$.

$$
             P_D(x)=\sum_{A\subseteq D} h_A x_A R(A)\ge0
                       \quad(D\subseteq B).                   \tag{1}
$$

When pieces have disjoint interiors with no edges between them,
identify their terminals using consistent colors and keep each terminal
edge once. Their profiles multiply entrywise. Conversely, at a fixed
terminal graph the set of accepted settings determines every entry.

**Proof of the test.** Expand the all-minus partial-transpose
eigenvalue according to which terminals are selected. Crossing
edges to the interior reverse precisely the signs at $N_{\rm odd}(A)$.
Up to positive factors this gives $P_B$. Setting terminals outside
$D$ to zero gives $P_D$, proving necessity. Both the interior sum
and its flipped version factor across pieces, giving the product rule.

For sufficiency scale the terminal settings from zero to $x$.
For $0\le s<1$, $P_B(sx)$ is the average of $P_D(x)$ with each
terminal included independently with probability $s$. This is strictly
positive since $P_\varnothing=1$. The initial spectrum is strictly
positive. At its first zero the state is still PPT and the all-minus
value is a smallest eigenvalue up to normalization. Thus there can be
no first zero before $s=1$, and closedness proves the test.

**Exceptional inputs.** Delete zero-coherence interior vertices.
If any interior component fails PPT the acceptance region is empty.
A singular passing component forces every neighboring terminal to
zero. Otherwise a connected positive-coherence graph would have a
singular proper induced subgraph, contradicting
[strictness](ring-dephasing.md#the-signed-partition-sum). These zeros
suffice to detach the singular component, whose remaining spectrum is
nonnegative. Retain the forced-zero set and the ratios for the strict
remainder on unforced subsets. Use the conventional value one on all
other subsets. On joining, take the union of forced sets and reset
entries meeting it to one after multiplication.

## Recovering the profile

First test the origin to detect failure. Forced terminals are exactly
those allowing no positive setting even alone. For each nonempty set
$D$ of unforced terminals, let $s_D$ be the largest accepted common
coherence on $D$ with the others zero. This number is positive by
strictness at the origin, and acceptance is downward closed by local
dephasing. At that threshold

$$
                  \sum_{A\subseteq D} h_A s_D^{|A|}R(A)=0 .     \tag{2}
$$

For $s_D<1$ the spectrum must be singular there, and the all-minus
value vanishes. At $s_D=1$ a singleton test already forces equality
since $R(\{i\})\ge1$. Its zero is an average over signs on the other
terminals in $D$, so their nonnegative values must vanish too.
Here we apply the argument to the strict remainder after detaching
singular components.

Equation (2) determines $R(D)$ from smaller subsets in order of size.
These are exact real thresholds, potentially algebraic even for rational
inputs. A finite number of yes/no queries need not reveal them exactly.
This proves that two pieces agree on all settings if and only if their
canonical profiles agree. By composition they then agree after every
compatible attachment as well.

For adjacent terminals (1) reduces to
$xR(u)+yR(v)+xyR(uv)\le1$. The example at the start has profiles

$$
 (13/7,13/7,17/7)\qquad\text{and}\qquad(13/7,13/7,169/49).
$$

Only the last entry distinguishes them.

### An exact distinguishing experiment

For two rational profiles the method `distinguish` finds a rational
setting accepted by exactly one, or reports agreement. Different
forced sets are detected at a single terminal using the free
profile's positive capacity. Otherwise choose an inclusion-minimal
set $A$ with unequal ratios and a terminal $i\in A$. Set the other
sites of $A$ to $\epsilon=1/(2\sum_D R(D))$ using the first profile,
and all sites outside $A$ to zero. With $x_i=0$ the all-minus
polynomials of all subsets are strictly positive, since their
nonconstant terms have total absolute value at most $1/2$.
They agree for both profiles.

Now $P_A$ is affine in $x_i$ with the same positive intercept
but different slopes. Its first zero is exactly the maximum
allowed $x_i$, by the first-zero argument and the singleton test
at one. Thus both slopes are negative, and taking the larger of
the two rational roots distinguishes the profiles. This requires
no search over quantum states.

## Why exponentially many values can matter

Take an edgeless terminal graph with all terminals in one color.
For every nonempty $S\subseteq B$ put a single independent interior
site in the other color adjacent exactly to $S$, with coherence
$t_S^*\in(0,1)$. Write $z_S=(1+t_S^*)/(1-t_S^*)$. Then

$$
            \log R(A)=\sum_{S:\,|A\cap S|\ {\rm odd}}\log z_S .
$$

The square matrix on nonempty subsets is invertible. Its columns
as functions of $A$ are $(1-(-1)^{|A\cap S|})/2$. A linear
relation would also hold at the empty set, where all columns vanish.
Orthogonality of the Boolean characters then forces every coefficient
to vanish.

In particular the ratios vary over an open set of dimension $2^k-1$.
Even restricting every $z_S$ to $M$ distinct rational choices above
one gives $M^{2^k-1}$ distinct acceptance regions on a **fixed**
graph. Any exact fixed-length binary summary therefore needs at least
$(2^k-1)\log_2 M$ bits in the worst case. This measures the information
retained for later queries. It does not lower-bound the time for one
PPT decision, or assume one real number has a bounded bit length.

Even complete agreement on every proper subset can be misleading.
Take $z_S=4$ everywhere in one graph and $z_S=2^{2+(-1)^{|S|}}$
in a second. The alternating sum of $(-1)^{|S|}$ over sets meeting
a fixed nonempty $A$ oddly vanishes whenever $A\ne B$, by toggling
an element outside $A$. At $B$ it equals $-2^{k-1}$. Thus every
setting with at least one zero passes or fails identically in the
two graphs, but the full experiment above distinguishes them.

## Computing the table without enumerating the interior

Leave the terminals until last in [bucket elimination](ring-dephasing.md#one-pass-for-an-arbitrary-crossing-graph).
At an interior vertex $i$, let $Q$ be the product of incoming normalized
tables, each evaluated only on its own boundary. Put $b=1-t_i Q(\{i\})$.
If $b>0$, send the ratio

$$
     \frac{Q(A)-t_i(-1)^{e(i,A)}Q(A\cup\{i\})}{b}
$$

for each subset $A$ of the remaining boundary. Here $e(i,A)$ counts
edges from $i$ to $A$. The numerator separates absence and presence
of $i$, and the denominator is its value at the empty set. The
incoming eliminated pieces are strict and touch $i$, so the
one-vertex first-zero argument applies. Negative $b$ means failure.
At zero the connected piece is singular. Force every remaining
neighbor to zero, failing if any is an interior site with positive
coherence. Retain the complete boundary up to this test, even where
table entries coincide. At the end combine the terminal tables.

For $n$ vertices, $m$ edges and induced width $w$ counting later
interior neighbors under the chosen order, this costs
$O((n+m+1)(k+w+1)2^{k+w})$ arithmetic operations. Evaluating (1)
is a subset sum transform on $k$ terminals. Rational bit costs and
the search for a good order are separate.

## Smaller representations

[Parity factors](parity-profile.md) characterize the exact support
of the logarithm of the profile. This yields
[adaptive recovery](parity-recovery.md) with small terminal sets.
A [rank decomposition](rank-ppt.md) gives a separate decision
algorithm for an individual setting.

## Formalization

The profile, recovery, size bound and normalized elimination are
written proofs by Codex, without Lean verification. The underlying
spectrum uses [Kay's stabilizer calculation](https://arxiv.org/abs/1008.2316).
Only the PPT acceptance region is observed here.

## Checks

[Exact tables and elimination](ppt_boundary.py) · [Tests](ppt_boundary_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/ppt_boundary_check.py
```

The checker compares elimination in several orders with exhaustive
component spectra, compares composed and direct tables, and tests
terminal decisions against an independent PPT computation.
