# Drawing a product state on parallel paths

A full separability proof can contain exponentially many positive
terms. For [rings sharing one edge](fused-rings.md) and
[parallel paths without a direct edge](theta-dephasing.md), one can
sample the mixture directly.

**Theorem.** On either family of independently dephased controlled-Z
graph states, one can reject an entangled input or draw a product
of single-site Pauli eigenstates whose mean density matrix is the
input state. On $n$ vertices the algorithm uses $O(n)$ arithmetic
operations, $O(n)$ storage locations and at most $2n$ independent
biased coin tosses. The count treats a draw with a prescribed
probability as one toss and excludes rational bit costs.

The key point is that the summation producing each nonnegative
weight has a constant number of possible states at any path position.
Its intermediate values can be negative. We compute probabilities
only after summing over all hidden choices for a prefix.

## Drawing the support

Run the linear PPT test first. For a passing graph the corresponding
decomposition has
$$
                     2^n\rho=\sum_S w_S P_S,\qquad w_S\ge0 .
$$
Each $P_S$ is a product of compatible factors $I+s_B K_B$ on
disjoint nonempty generator sets $B$, with $s_B\in\{1,-1\}$.
The identity occurs just once since any nonempty product of
distinct stabilizer generators acts by $X$ or $Y$ on the selected
sites. Thus $\operatorname{tr}P_S=2^n$ and $\sum_S w_S=1$.

Read the two terminal bits of $S$, followed by its internal bits
along each path from $u$ to $v$. We describe a signed sum for
$w_S$ using the baseline and equation (2) of the respective proof.
In each term label vertices by $0$ outside $T$, $1$ in $S$, and
$2$ in $T\setminus S$. Only membership in $S$ is visible.

**Baseline.** Give labels $0,1,2$ weights $1,t_j,-t_j$ at site
$j$. Give each edge weight zero on the unordered pair $1,2$,
minus one on $2,2$ and one otherwise. The vertices labeled $2$
are precisely a free subset of $V\setminus(S\cup N(S))$, with
the required signed partition weight. Retain the terminal labels
through all paths and charge any direct edge once.

**Corrections.** Both terminals belong to $T$. Choose one color
for $S\cap A$, where $A$ is the exceptional core of $T$. Require
that at least one core vertex be selected, making the color unique.
A core site has weight $-t_j$ when selected and $t_j$ otherwise.
No core edge needs an extra sign. The terminals are core sites.
On entering each path sum over two cases.

* On a complete path every internal vertex is a core site. Use
  labels $1,2$ and allow $1$ only on the chosen color.
* On an incomplete path at least one internal label must be $0$.
  Use the baseline vertex weights on the interior and baseline
  edge weights along the whole path. In particular a label $2$
  next to an unselected terminal gives a sign reversal.

These rules enforce the edge restriction on $S,T\setminus S$
outside the core. The last rule gives exactly the factor
$h_J(-1)^{e(J,A)}$ for the vertices $J$ labeled $2$ off the
core. A one-vertex interior on an incomplete path must have label
$0$. Require an odd number of complete paths
with a direct edge, a positive even number without it.

This sum uses only terminal labels, the baseline or chosen color,
a bit for whether a core site was selected, a count with values
zero, odd and positive even, and local path information. The latter
records a complete path or the preceding label and whether a gap
has occurred. The position, known from the input, gives the
vertex color. The number of states is bounded independently of
the graph size and degrees.

Let $M_j(b)$ be the transition matrix on reading bit $b$ at site
$j$, summing the signed weights of all consistent transitions.
Terminal labels can be initialized together and filtered on reading
each terminal bit. Let $r_n$ be the column of final acceptance
indicators and store the suffix columns
$$
               r_{j-1}=(M_j(0)+M_j(1))r_j .
$$
Starting with the initial row, maintain a row $a$ that has read the
visible prefix. The two masses $a M_j(b)r_j$ are sums of $w_S$
over all extensions of the prefix by $b$. Thus each is nonnegative
and their sum is positive at every reached prefix. Choose $b$
proportionally and replace $a$ by $a M_j(b)$. The resulting set
has exactly the law $w_S$. The forward and backward scans take
linear time in the stated model.

## Drawing a product eigenstate

For the sampled support find its connected components and apply
the split rule of the corresponding decomposition. This scans the
edges a constant number of times. For each resulting factor let
$e(B)$ count the edges internal to $B$ and $q_B$ the number of
vertices of odd degree in that induced graph. Writing $K_B$ as
a tensor of Pauli matrices contributes sign
$(-1)^{e(B)+q_B/2}$, from commuting $Z$ past $X$ and using
$XZ=-iY$. Use $Y$ at odd-degree vertices of $B$, $X$ elsewhere
in $B$, and $Z$ outside $B$ on sites with an odd number of
neighbors in $B$. All other sites carry the identity in this
factor.

Draw independent fair eigenvalue signs in the common product
basis, using $Z$ at unconstrained sites. For each factor the
product of signs on its nonidentity sites must equal
$s_B(-1)^{e(B)+q_B/2}$. Fix one sign in $B$ to achieve this.
No other factor acts there by the even crossing degrees of the
split and the separation of distinct components. Thus each equation
has a private variable and this gives a uniform draw from the
simultaneous solutions. Their mean projector is $P_S/2^n$.
All neighbor counts together require linear work because the sets
$B$ are disjoint and the graph has linearly many edges.

## Formalization

The argument is a written proof by Codex without Lean verification.

## Checks

[Exact sampler](parallel_sampler.py) · [Tests](parallel_sampler_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/parallel_sampler_check.py
```

The checker compares every prefix mass on small inputs with the
exhaustive coefficient expansion. For four states it enumerates
every positive-probability sequence of sampler bits and verifies
all entries of the density matrix. It also draws from 82-site
examples of both families.
