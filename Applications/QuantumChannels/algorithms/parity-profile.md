# A canonical replacement for a hidden graph

Suppose we can vary the local noise on some accessible qubits.
Which hidden interactions affect a partial-transpose test? In
general the [terminal profile](ppt-boundary.md) has an entry
for every nonempty subset of terminals. Yet a single hidden chain
touching 72 terminals might need only three numbers.

Work on a bipartite controlled-Z graph, with independent Z dephasing
and the partial transpose on one color. Fix the terminal graph.
Remove zero interior sites and handle failure and forced-zero
terminals as in the boundary theorem. The remainder has strictly
passing interior and unrestricted terminals $B$.

## Canonical parity factors

For each connected interior component $C$ take a binary matrix $M_C$,
one row per interior vertex and one column per terminal, recording
adjacency. Write $L_C$ for its row space over the field of two elements,
regarding vectors as sets. Then

$$
 \log R(A)=\sum_{\varnothing\ne S\subseteq B}
             c_S\,{\bf1}_{|S\cap A|\ {\rm odd}},\qquad
 c_S\ge0,\qquad c_S>0\iff S\in\bigcup_C L_C .                 \tag{1}
$$

Here $R(A)$ is the interior sum with the signs at odd neighbors
of $A$ reversed, divided by its unflipped value. The coefficients
are **unique**. If $r_C$ is the binary rank of $M_C$, there are
at most $\sum_C(2^{r_C}-1)$ positive coefficients.

**Proof.** In the [signed logarithm identity](signed-log.md#consequences)
each nonempty subset of $C$ occurs with strictly positive weight
as a parity pattern of the interior. For pattern $T$ and flip set
$M_C \mathbf{1}_A$, the exponent modulo two is
$\mathbf{1}_T^\mathsf{T} M_C \mathbf{1}_A$. Thus the resulting
terminal patterns are precisely the nonzero sums of rows. The
zero vector has no effect. Components contribute additively to the
logarithm, so nothing cancels. Finally the odd-intersection indicators
are $(1-\chi_S)/2$ for the distinct nonconstant Boolean characters
$\chi_S(A)=(-1)^{|S\cap A|}$. Orthogonality gives uniqueness. $\square$

**Realization.** When the terminals all have the same color,
replace the strict interior by independent vertices of the opposite
color. For each $c_S>0$ take one adjacent exactly to $S$ with
coherence
$$
                         \frac{e^{c_S}-1}{e^{c_S}+1}.
$$
Its unflipped and flipped sums are $1-t$ and $1+t$, giving exactly
the factor in (1). Conversely each independent interior vertex of
positive coherence below one contributes to a single coefficient
if attached to any terminal. Hence this realization uses the fewest
positive sites among strictly passing independent interiors. A forced
terminal can be handled separately by a leaf at coherence one. The
replacement preserves the PPT response in every compatible attachment.
It need not preserve the state or a separability property outside the
classes where PPT is known to suffice.

For mixed terminal colors the algebraic representation still works.
A factor meeting both colors cannot be realized by one opposite-color
vertex. Even with one terminal color the replacement can be exponentially
larger than an interacting interior. Take a connected chain with $k$
distinguished vertices of the same color each attached to a different
terminal, with positive coherences small enough for strict PPT. Its
incidence matrix has rank $k$, so all $2^k-1$ independent sites are
required.

## Computing and using the compressed profile

[The implementation](parity_profile.py) never takes a numerical
logarithm. For one component write $M=CB$ with the rows of $B$ an
echelon basis of its row space, here reusing the letters for matrices.
Use $r$ auxiliary terminals with incidence $C$, leaving the interior
unchanged. This is bipartite because original rows meeting opposite
terminal colors have disjoint supports. Each basis row and all the
original rows using that basis vector see just one terminal color.
The auxiliary inputs range over all $B\mathbf{1}_A\in\mathbb F_2^r$.
Interior elimination with these terminals computes the component
ratios $Q(a)$ using the [boundary algorithm](ppt-boundary.md#computing-the-table-without-enumerating-the-interior).
A singular positive component forces all adjacent original terminals
to zero.

For nonzero binary $b$ the Walsh formula is
$$
          \exp(2^{r-1} c_{b^\mathsf{T} B})
                    =\prod_{a\in\mathbb F_2^r} Q(a)^{-\chi_b(a)}
$$
for that component's contribution. A multiplicative Walsh transform
uses $O(r2^r)$ rational products and divisions after elimination.
Use a common power of two by raising the bases to integer powers.
Merge equal masks by multiplying their bases. To project away an
inactive terminal, drop it from every mask, merge and discard empty
masks. Ordinary ratios are rational for rational input and are
recovered exactly with integer square roots of numerators and
denominators. Individual replacement coherences can be irrational.

For a component of $n$ sites and $m$ internal edges with induced
interior width $w$, boundary elimination uses
$O((n+m+nr+1)(w+r+1)2^{w+r})$ arithmetic operations, plus binary
basis bookkeeping. This uses the incidence rank before any forced
terminals from other components are dropped. The code uses the
numbered order within each component. Integer bit costs are separate.

**Testing a setting.** Drop inactive terminals. Connect two remaining
terminals when adjacent or when some factor contains both. This
recovers exactly the terminal connectivity through the remaining
graph. Indeed, if two terminal columns in one component are nonzero,
the row space contains a vector nonzero in both positions. Choose
one with both if available, or add a vector hitting only the first
to one hitting only the second.

Work within each resulting component in terminal order. In the
subset sum for a prefix, group selected sets by two binary labels.

* The parities of their intersections with all factor supports
  determine their common $R$.
* Their odd-neighbor mask on future terminals determines the sign
  for each subsequent inclusion.

Keep the sum of $h_A x_A$ and one representative for each pair,
where $h_A=(-1)^{|A|+e(A)}$ counts vertices and induced edges in
the exponent. Excluding a terminal keeps the weight. Including it
multiplies by minus its coherence and an extra minus for odd adjacency.
Update labels by exclusive-or and erase the processed neighbor coordinate.
Summing weights times ratios gives the prefix test. Each proper
prefix must pass strictly by connectedness, while the last may
vanish. Sufficiency follows by adjoining one terminal at a time to
a strict interior as in the [first-zero test](ring-dephasing.md#the-signed-partition-sum).
There are at most $2^{p+q}$ keys at a step, where $p$ is the rank
of the active factor columns and $q$ the binary cut rank to future
terminals. Sparse factors alone do not guarantee small rank.
The solver caches ratios for repeated parity labels.

## Distinguishing two pieces

Suppose the forced-zero sets agree and exactly $s>0$ parity
coefficients differ. Some rational distinguishing setting uses at
most $\lfloor\log_2(s+1)\rfloor$ nonzero terminals.

Project the difference onto an inclusion-minimal terminal set that
retains a disagreement. This can be done greedily by the projection
rule above since a zero difference stays zero on further restriction.
On a minimal set of size $d$, the log-ratio difference vanishes on
every proper subset. Its Walsh transform is therefore nonzero at
all $2^d$ characters. In particular the restriction needs $2^d-1$
nonconstant parity factors and can have at most $s$. This proves the
bound. Now use the [rational separating experiment](ppt-boundary.md#an-exact-distinguishing-experiment)
on the small restriction for rational inputs. If forced sets differ
a singleton suffices. The [all-subsets example](ppt-boundary.md#why-exponentially-many-values-can-matter)
attains the logarithmic bound.

For recovery when neither set of coefficients is given, see the
[adaptive threshold algorithm](parity-recovery.md).

## Formalization

The positive parity expansion, exact support theorem and compression
algorithms are written results by Codex without Lean verification.
The transform is ordinary Boolean Fourier analysis.

## Checks

```sh
python3 -B Applications/QuantumChannels/algorithms/parity_profile_check.py
```

The tests compare support to binary row spaces, canonical ratios to
dense profiles and products to direct gluing. Large cases include
72 active terminals, a 200-site chain of incidence rank two and a
pair requiring four terminals for any distinguishing experiment.
