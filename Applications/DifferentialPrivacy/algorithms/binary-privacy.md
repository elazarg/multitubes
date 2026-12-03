# Interval promises for a binary private release

## Model

The vertices of a finite undirected multigraph are datasets. Each vertex $v$ has a floor
$\ell_v$ and a cap $h_v$ for the probability $p_v$ that the mechanism outputs 1. The probability
of output 0 is $1-p_v$. An edge $e$ between $s$ and $t$ carries a factor $a_e\ge1$.
This is pure binary differential privacy with a symmetric, edge-dependent privacy parameter
$\varepsilon_e=\ln a_e$. The model applies to the distribution of one released bit.

Each outcome's probability at either endpoint is at most $a_e$ times its probability at the
other endpoint. In particular, the inequalities $p_s\le a_e p_t$ and
$1-p_t\le a_e(1-p_s)$ hold exactly when

$$
p_t\ge L_{a_e}(p_s),\qquad L_a(x)=\max\{x/a,\;1-a(1-x)\}.
$$

Orient each edge both ways. The four inequalities for the two outcomes and two endpoints
then say precisely that $p$ is a lax section. The maps $L_a$ are continuous and increasing
on $[0,1]$, and $L_a(x)\le x$ there.

## The least mechanism and a conflicting path

At each $v$ take the largest lower bound obtained by starting at any floor and applying the
edge maps along a walk ending at $v$. Empty walks include the floors. Deleting a closed subwalk
can only increase the resulting bound because every edge decreases its input weakly and every
suffix is monotone. Thus a simple path attains the maximum, including in graphs with loops,
parallel edges or factor-one edges.

Extending a maximizing path by one edge shows that these maxima satisfy the edge inequalities.
Conversely, every mechanism above the floors dominates the bound propagated on every walk, by
induction on its length. Therefore the maxima form the least mechanism above the floors.
Feasibility is equivalent to these values lying below every cap. A single path from a floor to
a value strictly above a cap certifies infeasibility, even with real-valued mechanisms.

The algorithm initializes every vertex with its floor. Repeatedly settle a vertex of largest
tentative value and propagate its value to each neighbor, retaining the parent edge on strict
improvements. A settled value is final. Indeed, on any competing path to the vertex, the first
unsettled vertex already has a tentative bound at least as large as the prefix value. The bound comes from
its own floor or from the final value already propagated by its predecessor. The
suffix can only decrease that value. The competing path therefore cannot improve the current
largest tentative value. A settled vertex above its cap yields an immediate certificate by
following its parents back to a floor. If the queue empties, the final values and parent edges
certify the least solution.

There are at most $n+2m$ heap insertions, for $n$ vertices and $m$ undirected edges. A binary
heap gives $O((n+m)\log(2+n+m))$ rational operations and comparisons and $O(n+m)$ entries of
storage. Rationals carried along a simple path require $O((n+1)B)$ bits when each input
numerator and denominator uses at most $B$ bits. Each step multiplies the denominator by at
most the numerator or denominator of its edge factor, and every probability remains in $[0,1]$.

## Running and checking

The solver reads a JSON object from standard input. Its `bounds` maps each dataset name to
`[floor, cap]`. Its `edges` array contains triples `[source, target, factor]`. Every endpoint
must occur in `bounds`. Enter rational data as integers or quoted strings such as `"4/3"` and
`"0.90"`. Bounds lie in $[0,1]$ and factors are at least 1. A floor above its own cap is a
valid infeasibility instance, with a possible empty-path witness. Edge indices start at zero,
and either direction may be used in a certificate.

With the input in `promises.json`, the following commands solve and verify it from the repository root.

```sh
python3 Applications/DifferentialPrivacy/algorithms/binary_privacy.py < promises.json > answer.json
python3 Applications/DifferentialPrivacy/algorithms/binary_privacy_check.py \
  promises.json answer.json
```

On success, `probabilities` contains the proposed mechanism. Each entry `[v, edge]` in
`parents` derives a value strictly above its floor from an already justified value at the
other endpoint. The checker verifies both directions of the privacy inequality for each
outcome, checks the bounds, and replays the parent forest to certify leastness.

On failure, `start`, `edges`, and `end` describe the conflicting path, and `forced` is the
terminal probability lower bound. The checker tests that it exceeds the cap, then traces the
path backwards. The smallest source floor forcing a target lower bound $y$ is
$L_a^{-1}(y)=\min\{ay,1-(1-y)/a\}$. Reaching the stated starting floor exactly verifies the
claimed value. Calling the checker with no arguments runs the examples, certificate corruption
tests, all 1,875 two-vertex instances on a five-point bounds grid and three factors, and
250 seeded multigraphs.

## Formalization

The Lean package models probabilities in the complete lattice $[0,1]$ and allows arbitrary
dataset and edge types. `DifferentialPrivacy.isPrivate_iff_isLaxSection` proves the privacy
reduction and `DifferentialPrivacy.exists_private_between_iff` specializes the cap criterion.
`DifferentialPrivacy.lowerStep_monotone` and `DifferentialPrivacy.lowerStep_le_self` prove the
two order properties used to erase cycles. `DifferentialPrivacy.factorTwoChain_bounds` derives
the 80% and 60% lower bounds from the 90% floor. `DifferentialPrivacy.factorTwoChain_conflict`
proves the resulting 59% cap infeasible. [Lean declarations](../DifferentialPrivacy.lean)

The generic walk formula is `Maths.Transport.pathClosure_eq_leastLaxMajorant`. In the binary
model, continuity and monotonicity give its nonempty supremum hypothesis. This specialization,
simple-path attainment and the heap algorithm are justified by the mathematical argument above.
The executable certificates use rational data.
[Generic closure theorems](../../../Maths/Multitubes/Closure.lean)

## Prior work

Torkamani, Ebrahimi, Sadeghi, D’Oliveira and Médard study heterogeneous pure binary privacy
on a dataset graph and give a polynomial algorithm for extending a mechanism prescribed on
boundary datasets. They derive the strongest privacy condition induced along paths. This
application uses that edge calculus for arbitrary vertex intervals and provides certificates
for the coordinatewise least feasible output-1 probabilities or a conflicting interval.
[Heterogeneous Differential Privacy via Graphs](https://arxiv.org/abs/2203.15429)
