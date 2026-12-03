# Minimax interval tuning with a certificate

Each input row specifies a source note, a target note, a positive rational interval ratio
$r$ and an integer octave displacement $o$ (default zero). If their frequencies are $f_u,f_v$,
the performer hears the interval $2^o f_v/f_u$. For example, G to the D in the next octave
has $o=1$ when both note frequencies name their representatives in the same reference octave.
Displacements are supplied by the musician. The solver optimizes the frequencies without any
additional pitch-order or register constraints. Parallel requests and disconnected groups of
notes are allowed.

## Computation

Write $q=r/2^o$. The smallest worst error in cents is $1200\log_2 D$, where $D\ge1$ is the
smallest factor satisfying $q/D\le f_v/f_u\le qD$ on every request. Insert directed edges
$u\to v$ of weight $q$ and $v\to u$ of weight $1/q$. Multiplying the lower inequalities
along a closed walk of length $k$ gives $D^k\ge P$, where $P$ is its product of weights.
Taking logarithms, every closed-walk mean is a weighted average of simple-cycle means.
Consequently the largest such lower bound occurs on a simple cycle with at most $n$ edges,
for $n$ distinct notes.

For each starting note and each length up to $n$, the algorithm computes the greatest product
of a walk to each note. Parent edges recover a closed walk attaining the largest geometric
mean. Ties favor the shortest length, so an extremal walk with product greater than one
is simple. Comparisons use rational powers, including when two different cycles have the same
mean. There are $O(n^2 m)$ edge examinations for $m$ interval requests. The cost of rational
arithmetic depends on operand size.

The same lower bound is attainable. Given the winning product and length $(P,k)$, replace
each directed weight $q$ by $q^k/P$. Every closed walk now has product at most one. The
largest product of a walk ending at each note, allowing the walk to start anywhere with value
one, therefore occurs within $n-1$ edges. These maxima give positive rational values $f_v^k$
satisfying both inequalities after taking powers. Dividing them by the first note's value
sets its frequency to one. At zero error, including for empty input, use $(P,k)=(1,1)$.

## Reproduce

These commands run the circle of fifths example and check its certificate from the repository root.

```sh
cd Applications/MusicalTuning/algorithms
python3 optimal_tuning.py < circle_of_fifths.json > /tmp/circle-tuning.json
python3 optimal_tuning_check.py circle_of_fifths.json /tmp/circle-tuning.json
python3 optimal_tuning_check.py
```

The supplied example gives $k=12$ and $P=531441/524288=(3/2)^{12}/2^7$. Its error in cents is
$1200\log_2(P)/12$, about 1.955. Its frequency powers at C, C-sharp and G are 1, 2 and 128,
so their frequencies relative to C are $1,2^{1/12},2^{7/12}$. Set the overall pitch standard
by multiplying all frequencies by the same positive reference frequency.

The JSON answer gives `degree` ($k$), `error_factor_power` ($P$), and `frequency_powers`
($f_v^k$). The `cycle` field lists one-based input row numbers, positive for a forward traversal
and negative for a reverse traversal. The checker tests the connected closed walk and its
product to establish the lower bound, and tests every interval against the proposed frequencies
to establish the upper bound. An empty witness denotes zero error, certified by the frequencies.

## Formalization

For positive real frequencies and positive target ratios, `MusicalTuning.exists_frequency_iff`
proves that the heard interval errors meet a tolerance precisely when additive pitch errors in
cents do, with the specified octave displacements. For finitely many requests,
`MusicalTuning.mem_feasibleLevels_iff_simpleCycle` characterizes every feasible nonnegative
tolerance by signed simple-cycle inequalities. The note set may be infinite.

`MusicalTuning.isLeast_of_tight_cycle` proves optimality from a tuning meeting its tolerance and
a nonempty signed closed walk attaining it. This certificate implication holds for any number
of requests. `MusicalTuning.isLeast_zero_of_exact` covers the zero-error certificate. The search
for the rational frequency powers and the JSON checker are Python implementations with the
derivation and independent tests above. Run `lake build` from the dossier directory to check the
[Lean statements and proofs](../MusicalTuning.lean).
