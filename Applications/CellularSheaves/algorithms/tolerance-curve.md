# Least tolerance under simultaneous affine changes

Let row $i$ have a fixed rational normal $n_i$, offset $a_i$, and rate $s_i$. At parameter
$t$, a tolerance $L$ is feasible when some real vector $x$ satisfies every inequality
$$
a_i+t s_i-n_i\cdot x\le L.
$$
The solver returns the whole curve of least feasible tolerances for real $t$. Its breakpoints,
affine formulas and certificate weights are rational. The tolerance itself can be negative.
For calibration problems with absolute errors, include both signed rows for each comparison.

## Example

Save this input as `rows.json` and run `python3 tolerance_curve.py rows.json` in this directory.
The command also reads JSON on standard input. Coefficients may be integers or rational strings.

```json
{"normals":[[-1],[1],[0],[1]], "offsets":[0,0,1,0], "rates":[-2,0,0,6]}
```

| Parameter | Least tolerance | Positive row weights (zero-based) |
| --- | --- | --- |
| $t\le -1$ | $-t$ | $1/2$ on each of rows 0 and 1 |
| $-1\le t\le 1/2$ | $1$ | $1$ on row 2 |
| $1/2\le t$ | $2t$ | $1/2$ on each of rows 0 and 3 |

Each pair of adjacent certificates applies at their shared breakpoint. The JSON lists the
pieces in this order, using `null` for an unbounded endpoint. In Python,
`tolerance_curve(normals, offsets, rates).minimum(t)` evaluates the curve by binary search.
If every real tolerance is feasible, the JSON returns `all_levels_feasible: true` and an empty
piece list. In that case `minimum(t)` returns `None`.

## Algorithm and proof

A normalized certificate consists of weights $c_i\ge0$ with $\sum_i c_i=1$ and
$\sum_i c_i n_i=0$. It gives the lower bound $b+mt$, where $b=\sum_i c_i a_i$ and
$m=\sum_i c_i s_i$. The finite-inequality theorem identifies the least tolerance with the
largest such bound. If the certificate polytope is empty, every level is feasible. Otherwise
a basic feasible certificate attains the maximum. Its augmented support columns $(n_i,1)$
are independent, so at most $\operatorname{rank}(n)+1$ rows have positive weights.
On an interval where the certificate attains the maximum, those rows alone give the same
feasible tolerances as the full system. [Envelope and support theorems](../../../Maths/LinearProgramming/FiniteInequality/CertificateEnvelope.lean)

The solver runs rational phase-I simplex once to find a feasible basis. It removes zero
artificial variables and redundant equality rows, then reuses the current feasible basis for
each new objective. Bland's rule selects entering and leaving variables. Objective pairs are
ordered lexicographically with exact comparisons. Every returned line carries the positive
weights from its basis.

1. Minimize slope, breaking ties by highest intercept, to get the leftmost line. Maximize
   slope with the same tie rule to get the rightmost line. Equal slopes give one piece.
2. For two known active lines in slope order, query the optimizer at their intersection.
   If the optimal value equals their common value, both lines reach the envelope there.
   Each also attains it on the segment from its previous point of optimality to the intersection:
   every competing line lies below it at both ends. For the initial unbounded intervals the
   extreme slopes give the same conclusion on the tails.
3. A strictly larger value reveals an intervening piece. Among maximizers, choose the one
   with greatest slope, which stays active immediately to the right. Its slope lies strictly
   between the two known slopes. Split the interval at this new line and repeat on both sides.

The point at which several lines meet produces a single breakpoint. A line active only at
that point contributes no open piece. The solver supplies one support per piece, including
when different certificates give the same affine function.

With $k\ge2$ pieces, there are two extreme-slope queries, $k-2$ queries discovering new
pieces, and $k-1$ queries confirming adjacent pairs. This gives $2k-1$ lexicographic LP
queries after feasibility, or two when $k=1$. This counts queries; the work of each query
depends on simplex pivots and rational operand sizes. The search is an application of
dichotomic search in biobjective optimization to the intercept and slope of a certificate.
[Dichotomic search](https://www.sciencedirect.com/science/article/abs/pii/S0377221725004825)

## Verification

Run `python3 tolerance_curve_check.py`. The checker solves for all independent supports on
small systems and intersects the half-lines on which each resulting affine function dominates.
It checks every endpoint, coefficient and support, including the possibility of an empty
certificate polytope. It also compares the entire curve with the specialized single-comparison
calibration solver and exercises simultaneous ties and distinct breakpoints closer than
binary64 precision. [Checker](tolerance_curve_check.py) · [Single-comparison solver](calibration-replacement.md)

For a larger check, take two copies of each of 24 unit normals and one closing normal whose
coordinates are all $-1$. Every basic certificate selects one copy of each unit normal and the
closing row, each with weight $1/25$. Assigning one copy the offset $t-(i\bmod 4)$ and its
partner and the closing row offset zero gives $2^{24}$ basic certificates and five pieces.
The checker verifies all five supports and counts nine optimization queries after feasibility.

## Formalization

The finite envelope, existence of a sparse maximizing certificate, and preservation of level
feasibility on its support are proved in Lean. The rational simplex implementation and
breakpoint search have the proof and executable checks above.
[Result 15](../../../RESULTS.md#result-15) · [Solver](tolerance_curve.py)
