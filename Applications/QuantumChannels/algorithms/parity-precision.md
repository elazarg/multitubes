# How accurate must a threshold be?

Two hidden graphs can agree on every proper subset of their terminals.
Even on the whole boundary, the coherence capacities can be much closer
than the accuracy suggested by any single profile entry. The loss in
precision grows linearly with the number of active terminals, up to a
logarithmic factor in that number.

Use the [terminal profile](ppt-boundary.md) of an origin-feasible
bipartite graph, with known terminal edges. Assume the reduced numerator
and denominator of each unforced ratio are at most a known integer $H$.
They need no common denominator. Given fixed rational settings for all
terminals except $i$, an oracle returns a rational answer within $2^{-p}$
of the true capacity at $i$. Errors may be adversarial and correlated.
Only the answer is uncertain. The terminal settings are exact.

**Theorem.** For $k$ terminals and $s$ positive parity factors,
[the recovery algorithm](parity_recovery.py) still learns the exact
profile in at most $\min(2^k-1,k(s+1))$ experiments, including forced
zeros. On a query with $d$ other active terminals, it suffices to request
$$
 p=\left\lceil\log_2(256 H^4 B^d)\right\rceil,\qquad
 B=4\max(1,d)H,\qquad d\le\lfloor\log_2(s+1)\rfloor.            \tag{1}
$$
Conversely, for even $k\ge2$ and even $H\ge6$ there are profiles with
at most $2^{k-1}+1$ factors and integer ratios at most $H$ for which
$\Omega(k\log(kH))$ bits of absolute accuracy are necessary, even
with arbitrarily many adaptive queries. This matches (1) in order
on this family. The lower bound concerns the worst precision of one
answer, irrespective of the number of answers.

## Restore each ratio before moving on

Use the [same downward closed rows](parity-recovery.md#choosing-the-rows)
as in exact recovery. For a row $D$ of size $d$, set its sites to
$\epsilon=1/B$ and all remaining fixed sites to zero. For any subset
of $D$ the sum of absolute nonconstant terms in the normalized
boundary polynomial is at most
$$
 H((1+\epsilon)^d-1)\le H\sum_{j\ge1}(d\epsilon)^j\le1/3 .
$$
Thus the fixed setting is strictly feasible on the unforced remainder.
The first row is empty. The singleton capacity is either zero or
$1/R(\{i\})\ge1/H$, so a threshold of $1/(2H)$ distinguishes the
forced case even after error.

For an unforced terminal the full row polynomial has the form
$A+z(C+\sigma\epsilon^d R(D\cup\{i\}))$, where the sign $\sigma$
is known, $1/2\le A\le2$, and the absolute slope is at most $2H$.
At the true capacity $z$ it vanishes by the
[threshold identity](parity-recovery.md#obtaining-a-row-from-a-single-threshold).
Hence $z\ge1/(4H)$. Clip the answer $y$ to $[0,1]$, which keeps it
within the promised error and gives $y\ge1/(8H)$. Since all previous
rows have been reconstructed exactly, $A$ and $C$ are exact. Substituting
$y$ for $z$ in the solution for the missing ratio incurs error at most
$$
 \frac{A|z-y|}{\epsilon^d zy}\le64H^2 B^d 2^{-p}\le\frac{1}{4H^2}.
$$
Two distinct reduced fractions with denominators at most $H$ differ
by at least $1/H^2$. Taking the closest fraction of denominator at most
$H$ therefore recovers the true entry. This proves the induction and
prevents error from accumulating through the subsequent character
inversions. The count and width follow from exact recovery.

Alternatively an exact yes/no PPT oracle supplies each approximate
capacity by at most $p$ bisections on $[0,1]$, since all fixed settings
pass and acceptance is downward closed. This entails higher precision
in the settings. No bound on physical measurement repetitions follows
without a measurement model.

## A pair that hides the last ratio

Take $k$ even, $M=H/2\ge3$, with all terminals of one color and no
terminal edges. In one graph take an independent hidden star center
for every nonempty **even** terminal mask and in the other for every
**odd** mask. Use the same flip ratio $q=2^{1/2^{k-2}}$ at each
center, implemented by coherence $(q-1)/(q+1)$. In both graphs add
one more center attached to all terminals with flip ratio $M$.
These are strictly passing interiors. Their individual coherences may
be irrational. The height bound is on the observable ratios.

For every nonempty proper set $A$, exactly $2^{k-2}$ masks of each
parity meet $A$ oddly. The two parity equations are independent.
For the whole set $V$ the equations coincide. Consequently
$$
 R(A)=
 \begin{cases}
  1 & A=\varnothing,\\
  2M & |A|\text{ odd},\\
  2 & A\ne\varnothing,\ A\ne V,\ |A|\text{ even},\\
  1\text{ or }4 & A=V .
 \end{cases}
$$
Every ratio is at most $H$. The terminal profiles are distinct even
though the singleton capacities are identical.

Fix any queried site and let $x$ denote the other $k-1$ coherences.
Their feasibility agrees in both graphs, so a common infeasibility
flag gives no information. For feasible $x$ let $E,O$ be the even
and odd subset sums of products on those sites. The constant term
of the full inequality is
$$
              A=2E-1-2MO\ge0.
$$
Since $E-O=\prod_j(1-x_j)\le1$, we have
$\sum_j x_j\le O\le 1/(2(M-1))$. The negative of the slope is
$$
          L=2ME-2O-(R(V)-2)\prod_j x_j \ \ge M .
$$
Indeed $E\ge1$, $O\le1/4$ and $\prod_j x_j\le1$.
Every other inequality is shared. The capacity is the minimum of
the common bounds and $A/L$, so for the two answers
$$
 |z_1-z_2|\le\frac{3}{M}\prod_j x_j
 \le\frac{3}{M[2(M-1)(k-1)]^{k-1}} .                         \tag{2}
$$
Here we used $A\le1$ and the arithmetic–geometric mean inequality.
If the allowed error exceeds half the right side, the two answer
intervals overlap at every query and a common rational response is
possible at every step. Adaptivity and repetition cannot distinguish
the profiles. Taking logarithms proves the lower bound. In particular
no fixed absolute precision can replace a height or separation promise
even for two terminals.

## Formalization

These are written proofs by Codex, without Lean verification.
The algorithm charges bits of absolute oracle accuracy separately
from the cost of exact rational arithmetic.

## Checks

```sh
python3 -B Applications/QuantumChannels/algorithms/parity_precision_check.py
python3 -B Applications/QuantumChannels/algorithms/parity_recovery_check.py
```

The first check uses the two extreme error signs, forced sites,
large heights and dense supports. It also constructs the hard pair
directly in parity coordinates and compares exact thresholds.
The second checks the underlying exact interpolation algorithm.
