# Comparing two attachments in every exterior

A piece of a bipartite graph meets the rest at just two qubits.
Replace it by another piece, possibly changing the edge between
those qubits and rescaling their coherences. When does every
input passing the colour test still pass?

**It suffices to check the two pieces in isolation.** This gives
a sharp bound on the cost of the [parallel paths](physical-paths.md).
It also explains why reducing the core weights this way cannot
give a uniform improvement up to the original threshold.

## A comparison with three numbers per piece

Keep the colours of the two terminals $f,g$ fixed. Each piece
includes its choice of the direct edge $fg$. A common exterior
meets each piece only in the terminals, with no direct edge of
its own. All graphs respect the colours. Fix independent noise
rates on each interior, assuming a strict pass there.

Use the [boundary profile](ppt-boundary.md). For contacts $A,D$
of $f,g$ in the interior, put $R(W)=Z(-_W t)/Z(t)$ with $Z$
the interior signed sum. With direct-edge bit $e$ set
$$
 r=R(A),\qquad s=R(D),\qquad c=R(A\triangle D),\qquad
 k=(-1)^{1-e}c/(rs).
$$
Here $r,s\ge1$ and $|k|\le1$ by the [signed logarithm](signed-log.md).
Use $r',s',l$ for the new piece. For fixed nonnegative gains
$u,v$ send terminal coherences $(x,y)$ to $(ux,vy)$, counting
an output above one as failure. Write $a=ur'/r,\ b=vs'/s$.

**Theorem.** The following three conditions are equivalent.

1. Every passing input stays passing in every common exterior.
2. Every passing input stays passing with no exterior.
3. We have $a,b\le1$ and
$$
         \sqrt{(1+l)ab}
              \le\sqrt{1+k}+\sqrt{(1-a)(1-b)} .
$$

This is an order on PPT responses. It makes no assertion about
transforming one quantum state into the other by local operations.

**Proof.** The single-terminal tests with empty exterior force
$a,b\le1$. For an exterior strictly passing off the terminals let $p,q$
be its contact ratios and $\eta$ its joint ratio divided by $pq$.
Thus $0<\eta\le1$, with equality for the empty exterior.
Use $X=rpx,\ Y=sqy$. By multiplication of profiles, passing
before replacement means
$$
 0\le X,Y\le1,\qquad 1-X-Y-\eta kXY\ge0 .
$$
Indeed these three inequalities are the induced all-minus
tests retaining the entire interior and any subset of the
terminals. Increasing both terminal coherences from zero along
a ray, the first zero must occur at all minus by sign
monotonicity. The single-terminal bounds keep the two-variable
polynomial decreasing up to its first zero, with the case
$\eta k=-1$ given by $(1-X)(1-Y)$. This proves sufficiency.
Afterwards the same test uses $aX,bY,l$ in place of $X,Y,k$.
These tests also enforce the physical bounds on the coherences.

Both regions are downward closed. On the old upper boundary
with $0<X<1$ we have $Y=(1-X)/(1+\eta kX)$. Dividing the
new inequality by $XY$ gives
$$
 \eta(lab-k)\le (1-a)/Y+(1-b)/X .
$$
The infimum on the right is
$$
        2-a-b+2\sqrt{(1-a)(1-b)(1+\eta k)} .
$$
Indeed after subtracting $2-a-b$ the two terms are
$(1-a)(1+\eta k)X/(1-X)$ and $(1-b)(1-X)/X$.
Limits include zero coefficients and the case $\eta k=-1$,
when the upper boundary is horizontal. The axes are automatic.
At $\eta=1$ the inequality is precisely condition 3 after
squaring. The right side is concave in $\eta$ and the left
side linear. The inequality holds at zero, so checking one
suffices on the entire interval. A singular exterior at a
passing input follows by slightly dephasing its internal sites
and taking a limit. This proves all implications. $\square$

At rational rates there is a rational witness to every failure.
After checking the axes, minimize
$$
 (1-b)+(k-a+b-lab)X+(lab-ka)X^2
$$
on $[0,1]$. This is the new inequality on the old boundary
with its denominator cleared. Both endpoint values are
nonnegative, so a negative value is detected at the rational
vertex. Set $x=X/r$ and $y=(1-X)/(s(1+kX))$ there.

## What an extra path costs

Keep the direct edge and discard the entire attached interior.
Here $k=c/(rs)>0$, $r'=s'=l=1$. The largest common fraction
of the two separate gains $r,s$ that works in all exteriors is
$$
                \gamma(k)=\frac{1+\sqrt{1+k}}{1+\sqrt2}.
$$
Indeed put $a=b$ in the comparison. Equality occurs already
with empty exterior and $rx=sy=1/(1+\sqrt{1+k})$.
Since the two contact sets lie on opposite colours, they are
disjoint. Reversing additional signs can only increase the
signed sum, by deletion at the next site. Thus
$c\ge\max(r,s)$ and $\min(r,s)\ge1/k$.

Now suppose the attached piece can be removed in the
[five-table rule](physical-paths.md) at exterior edge weight
$0<D\le1$. Its interior may be arbitrary. The empty internal
coordinates of $M,C$ are $rs/Z(t),c/Z(t)$. Only local bit
zero can contribute positively to $C$, at most $D$ times its
contribution to $M$. Paired terms give zero there. Therefore
$k\le D$. Combining this with the sharp comparison gives a
guaranteed gain at **each** end simultaneously of at least
$$
 \frac{\gamma(k)}{k}\ge
 G(D):=\frac{\sqrt2-1}{\sqrt{1+D}-1} .
$$
With no direct edge on either side of the
comparison, the full separate gains $r,s$ work simultaneously
since $l=-1$.

For instance two parallel paths on an existing edge at
coherence $1/3$ have $r=s=25,\ k=49/625$. After removing the
paths the original graph passes even with both terminal
coherences multiplied by $25\gamma(49/625)>21$.
Thus a small effective weight comes with a substantial restriction
on the input to the original graph.

## A limit on proofs by adding auxiliary sites

Keep every edge of a core. Allow arbitrary separate interiors
attached along its edges, with no edges between interiors.
Several pieces on one edge count as one. Suppose the enlarged
state passes and each attachment admits the preceding five-table
reduction with weight $D_e$, taking $D_e=1$ elsewhere.

**Corollary.** The core passes at the simultaneous coherences
$$
                t_i\prod_{e\ni i}G(D_e).
$$
Moreover its original state belongs to the
[weighted simplex](weighted-simplex.md) with weights $D_e$.
For a fixed connected core on at least two sites, if the core
inputs tend to a positive singular threshold, every $D_e$
must tend to one, even for varying interiors of unbounded size.

**Proof.** Remove the interiors one edge at a time using the
comparison with all remaining pieces in the exterior. Smaller
gains follow by dephasing. For simplex membership take any
set of core sites to delete. Retain only the interiors on
edges crossing this deletion. Each now touches a single
surviving site and multiplies its coherence in the signed sum
by $r$ or $s$, at least $1/D_e$. This follows by conditioning
on whether the terminal was selected. Every induced restriction
of the surviving core obeys the same calculation, with the
unused interiors contributing positive constants. Hence the
boosted tests in the simplex criterion all pass.

Finally fix one endpoint $i$ of any edge and put $H$ equal to
the core without $i$. With $Z$ now the core signed sum,
dephasing all other boosts back gives
$$
    \prod_{e\ni i}G(D_e)
       \le 1+\frac{Z(t)}{t_i Z_H(-_{N(i)}t)} .
$$
At the limiting threshold the denominator is positive by strict
deletion. Every factor on the left is at least one and equality
holds only at $D_e=1$. This proves the claim. $\square$

The last bound holds without restrictions on the number of
auxiliary sites or their rates beyond strict interior passing.
It limits this particular use of auxiliary sites. It leaves open
preparations that operate directly on the original state.

## Formalization

Written proof without Lean verification. The rational
[comparison algorithm](terminal_comparison.py) returns a failing
input or certifies the implication. The [checker](terminal_comparison_check.py)
compares it with the radical inequality on 2,401 parameter tuples.
On pairs of actual pieces it verifies 5,342 boundary tests in
common exteriors and 1,570 failing inputs with empty exterior
using a separate exact PPT algorithm. Run

    python3 -B terminal_comparison_check.py
