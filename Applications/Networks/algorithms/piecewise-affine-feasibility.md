# Feasibility for monotone piecewise-affine maps on the real line

Given a finite graph and inequalities $f_e(x_u)\le x_v$ on its edges $e:u\to v$,
one can find a rational solution or decide that no real solution exists in strongly
polynomial time. Each $f_e$ is continuous and nondecreasing, and its affine pieces and
breakpoints are given explicitly as rationals. Slopes may rise and fall, intercepts may
have either sign, and both outer intervals extend to infinity. For example, a loop equal to
$x$ below 0, $2x$ on $[0,1]$, 2 on $[1,2]$ and $x$ above 2 allows exactly
$(-\infty,0]\cup[2,\infty)$. The algorithm handles such disconnected residues without
computing the residues, their components or the simple paths. A returned section $x$ also
specifies compatible residue components: at each $v$ take the component containing $x_v$.
For every path from $u$ to $v$, its endpoint witnesses are the same $x_u,x_v$, by
monotonicity and the edge inequalities. [Residues and paths](../../../Maths/Multitubes/LoopResidues.lean)

## A linear-size reduction

For a piece $a x+b$ on $[l,h]$, emit the disjunction

$$ x<l \quad\lor\quad ax+b\le y \quad\lor\quad ah+b\le y. $$

Omit the first disjunct on the left ray and the last on the right ray. Empty intervals
contribute no constraint. Suppose $f(x)\le y$. Within the interval the middle disjunct holds,
and to its right monotonicity gives $ah+b=f(h)\le f(x)\le y$. Conversely, take a piece
containing $x$. Its left disjunct fails, and either remaining disjunct implies $ax+b\le y$
since $a\ge0$ and $x\le h$ when $h$ exists. This works on closed overlapping intervals
and on singletons as well.

Each clause is a bend in the sense of Bodirsky and Mamino. For $a>0$ the coefficients of
$x,y$ in the middle inequality have signs $+,-$, respectively, as required by the directions
of the outer bounds. For $a=0$ the target bounds coincide whenever both occur. To use a
syntax requiring distinct variables in a bend, give each vertex a source copy and a target
copy and equate them by two weak inequalities. For $P$ pieces and $n$ vertices there are
at most $P$ bends and $2n$ copy inequalities. Forming an endpoint value takes one rational
multiplication and addition and increases the bit length by at most a constant factor.
A real solution selects a rational polyhedron containing it by taking a covering piece on
each edge. Every nonempty rational polyhedron has a rational point. This selection is only
needed in the proof of rationality. Applying Theorem 5.4 gives a strongly polynomial
decision procedure. [Bodirsky and Mamino](https://arxiv.org/pdf/1808.10068)

## Finding a witness with ordinary linear inequalities

At vertex $v$, sort the union of the knots of its outgoing maps. These knots cut the line
into closed intervals. Start each coordinate in its leftmost interval. In the current
product of intervals $D$, each edge has a single affine formula. Neighboring formulas agree at
the knots. First ask for a solution in $D$ using all edge inequalities. This is a linear
system with at most two variables per inequality (TVPI). Return any witness if it succeeds.

Write $U_v$ for the right endpoint when it is finite. Let $A_0$ contain all vertices with
no finite right endpoint. For $A\supseteq A_0$, call a point of $D$ admissible when it
satisfies the incoming inequalities at every target in $A$, and at every other target
unless its coordinate equals $U_v$. The following test decides admissibility with weak TVPI.

1. Form $P_A$ from the box and the incoming inequalities whose target belongs to $A$.
   If it is infeasible, there is no admissible point.
2. For each $v\notin A$, test $P_A$ with the extra bound $x_v\ge U_v$. If that test
   fails, every point of $P_A$ is strictly below $U_v$ at $v$. An admissible point must
   therefore obey the incoming inequalities there. Insert $v$ into $A$ and restart.
3. Otherwise every remaining endpoint is individually attainable. Take the coordinatewise
   maximum of one witness per endpoint. At the source of an edge this maximum equals one of
   the witnesses, whose target is at most the maximum target. Thus every required row holds.
   All the optional endpoints are attained together. With no optional target use the
   witness from step 1.

If the full box test failed, test admissibility with $A=A_0\cup\{v\}$ for each vertex $v$
with a finite right endpoint. A failed test forces a move to the next interval at $v$.
Indeed, let $y$ be any global solution above all current lower endpoints. If $y_v\le U_v$,
clip $y$ at each finite right endpoint. The clipped point is in the box. At each target
whose value stayed unchanged, all incoming inequalities survive by monotonicity at their
sources. Every changed target is at its endpoint. This would pass the test for $v$.
Hence **every** such global solution has $y_v>U_v$. Raising its lower endpoint to $U_v$
retains all possible solutions, including when another coordinate is unbounded.

If there is a finite endpoint, at least one test must fail. Otherwise take the coordinatewise
minimum of one admissible witness per tested vertex. At a target strictly below its
endpoint, take a witness attaining the minimum there. It obeys the incoming inequalities,
and monotonicity allows each source to be lowered to its minimum. If the minimum is at the
endpoint, every witness is at the endpoint there, including the one required to obey the
incoming rows at this vertex. All witnesses obey the rows at every uncapped target. This
constructs a solution to the full box, a contradiction. If no finite endpoint remains,
the box already contains every possible solution above the current lower endpoints, so
failure of its full test decides global infeasibility.

Let $K$ count distinct pairs $(v,t)$ of a source and an outgoing knot. Each move crosses a
different pair, giving at most $K+1$ boxes. Within one admissibility test each restart adds
a vertex, so it uses at most $(n+1)^2$ TVPI calls. The whole search uses at most
$(K+1)(1+n(n+1)^2)$ calls, each on at most $m+2n+1$ weak rows in $n$ variables for $m$
edges. The rows use only the original lines and knots, apart from collecting the two
coefficients of a self-loop. A strongly polynomial TVPI solver therefore gives a strongly
polynomial witness algorithm. The supplied Python oracle uses exact Fourier–Motzkin
elimination with back-substitution, which can take exponential time within a call.
[Hochbaum and Naor](https://doi.org/10.1137/S0097539793251876)

## Formalization

In `Maths.AffineBend`, `allows_iff` proves the single-edge equivalence, `length_ofPieces_le`
bounds the number of bends, and `exists_rat_iff_exists_isLaxSection` identifies simultaneous
rational bend solutions with real feasibility. The more general
`Maths.AffineEdgeBound.checkBranches_iff_rational` gives rational witnesses for finite
disjunctions of rational weak systems.
[Affine bends](../../../Maths/Multitubes/AffineBends.lean) ·
[Rational witnesses](../../../Maths/Multitubes/PiecewiseAffineFeasibility.lean)

In `Maths.Transport`, the four endpoint results are `isLaxExceptAtTop_of_clip`,
`exists_isLaxSection_iff_forall_isLaxExceptAtTop`, `isLaxExceptAtTop_insert_iff`, and
`exists_isLaxExceptAtTop_of_attainable`. The minimum and
maximum theorems allow arbitrary coordinate domains in chains. The maximum theorem also
allows arbitrary edge maps. The breakpoint loop, its oracle-call count, and the application
of the published complexity bounds have written proofs above.
[Endpoint lemmas](../../../Maths/Multitubes/FeasibilityCaps.lean)

## Running the solver

The vertices are numbered from zero. List each edge's knots in increasing order and its
lines as slope-intercept pairs from left to right. Integers, JSON decimals and quoted
fractions are exact. A feasible input returns a list of rational coordinates and an
infeasible one returns `null`. This example encodes $\min(x+1,2)\le x$ and returns `["2"]`.

```sh
python3 Applications/Networks/algorithms/piecewise_affine_feasibility.py <<'JSON'
{"vertices":1,"edges":[{"source":0,"target":0,"knots":[1],"lines":[[1,1],[0,2]]}]}
JSON
python3 Applications/Networks/algorithms/piecewise_affine_feasibility_check.py
```

The checker compares feasibility on 600 seeded graphs with exhaustive branch selection
using the same exact linear oracle. It evaluates every returned witness directly. Further
cases cover a rational singleton, unbounded solutions, incompatible disconnected residues,
and 64 distinct parallel loops with two pieces each.
