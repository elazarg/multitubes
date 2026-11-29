# Window peaks for stocked populations and spill-only storage

A fishery manager keeps a season log of a stocked population. Each season has its own growth rate, carrying capacity and stocking amount, together with a cap profile that is tighter during spawning. A reservoir operator keeps a similar log of retention, inflow and capacity, with a lower warning level during flood-control drawdown. Across many windows and proposed starting values, both ask the questions of the [scalar filter index](README.md). What is the terminal value? What is the peak relative to the cap profile, and when does it first occur? When is the first breach? Which starting values meet every cap on the window?

The filter index answers these questions with one property of its maps. Along a log, the running composites cross at most once, and always in the same direction. Here that property is proved for every log of concave nondecreasing self-maps of $[0,\infty)$. The same index then runs on any such family that has a finite-parameter representation closed under composition. Two families are implemented. **Nonnegative Möbius maps** include the stocked Beverton–Holt map $x\mapsto Rx/(1+x/M)+q$ and the Riccati steps. **Upper-clamped affine maps** $x\mapsto\min(c,ax+b)$ describe storage that can spill but has no withdrawal clamp. The costs are those of the filter index. A build takes $O(n\log n)$ arithmetic operations, and each query takes $O(\log^2 n)$, together with the bit-length caveat stated below.

## Logs and queries

A log has steps $f_1,\ldots,f_n$ from one family and a positive profile $w_0,\ldots,w_n$. A query fixes a window $(l,r]$, an initial value $p_l\ge0$ and a cap multiplier $h\ge0$. It replays $p_t=f_t(p_{t-1})$ for $t=l+1,\ldots,r$ and checks $p_t\le h w_t$. The report gives the terminal value $p_r$, the peak of $p_t/w_t$ with its earliest time, and the first time with $p_t>hw_t$. The inverse query returns the set of initial values meeting every cap. That set is empty, all of $[0,\infty)$, or $[0,x^*]$ for an exact rational $x^*$. An empty window has no peak or breach and accepts every initial value.

**Stocked populations.** Growth $R_t\ge0$, carrying capacity $M_t>0$ and stocking $q_t\ge0$ give

$$
x\mapsto \frac{R_t x}{1+x/M_t}+q_t=\frac{(R_t+q_t/M_t)\,x+q_t}{x/M_t+1},
\qquad
\begin{pmatrix}R_t+q_t/M_t & q_t\\ 1/M_t & 1\end{pmatrix}.
$$

The coefficients are nonnegative, the lower right entry is positive and the determinant is $R_t+q_t/M_t-q_t/M_t=R_t\ge0$. A missing capacity ($M_t=\infty$) gives the affine map $R_tx+q_t$. General steps $(ax+b)/(cx+d)$ with $a,b,c\ge0$, $d>0$ and $ad-bc\ge0$ are also accepted. This class includes Michaelis–Menten uptake and the scalar Riccati updates. Composition is matrix multiplication with the later step on the left, and the coefficient conditions are preserved.

**Spill-only storage.** Retention $a_t\ge0$, inflow $b_t\ge0$ and capacity $c_t\in[0,\infty]$ give $x\mapsto\min(c_t,a_tx+b_t)$. Water above capacity spills, and outflow never empties the store within the window. Composition stays in the family:

$$
(c_2,a_2,b_2)\circ(c_1,a_1,b_1)=\bigl(\min(c_2,\;a_2c_1+b_2),\;a_2a_1,\;a_2b_1+b_2\bigr),
$$

because $a_2\ge0$ lets the outer minimum pass through the inner one. The code stores a constant map with no cap, and otherwise keeps $b<c$.

**Profile normalization.** As in the filter index, the index works with $x_t=p_t/w_t$. The normalized step is $x\mapsto f_t(w_{t-1}x)/w_t$, and it remains in the same family. A Möbius matrix becomes $\begin{pmatrix}a w_{t-1}&b\\ c w_{t-1}w_t& d w_t\end{pmatrix}$, which keeps nonnegative coefficients, a positive lower right entry and a determinant $w_{t-1}w_t(ad-bc)\ge0$. A clamped map becomes $(c/w_t,\;a w_{t-1}/w_t,\;b/w_t)$. Caps then become the constant $h$, and returned bounds are multiplied by $w_l$.

## Running composites cross once

**Theorem.** Let $P_i$ and $P_j=G\circ P_i$ be composites of concave nondecreasing self-maps of $[0,\infty)$, with $i<j$. Then $\{x>0: P_j(x)>P_i(x)\}$ is an initial segment of $(0,\infty)$.

*Proof.* Composites of concave nondecreasing maps are again concave and nondecreasing, so $G$ is concave with $G(0)\ge0$. Put $\varphi(y)=G(y)-y$. It is concave with $\varphi(0)\ge0$. If $\varphi(y')>0$ and $0<y\le y'$, write $y=ty'+(1-t)\cdot0$ with $t=y/y'\in(0,1]$. Then $\varphi(y)\ge t\varphi(y')+(1-t)\varphi(0)>0$, so the positive inputs at which $\varphi>0$ form an initial segment. A concave nondecreasing $P_i$ that vanishes at some $x>0$ vanishes identically, because concavity gives $0=P_i(x)\ge(1-x/z)P_i(0)+(x/z)P_i(z)$ for every $z>x$. In that case the comparison is the constant $G(0)>0$ or its failure. Otherwise $P_i(x)>0$ for all $x>0$, and $P_j(x)>P_i(x)$ holds exactly when $\varphi(P_i(x))>0$. Since $P_i$ is nondecreasing, the preimage of an initial segment is an initial segment. $\square$

The scalar statements are in [`ConcaveCrossing`](../../../Maths/Recursion/ConcaveCrossing.lean). They are `lt_apply_of_le_of_lt_apply` and `lt_of_le_of_lt_of_eq_comp` for the crossing, `IsConcaveMonotoneSelfMap.comp` for closure, `UpperClampedAffine.apply_comp` for the clamped law, and `mobius_mul` with `mobius_bevertonHoltMatrix` for the Möbius family. Both families are continuous on $[0,\infty)$, so each strict dominance set is open and has the form $\emptyset$, $(0,\infty)$ or $(0,\tau)$. The earlier time wins at $\tau$. This is exactly the property used by the stack build, the envelope lookup and the inverse search of the filter index. Their correctness proofs in [the filter note](README.md#ordered-crossings-of-prefix-maps) use only this property, together with continuity and monotonicity of each composite. They therefore carry over unchanged.

**Sharpness.** Lower-clamped maps $x\mapsto\max(l,ax+b)$, which model withdrawals with a minimum level, are convex, and the property fails for them. Take $P_1(x)=x$ and a second step $G(y)=\max(1,2y-2)$. Then $P_2(x)>P_1(x)$ holds at $x=1/2$, fails at $1$, $3/2$ and $2$, and holds again at $5/2$ and $3$. The set is $(0,1)\cup(2,\infty)$, and time 1 is the unique peak only on $(1,2)$. A stack of decreasing cutoffs cannot represent that pattern. The failure needs amplification. When every slope is at most one, a lower-clamped composite $\max(L,Ay+B)$ has $A\le1$, so $G(y)-y=\max(L-y,(A-1)y+B)$ is nonincreasing and single crossing returns. The checker confirms both statements.

## Crossing points in each family

The index needs one family-specific primitive: for prefix composites $P_i,P_j$, return the cutoff $\tau$, or report that the dominance set is empty or everything. All other operations are evaluation, composition and the one-map inverse $\{x:P(x)\le h\}$.

**Möbius.** Cross multiplying the positive denominators gives the sign of $P_j-P_i$ as the sign of a polynomial of degree at most two, $Ax^2+B'x+C$. The first and last nonzero coefficients give the signs near zero and near infinity. By the theorem, a finite cutoff occurs only for a linear polynomial or for $A<0$, and it is the unique positive root. This primitive and the exact comparison of cutoffs of the form $u+\sqrt v$ are taken from the filter index. Cutoffs can be irrational. For example, $P_1(x)=2x$ and $P_2(x)=2x/(1+2x)+1$ cross at $(1+\sqrt5)/4$. Peak values, terminal values and inverse endpoints are always rational. An inverse endpoint solves $P(x)=h$ for a single Möbius map, so $x^*=(hd-b)/(a-hc)$. At an irrational cutoff, the inverse search only asks whether $P(\tau)>h$. This is the comparison of $\tau$ with that rational.

**Clamped affine.** Each composite has at most one knee, at $(c-b)/a$, where the clamp starts to bind. On the at most three intervals cut out by the two knees, $P_j-P_i$ is affine. Scanning the intervals from zero finds the first one whose right endpoint is not strictly dominated, and solving its affine piece gives $\tau$. Cutoffs, peaks and inverse endpoints are rational. Each primitive call costs $O(1)$.

## Complexity

The segment tree, stack build, range lookup and inverse pass are those of the filter index. A build therefore takes $O(n\log n)$ arithmetic operations and stores $O(n\log n)$ records. A forward query or an inverse query takes $O(\log^2 n)$ operations. This counts rational operations and constant-degree comparisons with quadratic surds at unit cost. Exact numbers grow. A product of $k$ Möbius matrices with $B$-bit entries has $O(k(B+1))$-bit entries. A clamped composite over $k$ steps has a slope that is a product of $k$ retentions and a shift and cap with the same order of bit length. Constant maps are stored in reduced form, so a reset discards earlier dependence. As in the filter index, the stored bit total is $O(n^2(B+1))$ in the worst case. Python's integer arithmetic costs scale with these lengths. A Beverton–Holt log never resets unless a step has $R_t=0$, which is why exact direct replay slows down sharply on long windows in the measurement below.

## Population-monitoring example

The log covers twelve seasons in thousands of fish. Seasons 4 to 7 are a spawning period with lower growth and capacity. Stocking takes place in seasons 1, 5 and 10. The cap profile is $30$, except $22$ at times 4 to 7.

| Season | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $R_t$ | 3/2 | 2 | 2 | 5/4 | 6/5 | 6/5 | 3/2 | 2 | 9/4 | 2 | 2 | 3/2 |
| $M_t$ | 30 | 30 | 30 | 24 | 24 | 24 | 24 | 30 | 32 | 28 | 30 | 30 |
| $q_t$ | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |

| Window | Initial | Cap | Terminal (≈) | Peak ratio at time | First breach | Initial values meeting every cap |
| --- | ---: | ---: | ---: | --- | ---: | --- |
| $(0,12]$ | 40 | 1 | 22.12 | $416/417$ at 3 | None | $[0,780/19]$ |
| $(0,12]$ | 50 | 1 | 22.13 | $257/240$ at 1 | 1 | $[0,780/19]$ |
| $(8,12]$ | 40 | 1 | 23.32 | $4/3$ at 9 | 9 | $[0,224/11]$ |
| $(0,12]$ | 8 | $3/4$ | 22.09 | $\approx0.9639$ at 11 | 3 | Empty |

Starting a season with $40$ thousand fish stays within the profile, peaking just below the cap in season 3. The largest admissible start is $780/19\approx41.05$ thousand, and the binding constraint is season 1. A restart after the survey at time 8 is held back by the strong season-9 growth to at most $224/11\approx20.36$ thousand. A cap at three quarters of the profile cannot be met from any start. Even from zero, stocking and regrowth exceed it.

## Reservoir example

The log has eight steps in hm³. The capacity is $20$, except $12$ during the flood-control drawdown at steps 5 to 7. The warning profile is $16$, except $11$ at times 5 to 7.

| Step | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| retention $a_t$ | 9/10 | 9/10 | 9/10 | 19/20 | 4/5 | 9/10 | 9/10 | 19/20 |
| inflow $b_t$ | 2 | 4 | 5 | 0 | 0 | 1 | 2 | 3 |
| capacity $c_t$ | 20 | 20 | 20 | 20 | 12 | 12 | 12 | 20 |

| Window | Initial | Cap | Terminal | Peak ratio at time | First breach | Initial values meeting every cap |
| --- | ---: | ---: | ---: | --- | ---: | --- |
| $(0,8]$ | 4 | 1 | $10497809/781250$ | $858322/859375$ at 7 | None | $[0,55820/13851]$ |
| $(0,8]$ | 10 | 1 | $72/5$ | $1751/1600$ at 3 | 3 | $[0,55820/13851]$ |
| $(4,8]$ | 15 | 1 | $72/5$ | $12/11$ at 5 | 5 | $[0,25/2]$ |
| $(4,8]$ | 15 | $12/11$ | $72/5$ | $12/11$ at 5 | None | $[0,\infty)$ |

A start of $10$ hm³ fills the store above the warning level at step 3. In the last row, the drawdown capacity $12$ is the cap itself, so the clamp keeps every start admissible.

## Run the examples and checks

```sh
python3 concave_windows.py
python3 concave_windows_check.py
python3 concave_windows_check.py --benchmark
```

The first command prints both examples:

```text
# beverton-holt
{"final_value": "955634005/43196501", "peak_ratio": "416/417", "peak_time": 3, "first_excess": null, "safe_initial": "780/19"}
{"final_value": "9436275535/426493007", "peak_ratio": "257/240", "peak_time": 1, "first_excess": 1, "safe_initial": "780/19"}
{"final_value": "4455/191", "peak_ratio": "4/3", "peak_time": 9, "first_excess": 9, "safe_initial": "224/11"}
{"final_value": "1195763035/54140507", "peak_ratio": "239152607/248111956", "peak_time": 11, "first_excess": 3, "safe_initial": "impossible"}
# storage
{"final_value": "10497809/781250", "peak_ratio": "858322/859375", "peak_time": 7, "first_excess": null, "safe_initial": "55820/13851"}
{"final_value": "72/5", "peak_ratio": "1751/1600", "peak_time": 3, "first_excess": 3, "safe_initial": "55820/13851"}
{"final_value": "72/5", "peak_ratio": "12/11", "peak_time": 5, "first_excess": 5, "safe_initial": "25/2"}
{"final_value": "72/5", "peak_ratio": "12/11", "peak_time": 5, "first_excess": null, "safe_initial": "unbounded"}
```

Use `python3 concave_windows.py request.json`, or `-` for standard input. The request has a `family` of `"beverton-holt"`, `"mobius"` or `"storage"`. Its `steps` are respectively `[R, M, q]` with `M` possibly `null`, `[a, b, c, d]`, or `[retention, inflow, capacity]` with `capacity` possibly `null`. It may give a `profile` of $n+1$ positive values and must give `queries` with `left`, `right`, `initial` and an optional `cap`. Numbers are integers or rational strings. [Implementation](concave_windows.py), [exact checker](concave_windows_check.py).

The checker writes each step directly from its model, such as $Rx/(1+x/M)+q$ and $\min(c,ax+b)$. It compares the index against forward replay and against a backward pass that inverts one step at a time. It covers every log of length up to four from a six-step palette for each family, and random logs of up to 127 steps. It also tests every running-composite pair of 900 random chains, comparing the reported cutoff with the sign of $P_j-P_i$ at sampled rational points, including points within $10^{-4}$ of irrational cutoffs. Targeted cases cover an irrational Beverton–Holt cutoff, crossings at and beyond a knee, unattained and empty inverse sets, a full-size envelope in which every prefix is the unique peak somewhere, and the lower-clamp counterexample. One run printed:

```text
Verified 794,700 exact report/bound pairs, 900 crossing chains, and targeted boundary cases.
```

The benchmark uses 2,048 steps and 400 windows of each length class. Short windows have 1–4 steps and long windows 512–1,536. One run printed:

```text
beverton-holt: build (2048 steps) 3.457 s
beverton-holt: 400 short windows: direct 0.025 s, index 0.044 s
beverton-holt: 400 long windows: direct 41.406 s, index 1.858 s
storage: build (2048 steps) 0.834 s
storage: 400 short windows: direct 0.013 s, index 0.018 s
storage: 400 long windows: direct 3.674 s, index 0.065 s
```

For short windows direct replay is faster. For long windows the index wins by more than an order of magnitude, after paying for the build. The direct Beverton–Holt replay is dominated by the growth of exact rationals on a log with no resets.

## Related work

- The index, its stack build and its inverse pass come from the [scalar filter deadline note](README.md). There the crossing order was derived from the special form of the Riccati steps. The theorem above derives it from concavity alone, which admits the stocked population and storage families. Uniqueness of fixed points of concave maps with $f(0)>0$ goes back to Krause, and the same inequality underlies the network fixed points in [the companion note](../../Networks/algorithms/max-coupled-networks.md). [Krause, *Concave Perron–Frobenius theory*](https://doi.org/10.1016/S0362-546X(01)00281-4).
- The time-varying Beverton–Holt map is classical in population dynamics, and nonautonomous and periodic versions are studied through their long-run attractors. Elaydi and Sacker resolve the Cushing–Henson conjectures on the periodic case. This note fixes a finite realized log and asks exact window questions in the initial population. [Beverton and Holt](https://doi.org/10.1007/978-94-011-2106-4), [Elaydi and Sacker](https://doi.org/10.1080/10236190412331335418).
- A store with both a withdrawal clamp and a spill clamp is the two-sided reflection of the [battery storage dossier](../../ObstacleProblems/algorithms/pulse-response.md). Its single-burst sensitivity index uses threshold sequences instead of crossings. The sharpness example shows why the window index needs the spill-only half, or retention at most one: two-sided clamps with every slope at most one also cross at most once, and the [storage windows](../../ObstacleProblems/algorithms/storage-windows.md) apply the index to them. Literature priority for window peak and inverse queries over these logs is open.

## Formalization

Single crossing at every positive input, running composites, antitonicity of the window peak time in the initial value (the monotone predicate behind the binary search over cutoffs), the first breach as the first index of a monotone predicate, and the shape of the restart set (empty, all of `[0, ∞)`, or an interval `[0, x]`) are formalized ([`ConcaveWindow`](../../../Maths/Recursion/ConcaveWindow.lean), [`lt_of_lt_of_eq_comp`](../../../Maths/Recursion/ConcaveCrossing.lean)): the antitone peak time is `Maths.ConcaveWindow.IsConcaveRun.antitoneOn_peakTime`, the first breach `Maths.ConcaveWindow.firstBreach_eq_find_breachBy`, and the restart set `Maths.ConcaveWindow.restartSet_trichotomy`. The stack build, the segment-tree descent and the family-specific cutoff primitives are not.

**Status.** Single crossing is one of the smaller applied results of [result 15](../../../RESULTS.md#result-15) of the results list; its 1-Lipschitz half is in the [storage windows note](../../ObstacleProblems/algorithms/storage-windows.md#formalization). **[Lean](../../../RESULTS.md#status-tags)** for concave maps: single crossing, the antitone peak time, and the first breach and the shape of the restart set, the declarations above. **proof + check** for the window algorithms: the checker above compares every query with exact forward replay and with a backward pass.
