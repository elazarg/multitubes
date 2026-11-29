# Window peaks and reserves for storage with two clamps

A battery or reservoir log records, for each step, the fraction $a_t$ of the level that is retained, the net inflow $b_t$, which is negative when demand exceeds supply, and the band $[l_t,u_t]$ between the empty or minimum level and the full one. Across many windows and proposed starting levels an operator asks the following. What is the terminal level? What is the largest excess over a cap profile, and when does it first occur? When is the cap first breached? Which starting levels meet every cap? The same questions arise for a lower reserve profile. What is the largest shortfall below the reserve, when does the level first fall below it, and what is the least starting level that keeps it?

The [concave window index](../../RiccatiFiltering/algorithms/concave-windows.md) answers the first set of questions for spill-only storage, $x\mapsto\min(u,ax+b)$, whose steps are concave. A floor makes a step convex at its knee, and that index's proof does not apply. With retention at most one, single crossing holds by a different argument, so the same index runs unchanged on two-clamp steps. A build takes $O(n\log n)$ exact operations and each query $O(\log^2 n)$. The headroom $x\mapsto C-x$ turns reserve queries into cap queries in the same family.

## Logs and queries

Step $t$ is the clamped affine map

$$
f_t(x)=\min\bigl(u_t,\max(l_t,\,a_tx+b_t)\bigr),\qquad 0\le a_t\le1,\quad 0\le l_t\le u_t\le\infty,
$$

the stage of the [pulse-response index](pulse-response.md) and of the [PV sweep](README.md), at a fixed PV rating. The inflow $b_t$ has any sign. The floor $l_t\ge0$ makes $f_t$ a nondecreasing self-map of $[0,\infty)$. A step that is constant on $[0,\infty)$ counts as retention $0$. Composition stays in the family:

$$
f_2\circ f_1(x)=\min\bigl(f_2(u_1),\max(f_2(l_1),\,a_2a_1x+a_2b_1+b_2)\bigr),
$$

because $a_2\ge0$ pushes both inner clamps through the outer affine part. The composite band is the image of the inner band, and the composite retention is the product. This is `Maths.TransferSummary.ClampedAffineSummary.apply_comp`.

A level query fixes a window $(l,r]$, a starting level $p_l\ge0$, a cap profile $c_0,\ldots,c_n$ and a margin $m$. It replays $p_t=f_t(p_{t-1})$ and reports the terminal level $p_r$, the largest excess $p_t-c_t$ with its earliest time, and the first time with $p_t>c_t+m$. The inverse query returns the restart set, the starting levels with $p_t\le c_t+m$ throughout. That set is empty, all of $[0,\infty)$, or $[0,x^*]$ with $x^*$ rational, and an empty window accepts every level. Any rational profile is allowed. The implementation works with $x_t=p_t-c_t+M$ for $M=\max_t c_t$. Each shifted step is again a two-clamp step with the same retention and a floor $l_t+M-c_t\ge0$, and caps become the constant $m+M$.

A reserve query fixes a reserve profile $r_t$ and a capacity $C$ with every $u_t\le C$ finite. The headroom $z=C-p$ evolves by

$$
C-f_t(C-z)=\min\bigl(C-l_t,\max(C-u_t,\,a_tz+C(1-a_t)-b_t)\bigr),
$$

again a two-clamp step with retention $a_t$, floor $C-u_t\ge0$ and cap $C-l_t$. The reserve $p_t\ge r_t-m$ becomes the cap $z_t\le C-r_t+m$. The largest excess of headroom is the largest shortfall $r_t-p_t$, the first breach is the first time with $p_t<r_t-m$, and a headroom bound $z^*$ gives the least starting level that keeps the reserve, $\max(0,C-z^*)$.

## Single crossing without concavity

**Lemma.** Let $G(y)=\min(U,\max(L,Ay+B))$ with $A\le1$ and $L\le U$ in $[-\infty,\infty]$. Then $y\mapsto G(y)-y$ is nonincreasing on $\mathbb R$.

*Proof.* Subtracting $y$ commutes with minima and maxima, so
$G(y)-y=\min\bigl(U-y,\max(L-y,(A-1)y+B)\bigr)$. Each of the three terms is nonincreasing because $A-1\le0$, and minima and maxima of nonincreasing functions are nonincreasing. $\square$

**Theorem.** Let $P_i$ be a running composite of two-clamp steps and $P_j=G\circ P_i$, where $G=f_j\circ\cdots\circ f_{i+1}$ and every $a_t\le1$. Then $\{x\ge0:P_j(x)>P_i(x)\}$ is an initial segment of $[0,\infty)$. More generally, for any constants $c_i,c_j$, the set $\{x\ge0:P_j(x)-c_j>P_i(x)-c_i\}$ is an initial segment.

*Proof.* $G$ is a two-clamp map with retention $\prod a_t\le1$ by the composition law, and $P_i$ is nondecreasing. If $0\le x\le x'$ and $P_j(x')-c_j>P_i(x')-c_i$, put $y=P_i(x)\le y'=P_i(x')$. By the lemma, $G(y)-y\ge G(y')-y'>c_j-c_i$. $\square$

Each composite is continuous, so the strict dominance set is $\emptyset$, $[0,\tau)$ or $[0,\infty)$, and the earlier time wins at $\tau$. The stack build, the envelope lookup and the inverse search of the [filter index](../../RiccatiFiltering/algorithms/README.md#ordered-crossings-of-prefix-maps) use only this property, continuity and monotonicity. They therefore apply unchanged, with the additive profile, to the headroom log, and to a ratio profile when its normalized retentions are at most one.

The hypothesis is exactly that every step has retention $a_t\le1$ in the normalized coordinates of the query. No condition is placed on the bands, on the sign of $b_t$, or on positivity. Three remarks make it precise.

- **Retention one is included.** A lossless store has $A=1$, and $G(y)-y=\min(U-y,\max(L-y,B))$ can be constant on an interval. When the net inflow between times $i$ and $j$ is zero and no clamp binds, $P_j=P_i$ on a whole interval of starting levels. The strict dominance set is still an initial segment, and the earlier time keeps every tie. Retention one is the boundary only for crossing. The unique periodic orbit of the [steady-state replay](README.md#periodic-replay) needs a product below one, and crossing does not.
- **Zero is not special.** Unlike the concave case, the initial segment contains $0$ whenever it is nonempty. The concave index records the peak at a starting value of zero separately because a concave composite can tie at zero and dominate just after. Here that cannot happen, and the separate record is harmless.
- **Ratio profiles need more.** Against a positive profile $w_t$ with peaks of $p_t/w_t$, the normalized step $x\mapsto f_t(w_{t-1}x)/w_t$ has retention $a_tw_{t-1}/w_t$. Single crossing then needs $a_tw_{t-1}\le w_t$, whereas the concave family accepts every positive profile. The step $\max(1/2,y-1)$ against the profile $1,1,1/2$ normalizes to $\max(1,2y-2)$, which fails. The implementation refuses such logs, and additive profiles never need the condition.

## Sharpness

Every retention above one fails. After the identity, the step $G(y)=\max\bigl(1,A(y-2)+2\bigr)$ with $A>1$ gives $G(y)-y=\max\bigl(1-y,(A-1)(y-2)\bigr)$. This is positive on $[0,1)$, at most zero on $[1,2]$, and positive again beyond $2$, up to any cap above $2$. Time 1 is the unique peak only on $(1,2)$, and no stack of decreasing cutoffs represents that. For $A=2$ this is the example of the concave note.

Concavity and the lemma are different mechanisms, and neither family contains the other. The spill-only step $\min(c,3x)$ is concave with retention $3$. The step $\max(1,x/2)$ has retention $1/2$ and is convex at its knee. A log may not mix them: $\max(1/2,y-1)$, with retention one, followed by $z\mapsto2z$, which is spill-only, composes to $\max(1,2y-2)$. The implementation accepts two-clamp steps with retention at most one, and spill-only logs with larger retentions stay with the concave index.

On 1,500 random chains of two to six steps with retentions in $\{0,\tfrac14,\ldots,1\}$, every pair of running composites crossed once. With retentions in $\{0,\tfrac14,\ldots,3\}$, 152 of 1,500 chains had a pair whose dominance set is not an initial segment. The checker tests this exactly at the knees.

## Crossing primitive and inverse

A composite has at most two knees, $(l-b)/a$ and $(u-b)/a$. On the at most five intervals cut out by the knees of two composites, the difference $P_j-P_i$ is affine. If it is not positive at zero, the dominance set is empty by the theorem. Otherwise the scan finds the first interval whose right end is not dominated and solves its affine piece. A positive or zero slope with a positive value on the last interval means dominance everywhere. Cutoffs are rational. The one-map inverse $\{x\ge0:f(x)\le h\}$ is everything when $u\le h$, empty when $l>h$ or $b>h$, everything when $a=0$, and $[0,(h-b)/a]$ otherwise.

The costs are those of the filter index: an $O(n\log n)$ build, $O(n\log n)$ stored records and $O(\log^2 n)$ operations per query. The composite retention over $k$ steps is a product of $k$ retentions, so bit lengths grow as in the concave note. With retention one and decimal data they stay small.

## What this adds to the dossier

The [PV sweep](README.md) varies the PV rating and keeps the initial charge fixed, or solves the steady-state cycle. It returns import and spill as exact functions of the rating. The [import hinges](metered-pv-hinges.md) specialize it to an ideal battery. The [pulse-response index](pulse-response.md) perturbs one stage of a fixed baseline trajectory and returns the changes in import, spill and final charge by a deadline. Its single-amplitude sweep also needs retention at most one, for a different monotonicity. Here the starting level of any window is the query variable, and the questions concern levels against time-varying profiles rather than losses. The new queries are the earliest peak against a cap profile, the first breach, and the exact set of admissible starting levels, together with their reserve versions: the largest shortfall below a reserve, the first reserve breach, and the least starting charge that keeps the reserve. A restart from a forecast or measured state of charge is one query, not a replay.

## Metered example

Take the [96-hour household excerpt](opsd_residential3_may2017.csv) with measured PV and inferred load, as in the [import hinges](metered-pv-hinges.md#metered-household-example), and an ideal lossless 8 kWh store with floor $0$ and cap $8$. Time $t$ counts hours from May 1, 2017, 00:00 UTC. The overnight windows run from 18:00 to 06:00, start at 4 kWh, and keep a 1 kWh reserve.

| Window | Terminal | Largest shortfall at | First breach | Least start keeping the reserve |
| --- | ---: | --- | ---: | ---: |
| $(18,30]$ | $209/1000$ | $1$ at 23 | 21 | $1507/250$ |
| $(42,54]$ | $0$ | $1$ at 50 | 47 | $6931/1000$ |
| $(66,78]$ | $179/1000$ | $1$ at 73 | 69 | $5601/1000$ |

Each night the store runs empty, and the reserve is first breached at 21:00, 23:00 and 21:00. Holding it until 06:00 needs about 6.03, 6.93 and 5.60 kWh at 18:00. With no generation and an unclamped trajectory, each value is the reserve plus the largest drain since 18:00. On the first night that is $1+5.028$, reached at 04:00.

The daytime windows run from 06:00 to 16:00, start at 2 kWh, and keep 2 kWh of headroom, a level at most 6, from 10:00 to 15:00.

| Window | Terminal | Largest excess at | First breach | Largest start meeting every cap |
| --- | ---: | --- | ---: | ---: |
| $(6,16]$ | $77/200$ | $-109/25$ at 10 | none | $159/25$ |
| $(30,40]$ | $1401/200$ | $2$ at 34 | 34 | impossible |
| $(54,64]$ | $8$ | $2$ at 60 | 59 | impossible |
| $(78,88]$ | $3323/500$ | $2$ at 85 | 82 | impossible |

On the overcast first day the headroom holds from any start up to $6.36$ kWh. On the three sunny days the PV-first rule fills the store inside the protected hours from every start, even from empty, so the requirement cannot be met by choosing the morning charge. The peak times also show the crossing order: on the third day the earliest peak is at 61 from an empty start and at 60 from 2 kWh.

## Run the examples and checks

```sh
python3 storage_windows.py
python3 storage_windows_check.py
```

The first command prints both tables. `python3 storage_windows.py request.json`, or `-` for standard input, takes `"kind": "level"` with `steps` of `[retention, inflow, floor, cap]`, `cap` possibly `null`, an optional `caps` profile of $n+1$ values defaulting to zeros, and `queries` with `left`, `right`, `initial` and an optional `margin`. `"kind": "reserve"` takes `capacity`, finite caps and an optional `reserves` profile instead. Numbers are integers or rational strings. In Python, `LevelWindows`, `ReserveWindows` and `ratio_index` in [storage_windows.py](storage_windows.py) also accept `Stage` records of the pulse-response index.

```json
{"kind": "level", "steps": [["1/2", 1, 0, 4], [1, -1, 1, 4], [1, 3, 0, 4]],
 "caps": [4, 4, 2, 4],
 "queries": [{"left": 0, "right": 3, "initial": 4, "margin": 0}]}
```

From 4 the levels are $3$, $2$ and $4$. The largest excess is $0$, first at time 2, with no breach, and the largest start meeting every cap is $4$. With `"kind": "reserve"`, capacity $4$ and reserves $0,1,\tfrac32,1$, the same log has largest shortfall $-1/2$ at time 2 and least start keeping the reserve $3$.

[storage_windows_check.py](storage_windows_check.py) evaluates each step from its record and compares level, reserve and ratio queries with forward replay on every window. It covers all logs of up to three steps from a six-step palette, with a constant and a varying profile, and 300 random logs of up to ten steps with negative inflows, positive floors, missing caps, zero-width bands, retention zero and retention one. Restart sets are compared with a backward pass that inverts one step at a time, then probed at the bound and just beyond it. Every pair of running composites in 900 random chains is tested against its reported cutoff at the knees and near the cutoff, and every composite against direct replay. The script runs the sharpness count above, the explicit failures for retentions $101/100$, $3/2$, $2$ and $3$, and three mutants that must be caught. The index with the retention test removed is wrong on 4 of 150 logs with retentions up to three, the ratio form with an amplifying profile on 2 of 150, and a crossing primitive that ignores floors, as for spill-only storage, on 41 of 150. Both two-step failures above are checked directly. The script exits with status 1 on any mismatch or surviving mutant. One run printed:

```text
200581 exact window comparisons on palette logs and 300 random logs, 10647 crossing pairs, demo and refusals passed in 16.9 s.
Single crossing failed on 0/1500 chains with retention at most one and on 152/1500 with retention up to three.
Mutants caught: retention test removed 4/150, amplifying ratio profile 2/150, floor-blind crossing 41/150.
```

## Related work

The index, its stack build and its inverse pass are those of the [scalar filter note](../../RiccatiFiltering/algorithms/README.md) and the [concave window note](../../RiccatiFiltering/algorithms/concave-windows.md). The latter remarks that one-sided floors with retention at most one cross once. The theorem above covers both clamps, additive profiles and the headroom conjugation. Explicit two-sided reflection maps for a fixed input are classical. Kruk, Lehoczky, Ramanan and Shreve give the map for fixed barriers, and Burdzy, Kang and Ramanan the time-dependent one. They compose the trajectory for one input, while the index here compares running composites across starting levels. [Kruk, Lehoczky, Ramanan and Shreve](https://arxiv.org/pdf/0710.2977) · [Burdzy, Kang and Ramanan](https://arxiv.org/abs/0712.2863). A short search found no window peak, first-breach or restart-set index for clamped storage logs. Literature priority for these queries is open.

## Formalization

The composition law, monotonicity and the product of retentions are formalized (`Maths.TransferSummary.ClampedAffineSummary.apply_comp`, `Maths.TransferSummary.ClampedAffineSummary.monotone_apply`, `Maths.TransferSummary.ClampedAffineSummary.slope_comp_nonneg` in [`TwoSidedReflection`](../../../Maths/Recursion/TwoSidedReflection.lean)). The first breach and the shape of the restart set need only monotonicity and continuity, and their statements apply as they stand (`Maths.ConcaveWindow.firstBreach_eq_find_breachBy`, `Maths.ConcaveWindow.restartSet_trichotomy` in [`ConcaveWindow`](../../../Maths/Recursion/ConcaveWindow.lean)). The lemma, the theorem and the antitonicity of the peak time for two-clamp logs are formalized too: `G(y) − y` is nonincreasing for slope at most one, so a later running composite above an earlier one at a level stays above it at lower levels, for every additive constant (`Maths.TransferSummary.ClampedAffineSummary.antitone_apply_sub`, `Maths.TransferSummary.ClampedAffineSummary.lt_apply_add_of_le` in [`TwoSidedReflection`](../../../Maths/Recursion/TwoSidedReflection.lean)); runs of monotone 1-Lipschitz maps cross at most once and their peak time is antitone (`Maths.NonexpansiveCrossing.IsNonexpansiveRun.isSingleCrossing`, `Maths.NonexpansiveCrossing.IsNonexpansiveRun.antitone_peakTime` in [`NonexpansiveCrossing`](../../../Maths/Recursion/NonexpansiveCrossing.lean)). The ratio-profile form is not.

**Status.** Single crossing is one of the smaller applied results of [result 15](../../../RESULTS.md#result-15) of the results list; its concave half is in the [concave window note](../../RiccatiFiltering/algorithms/concave-windows.md#formalization). **[Lean](../../../RESULTS.md#status-tags)** for monotone 1-Lipschitz maps, two-sided clamps against any additive profile included: single crossing and the antitone peak time, with the first breach and the shape of the restart set, the declarations above. **proof + check** for the window algorithms and the ratio-profile form: the checker above compares every query with exact forward replay, and requires three mutants to be caught.
