# Worst covariance under a budget of shared outage causes

A jammer, a failing relay or a storm rarely removes one scan. It removes every scan it reaches during its activity, on every route it reaches. For a filter or a fusion center that must keep its variance below caps at given checkpoints, the questions are these. With at most $k$ causes active, what is the largest excess of a checkpoint variance over its cap, and which causes and which walk through the scans attain it? At the budget $K$, which single cause, if hardened, lowers that worst case, and how much margin remains when a cause is known to be active?

The forward sweep of the [shared delay calendars](../../DiscreteEventSystems/algorithms/README.md) answers the first question exactly for every $k\le K$, because covariance maps are nondecreasing and the bound merges routes by maxima. The one-cause tables need $G$ further forward sweeps, one per cause, because the envelope backward pass of the [max-affine calendars](../../DiscreteEventSystems/algorithms/max-affine-calendars.md) cannot carry concave labels. Each sweep costs $O(H+n+(M+WG)(K+1)2^w)$ exact operations, with the parameters of the calendar note.

## Model

Use one vertex $(t,v)$ per estimator $v$ and scan $t$, with arcs from layer $t-1$ to layer $t$. Each arc $e$ is one scan occurrence. Its off label is the prediction and update of that scan, and if it belongs to a cause $g(e)$, its on label is the prediction alone. With squared gain $g$, process noise $q$ and observation noise $r$,

$$
f_e^0(p)=\frac{r(gp+q)}{gp+q+r},\qquad f_e^1(p)=gp+q,\qquad
\begin{pmatrix}rg&rq\\ g&q+r\end{pmatrix},\quad\begin{pmatrix}g&q\\0&1\end{pmatrix},
$$

the matrices of the [filter index](README.md). Any nonnegative Möbius map $(ap+b)/(cp+d)$ with $a,b,c\ge0$, $d>0$ and $ad\ge bc$ is accepted as a label. This includes the constant map to $\bar P$, a delivered estimate of known error variance. A scenario $S$ is a set of causes, fixed over the horizon, and

$$
p_t(v;S)=\max_{e=(u,v)\text{ at }t} f_e^{\mathbf 1[g(e)\in S]}\bigl(p_{t-1}(u;S)\bigr).
$$

A single filter has one vertex and one arc per layer. A fusion center whose scan may arrive over any of several routes, without control over which, has one arc per route. Its bound must cover every route, so it takes the maximum. A cause may switch scans in several layers and on several routes, and each occurrence belongs to at most one cause. A checkpoint $(t,v,c)$ contributes $p_t(v;S)-c$, the scenario's excess is the largest contribution, and the worst excess at budget $k$ is its maximum over $|S|\le k$. Initial variances are nonnegative, and unreached vertices stay unreached.

## The forward sweep is exact

The calendar sweep uses three properties: maxima at merges, nondecreasing labels, and labels that depend on the scenario only through their own cause. A nonnegative Möbius map is nondecreasing on $[0,\infty)$, strictly increasing when $ad>bc$ and constant when $ad=bc$, and every reached variance stays in $[0,\infty)$. The frontier invariant of the [max-affine note](../../DiscreteEventSystems/algorithms/max-affine-calendars.md#why-the-sweep-stays-exact) therefore holds verbatim. Two scanned prefixes with the same frontier vertex, open causes and total count admit the same continuations, each continuation is a nondecreasing composite, and the larger current variance dominates. No line or summary is stored, only one rational per state. The implementation imports the arc order, the calendar scopes and the sweep unchanged and hands them Möbius labels.

## One-cause tables

**The envelope pass has nothing exact to store.** For max-affine labels the backward pass keeps each suffix summary as a maximum of lines. A maximum of lines is convex, while $f_e^0$ is strictly concave whenever $g,r>0$. A convex map can agree with a strictly concave one at no more than two points, so any max-affine stand-in for the label is wrong at a third date. The checker's smallest instance has three scans of $p\mapsto 2(p+1)/(p+3)$ from $p=1$, its fixed point. Cause $a$ turns scan 1 into $p\mapsto p+1$ and cause $b$ does the same to scan 2, and the variance after scan 3 is checked against cap $0$ at budget one. Cause $b$ is worst, at $6/5$, and ruling it out leaves $a$, which gives $22/21$. The forward sweep sends the dates $1$, $6/5$ and $2$ into the third label. The line through its values at $1$ and $2$ gives $26/25$ at $6/5$, and the envelope pass, handed that line, reports $26/25$ for ruling out $b$.

**Forced sweeps.** Rerunning the forward sweep with one cause's opening restricted to its off branch or its on branch gives the worst excess at budget $K$ with that cause ruled out or required, with a witness, by the same invariant restricted to scenarios that fix that bit. One rerun per cause suffices. Let $S^\ast$ be the scenario attaining the unconditioned optimum. A cause in $S^\ast$ is required by an optimal scenario, so only its ruled-out value needs a sweep. A cause outside $S^\ast$ is ruled out by one, so only its required value does. The tables therefore take $G+1$ forward sweeps in all, against $2G+1$ when both restrictions are rerun.

## Complexity and limits

A sweep applies a label in $O(1)$ rational operations, so each costs $O(H+n+(M+WG)(K+1)2^w)$ operations for $H$ layers, $n$ estimators, $M$ arcs, $G$ causes, peak frontier $W$ and calendar width $w$. The whole report costs $G+1$ times as much. A composite of $H$ labels with $B$-bit entries has $O(H(B+1))$-bit entries, and Python's exact arithmetic pays for that length. The unit translations $p\mapsto p+b$ are Möbius maps, so the additive calendars embed and the problem stays NP-hard when the calendar width is unbounded, by the reduction of the calendar note. The objective is a maximum over checkpoints. A sum of variances over the horizon, the average error of the remote-estimation literature, is not a maximum over walks and is not covered.

## A fusion center with three causes

A fusion center tracks a random walk, $g=q=1$, over eight scans. Each scan arrives over route A, with observation noise $1$, or route B, with noise $2$, and the bound covers both, so in normal operation it follows route B and stays at its fixed point $1$. An outage on either route at a scan makes that scan prediction-only. A `jammer` near A is active at scans 2 to 4, the `relay` on B fails at scans 4, 7 and 8, and a `storm` hits both routes at scan 6. The bound must be at most $3$ after scan 4, a handover, and at most $5/2$ after scan 8.

| Budget | Worst excess | Variance | Causes | Route per scan |
| ---: | ---: | --- | --- | --- |
| 0 | $-3/2$ | $1$ after scan 8 | none | BBBBBBBB |
| 1 | $1$ | $4$ after scan 4 | `jammer` | BAAA |
| 2 | $17/10$ | $21/5$ after scan 8 | `relay`, `storm` | BBBBBABB |
| 3 | $27/14$ | $31/7$ after scan 8 | all three | BAAABABB |

The worst single cause is not in the worst pair. The jammer's three consecutive outages peak at the handover, and by scan 8 the filter has mostly recovered. The relay's failure at scan 4 leaves $6/5$ after scan 5, and the storm and the relay then chain three prediction-only scans to $21/5$. At budget two the tables are:

| Cause | Ruled out | Required |
| --- | ---: | ---: |
| `jammer` | $17/10$ | $1$ |
| `relay` | $1$ | $17/10$ |
| `storm` | $1$ | $17/10$ |

Hardening the jammer, the most damaging single cause, buys nothing at budget two. Hardening the relay or the storm lowers the worst excess from $17/10$ to $1$. With the jammer known to be active, one more cause can only reach the handover excess $1$. A budget charged per outage occurrence gives $1/2$ at two occurrences and needs four to reach $17/10$. Under the maximum over routes the storm's two occurrences at scan 6 act as one, and the relay's at scan 4 duplicates the jammer's.

## Relation to known work

Zhang, Cheng, Shi and Chen study remote estimation of a linear system whose sensor runs a steady-state Kalman filter and sends its estimate over a wireless channel. A delivered packet sets the remote error covariance to $\bar P$, and a lost one gives $h(P)=APA^\top+Q$. An attacker with energy for $M$ of $T$ slots chooses each slot separately, and the objective is the trace of the time-averaged expected error covariance. When unjammed packets always arrive, every schedule of $M$ consecutive jammed slots is optimal. Qin, Li, Shi and Yu add packet loss without attack, and then the block of jammed slots belongs in the middle of the horizon. The statements were checked against the restatement in Li and Qin's MTNS 2018 paper (§§II–III), not against the full text of the 2015 note. [Zhang, Cheng, Shi and Chen, *Optimal Denial-of-Service Attack Scheduling With Energy Constraint*, IEEE TAC 60(11), 2015](https://doi.org/10.1109/TAC.2015.2409905) · [Qin, Li, Shi and Yu, IEEE TAC 63(6), 2018](https://doi.org/10.1109/TAC.2017.2756259) · [Li and Qin, MTNS 2018](https://mtns2018.hkust.edu.hk/media/files/0090.pdf)

Here one cause switches a set of scans that need not be consecutive and may lie on several routes, the budget counts causes, the parameters vary with time, and the objective is the deterministic worst checkpoint excess rather than an expected average. Only the scalar case is treated. In the remote-estimation special case, with one cause per slot, constant parameters, the constant label to $\bar P$ for delivered packets and $h(\bar P)>\bar P$, the sweep recovers the block structure. With a checkpoint at every slot the worst scenarios are exactly the blocks of $M$ consecutive slots, and with a terminal checkpoint the worst is the last $M$ slots. The checker confirms both by enumeration.

Charging a delay group once for all its occurrences is the model of Wu, Demeulemeester and Matuschke for project makespans, and the calendar notes treat its additive and max-affine forms. [Wu, Demeulemeester and Matuschke](https://arxiv.org/abs/2608.27386). A short search found no treatment of budgeted shared-cause outage selection for Kalman covariance bounds, nor of one-cause hardening tables for it. Its ingredients are the monotone frontier sweep of the calendar notes and the Möbius algebra of the filter index.

## Running it

`analyze(problem, budget)` in [outage_budgets.py](outage_budgets.py) takes a `LabelProblem` of the max-affine calendars whose labels are `Mobius` maps. `update(g, q, r)`, `outage(g, q)` and `reset(p)` build the common labels, `scan(tail, head, off, on, cause)` builds an occurrence, and `checkpoint(layer, vertex, cap)` a checkpoint. `python3 outage_budgets.py --budget 3` prints the fusion example. `--input` reads JSON with `initial`, `layers` and `checkpoints`. A scan has `tail`, `head`, `off` and optionally `cause` and `on`. A label is `{"update": [g, q, r]}`, `{"outage": [g, q]}`, `{"reset": p}` or `{"mobius": [a, b, c, d]}`, and a caused update scan without `on` gets the outage of its own gain and noise. Numbers are integers or rational strings.

```json
{
  "initial": [1],
  "layers": [[{"tail": 0, "head": 0, "off": {"update": [1, 1, 2]}, "cause": "jammer"}],
             [{"tail": 0, "head": 0, "off": {"update": [1, 1, 2]}, "cause": "jammer"}]],
  "checkpoints": [{"layer": 2, "vertex": 0, "cap": 2}]
}
```

The budgets zero and one give excesses $-1$ and $1$: the jammed horizon predicts twice, from $1$ to $3$.

[outage_budgets_check.py](outage_budgets_check.py) enumerates every scenario with at most $K$ causes on 700 random instances: single filters with parallel routes, fusion networks of up to four estimators with unreached vertices, and time-varying Kalman chains, with update, outage, constant and general Möbius labels, perfect observations and zero gains. It replays the recurrence from the filter equations with exact rationals, compares the budget profile and both restrictions of every cause in two arc orders, and recomposes every witness. It also checks the block structure on 45 remote-estimation cases and the fusion example. Three mutants must be caught. The envelope backward pass after an exact forward pass, with each label replaced by its chord through the least and greatest dates the forward pass sends into it, is wrong on 42 of 488 instances. The sweep with minima at merges is wrong on 7 of 407 instances that have merges and agrees with enumeration on those without. A budget charged per occurrence differs on 284 of 574. The script exits with status 1 on any mismatch or surviving mutant. One run printed:

```text
700 enumerated instances, 10838 exact value comparisons with witnesses, 45 consecutive-block cases and the demo passed in 7.2 s.
Mutants caught: envelope 42/488, minimum 7/407, occurrence 284/574.
```

## Formalization

Monotonicity of nonnegative Möbius maps on $[0,\infty)$ and their closure under products are formalized (`Maths.ConcaveCrossing.IsNonnegMobius.monotoneOn`, `Maths.ConcaveCrossing.IsNonnegMobius.mul` in [`ConcaveCrossing`](../../../Maths/Recursion/ConcaveCrossing.lean)), as are the exchange of nondecreasing suffixes with a maximum over prefixes and the convexity of envelopes (`Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`, `Maths.LineEnvelope.IsEnvelope.convexOn` in [`LineEnvelope`](../../../Maths/Recursion/LineEnvelope.lean)). The frontier invariant and the one-sweep-per-cause tables are not formalized.

**Status.** This note is one of the smaller applied results of [result 15](../../../RESULTS.md#result-15) of the results list. **[proof + check](../../../RESULTS.md#status-tags)** for the exact forward sweep and the rule-out/require tables: the checker above enumerates every scenario with at most $K$ causes on 700 instances, and requires three mutants to be caught. **Lean** for the monotonicity and closure under products of nonnegative Möbius maps, and for the exchange of suffixes with a maximum over prefixes, the declarations above.
