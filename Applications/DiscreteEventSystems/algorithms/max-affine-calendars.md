# Shared delay calendars on max-affine labels

The [calendar sweep](README.md) adds a fixed increment to every occurrence of a selected cause. Some quantities do not add. A backlog that keeps a fraction $a$ of its level per firing, receives arrivals and is served, and never goes below zero evolves by $x\mapsto\max(0,\,a x+b)$. With $a<1$ an outage early in the horizon is partly forgotten by the due date. The same sweep stays exact when every dependency carries a max-affine label with nonnegative slopes,
$$
f(x)=\max_i\,(a_i x+b_i),\qquad a_i\ge 0,
$$
where a slope-zero piece is a floor. A selected group replaces the label of each of its occurrences by a second label of the same kind. The worst lateness at every budget comes from the same forward pass. A backward pass over convex suffix summaries gives the one-group mitigation table. A cap $x\mapsto\min(c,x)$ after a label leaves the forward pass exact, contrary to what one might expect, but makes suffix summaries nonconvex. A minimum at a merge or a negative slope breaks the forward pass itself. Each failure has a concrete instance below, and the checker replays all three.

## Model

Keep the horizon expansion of the main note: vertices $(t,v)$, a super-source with a release arc to each finite initial event, dependency arcs from layer $t-1$ to layer $t$, and checkpoint arcs to a common sink. Every arc $e$ carries an off label $f_e^0$ and, if it has a group $g(e)$, an on label $f_e^1$. Release arcs carry the constant $x_0(v)$ and the checkpoint arc for due date $D$ carries $x\mapsto x-D$. For a scenario $S$,
$$
x_t(v;S)=\max_{e=(u,v)\text{ at }t} f_e^{\mathbf 1[g(e)\in S]}\bigl(x_{t-1}(u;S)\bigr),
$$
with unreached dates equal to $-\infty$ and $f(-\infty)=-\infty$. Labels act only on reached dates. The scenario's excess is the largest checkpoint value $x_t(v;S)-D$. The additive calendars are the case $f_e^0(x)=x+a_e$ and $f_e^1(x)=x+a_e+d_e$. The lower half of a storage recurrence is $f(x)=\max(0,ax+b)$, a floor $0$ with slope $a$ and shift $b$. The on label need not dominate the off label.

## Why the sweep stays exact

The proof uses three properties and nothing else.

1. **Max at merges.** A date is the maximum over its incoming arcs.
2. **Monotone labels.** Every label is nondecreasing on $\mathbb R\cup\{-\infty\}$.
3. **Local scenario dependence.** The label applied on an arc depends on the scenario only through the bit of that arc's own group.

On a totally ordered set, a nondecreasing map commutes with binary maxima: $f(\max(y,z))=\max(f(y),f(z))$. By induction on layers, properties 1 and 2 turn the recurrence into a maximum over source-to-sink paths $P$ of the composite label $f_P^S$ applied in chronological order. The excess at scenario $S$ is $\max_P f_P^S(0)$.

**Forward pass.** Let $F(v,A,j)$ be the largest current date over scanned prefixes ending at frontier vertex $v$ whose open selected groups form $A$ and whose total selected count is $j$. The open, scan and close steps of the main note are unchanged, except that a scan applies the arc's label instead of adding a weight. Two prefixes with the same $(v,A,j)$ admit the same continuations: a continuation fixes the remaining arcs and the bits of groups that open later, and by property 3 it applies a fixed composite map $h$ to the date at $v$. Closed groups enter only through the remaining budget, as before. By property 2, $h$ is nondecreasing, so $\max_p h(p)=h(\max_p p)$, and the largest date dominates every other prefix with that state. Induction over the scan gives the invariant, and the sink entries give the exact excess for each count. This argument never uses that labels are max-affine. Any nondecreasing labels work, including capped ones.

**Backward pass.** The suffix summary $B(v,A,j)$ is the pointwise maximum, over suffixes compatible with the state, of their composite maps. For additive labels it is a translation, which is why the main note can add a prefix score to a suffix score. Here it is a function. Call a map an *envelope* if it is a finite maximum of lines $c x+d$ with $c\ge 0$. Envelopes are convex and nondecreasing. They are closed under pointwise maximum, and under precomposition with a nonnegative-slope max-affine label $f=\max_i(a_i x+b_i)$:
$$
h\circ f(x)=\max_i h(a_i x+b_i)=\max_{i,j}\bigl(c_j a_i\,x+c_j b_i+d_j\bigr),
$$
where the first equality uses that $h$ is nondecreasing and the slopes $c_j a_i$ are again nonnegative. The sink summary is the identity line. Induction from the sink shows that every suffix summary is an envelope, computed by these two operations. The one-group results join a forward label $F$ before a group's opening with the summary $B$ after it. For a fixed compatible state, every suffix $s$ is nondecreasing, so
$$
\max_{p,s} s(p)=\max_s s\bigl(\max_p p\bigr)=B(F).
$$
Maximizing over compatible states with the chosen bit gives the restricted value exactly, as in the main note. Each line keeps a link to the suffix that produced it, so the line attaining $B(F)$ supplies the witness suffix.

The additive calendars are recovered with one line per summary: every suffix composite has slope $1$ before the release arc and slope $0$ after it.

## Complexity

Let $r$ bound the number of pieces in a label and $P$ the number of lines in a suffix summary after pruning to the upper envelope. The forward pass costs $O(H+n+(rM+WG)(K+1)2^w)$ operations, the bound of the main note with each arc update multiplied by $r$. The backward pass multiplies each arc update by $O(rP\log(rP))$ for the envelope merge, and each group decision by $O(P)$ to evaluate summaries.

Each line slope is a product of piece slopes along a suffix, so $P$ is at most the number of distinct such products. When every slope lies in $\{0,1\}$, as for unit-slope translations, Lindley stages $x\mapsto\max(0,x-g)$, or storage stages without retention, $P\le 2$, and the backward pass costs a constant factor over the additive one. With general slopes $P$ can grow with the number of distinct slope products. The implementation reports the largest $P$ it met. The alternative of rerunning the forward pass with each group's opening forced off and then on costs $2G+1$ forward passes and needs no summaries. It is the method used when a label has a cap. Composites of $H$ labels multiply up to $H$ slopes, so exact coefficients need $O(HL)$ bits for $L$-bit inputs. The hardness reduction of the main note uses unit slopes, so the problem remains NP-hard when the calendar width is unbounded.

## What breaks it

**A cap does not break the forward pass.** The map $x\mapsto\min(c,\max(\ell,ax+b))$ with $a\ge0$ is nondecreasing, so properties 1 to 3 hold and the forward pass is exact. The checker confirms this on 224 enumerated instances containing caps, 100 of them two-sided storage stages. What a cap breaks is the convexity of suffix summaries. The single-stage suffix $x\mapsto\min(5,x)$ takes the values $0,5,5$ at $0,5,10$, so $5>\tfrac{0+5}2$ and it is no maximum of lines. The envelope backward pass is therefore wrong for capped labels, and the implementation refuses them there. Two exact replacements remain: the forced forward passes, implemented, or suffix summaries stored as general nondecreasing piecewise-affine maps with breakpoint lists, not implemented. This mirrors the two-sided reflection, whose Lindley representation becomes an infimum of suprema (`Maths.TransferSummary.bandIter_eq_inf'_sup'`), while the composite of clamped affine stages is still one nondecreasing clamped affine map (`Maths.TransferSummary.ClampedAffineSummary.apply_comp`). The sweep relies only on that monotone composite.

**A minimum at a merge breaks it.** Let events $0$ and $1$ start at $0$, let group $g_1$ add $5$ on event $0$'s only arc and $g_2$ add $5$ on event $1$'s, and let a later event wait for the earlier of the two, $x=\min(x_0,x_1)$. At budget one, every scenario leaves one input at $0$, so the worst value is $0$. Both groups have closed when the branches meet, so each branch's count-one state holds $5$: from $g_1$ on one branch, from $g_2$ on the other. Combining these states by minimum returns $5$. The frontier state forgets which closed groups were used, which is harmless only when merges take the maximum, since then the two prefixes never need to agree. These are the min-max functions of Gaubert and Gunawardena, and the sweep covers only their max-only corner.

**A negative slope breaks it.** Start one event at $3$. Group $g_1$ changes the first arc to $x\mapsto x-1$, group $g_2$ changes the second to $x\mapsto x-2$, and the third arc is $x\mapsto -x$ with deadline $0$. At budget one the scenarios give $-3$, $-2$ and $-1$, so the worst excess is $-1$, attained by $g_2$. Both groups have closed before the last arc, and the count-one state keeps only the larger date $2$, from $g_1$. The sweep returns $-2$. The checker builds this label past the slope test and observes the wrong value.

## A storage example

Two backlogs keep half their level per firing and are served one unit. They start empty and never go below zero, so every stage is $x\mapsto\max(0,\tfrac12x-1)$ until an outage adds to the shift. On the monitored line an `upstream` outage adds $4$ at firing one and a `crew` outage adds $12$ at firing three. On the feeding line a `power` outage adds $8$ at firings two and three, and that line feeds the monitored backlog at firing four. The due level is $4$. Budgets zero, one and two give excesses $-4$, $\tfrac12$ and $\tfrac58$. The single worst cause is `crew`, and the worst pair adds `upstream`, whose effect has mostly decayed. Ruling out `crew` brings the budget-two value down to $\tfrac14$, attained by `power`. With retention $1$ instead, the same outages give the budget-one value $9$ through the repeated `power` outage, so the ranking of causes changes with the retention.

## Relation to known work

For independently perturbed arc durations with a budget on the number of perturbed arcs, worst-case longest paths are computed by a dynamic program linear in $\Gamma|A|$, which Bendotti, Chrétienne, Fouilhoux and Pass-Lanneau attribute to Minoux (2009). Wu, Demeulemeester and Matuschke charge delay groups once each, which matches the additive calendars of the main note. Both are additive. [Bendotti et al., *Dominance-based linear formulation for the Anchor-Robust Project Scheduling Problem*, §2](https://arxiv.org/abs/2106.12055) · [Wu, Demeulemeester and Matuschke, *The Project Scheduling Interdiction Problem with Delay Groups*](https://arxiv.org/abs/2608.27386)

Labels with slopes other than one occur in timed event graphs with multipliers. Cohen, Gaubert and Quadrat study their fluid version in an algebra of concave increasing piecewise-linear functions under pointwise minimum and composition, the counter-domain mirror of the envelopes here, and reduce homogeneous systems to min-plus linear ones. They do not optimize over delay scenarios. Gaubert and Gunawardena's min-max functions add minima at merges, which the second counterexample excludes. Max-plus timetable analysis, such as Goverde's, uses unit slopes and studies stability and delay propagation rather than a budget of shared causes. [Cohen, Gaubert and Quadrat, *Timed-event graphs with multipliers and homogeneous min-plus systems*, IEEE TAC 43(9), 1998](https://jpquadrat.github.io/IEEE-TAC-97.pdf) · [Gaubert and Gunawardena, *The duality theorem for min-max functions*, C. R. Acad. Sci. Paris 326, 1998](https://doi.org/10.1016/S0764-4442(97)82710-3) · [Goverde, *Railway timetable stability analysis using max-plus system theory*, Transportation Research B 41(2), 2007](https://ideas.repec.org/a/eee/transb/v41y2007i2p179-201.html)

A short search found no treatment of budgeted common-cause scenario selection over max-affine labels with slopes other than one, or of the envelope backward pass for one-group sensitivities. In that sense the extension appears unreferenced. Its ingredients are standard: monotone dynamic programming, upper envelopes of lines, and the variable elimination cited in the main note.

## Running it

`analyze(problem, budget)` in [max_affine_calendars.py](max_affine_calendars.py) takes a `LabelProblem` with the deadlines of the main note. Each `Dependency` holds a `MaxAffine` label of `(slope, shift)` pieces and an optional `cap`, plus a `delayed` label used when its group is selected. `label(slope, shift, floor, cap)` builds the common one-breakpoint case. `method="envelope"` or `"forced"` selects how the one-group table is computed. The default uses the envelope pass unless a label has a cap. `python3 max_affine_calendars.py` prints the storage example, and `--input` reads JSON in the layout of the main note with `"label": {"pieces": [[slope, shift], ...], "cap": c}` and an optional `"delayed"` of the same form.

[max_affine_calendars_check.py](max_affine_calendars_check.py) enumerates every allowed scenario on 654 small instances and replays the recurrence with exact rationals. The instances are random labels with up to three pieces and slopes in $\{0,\tfrac12,1,\tfrac32,2\}$, with and without caps, storage stages with and without caps, and the example. It compares the budget profile and both restrictions of every group for both methods and both arc orders, and recomposes each witness along its dependencies. It also checks 150 additive instances against the main sweep through the unit-slope embedding, with one-line summaries, and replays the three counterexamples. It exits with status 1 on any mismatch. The run makes 15,802 value comparisons and took 7 to 13 seconds on a 6-core machine.

## Formalization

The envelope algebra is formalized: envelopes are monotone and convex, closed under maxima and composition with at most `|h|·|f|` composite lines, a nonnegative-slope max-affine summary is one, `min(5, x)` is not, and the exchange of a family of monotone suffixes with a maximum over prefixes holds ([`LineEnvelope`](../../../Maths/Recursion/LineEnvelope.lean): composition, `Maths.LineEnvelope.IsEnvelope.comp`; the minimum, `Maths.LineEnvelope.not_isEnvelope_min`; the exchange, `Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`). The sweep and its exactness are not formalized.

**Status.** This note is one of the smaller applied results of [result 15](../../../RESULTS.md#result-15) of the results list. **[proof + check](../../../RESULTS.md#status-tags)** for budgeted scenario selection under max-merges, exact for any nondecreasing stage maps, with the backward pass extended to max-affine maps by envelopes of lines: the checker above enumerates every allowed scenario on 654 small instances and replays the three counterexamples. **Lean** for the envelopes, the declarations above.
