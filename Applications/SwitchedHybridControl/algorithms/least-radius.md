# Exact least radii and worst-case executions

The [least-radius construction](../SwitchedHybridControl/LeastRadius.lean) proves that a contractive gauge selects a pointwise least invariant error radius, but it is noncomputable, and the [feedback margins](README.md) take that radius as given. This note computes the least radius exactly, including infinite values and saturating transitions. For every mode it also returns a worst-case execution: a seed and a switching path along which the error bound is carried exactly to the radius. Together with invariance, which is checked by substitution, the execution proves the radius least. The note also decides whether a contractive gauge exists, which is the hypothesis of the Lean construction, and returns a rational one or a closed walk that rules it out.

For transitions without saturation this is known mathematics. The radius is the least solution of a monotone system with two variables per inequality, and least solutions of such systems are computable in strongly polynomial time. Bounds of TVPI systems are also known to be attained along paths and simple cycles (Shostak's loop residues). The new parts are the certificate extraction, which must handle closed walks of gain one and zero offset, saturating transitions, activation of zero-offset loops and unbounded radii, and the exact contraction verdict with a rational gauge.

## Model

Each mode $v$ has a floor $\ell_v\ge0$, for instance an initial error bound. A transition $e:u\to v$ demands

$$
r_v\ \ge\ T_e(r_u)=\min\bigl(K_e,\ a_er_u+b_e\bigr),\qquad a_e,b_e\ge0,\quad 0\le K_e\le\infty .
$$

The cap $K_e$ is optional. A mode whose state set has diameter $D_v$ caps every transition into it at $D_v$, because the error there can never exceed $D_v$. The least radius $r^*\in[0,\infty]^V$ is the least family satisfying the floors and every demand, the least lax section of these maps above the floors. It is also the supremum, over all finite executions started at some mode $s$ with error $\ell_s$, of the propagated error bound. Write $n$ for the number of modes and $m$ for the number of transitions.

A walk $W$ of transitions has walk map $T_W$. A composite of capped affine maps is again capped affine: $\min(K,a\min(M,Ay+B)+b)=\min(K,aM+b,aAy+aB+b)$, so every walk map is $y\mapsto\min(M_W,A_Wy+B_W)$, where $A_W$ is the gain product and $M_W=\infty$ when no transition on $W$ saturates. For a simple cycle $C$ read from a base $c$, its threshold is

$$
\pi(h_C)=\inf\{t>0:h_C(t)\le t\}=\min\Bigl(M_C,\ \tfrac{B_C}{1-A_C}\Bigr),
$$

with $B_C/(1-A_C)$ read as $0$ when $B_C=0$ and $A_C\le1$, and as $\infty$ when $A_C\ge1$ and the pair is not $(1,0)$.

## Computation

The radius is computed by the [strongly polynomial solver](../../RiccatiFiltering/algorithms/strongly-polynomial-networks.md). Its edges are clamped nonnegative Möbius maps, and affine maps with caps are the case $c=0$ with no floor clamp, so Theorem T8 there applies verbatim. The solver uses $O(n^3(n+m)^2)$ exact operations on rationals of $O(nL)$ bits for $L$-bit data. Every value is rational, because with $c=0$ every critical point of the parametric search is the root of a linear equation. Corollary C6 there records that without caps this adds nothing to the known strongly polynomial algorithms for monotone TVPI systems.

## Worst-case executions

Call a transition $e:u\to v$ with $r^*_v<\infty$ *tight* when $T_e(r^*_u)=r^*_v$. A tight transition is *flat* when its map is locally constant at $r^*_u$, that is $a_e=0$, or the cap is strictly active ($r^*_u=\infty$, or $a_er^*_u+b_e>K_e$). Otherwise it is *affine*: $a_e>0$ and $a_er^*_u+b_e=r^*_v$. A *seed* is one of the following.

- **Floor.** A mode with $\ell_v=r^*_v$, including every mode with $r^*_v=0$. The execution starts there.
- **Reset.** A tight transition of gain $0$ into $v$. It sets the error to $\min(K_e,b_e)$ whatever the incoming error.
- **Periodic switching cycle.** The base $c$ of a simple cycle $C$ of tight transitions among modes with $0<r^*<\infty$ whose threshold equals $r^*_c$.
- **Unbounded mode.** A mode with $r^*_v=\infty$.

**Theorem 1.** Every mode with finite radius is reached from a seed along tight transitions. Along such a path from a seed $s$, the walk map carries the seed value ($\ell_s$, the reset constant, $\pi(h_C)$, or $\infty$) exactly to $r^*_v$.

*Proof.* The second sentence is the definition of tightness. For the first, let $U$ be the set of finite modes not reached, and suppose it is nonempty. A mode $u\in U$ has $r^*_u>0$, since otherwise it is a floor seed. It has $r^*_u>\ell_u$, and $r^*_u=\max(\ell_u,\max_eT_e(r^*_{\mathrm{src}(e)}))$ is attained by a tight transition. That transition's source is not reached and is not unbounded, so it lies in $U$, and the transition does not have gain $0$. Thus every mode of $U$ has a tight transition coming from $U$, and every tight transition into $U$ comes from $U$.

*Every simple cycle $C$ of tight transitions inside $U$ is neutral:* all its transitions are affine, $A_C=1$ and $B_C=0$. Indeed $h_C(r^*_c)=r^*_c$ by tightness. By laxity and Theorem T1 of the strongly polynomial note, $\pi(h_C)\le r^*_c$, and equality would make $c$ a seed, so $\pi(h_C)<r^*_c$. If some transition of $C$ were flat, $h_C$ would equal $r^*_c$ on an interval just below $r^*_c$, contradicting T1, which gives $h_C(t)\le t<r^*_c$ for $\pi(h_C)<t<r^*_c$. So all transitions are affine, and $A_Cr^*_c+B_C=r^*_c\le M_C$. If $A_C<1$, the threshold would be $\min(M_C,r^*_c)=r^*_c$. If $A_C>1$, then $B_C<0$. Hence $A_C=1$ and $B_C=0$.

Let $S$ be a source strongly connected component of the tight transitions inside $U$. Every mode has an incoming tight transition from $U$, so $S$ contains a closed walk. No flat transition lies inside $S$, since it would lie on a simple cycle inside $S$. Every closed walk in $S$ decomposes into neutral simple cycles, so it has gain product $1$. Fix $\rho\in S$ and let $g_v>0$ be the gain product of any walk in $S$ from $\rho$ to $v$, which does not depend on the walk. Then $a_eg_u=g_v$ on every tight transition inside $S$. Set $y=r^*-\varepsilon g$ on $S$ and $y=r^*$ elsewhere. For small $\varepsilon>0$, $y$ meets every demand. At $v\in S$ the floor and the non-tight transitions have slack. Every tight transition into $v$ comes from $S$ and is affine, so $T_e(y_u)\le a_e(r^*_u-\varepsilon g_u)+b_e=r^*_v-\varepsilon g_v$. Outside $S$ the demands only weaken. So $y$ is a smaller invariant radius above the floors, contradicting leastness. $\square$

The reset seeds are not needed for the first sentence of Theorem 1. Without them, a tight transition of gain $0$ into $U$ also comes from $U$, since its source is neither reached nor unbounded, and the argument is unchanged: such a transition is flat, so it lies on no closed walk inside the source component $S$.

**Soundness of the seeds.** Each seed gives the same lower bound for *every* invariant radius $r$, so the path transports it to $r_v\ge r^*_v$. A floor gives $r_s\ge\ell_s$, and a reset gives $r_v\ge T_e(r_u)=\min(K_e,b_e)$. For a cycle, laxity around $C$ gives $r_c\ge h_C(r_c)$. If $M_C=0$, then $h_C\equiv0$, the threshold is $0$, and the seed is trivially sound. If $M_C>0$ and $B_C>0$ at the base, then $r_c\ge h_C(0)=\min(M_C,B_C)>0$. If $B_C=0$ and $\pi(h_C)>0$, which happens only when $A_C>1$, the certificate includes an *activating entry*, a walk from a positive floor or from a transition positive at $0$ through transitions positive on positive inputs, which forces $r_c>0$. In these two cases T1 gives $r_c\ge\pi(h_C)$. As executions, a contracting cycle is approached by executions that circle it $k$ times, $h_C^k(\ell_c)\uparrow\pi(h_C)$, while a cap strictly below $B_C/(1-A_C)$ is reached after finitely many laps. The output reports that number.

**Proposition 2 (unbounded radii).** Every mode with $r^*_v=\infty$ is reached, through uncapped transitions of positive gain among unbounded modes, from the base of an *amplifying* simple cycle: uncapped, with $A_C>1$, or with $A_C=1$ and a positive offset on $C$. When $B_C=0$ at the base, an activating entry exists. Every invariant radius is then infinite at the base, since $r_c\ge A_Cr_c+B_C$ fails for finite $r_c>0$.

*Proof.* An unbounded mode attains $\infty$ through some $T_e(r^*_u)=\infty$, which needs $r^*_u=\infty$, $a_e>0$ and no cap. Let $R$ be the set reached from amplifying cycles, and let $S$ be a source component of these transitions on the unbounded modes outside $R$. Every simple cycle in $S$ has $A_C<1$, or $A_C=1$ and zero offsets. Freeze $r^*$ outside $S$ and fold the transitions entering $S$ into finite floors $\ell'$. They are finite because the only transitions with infinite value come from $S$. By the lasso formula with thresholds (T3 of the strongly polynomial note), the least radius $z$ of this system on $S$ is finite. Then $z$ on $S$ and $r^*$ elsewhere is invariant above the floors, so $r^*\le z$ on $S$, a contradiction. $\square$

**Neutral closed walks are the obstruction to naive tracing.** Following an arbitrary tight transition backwards from each mode, as in holonomy generation, fails when a tight closed walk has gain one and zero offset, for example identity transitions between two modes entered from a floor elsewhere. The trace can close the neutral walk, whose threshold is $0$, below the radius. The proof above shows that a strongly connected set of tight transitions containing a flat transition or a closed walk of gain product below one always contains a seeding cycle, and that a neutral set never needs one. The checker includes this naive tracer as a broken variant and requires it to fail.

**Algorithm.** Compute the tight transitions. Take the floor and reset seeds. In every strongly connected component of tight transitions among positive finite modes, take a flat transition $e$ and the cycle through it based at its target. Otherwise compute greatest gain products $g$ by multiplicative Bellman–Ford, take a transition with $a_eg_u<g_v$, and form the cycle through it, whose gain product is below $1$. The code asserts that this cycle's threshold equals the radius at its base, which the case analysis in the proof guarantees. For the unbounded modes, the same search on the components of infinite transitions finds a cycle of product above $1$, or a product-one cycle through a transition with positive offset. One breadth-first search from all seeds then gives every path. After the solve this takes $O(n(n+m))$ operations on numbers of $O(nL)$ bits.

## Contraction verdict

**Theorem 3.** For gains $a_e\ge0$ the following are equivalent.

1. Every closed walk has gain product below $1$, condition (C).
2. There are a gauge $g>0$ and a rate $\rho<1$ with $a_eg_u\le\rho g_v$ on every transition, `IsContractiveGauge` with rate below one in [`LeastRadius`](../SwitchedHybridControl/LeastRadius.lean).

The algorithm below decides (C) with $O(nm)$ operations. It returns a rational gauge and rate, or a simple cycle of gain product at least $1$. Under (C) the radius is finite, it is the unique fixed point of the Bellman operator, and it equals the Lean `leastErrorRadius` with the floors as lower data, since with nonnegative floors every real invariant radius is nonnegative.

*Proof and algorithm.* Statement 2 implies 1, since a closed walk of length $k$ has product at most $\rho^k$. Multiplicative Bellman–Ford over the positive-gain transitions, started from $g=1$, either still improves after $n$ rounds, and then the predecessor graph contains a cycle of product above $1$, or it returns the greatest potentials $g\ge1$ with $a_eg_u\le g_v$. Around a closed walk the product equals $\prod a_eg_u/g_v\le1$, with equality only if every transition is *level*, $a_eg_u=g_v$. So a product-one cycle exists iff the level transitions contain a cycle, and a depth-first search finds it. Otherwise the level transitions form a DAG. Let $d(v)\le n-1$ be the longest level path ending at $v$, let $r<1$ be the largest ratio $a_eg_u/g_v$ over the other transitions, and put $t=1+(1-r)/(2n)$ and $g'_v=g_vt^{d(v)}$. A level transition has ratio $t^{d(u)-d(v)}\le1/t$. Any other transition has ratio at most $rt^{n-1}\le re^{(1-r)/2}<1$, because $\ln r+(1-r)/2$ increases on $(0,1]$ and vanishes at $1$. So $\rho=\max_ea_eg'_u/g'_v<1$. The numbers have $O(n^2L)$ bits. $\square$

A violating cycle does not make the radius infinite by itself. A saturated cycle, a dormant zero-offset cycle and a neutral cycle all leave it finite, and Theorems 1 and 2 cover those cases.

## Feedback margins without a supplied baseline

Under (C), `feedback_baseline` passes $r^*$ and the returned gauge to [feedback_margins.py](feedback_margins.py), whose normalized arcs then satisfy its requirements: gains $a_eg'_u/g'_v\le\rho<1$, and offsets $(b_e+a_er^*_u-r^*_v)/g'_v\le0$ by invariance. The margin queries no longer need the least radius and gauge as inputs. The checker of the [germ note](radius-germs.md) compares their left slopes with exact germs through this adapter.

## Examples

`python3 least_radius.py` prints two comparisons in JSON.

- **The weighted two-mode comparison** of the application ($A\to B: r\mapsto2r+1$, $B\to A: r\mapsto r/8+1$, zero floors) has radii $3/2$ and $4$. The worst-case execution of $A$ is the periodic switching cycle $A\to B\to A$, with composite $r\mapsto r/4+9/8$ and seed $(9/8)/(3/4)=3/2$. The execution of $B$ follows that cycle with $A\to B$. The verdict returns the gauge $(1,19/8)$ with rate $16/19$. The gauge $(1,4)$ with rate $1/2$ of the Lean example is also valid. The algorithm returns a rate below one, not the best one.
- **A saturating recovery mode** $R$ is entered from $B$ at half the error and has an amplifying self-loop $r\mapsto2r+1$, but its state set has diameter $6$. Its seed is the cap $6$, reached after $3$ laps from $0$ ($0,1,3,6$). Through $R\to A: r\mapsto r/4+1/2$ it raises $A$ to $2$ and $B$ to $5$. Modes $S$ and $T$, joined by identity transitions, are seeded by $S$'s floor $1$. Mode $U$ has the loop $r\mapsto3r/2$ with zero offset. It is activated by the entry $S\to T\to U$, so $r^*_U=\infty$, and the verdict reports that loop as violating (C).

## Run and check

```sh
python3 least_radius.py
python3 least_radius.py instance.json
python3 least_radius_check.py            # about 15 s
python3 least_radius_check.py --quick    # about 5 s
```

An instance lists `modes`, `floors`, optional per-mode `saturation` caps, and `transitions` with `source`, `target`, `gain`, `offset` and optional `cap`. Numbers are integers or rational strings. The output gives each mode's radius, its worst-case execution (kind, seed mode, seed, cycle with its composite law, activating entry, laps, path) and the contraction verdict. [Implementation](least_radius.py), [checker](least_radius_check.py).

The checker shares no code with the certificate extraction. It runs the following checks.

- Every radius is compared with the lasso formula with thresholds, evaluated by brute force. This uses its own positivity support, every simple cycle from every base with its own composition of capped maps, and every simple path. Uncapped instances are also compared with the policy iteration of the [least-fixed-point note](../../RiccatiFiltering/algorithms/max-coupled-networks.md). Every radius is substituted into the demands.
- Every certificate is replayed from the input. The checker verifies that the path is a switching path with distinct modes and recomputes the seed. It checks soundness: a positive offset or a contraction, a valid activating entry for zero-offset activation, and for unbounded seeds an uncapped amplifying cycle with uncapped positive-gain paths. It checks the reported number of laps. The replayed value must equal the radius exactly.
- The contraction verdict is compared with brute force over simple cycles, and every returned gauge inequality is checked.
- The instances are random comparisons with up to 5 modes and 9 transitions, mixing zero, contracting, unit and amplifying gains, zero offsets, caps and saturation, plus contracting instances, rings of identity transitions entered from a floor, and 40 larger instances (up to 14 modes) whose certificates are replayed without brute force.
- Three broken variants must be caught: the naive tracer, the gauge without the level-DAG perturbation, and the solver without its positivity reduction.

One run printed:

```text
Checked in 12.9s, large instances in 2.3s:
  agree with policy iteration (uncapped): 748
  capped instances: 1554
  certificates: cycle: 958
  certificates: cycle (activated): 94
  certificates: floor: 4802
  certificates: reset: 292
  certificates: unbounded: 1024
  certificates: unbounded (activated): 383
  certificates: via unbounded: 98
  contraction fails: 841
  contraction fails (gain exactly 1): 768
  contraction holds: 693
  instances: 2302
  large instances (n <= 14, m <= 34): 40
  modes: 7269
  unbounded modes: 1225
  mutant caught: naive tracing: 385
  mutant caught: gauge without perturbation: 433
  mutant caught: solver without positivity reduction: 100
All checks passed.
```

## Related work

Shostak (JACM 1981) decides TVPI systems by loop residues, bounds propagated along paths and around simple cycles. Aspvall and Shiloach (1980), Megiddo (1983), Hochbaum and Naor (1994) and Cohen and Megiddo (1994) give polynomial and strongly polynomial algorithms, and Cohen and Megiddo also use path and cycle certificates. Theorem 1 is in that tradition. The certificate is extracted from the exact radius in $O(nm)$ operations, with neutral closed walks, saturating transitions, activation and unbounded radii handled explicitly. Theorem 3 is the standard max-plus statement that a maximum cycle geometric mean below one admits a strict subeigenvector, made exact with rational data by the level-DAG perturbation. The sources checked did not give either step in this form for saturating affine demands. Shostak, *Deciding linear inequalities by computing loop residues*, JACM 28(4) · [Megiddo](https://doi.org/10.1137/0212022) · [Hochbaum and Naor](https://doi.org/10.1137/S0097539793251876) · [Cohen and Megiddo](https://doi.org/10.1137/S0097539791256325)

## Formalization

**Status.** Theorems 1 and 3 and Proposition 2 are [result 14](../../../RESULTS.md#result-14) of the results list, with the [radius germs](radius-germs.md#related-work-and-formalization) and the [static design](design-switching.md#related-work-and-formalization), whose statuses are in their notes. **[Lean](../../../RESULTS.md#status-tags)**, with the declarations below, for the certificate, sound for any monotone transitions and complete for monotone, continuous, subhomogeneous ones; tight worst-case executions, with no reset seeds; unbounded radii from amplifying simple cycles; the composition law and thresholds of capped affine maps; and the contraction verdict as an equivalence with a contractive gauge. **proof + check** for the extraction algorithm and its cost: the checker above compares 2,302 instances with brute-force lasso formulas, replays every certificate, and requires three broken variants to fail.

The existence and leastness of the radius under a contractive gauge are formalized ([`LeastRadius`](../SwitchedHybridControl/LeastRadius.lean)), and so is the lasso formula for concave transports with positive simple-cycle holonomies ([`LassoFormula`](../../../Maths/Multitubes/LassoFormula.lean)). The composition law of capped affine maps and the threshold formula of the Model are formalized ([`Maths.UpperClampedLine.apply_comp`, `Maths.UpperClampedLine.threshold_apply`, `Maths.UpperClampedLine.threshold_apply_eq_top_iff`](../../../Maths/Recursion/UpperClampedLine.lean)), and so are walk maps and cycle thresholds computed from the composite coefficients ([`Maths.Transport.walkMap_eq_apply_walkLine`, `Maths.Transport.threshold_holonomy_eq_of_upperClamped`](../../../Maths/Multitubes/WorstCaseExecution.lean)). The soundness of the seeds and the certificate are formalized for any monotone transition maps of $[0,\infty]$. A seed value is a floor, the value at $0$ of an entering transition, or a cycle threshold at a mode with an activating entry, and an invariant radius attained at every mode by a worst-case execution is the least radius ([`Maths.Transport.IsSeedValue.le`, `Maths.Transport.HasActivatingEntry.pos`, `Maths.Transport.eq_leastLaxMajorant_of_hasWorstCaseExecution`](../../../Maths/Multitubes/WorstCaseExecution.lean)). Theorem 1 and Proposition 2 are formalized for monotone, continuous, subhomogeneous transition maps, for Proposition 2 also finite on finite values, of which capped affine maps are a case. Every mode is reached along tight transitions and distinct modes from a floor seed, a periodic switching cycle or an unbounded mode, with no reset seeds ([`Maths.Transport.exists_tight_worstCaseExecution`, `Maths.Transport.exists_tight_seedValue_of_upperClamped`](../../../Maths/Multitubes/WorstCaseExecution.lean)). A positive radius has an activating entry, so the certificate is also complete ([`Maths.Transport.exists_activatingEntry`, `Maths.Transport.eq_leastLaxMajorant_iff_hasWorstCaseExecution`](../../../Maths/Multitubes/WorstCaseExecution.lean)). An unbounded mode is reached from an amplifying simple cycle with an activating entry, whatever $B_C$ ([`Maths.Transport.exists_unbounded_worstCaseExecution`, `Maths.Transport.exists_amplifying_of_upperClamped`](../../../Maths/Multitubes/WorstCaseExecution.lean)). Of Theorem 3, the equivalence of (C) with a contractive gauge of some rate below one is formalized ([`Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one'`](../../../Maths/Multitubes/MaxAffine/ContractionVerdict.lean)). The $O(nm)$ verdict with its rational gauge, the identification of $r^*$ with `leastErrorRadius`, the extraction algorithm, its cost and the number of laps are not formalized.
