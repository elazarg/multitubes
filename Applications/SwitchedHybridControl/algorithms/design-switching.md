# Static design against adversarial switching

A designer chooses, once and for all, one error law per mode, for example a model-based observer, a cross-mode sensor or a reset to a fixed error bound. The switching signal then moves through the modes adversarially. The question is which static design minimizes the worst-case invariant radius, whether one design is best at every mode at once, and when no design keeps the radii bounded. This is a two-player instance of the [min-max networks](../../RiccatiFiltering/algorithms/min-max-networks.md). The design points are minimizing vertices and the mode entries are maximizing vertices.

## Model

Each mode $m$ has an *entry radius* $r_m$ and a *designed radius* $q_m$. A transition $u\to v$ demands $r_v\ge a\,q_u+b$, since the error leaving $u$ is the one the design maintains there. Entries also have floors $\ell_m\ge0$. At the design point of $m$ the designer chooses one option: a *law* $q_m=a\,r_s+b$ reading the entry radius of some mode $s$, which may be $m$ itself or another signal, or a *fallback* $q_m=D$, a reset to a fixed bound. All gains and offsets are nonnegative. A mode without listed laws keeps its entry error, $q_m=r_m$. Entries take the maximum over their options (the floor and the incoming transitions), and design points take the minimum. This is the min-max Bellman operator $B$ of the min-max note on a graph alternating between the two kinds of vertex.

A *static design* $\tau$ fixes one option at every design point. The operator $B_\tau$ keeps the maxima at the entries, and its least fixed point is the least radius of that design under **every** switching sequence. The [least-radius note](least-radius.md) computes it in strongly polynomial time, with worst-case executions. A *switching rule* $\sigma$ fixes one entry option at every mode, and $B_{\sigma,\tau}$ fixes both.

## Condition (K) for affine laws

Condition (K) of the min-max note asks that every simple cycle composite $h$ satisfy $h(0)>0$ or $h(y)<y$ for all $y>0$. For affine maps this says that **every closed walk whose offsets are all zero has gain product below one**. It does not depend on the base, and a law of gain zero never violates it ([Lemma A(1)](radius-germs.md)). A violation is a loop of pure relabelings or amplifications with no additive error. It makes $0$ and some positive radius both self-consistent: a fallback $D$ together with a zero-offset law of gain $2$ fixes both $0$ and $D$, as in counterexample C3 of the min-max note. `min_max_networks.condition_k` decides (K) by multiplicative Bellman–Ford in $O(nm)$ operations.

## Results

**Theorem D.** Assume (K).

1. There is at most one finite equilibrium, a finite fixed point of $B$, and when it exists it is $\operatorname{lfp}B$.
2. $\operatorname{lfp}B=\min_\tau\operatorname{lfp}B_\tau$ pointwise. Every design $\tau^*$ tight at the equilibrium $y$ attains the minimum at every vertex at once, $\operatorname{lfp}B_{\tau^*}=y$. No mode trades against another: the best static design for one mode is best for all.
3. If $\sigma^*$ is a switching rule tight at $y$, then $(\sigma^*,\tau^*)$ is a saddle pair: $\operatorname{lfp}B_{\sigma,\tau^*}\le y\le\operatorname{lfp}B_{\sigma^*,\tau}$ for every switching rule $\sigma$ and every design $\tau$.
4. If there is no finite equilibrium, the solver returns a switching rule $\sigma$ and a *trap* $I$ such that every static design is unbounded on $I$.

*Proof.* (1) and (3) are the Corollary of Theorem U and the saddle-point statement of the min-max note. For (2), $B\le B_\tau$ gives $\operatorname{lfp}B\le\operatorname{lfp}B_\tau$ for every $\tau$, and $B_{\tau^*}(y)=B(y)=y$ gives $\operatorname{lfp}B_{\tau^*}\le y=\operatorname{lfp}B$.

For (4), the trap satisfies three conditions, which are checked edge by edge.

- Every entry $v\in I$ follows its rule $\sigma(v)$, a transition from $I$ with positive gain.
- Every design point in $I$ has no fallback, and all its laws read entries in $I$ with positive gain.
- A gauge $g>0$ on $I$ satisfies $a_eg_u\ge g_v$ on these edges, so every closed walk inside $I$ has gain product at least one.

Fix any design $\tau$. Following the functional graph of $(\sigma,\tau)$ backwards from $v\in I$ stays in $I$, so it ends in a simple cycle inside $I$ of gain product at least one. By (K) and Lemma A(1) that cycle has a positive offset at every base. Its composite then satisfies $h(y)>y$ for every finite $y$, so its least fixed point is $\infty$, which propagates to $v$ along transitions and laws of positive gain. Hence $\operatorname{lfp}B_\tau\ge\operatorname{lfp}B_{\sigma,\tau}=\infty$ on $I$. The finite-start pass of the min-max solver returns exactly such a set for the switching rule it is evaluating. Its unmarked vertices are those where $\operatorname{lfp}B_\sigma=\infty$, every remaining option is affine with positive gain, and no cycle of product below one remains. That last fact is why min-product Bellman–Ford finds the gauge. $\square$

Without (K) the identity $\operatorname{lfp}B=\min_\tau\operatorname{lfp}B_\tau$, with one design attaining it, still holds by Tarski's theorem, but $\operatorname{lfp}B$ need not be the only equilibrium, and the solver does not apply. The tool then reports the violating closed walk.

**Certificates.** For an equilibrium, the tool also solves $B_{\tau^*}$ with the strongly polynomial least-radius solver and asserts that it equals $y$. Every switching sequence therefore stays within $y$ under $\tau^*$, and the least-radius note supplies the worst-case executions. The lower bound is the switching rule $\sigma^*$. The equilibrium $y$ is a finite fixed point of the min-only operator $B_{\sigma^*}$, which satisfies (K), so by Theorem U it lies below $\operatorname{lfp}B_{\sigma^*,\tau}$ for every design $\tau$. For unboundedness, the certificate is $(\sigma,I,g)$ above.

## How hard is the finiteness question

"Does some static design keep every radius finite?" is the question "is $\operatorname{lfp}B$ finite at every vertex?", by the identity in (2). Section 4 of the min-max note relates it to mean-payoff games. Its results apply here as follows.

- **Mean-payoff games reduce to it.** Results A1 and Lemma G there turn the question "does Min win at $t$?" of a mean-payoff game into "is $\operatorname{lfp}B$ finite at every vertex?" for a min-max network with maps $y\mapsto gy+1$, $g>0$, of polynomial size. Instances here alternate between entries and design points. A game becomes alternating if each move between two vertices of the same player is routed through a new vertex of the other player that has that single move, with weight $0$. This keeps the sign of every cycle weight, so it keeps the winners, and it at most doubles cycle lengths, which A1's construction allows since it takes the game as given. Unused entries take floor $0$, and unused design points take a fallback $0$. So deciding whether some static design keeps every radius finite is at least as hard as solving mean-payoff games.
- **It reduces to mean-payoff games for positive data.** Result A2 there covers min-max affine networks whose gains and offsets are all positive rationals, so this direction holds for such instances. Instances with zero gains, zero offsets, floors or fallbacks are outside A2 as stated, and no reduction is claimed for them here.

Consequently no polynomial bound is claimed for the nested strategy iteration. One is not expected without a polynomial algorithm for mean-payoff games. The one-player cases are easy. A fixed design is the strongly polynomial least-radius computation. A mode set where every entry has a single option is a min-only system, whose finite fixed point, unique under (K), is a greatest TVPI solution computable in strongly polynomial time.

## Example

`python3 design_switching.py` prints three cases.

- **Observer or sensor.** Modes `cruise` (floor $1/2$) and `dock` have transitions $\mathit{cruise}\to\mathit{dock}: 2q+1$, $\mathit{dock}\to\mathit{cruise}: q/2+1/2$ and $\mathit{dock}\to\mathit{dock}: q+1$. Cruise can run an observer $q=r_{\mathit{cruise}}/2+1/4$ or a sensor reading dock, $q=r_{\mathit{dock}}/8+1$. Dock can run an observer $q=3r_{\mathit{dock}}/4$ or reset to the bound $2$. The equilibrium has entry radii $3/2$ at cruise and $3$ at dock, with designed radii $1$ and $2$. It is attained by the observer at cruise and the reset at dock at both modes simultaneously. Every other design has dock radius $4$. The saddle switching rule enters cruise from dock and dock through its own loop. The loop is tied there with the entry from cruise, since $q_{\mathit{dock}}+1=3=2q_{\mathit{cruise}}+1$.
- **No design keeps the error bounded.** Modes $p$ and $q$ have transitions $p\to q: 2q_p+1$ and $q\to p: q_q+1/2$, and $q$ chooses between keeping its error and a cross law $q_q=3r_p/2$. Every design contains an amplifying closed walk with a positive offset. The certificate is the switching rule ($p$ entered from $q$, $q$ from $p$) and the trap of all four vertices, with gauge $1$.
- **Neutral loop.** One mode whose transition to itself has gain one and offset zero, with no design choice, violates (K). Every radius is an equilibrium.

## Run and check

```sh
python3 design_switching.py
python3 design_switching.py instance.json
python3 design_switching_check.py            # about 20 s
python3 design_switching_check.py --quick    # about 4 s
```

An instance lists `modes`, `floors`, `transitions` (`source`, `target`, `gain`, `offset`) and `designs`, a list of options per mode: laws with `reads`, `gain` and `offset`, or `{"fallback": D}`. The output is the status (`equilibrium`, `unbounded for every design`, or `condition (K) fails` with the closed walk) and either each mode's entry and designed radius, optimal law and worst entry, or the trap with its switching rule and gauge. [Implementation](design_switching.py), [checker](design_switching_check.py).

The checker builds the entry and design vertices itself and never calls the min-max solver.

- **Designs.** It enumerates every static design and solves each design's max-only network by the policy iteration of [max_coupled_networks.py](../../RiccatiFiltering/algorithms/max_coupled_networks.py). It takes the pointwise minimum and confirms that a single design attains it everywhere.
- **Condition (K).** It decides (K) by brute force over every simple cycle from every base.
- **Equilibria.** The tool's equilibrium must equal the minimum, and its design must attain it. Every switching rule against the design, and every design against the switching rule, is evaluated on its functional graph with the checker's own affine arithmetic. None may beat the saddle.
- **Unboundedness.** Every design must be infinite on the trap, and the trap conditions and gauge inequalities are verified edge by edge.
- **Instances.** Random instances with up to 3 modes, 4 transitions and 3 options per design point, with zero gains, zero offsets and fallbacks, plus loops where a design point chooses between an expanding and a contracting law, which defeats descent from the wrong start.
- **Broken variants.** Three must be caught: the inner descent started from the all-constant strategy, a myopic design that picks each law by its value at the floors, and a trap computed for one design instead of the best response.

One run printed:

```text
Checked in 19.0s:
  (K) fails: 177
  designs enumerated: 5554
  equilibria: 1253
  equilibria with several optimal designs: 205
  saddle deviations (design): 5120
  saddle deviations (switching): 5153
  unbounded for every design: 223
  mutant caught: naive inner: 435
  mutant caught: greedy: 619
  mutant caught: one design trap: 23
All checks passed.
```

## Related work and formalization

The solver, the uniqueness theorem, the saddle point and the mean-payoff equivalence are those of the [min-max note](../../RiccatiFiltering/algorithms/min-max-networks.md), with its references to Gawlitza and Seidl, Cochet-Terrasson, Gaubert and Gunawardena, and Zwick and Paterson. What is added here is the domain model, in which design points are minimizing vertices and mode entries maximizing ones. Also added are the observation that one static design is optimal at every mode at once, the trap certificate with its gauge, the alternating form of the hardness reduction, and an exhaustive check on random instances. No source in the control literature was checked for this formulation. The uniqueness comparison, the saddle point and the outer strategy iteration are formalized ([`Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq`](../../../Maths/Networks/MinMaxBellman.lean), [`Maths.Transport.IsConcaveOnFinite.lfp_strategyPairBellmanOrderHom_saddlePoint`](../../../Maths/Networks/MinMaxDuality.lean), [`Maths.Transport.IsConcaveOnFinite.maxStrategyMinMaxIterate_eq_lfp`](../../../Maths/Networks/StrategyIteration/MaxStrategyIteration.lean)). The trap certificate is not.

**Status.** Static design is part of [result 14](../../../RESULTS.md#result-14) of the results list, whose main part is in the [least-radius note](least-radius.md#formalization). **[proof + check](../../../RESULTS.md#status-tags)** for static design against adversarial switching, Theorem D with its trap certificate: the checker above enumerates every static design, evaluates every deviation from the saddle, verifies every trap edge by edge, and requires three broken variants to fail. **Lean** for the uniqueness comparison, the saddle point and the outer strategy iteration, the declarations above.
