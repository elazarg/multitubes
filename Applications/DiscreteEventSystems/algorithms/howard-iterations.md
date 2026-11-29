# How many iterations does Howard's algorithm need?

The cycle time of the capstone's timed event graph is the maximum cycle mean of its delay matrix: the two-event network of the [dossier](../README.md) has cycle time $3$, attained by the self-loop of delay $3$. [`CertifiedSchedule`](../DiscreteEventSystems/CertifiedSchedule.lean) turns a maximizing closed walk into a certified schedule, but it does not say how to find one. The method used in practice is Howard's policy iteration, specialized to max-plus algebra by Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat (CCGMQ). It is observed to run in almost linear time. Its worst case is open. CCGMQ conjectured that the number of iterations is polynomial in the number of edges, and Hansen conjectured that it is at most the number of edges.

This note does five things.

1. It reproduces the known lower-bound family of Asadi, Chatterjee and de Raaij exactly.
2. It records a recent preprint's exponential lower bound for Howard's rule, confirms its counting lemma computationally and reproduces its iteration counts. The proofs are not verified here.
3. It gives a *gated* family on which every admissible run of the CCGMQ rule is forced and takes $6\cdot2^d+3$ iterations. This is checked for $d\le8$ and conjectured for all $d$.
4. It proves structural bounds that relate the iteration count to closed-walk creations and to the number of distinct cycle means.
5. It shows that Howard's algorithm on deterministic discounted problems is exactly the library's strategy iteration. Its bound by the number of strategies therefore cannot become polynomial, if the preprint is right.

None of this settles polynomiality of the CCGMQ rule.

## Setting

A graph has $N$ vertices, and every vertex has at least one outgoing *move* $v\to t$ with a rational weight. For a timed event graph with $x_k(v)=\max_e(x_{k-1}(u)+a_e)$, vertex $v$ has a move to each $u$ it depends on, with weight $a_e$. A *policy* $\pi$ picks one move per vertex. Following $\pi$ from $v$ reaches a closed walk, whose mean is $\eta_\pi(v)$. This is the gain of an average-reward Markov decision process, and its maximum over policies is the maximum cycle mean reachable from $v$. The *bias* satisfies $x_\pi(v)=w(v,\pi(v))-\eta_\pi(v)+x_\pi(\pi(v))$, and it is fixed on each closed walk of $\pi$ by a normalization at one of its vertices. The normalization sets $0$ at the least vertex (Howard; Zhong and Ye), keeps the previous bias at the least vertex (*inherit*), or keeps the previous bias at the vertex where a walk from the least unvisited vertex first repeats (CCGMQ, Algorithm 4.1). The *appraisal* of a move $v\to t$ of weight $w$ is $w-\eta(t)+x(t)$, and a policy's own moves have appraisal $x(v)$.

- **Rule L** (Hansen; rule (4.2) of Zhong and Ye). Every vertex maximizes $(\eta(t),\text{appraisal})$ lexicographically over its moves, keeping its move when that attains the maximum.
- **Rule C** (CCGMQ, Algorithm 4.3). Let $J$ be the set of vertices with a move to a target of larger mean. If $J\ne\varnothing$, a *gain step*: only the vertices of $J$ switch, each to some move of largest target mean. Otherwise a *bias step*: every vertex whose best appraisal among moves to targets of equal mean exceeds its bias switches to such a best move.

A step *creates* a closed walk when the new policy contains a closed walk that the old one does not. $m_c$ denotes the number of distinct means of simple cycles of the graph. Every value $\eta(v)$ is one of them.

## Known families, reproduced exactly

**Asadi, Chatterjee and de Raaij (UAI 2025).** On $2n$ vertices with weights of size $O(n^2)$, Howard's rule started at their policy $\pi_1$ visits $(n^2+7n-6)/2$ policies, which their Theorem 3.2 counts as iterations. That is $(n^2+7n-8)/2$ improvements. The checker reproduces this exactly for $n=2,\dots,15$, with the edge sets of their Section 4.1 read with $(t_i,t_j)$ for $j<i$ and a loop at each $t_i$. Those edge sets have $(5n^2+n)/2$ edges, not the $(3n^2+n)/2$ stated in the theorem. The family is quadratic, not exponential.

**Zhong and Ye (preprint).** *Policy Iteration Is Not Polynomial for Deterministic Markov Decision Processes: The Price of Algorithmic Anarchy*, [arXiv:2609.40147](https://arxiv.org/abs/2609.40147) (v1 30 September 2026, v3 25 November 2026), is treated here as a lead. Its proofs have not been verified. Its Theorem 5.1 gives deterministic average-reward instances with $N=44d$ vertices, at most four moves each and a strongly connected graph. With weights of $O(N)$ bits, Howard's rule (4.2) needs at least $6\cdot2^d-6$ iterations before any vertex attains its optimal mean. This refutes Hansen's conjecture of at most $M$ iterations on a graph with $M$ edges. Its Theorem 2.1 gives the same for discounted problems. Computationally, the checker confirms the following for $d=1,\dots,6$, and `--large` adds $d=7,8$.

- Lemma 5.2 holds: the policy after $3k-1$ improvements contains the encoded closed walk $C_k$, for $1\le k\le2^{d+1}-2$.
- No vertex attains its optimal mean before iteration $6\cdot2^d-6$.
- No step offers a tie between non-current maximizers, so the run does not depend on tie-breaking.
- Rule L takes $13,27,51,99,195,387,771,1542$ improvements for $d=1,\dots,8$. That is $6\cdot2^d+3$ for $2\le d\le7$, but not for $d=1$ or $d=8$. At $d=8$ the count exceeds $M=143d=1144$.

The CCGMQ rule behaves differently on the same instances. Choosing, in a gain step, the move of largest target mean with the best appraisal gives $14,27,51,99,195,388$ improvements for $d=1,\dots,6$. Choosing the first such move ends after $12,9,9,9,9,9$. CCGMQ allow any move of largest target mean, so this family does not decide their conjecture.

## A gated family with forced runs

In the Zhong–Ye family, replace the two moves $a_2,a_3$ of each vertex of the first group, which cross into the second group, by one move of weight $0$ into a private *gate* vertex that carries both. Every vertex then has at most one move into the other group. The result has $55d$ vertices, $154d$ moves, at most three moves per vertex, and $146d$ entries in its max-plus matrix. It is strongly connected.

**Checked ($d\le8$).** Along the CCGMQ run from the image of the start policy, every gain step offers each vertex of $J$ exactly one move of largest target mean. Every bias step offers each switching vertex exactly one best move. Every policy of the run has closed walks with pairwise distinct means. By Proposition N below, every admissible CCGMQ run is therefore the same run, whatever choices and normalization it uses. It takes $6\cdot2^d+3$ improvements for $2\le d\le8$, and $14$ for $d=1$. Rule L and the CCGMQ rule on the max-plus matrix give the same counts. The checker verifies $d\le5$, and `--large` verifies $d=6,7,8$.

**Conjecture.** For every $d\ge2$, every admissible CCGMQ run on the gated family takes $6\cdot2^d+3$ improvements. With $146d$ matrix entries, this would refute CCGMQ's conjecture that the number of iterations is polynomial in the number of edges.

## Structural results

**Lemma A (CCGMQ steps).** Under rule C:

1. A gain step creates no closed walk and strictly raises the mean of every vertex that switches.
2. A bias step keeps every mean, except on vertices that reach a closed walk it creates, where the mean strictly rises.
3. Means never decrease.

*Proof.* In a gain step the vertices of $J$ move to targets of strictly larger old mean, and the others keep moves whose targets have equal old mean. Along the new policy, old means are therefore nondecreasing, with a strict rise at each vertex of $J$. Around a new closed walk they would return to their start, so a new closed walk contains no vertex of $J$, and all its moves are old. So no closed walk is created. The new policy leads every vertex $v$ to an old closed walk, whose mean is its old mean, and that is at least the old mean of $v$'s new target. This gives (1) and (3) for gain steps. In a bias step every move of the new policy goes to a target of equal old mean $\eta$. A walk of the new policy reaches either an old closed walk, keeping the mean, or a new closed walk $C$. On $C$ the appraisals are at least the biases, strictly at the switched vertices, of which there is at least one. Summing around $C$, the biases cancel and give $\sum_Cw-|C|\eta>0$. So the mean of $C$ exceeds $\eta$. $\square$

For rule L, Zhong and Ye's Lemma 4.1 gives the same monotonicity: means never decrease, and where a mean is unchanged the bias does not decrease, strictly at switched vertices. Their proof of Theorem 6.2 shows that every $N$ consecutive steps create a closed walk. CCGMQ's inherited normalization gives the bias monotonicity for rule C. The checker tests both on random graphs.

**Theorem B.** Under rule C, a maximal run of steps that create no closed walk consists of gain steps followed by bias steps, each part of length at most $N-1$. So at most $2N-2$ consecutive steps create no closed walk.

*Proof.* A bias step that creates nothing keeps every mean by Lemma A, so $J$ stays empty and the next step is again a bias step. This gives the order. Now take $K$ consecutive steps of one kind that create nothing, with policies $\pi_0,\dots,\pi_K$. Every closed walk of $\pi_K$ lies in every $\pi_t$ with the same moves. So the means on it are constant, and so are the biases on it under each normalization. Let $P_t(v)$ be $\eta_t(v)$ for gain steps, and $x_t(v)$ for bias steps, where means are constant. Then $P_t\le P_K$ by monotonicity.

We show by induction on $\tau$: if $v$ reaches a closed walk of $\pi_K$ within $\tau$ moves of $\pi_K$, then $P_t(v)=P_K(v)$ for all $t\ge\tau$. For $\tau=0$ this was just shown. Otherwise let $u$ be the target of $\pi_K(v)$, so $P_t(u)=P_K(u)$ for $t\ge\tau-1$. In a gain step with $\eta_t(v)<\eta_K(v)=\eta_t(u)$, the vertex $v$ lies in $J_t$ and moves to a target of mean at least $\eta_K(v)$. By Lemma A, $\eta_{t+1}(v)\ge\eta_K(v)$. In a bias step, the move $\pi_K(v)$ has appraisal $w-\eta+x_t(u)=x_K(v)$. If $x_t(v)<x_K(v)$, then $v$ switches to an appraisal of at least $x_K(v)$, and bias monotonicity gives $x_{t+1}(v)\ge x_K(v)$. Either way $P_{t+1}(v)=P_K(v)$.

Every vertex reaches a closed walk of $\pi_K$ within $N-1$ moves, so $P_{N-1}=P_K$. If $K\ge N$, the step from $\pi_{N-1}$ to $\pi_N$ strictly raises $P$ at a switched vertex, which contradicts $P_N\le P_K$. $\square$

For rule L the bound is $N-1$ (Zhong and Ye). The checker also confirms on every run that gain steps never create closed walks.

**Theorem C (strongly connected graphs).** Under either rule on a strongly connected graph, the top mean $\mu_t=\max_v\eta_t(v)$ strictly increases within every $2N-1$ consecutive steps. Hence the number of iterations is less than $(2N-1)\,m_c$.

*Proof.* Suppose $\mu$ stays constant over $2N-1$ steps from $\pi_t$, and let $T_s=\{v:\eta_s(v)=\mu\}$. This set is nonempty and grows with $s$, since means do not decrease. Each step adds every vertex with a move into $T_s$. Under rule L the chosen move maximizes the target's mean first, so $\eta_{s+1}(v)\ge\max_a\eta_s(\text{target})$. Under rule C, while $T_s\ne V$ strong connectivity gives a vertex outside $T_s$ with a move into it. So $J_s\ne\varnothing$, the step is a gain step, and Lemma A applies to such a vertex. Since every vertex reaches $T_t$ within $N-1$ moves, all means equal $\mu$ after at most $N-1$ steps. Then at most $N-1$ further steps create nothing, by Theorem B for rule C (bias steps) and by Zhong and Ye for rule L. The next step creates a closed walk $C$. All means were $\mu$, so summing appraisals around $C$ gives a mean above $\mu$, and $\mu$ rises within $2N-1$ steps. The top mean takes at most $m_c$ values. So there are at most $(2N-1)(m_c-1)+2N-2$ steps. $\square$

**Theorem D (all graphs).** Under either rule, among any $N$ consecutive steps one raises the mean of some vertex. Hence the number of iterations is less than $N\,(N(m_c-1)+1)$.

*Proof.* For rule L, every $N$ consecutive steps create a closed walk, and a creating step raises the sum of the means on the new closed walk (Zhong and Ye, (6.12)). For rule C, a gain step raises every switched vertex's mean, and so does a bias step that creates a closed walk, by Lemma A. At most $N-1$ consecutive bias steps create nothing, by Theorem B. Each vertex's mean rises at most $m_c-1$ times, so at most $N(m_c-1)$ steps raise a mean. $\square$

The constant is $N$ for both rules. For rule C a bound of $2N-1$ steps follows from Theorem B alone, and Lemma A improves it to $N$, because gain steps always raise a mean. The checker confirms on every run that no $N$ consecutive steps leave all means unchanged.

**Corollary E (few weights).** If the weights take $d$ distinct values, a simple cycle's mean is $\sum_ic_iv_i/k$ with counts $c_i\ge0$ summing to $k\le N$. Hence $m_c\le\binom{N+d}{d}=O(N^d)$ for fixed $d$. Howard's algorithm then takes $O(N^{d+1})$ iterations on strongly connected graphs, by Theorem C, and $O(N^{d+2})$ in general, by Theorem D, under either rule.

**Corollary F.** A family on which either rule needs $e^{cN}$ iterations uses $\Omega(N/\log N)$ distinct weights. Indeed Theorem D and Corollary E give $e^{cN}<N^2\binom{N+d}{d}\le N^2(2N)^d$ for $d\le N$. The Zhong–Ye family uses $26d+4$ distinct weights on $44d$ vertices, $\Theta(N)$.

**Proposition N (normalization).** If every policy of a run has closed walks with pairwise distinct means, the run does not depend on the normalization of the bias.

*Proof.* Two normalizations differ by a constant on each *basin*, the set of vertices that reach a given closed walk of the policy. Every comparison either rule makes involves appraisals of targets of equal mean, possibly together with the current bias of a vertex of that same mean. When the closed walks have distinct means, vertices of equal mean lie in one basin, so each comparison is shifted by the same constant on both sides. The rules then choose the same policy, the means do not depend on the normalization, and induction gives the claim. $\square$

The hypothesis matters. On the checker's random graphs, the normalization changed the run in 26 of the 251 runs where some policy had two closed walks of equal mean.

**Proposition E (evaluation above the current iterate).** Consider a step that keeps every mean and creates no closed walk. Let $B(y)_v=w(v,\pi_{t+1}(v))-\eta(v)+y_{\pi_{t+1}(v)}$ on $[-\infty,\infty]^V$, whose edge maps are translations along the reversed moves. With the inherited normalization, Howard's new bias is `Maths.StrategyIteration.lfpAbove` of $B$ at the old bias $x_t$, the value above the current iterate used by the library's strategy iteration.

*Proof.* Since means are kept, every chosen move goes to a target of the vertex's own mean, and its appraisal is at least $x_t(v)$. So $x_t\le B(x_t)$. On each closed walk of $\pi_{t+1}$, which is old, the new bias equals $x_t$. A fixed point $y\ge x_t$ of $B$ differs from $x_t$ by a nonnegative constant on each closed walk, because the weights minus the mean sum to $0$ around it. Along the trees, the recurrence is monotone, so $y$ dominates the new bias, and the new bias dominates $x_t$. The new bias is therefore the least fixed point of $B$ above the post-fixed point $x_t$, which is `Maths.StrategyIteration.isLeast_lfpAbove`. $\square$

**Bridge B2 (discounted problems).** In a deterministic discounted problem, a move $v\to t$ has reward $r>0$, the rewards being shifted if necessary, and the discount is $\gamma\in(0,1)$. A policy's value solves $V(v)=r+\gamma V(t)$. Howard's rule switches a vertex to the first move maximizing $r+\gamma V(t)$ when its own move does not attain the maximum. Reverse every move into an edge $t\to v$ with the edge map $y\mapsto\gamma y+r$ on $[0,\infty]$, and take lower data $0$. Then Howard's run from any start policy is `Maths.Transport.maxStrategyIterate` with Howard's rule as the improvement rule.

*Proof.* Every option's value is at least $r>0$, above the lower data $0$, so a strategy of the maximizer that is tight at some family chooses a move at every vertex, every vertex having one. The strategies of the run, the start policy and then strategies tight at the current iterate, are therefore policies. The start $(\pi_0,V_{\pi_0})$ is a post-fixed point of the Bellman operator below its least fixed point, since $B_{\pi_0}\le B$. Howard's rule is tight at the current iterate. On each closed walk of a policy the holonomy is $y\mapsto\gamma^ky+c$ with $c>0$, whose fixed points are one finite point and $\infty$. The current iterate is post-fixed for the new strategy operator, so it lies below the finite point, and the value above it is the finite fixed point, which is $V_{\pi_{t+1}}$. $\square$

These transports satisfy every hypothesis of [`IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`](../../../Maths/Multitubes/MaxStrategyIteration.lean). The maps are affine, hence concave on finite values. Every closed walk's real holonomy is positive at $0$. The least lax majorant is finite since $\gamma<1$. The theorem bounds the run by the number of strategies, $\prod_v(1+\#\text{moves}(v))$, which is $3^N$ on the Zhong–Ye discounted instances with two moves per vertex. If Zhong and Ye's Theorem 2.1 holds, Howard's run there takes $\exp(\Omega(N))$ steps. The bound by the number of strategies then cannot be replaced by any polynomial in $N$ under these hypotheses. The checker's `--discounted` option builds the discounted instance for $d=3$, with $363$ vertices. It confirms their Lemma 3.1, under which policy $\pi[b]$ appears after $5\sum_i2^ib_i$ iterations, with $42\ge5(2^d-2)$ iterations in all. It also reruns the whole run through the least-fixed-point evaluation of [`max_coupled_networks.py`](../../RiccatiFiltering/algorithms/max_coupled_networks.py) and gets every policy and the final values exactly. Lemma 3.1 has also been confirmed for $d=4,5,6$ by runs of up to fifteen minutes that the checker does not repeat. The small iteration counts reported in the [Möbius network notes](../../RiccatiFiltering/algorithms/max-coupled-networks.md) are therefore observations, not worst-case guarantees. Their solver starts from the all-floor policy, and no lower bound is claimed for that start.

**Why the holonomy theory does not settle it.** Holonomy generation and Kleene domination bound the number of steps between closed-walk creations, as in Theorems B and D. The exponential behaviour of both families lies in the length of the chain of created closed walks, each with a strictly larger mean than the last. No statement about one closed walk at a time bounds that chain.

## Run the checks

```sh
python3 howard_iterations.py                         # the two-event network, then the families
python3 howard_iterations.py --family gated --size 5 --rule ccgmq --sub first --norm ccgmqwalk
python3 howard_iterations_check.py                   # about 35 s
python3 howard_iterations_check.py --quick           # about 13 s
python3 howard_iterations_check.py --large           # adds d = 7, 8 and gated d = 6..8, about 3 min
python3 howard_iterations_check.py --discounted      # adds the discounted family and bridge B2
```

A graph can also be given as JSON, `{"moves": [[[target, weight], ...], ...], "policy": [...]}`, through `--input`. Weights are integers or rational strings. [Implementation](howard_iterations.py), [checker](howard_iterations_check.py). The checker uses exact rationals throughout. Besides the families, it runs both rules under three normalizations on 600 random graphs with up to 8 vertices and on every $3\times3$ matrix with entries in $\{0,1\}$ from every start policy, and checks the following.

- Theorems B, C and D.
- That gain steps never create closed walks.
- The monotonicity of means and biases.
- Termination at the optimal means, compared with Karp's algorithm.
- Proposition N.

One run with `--discounted` printed:

```text
Asadi-Chatterjee-de Raaij, n = 2..15 (1.6 s): improvements [5, 11, 18, 26, 35, 45, 56, 68, 81, 95, 110, 126, 143, 161] = (n^2 + 7n - 8)/2, so (n^2 + 7n - 6)/2 policies including the first.
Zhong-Ye, d = 1..6 (12.2 s): Lemma 5.2 holds; rule lex takes [13, 27, 51, 99, 195, 387] improvements, with no tie and no vertex optimal before 6*2^d - 6; CCGMQ takes [14, 27, 51, 99, 195, 388] with the best-bias choice and [12, 9, 9, 9, 9, 9] with the first index.
Gated family, d = 1..5 (13.5 s): every admissible CCGMQ run is forced and takes [14, 27, 51, 99, 195] improvements; rule lex and the max-plus matrix agree.
Random graphs (7.2 s): Theorems B, C and D and monotonicity hold on 1200 runs and on all 27648 runs over 3 x 3 matrices with entries 0, 1; Proposition N holds, and normalizations changed the run in 26 of the 251 runs with equal closed-walk means in some policy.
Discounted Zhong-Ye, d = 3, 363 vertices (26.1 s): Lemma 3.1 holds, 42 iterations >= 5(2^d - 2); the least-fixed-point evaluation of max_coupled_networks.py reproduces every policy and the final values.
```

## Related work

- **Algorithms.** Howard introduced policy iteration (1960). CCGMQ specialized it to max-plus spectral problems and conjectured that "the worst case value of the number of iterations $N_H$ is polynomial in $E$". Hansen's thesis (2012, Conjecture 6.1.1) conjectures at most $M$ iterations on deterministic problems with $M$ moves. Hansen and Zwick (2010) attain $M-N+1$ iterations with exponentially large weights. Friedmann (2009) proved exponential lower bounds for strategy improvement on parity games.
- **Lower bounds.** Asadi, Chatterjee and de Raaij (UAI 2025, [arXiv:2506.12254](https://arxiv.org/abs/2506.12254)) give the quadratic family above. Zhong and Ye (preprint, arXiv:2609.40147) claim the exponential bounds above, and also that Dantzig's single-switch rule is strongly polynomial on deterministic average-reward problems (their Theorem 6.1). They also prove a bound of $O(N^32^b)$ for rule L with nonnegative integer weights below $2^b$ (Theorem 6.2). Their proof of Theorem 6.2 contains the bound of $N-1$ steps without creation for rule L.
- **The problems, not the rule.** OpenAI's 2026 preprints (a lead in [PRIOR_ART.md](../../../PRIOR_ART.md), proofs not verified here) claim strongly polynomial algorithms for linear programming and for turn-based mean-payoff and discounted games, and disprove the polynomial Hirsch conjecture, so that no pivot rule walking along polytope edges is polynomial in general. The lower bounds here concern Howard's rules, not the problems. Howard's rule also switches many moves at once, so it is not an edge walk, and the polytope result does not bear on it directly.
- **This note.** Theorems B, C and D, Corollaries E and F, Propositions N and E, bridge B2 and the gated family are unreferenced in the sources checked.

## Formalization

Strategy iteration with evaluation above the current iterate, and its termination within the number of strategies for concave networks, are formalized in [`MaxStrategyIteration`](../../../Maths/Multitubes/MaxStrategyIteration.lean) (`Maths.Transport.maxStrategyIterate`, `Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`) and [`StrategyIteration`](../../../Maths/Recursion/StrategyIteration.lean) (`Maths.StrategyIteration.lfpAbove`). The structural results for rule C are formalized for every admissible run. Policies are positional strategies, mean–bias pairs, appraisals and steps are defined as relations that admit every choice the rule allows, and a run inherits the bias on every closed walk a step keeps ([`Maths.HowardIteration.IsMeanBias`, `Maths.HowardIteration.appraisal`, `Maths.HowardIteration.IsMeanStep`, `Maths.HowardIteration.IsBiasStep`, `Maths.HowardIteration.CreatesClosedWalk`, `Maths.HowardIteration.InheritsBias`, `Maths.HowardIteration.IsRun`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). A normalization that keeps the bias at one vertex of each kept closed walk gives that inheritance, and the three normalizations of the Setting do ([`Maths.HowardIteration.inheritsBias_of_exists`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). Lemma A is formalized ([`Maths.HowardIteration.IsMeanStep.not_createsClosedWalk`, `Maths.HowardIteration.IsMeanStep.mean_lt_of_ne`, `Maths.HowardIteration.IsBiasStep.mean_eq_of_not_reachesCreatedClosedWalk`, `Maths.HowardIteration.IsBiasStep.mean_lt_of_reachesCreatedClosedWalk`, `Maths.HowardIteration.IsStep.mean_le`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). So are Proposition E, and through it the monotonicity of the bias for rule C ([`Maths.HowardIteration.biasOperator`, `Maths.HowardIteration.IsBiasStep.coe_bias_eq_lfpAbove`, `Maths.HowardIteration.IsBiasStep.bias_le`, `Maths.HowardIteration.IsBiasStep.appraisal_le_bias`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)), and Proposition N ([`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`, `Maths.HowardIteration.IsRun.of_hasDistinctCycleMeans`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). Theorems B, C and D and Corollaries E and F are formalized for rule C ([`Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`, `Maths.HowardIteration.IsRun.exists_forall_mean_lt`, `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`, `Maths.HowardIteration.IsRun.exists_mean_lt`, `Maths.HowardIteration.IsRun.lt_card_mul_ncard`, `Maths.HowardIteration.ncard_cycleMeans_le`, `Maths.HowardIteration.IsRun.lt_card_mul_choose`, `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_choose`, `Maths.HowardIteration.IsRun.lt_card_sq_mul_pow`](../../../Maths/Multitubes/MaxAffine/HowardBounds.lean)). These bounds count the means of the closed walks reached by plays of policies ([`Maths.HowardIteration.cycleMeans`](../../../Maths/Multitubes/MaxAffine/HowardBounds.lean)). Each is the mean of a simple cycle, so the bounds imply those stated with $m_c$, and that the two counts are equal is not formalized. Bridge B2 is formalized for every improvement rule tight at the current iterate. Howard's switch to the first maximizing move is one such rule and is not defined separately. A tight strategy chooses a move at every vertex, every iterate whose strategy is a policy is that policy's discounted value, and the run reaches the least lax majorant within the number of strategies ([`Maths.Transport.IsTightMaxStrategy.ne_none_of_reverseAffine`, `Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`, `Maths.Transport.maxStrategyIterate_reverseAffine_eq_leastLaxMajorant`](../../../Maths/Multitubes/DiscountedStrategyIteration.lean)). Rule L is not formalized, since its halves of Theorems B, C and D rest on Zhong and Ye's lemmas. Neither are the families, which are computational, nor the conjecture.
