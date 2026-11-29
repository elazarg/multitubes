# One-pass one-sided germs of parametric closures

Let the edge maps of a transition graph depend on a scalar parameter $\theta$, such as a gain, a delay or a budget being tuned. The path closure $z_v(\theta)$ is the largest value that reaches mode $v$ along any walk. A single label-setting or label-correcting pass at a fixed $\theta_0$ can carry truncated Taylor jets $(z,z',\ldots,z^{(k)}/k!)$ instead of values. Jets are composed by the chain rule and compared lexicographically, largest first. Under the hypotheses below, the pass returns the one-sided Taylor coefficients of $z_v$ at $\theta_0$ up to order $k$. Without them it can terminate and return the wrong germ, even when every function involved is a polynomial and the closure is bounded and Lipschitz.

The [feedback-margin forward pass](README.md) is the case $k=1$ on the left side with affine edge maps. It uses the key $(z,-p)$, largest value first and then smallest slope among ties. This note covers every order, monotone nonlinear rational edge maps, and both sides. It also states exactly which cycle conditions the general version needs.

## Setting

Take a finite directed multigraph with $n$ vertices and $m$ edges. An edge $e:u\to v$ carries a map $f_e(x,\theta)$, and a seeded vertex $s$ carries $\sigma_s(\theta)$. A walk $P$ from a seeded vertex $s$ along $e_1,\ldots,e_\ell$ has the value $g_P(\theta)=f_{e_\ell}(\cdots f_{e_1}(\sigma_s(\theta),\theta)\cdots,\theta)$, and
$$
z_v(\theta)=\sup_{P\text{ ends at }v} g_P(\theta).
$$
This is the path closure of the seeds, which is the least lax section above them when the maps are monotone. Fix $\theta_0$, $\varepsilon>0$ and the right neighbourhood $I=[\theta_0,\theta_0+\varepsilon)$. A function $\varphi$ has *right $k$-germ* $c=(c_0,\ldots,c_k)$ when $\varphi(\theta_0+h)=\sum_j c_jh^j+o(h^k)$ as $h\downarrow0$. The *jet transport* of an edge is the map $\Phi_e:\mathbb R^{k+1}\to\mathbb R^{k+1}$ sending $a$ to the right $k$-germ of $h\mapsto f_e(\sum_j a_jh^j,\theta_0+h)$. Order $\mathbb R^{k+1}$ lexicographically.

The hypotheses are as follows.

- **(R) Regularity.** Each $\sigma_s$ is $C^k$ near $\theta_0$. Each $f_e$ is $C^k$ on an open set containing $(g_P(\theta_0),\theta_0)$ for every walk $P$ into the tail of $e$. Rational maps whose denominators do not vanish at those points satisfy this.
- **(M) Monotonicity.** For $\theta\in I$, $f_e(\cdot,\theta)$ is nondecreasing on an interval containing $g_P(\theta)$ for every walk $P$ into the tail of $e$.
- **(F) Finite support.** A finite set $W$ of walks satisfies $z_v(\theta)=\max_{P\in W,\,P\to v}g_P(\theta)$ for every $\theta\in I$ and every reached $v$.

Two checkable conditions imply (F) under (M).

- **(N) Non-improving cycles on $I$.** For $\theta\in I$, every simple cycle $C$ based at $u$ satisfies $f_C(y,\theta)\le y$ for each value $y=g_Q(\theta)$ of a walk $Q$ into $u$.
- **(K) Non-improving edges on $I$.** For $\theta\in I$, every edge satisfies $f_e(y,\theta)\le y$ at the values arriving at its tail. This is the max-form of Knuth's superior-function condition, and it implies (N).

## Theorem

1. Under (R) and (F), each reached $z_v$ has a right $k$-germ. It equals
   $$
   \max_{\mathrm{lex}}\{\Phi_P(J\sigma_s):P\in W\}
   =\sup_{\mathrm{lex}}\{\Phi_P(J\sigma_s):P\text{ any walk to }v\},
   $$
   and the supremum is attained. Here $J$ is the right $k$-germ and $\Phi_P$ composes the jet transports along $P$. Monotonicity is not needed for this identity.
2. Under (R) and (M), each $\Phi_e$ is nondecreasing on the jets of walks into its tail. Consequently, any label-correcting pass that stops with no strict improvement returns $S_v=\sup_{\mathrm{lex}}\Phi_P(J\sigma)$, and that supremum is attained. Under (F), Bellman–Ford rounds stop after at most $\ell+1$ rounds, where $\ell$ is the longest walk in $W$.
3. Hence, under (R), (M) and (F), the pass returns the right $k$-germ of every $z_v$.
   - On an acyclic graph, (F) is automatic, and one topological pass suffices.
   - Under (N), $W$ can be the simple paths, and label correction stabilizes within $n$ rounds.
   - Under (K), Dijkstra on jets, popping the lexicographically largest label, settles each vertex once. Ties need no special treatment.
4. The left germ is the right germ of $\theta\mapsto z(\theta_0-\theta)$. All hypotheses are taken on $(\theta_0-\varepsilon,\theta_0]$. The comparison becomes the *alternating* order $(c_0,-c_1,c_2,-c_3,\ldots)$, which is not the reverse of the lexicographic order.

Strict monotonicity in $x$ is never used. It would not help either. For example, $x\mapsto x^3$ is strictly increasing, yet its jet transport at $x_0=0$ sends the distinct jets of $h$ and $2h$ to the same 2-jet.

## Proof

**Lemma (eventual comparison).** Suppose $\varphi,\psi$ have right $k$-germs $a<_{\mathrm{lex}}b$, first differing at index $j$. Then $\psi-\varphi=(b_j-a_j)h^j+o(h^j)>0$ on some $(\theta_0,\theta_0+\delta)$. Contrapositively, if $\varphi\le\psi$ near the right of $\theta_0$, then $a\le_{\mathrm{lex}}b$. If $a=b$, then $\psi-\varphi=o(h^k)$.

**Chain rule.** Under (R), the right $k$-germ of $f(\varphi(\theta),\theta)$ depends only on that of $\varphi$, by Faà di Bruno's formula, and equals $\Phi(J\varphi)$. Induction along a walk gives $Jg_P=\Phi_P(J\sigma_s)$.

**Part 1.** Choose $P^\ast\in W$ with lexicographically largest jet. By the lemma, a $P\in W$ with a smaller jet satisfies $g_P<g_{P^\ast}$ near $\theta_0^+$, and one with an equal jet satisfies $g_P-g_{P^\ast}=o(h^k)$. Thus $0\le z_v-g_{P^\ast}=o(h^k)$, and $Jz_v=Jg_{P^\ast}$. Every walk $P'$ satisfies $g_{P'}\le z_v$ on $I$, so the lemma gives $Jg_{P'}\le_{\mathrm{lex}}Jz_v$.

**Part 2.** Let $a=Jg_P<_{\mathrm{lex}}b=Jg_Q$ be the jets of two walks into $u$. By the lemma, $g_P<g_Q$ on some $(\theta_0,\theta_0+\delta)$, so (M) gives $f_e(g_P,\theta)\le f_e(g_Q,\theta)$ there, and the lemma gives $\Phi_e(a)\le\Phi_e(b)$. Equal jets have equal images. Labels are always jets of walks, so they are bounded by $S$. A stopped labelling satisfies $L_v\ge J\sigma_v$ and $L_v\ge\Phi_e(L_u)$. Induction on walk length with monotonicity gives $\Phi_P(J\sigma)\le L_v$, hence $L=S$. After $r$ in-place rounds, each label dominates every walk of length at most $r$. Under (F), part 1 gives a maximizing walk of length at most $\ell$.

**Part 3.** For (N), fix $\theta\in I$ and a walk with a repeated vertex. Its innermost repetition is a simple cycle entered with value $y$ and left with $f_C(y,\theta)\le y$. By (M), the rest of the walk does not decrease when the cycle is removed. Repeating this ends at a simple path, so $W$ can consist of the finitely many simple paths. Under (K), the lemma gives $\Phi_e(a)\le a$ for arriving jets. Suppose $u$ is popped with $L_u<S_u$. Take a maximizing path, and let $y$ be its first unsettled vertex. By induction, its settled predecessor carried the correct prefix jet. So $L_y$ is at least the prefix jet at $y$. Because the remaining edges are non-improving and monotone, that prefix jet is at least $S_u$, which exceeds $L_u$. This contradicts the choice of $u$ as the largest label.

**Part 4.** $z(\theta_0-h)=\sum_jc_j(-h)^j+o(h^k)$, and the left neighbourhood corresponds to $h\downarrow0$. The implementation substitutes $h\mapsto-h$ in all inputs, runs the right pass, and negates the odd coefficients.

## Counterexamples delimiting the hypotheses

In each example $\theta_0=0$ and there is one vertex with a self-loop and seed $0$, unless stated otherwise. All are checked by the companion script.

1. **Nonmonotone edge, so (M) fails.** Seeds $\theta$ and $-\theta$ enter vertex 2, and the edge $2\to3$ is $x\mapsto-x$. The pass keeps $(0,1)$ at vertex 2 and reports $(0,-1)$ at vertex 3, but $z_3=|\theta|$ has right germ $(0,1)$. Part 1 still holds, since the supremum over walk jets is $(0,1)$. What fails is keeping one label per vertex.
2. **Tight at $\theta_0$, improving on $I$: $x\mapsto x+\theta$.** The loop is non-improving at $\theta_0$ for *every* $y$, but $z=+\infty$ on $(0,\infty)$. So (N) must hold on a one-sided neighbourhood, not merely at $\theta_0$. The pass detects this at order 1, because the loop raises the jet $(0,0)$ to $(0,1)$.
3. **Improvement invisible below the truncation order: $x\mapsto x+\theta^3$.** At orders 0 to 2, every walk has the jet $0$. The pass stops at once with $(0,0,0)$, although $z=+\infty$ for $\theta>0$. Termination therefore certifies nothing. At order 3 the improving loop is detected.
4. **Bounded and Lipschitz, with the wrong slope: $x\mapsto x+(\theta-x)^3$.** For $|\theta|<1/2$, all walk values lie between $0$ and $\theta$, where $\partial_xf=1-3(\theta-x)^2>0$, so (M) holds. For $\theta>0$, the gap $d=\theta-x$ obeys $d\mapsto d-d^3$, so the walk values increase to $\theta$ without reaching it. For $\theta<0$ they decrease from $0$. Hence $z(\theta)=\max(\theta,0)$, with right germ $(0,1,0,\ldots)$. Every walk value is $n\theta^3+O(\theta^5)$, with zero slope. At orders 1 and 2 the pass returns $(0,0)$ and $(0,0,0)$. At order 3 or higher it never stops. This is Danskin's interchange failing for an index set whose supremum is not attained. The left germ $0$ is computed correctly, since there the loop is non-improving.
5. **A moving fixed point: $x\mapsto(1-\theta)x+\theta$.** The loop gain is $1$ at $\theta_0$. For $\theta\in(0,1]$ the fixed point is $1$, and the iterates from $0$ increase to it. So $z(0)=0$ but $z\to1$ from the right, and no germ of the walk values reaches $1$. The pass silently returns $0$ at order 0 and detects an improving jet at order 1.
6. **Unattained limit without a parameter: $x\mapsto(x+1)/2$.** $z\equiv1$ is the limit of $1-2^{-n}$. The loop improves every $y<1$, so (N) fails and no finite $W$ exists. Label correction never stops.
7. **Left germ.** Two parallel edges $x\mapsto x\pm\theta^2$ give the right germs $(0,0,\pm1)$. On the left, $z=\theta^2$, but reversing the lexicographic order would choose $(0,0,-1)$. The alternating order chooses $(0,0,1)$. At $k=1$ the alternating order is the feedback-margin rule: largest value first, then smallest slope.
8. **One-sidedness: $x\mapsto x-\theta$.** On the right, (K) holds and Dijkstra returns $z=0$. On the left, the loop improves and $z=+\infty$. The Dijkstra implementation reports the strictly improving jet.

Examples 3 to 5 show that a jet-level check, that no cycle strictly improves a jet of order $k$, is necessary but not sufficient. The implementation raises on a strict jet improvement, and a silent finish does not certify (F).

**A self-certifying special case.** Suppose every edge is a translation $x\mapsto x+w_e(\theta)$ by a polynomial of degree at most $D$. Run the pass at order at least $D$. A jet is then the entire polynomial, and the jets form the lexicographically ordered group $(\mathbb R^{D+1},+)$. Bellman–Ford stops within $n$ rounds exactly when no reachable cycle weight is lexicographically positive. A polynomial cycle weight that is lexicographically nonpositive is $\le0$ on a right neighbourhood. So termination certifies (N), and the opposite outcome certifies $z=+\infty$ just to the right of $\theta_0$. The same argument applies to analytic weights whenever the order bounds the vanishing order of every nonzero cycle weight.

## Complexity

Write $d_e$ for the larger $x$-degree of the numerator and denominator of $f_e$. One scan evaluates both by Horner's rule on truncated series and divides once. This takes $O(d_ek^2)$ rational operations, after a one-time shift of each coefficient polynomial to $h=\theta-\theta_0$. A comparison takes $O(k)$ operations. The cost of one pass is as follows.

| Pass | Rational operations |
| --- | --- |
| Topological | $O(n+k^2\sum_e d_e)$ |
| Dijkstra, binary heap | $O(k^2\sum_e d_e+mk\log n)$ |
| Label correction, at most $n$ rounds | $O(nk^2\sum_e d_e)$ |

The prototype uses lazy deletion in its heap. With edge maps affine in $x$, jet coefficients along simple paths have bit size polynomial in $n$, $k$ and the input size. Nonlinear maps can square bit sizes at each edge. The values themselves already do this, as in $x\mapsto x^2$ iterated, so no pass on exact values avoids it.

## Relation to known work

- [Knuth (1977)](https://doi.org/10.1016/0020-0190(77)90002-3) generalizes Dijkstra's algorithm to grammars whose rules are superior functions. Condition (K) is the one-sided maximization form of that condition, read in the lexicographic order on jets.
- [Mohri (2002)](https://cs.nyu.edu/~mohri/pub/jalc.pdf) gives a generic semiring shortest-distance framework. The translation case above is an instance over an ordered group. General monotone nonlinear jet transports compose but do not distribute, so they fall outside a semiring.
- [Karp and Orlin (1981)](https://dspace.mit.edu/handle/1721.1/5180) compute the whole piecewise-linear profile of shortest paths whose weights are linear in a parameter. The pass here is local at one $\theta_0$. In exchange, it allows nonlinear parameter dependence and monotone nonlinear edge maps, and it gives higher-order coefficients.
- [Danskin's theorem](https://en.wikipedia.org/wiki/Danskin%27s_theorem) gives the first-order directional derivative of a maximum over a compact index set as the maximum over the active set. Part 1 is the elementary higher-order, finite-index analogue with a lexicographic tie-break. Example 4 shows the interchange failing when the supremum over walks is not attained.
- [Nesterov's lexicographic differentiation (2005)](https://doi.org/10.1007/s10107-005-0633-0) defines first-order generalized derivatives of nonsmooth functions, including maxima, through successive directional derivatives along a basis, with an exact chain rule. It does not address higher one-sided Taylor coefficients of graph closures.
- Forward propagation of truncated univariate Taylor series is the standard Taylor mode of algorithmic differentiation, as in [Griewank, Utke and Walther (2000)](https://doi.org/10.1090/S0025-5718-00-01120-0) and the 2008 Griewank–Walther book *Evaluating Derivatives*. The jet transport $\Phi_e$ is exactly this arithmetic.

The searches did not locate a source that runs Dijkstra or Bellman–Ford over lexicographically ordered Taylor jets of arbitrary order through monotone nonlinear edge maps. Nor did they locate one stating the hypotheses (F), (N) and (K) and the counterexamples above. Within the sources surveyed, the general jet version is unreferenced. Part 1 is elementary, but no source was verified for its higher-order form.

## Implementation and check

[parametric_germs.py](parametric_germs.py) uses exact `Fraction` arithmetic with edge maps $P(x,\theta)/Q(x,\theta)$. `germs(network, order, theta0, side, method)` offers the methods `topological`, `dijkstra`, and `label-correcting`. The `dijkstra` method raises `NotSuperiorError` on a strictly improving jet. The `label-correcting` method raises `NonTerminationError` if round $n$, or `max_rounds`, still improves. Results are the one-sided coefficients $c_j$ in $\theta-\theta_0$, and `derivatives(v)` returns $j!\,c_j$. `witness` recovers a walk attaining a label. Run `python3 parametric_germs.py` for three branches agreeing to second order, which the cubic coefficient separates differently on each side, and for example 4.

[parametric_germs_check.py](parametric_germs_check.py) is independent of the series code. It composes the exact rational function of $\theta$ along every walk. Acyclic instances use all paths, and cyclic instances use all walks of length at most $n+1$. It finds the walk maximal on $(0,\delta]$ or $[-\delta,0)$ by exact evaluation, with $\delta$ below a root-free radius of every difference. It then differentiates that function by the quotient rule. Random instances mix affine, cubic and bump edges, have small integer coefficients that force ties up to high order, use $\theta_0\in\{0,\pm\tfrac12,\pm1\}$, and run at orders 1 to 3 on both sides. Cyclic instances use edges $x\mapsto x-\beta(\theta)$ and $x\mapsto x-\beta(\theta)-\gamma(\theta)/(1+x^2)$, with $\beta,\gamma\ge0$ near $\theta_0$, so that (K) holds on both sides. Instances are kept to at most 200 walks with at most two nonlinear edges on any walk. The script also checks the eight counterexamples. It exits with status 1 on any mismatch. A run over 260 seeded networks compares 2,128 acyclic and 1,612 cyclic vertex germs, enumerating 3,852 walks, and makes 15 fixed counterexample checks in about 6 seconds. Two deliberately broken variants of the pass are caught on 444 and 111 comparisons. One reverses the order on the left instead of alternating it, and the other compares values only.

## Formalization

**Status.** The one-player passes are part of [result 13](../../../RESULTS.md#result-13) of the results list, whose two-player part is in the [min-max sensitivity note](../../RiccatiFiltering/algorithms/minmax-sensitivity.md#formalization). **[Lean](../../../RESULTS.md#status-tags)**, with the declarations below, for the germ of a finite maximum, the lexicographic and alternating comparisons, monotone jet transport at every order, and germs at graph level on the right (statement 1, and the stable labelling of statement 2). **proof + check** for left germs at graph level (statement 4): the checker above compares the passes with every walk on 260 networks, on both sides and at orders 1 to 3, checks the eight counterexamples, and requires two broken variants to fail. **proof** for the round bounds of the passes and for (N) and (K) implying (F) (statements 2 and 3).

Statement 1, the lexicographic comparison on both sides, and monotonicity of jet transport at every order are formalized, with one-sided germs defined by little-o expansions and a bridge from one-sided `C^k` hypotheses ([`OneSidedGerm`](../../../Maths/Recursion/OneSidedGerm.lean): the germ of a finite maximum, `Maths.hasRightGerm_of_eventually_eq_sup'`; the comparisons, `Maths.HasRightGerm.eventually_lt` and `Maths.HasLeftGerm.eventually_lt`; monotone composition, `Maths.HasRightGerm.toLex_le_comp`). The order-`k` chain rule, the explicit jet transport of maps polynomial or rational in the state, and lex-monotonicity of jet transport for maps nondecreasing in the state are formalized too ([`HasRightGerm.comp_contDiffAt`, `jetComp`, `jetInv`, `monotone_jetComp`](../../../Maths/Recursion/GermComposition.lean)). At graph level, the germ of the closure under (F) is the lexicographic maximum of walk jets computed by iterated jet transport, and a stable labelling by walk jets is the germ ([`exists_hasRightGerm_closureValue`, `hasRightGerm_closureValue_of_stable`](../../../Maths/Multitubes/ParametricGerm.lean)). The explicit bivariate Faà di Bruno formula, the round bounds of the passes, (N) and (K) implying (F), and left germs at graph level are not.
