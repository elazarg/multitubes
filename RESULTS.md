# Results

This file collects results that may interest readers who do not care about the library's unifying framework. Each statement is self-contained.

"New" means that a literature search did not find the result stated elsewhere. That is weaker than knowing it is new. [PRIOR_ART.md](PRIOR_ART.md) records, for every claim, the closest known result and the extra generality claimed.

This file is the single record of each result's status and of the Lean declarations it rests on. The Formalization section of the linked note gives the full detail. Each result has an anchor that does not depend on its title (`#result-1` to `#result-15`), and the other documents link to it instead of restating its status.

Some proofs were contributed by Codex, OpenAI's coding agent; those results say so.

## Status tags

Every Status below uses only these tags, each attached to the part of the result it covers.

- **Lean**: kernel-checked in this repository, with no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`. The Status names the main declarations, and the note's Formalization section lists the rest. A part tagged otherwise is not formalized.
- **proof + check**: a written proof in the linked note, not formalized, together with an independent exact or exhaustive computation in the repository that tests it. The computation is evidence at the sizes it runs, not a proof, and the Status says what it covers.
- **proof**: a written proof in the linked note, neither formalized nor tested by computation.
- **sketch**: an argument given in outline, with steps that are not written out in full. It is not a complete proof, and the Status names the steps.
- **conditional**: follows from the results here together with an external theorem, named where used, whose proof is not verified here.
- **lead**: an external claim, such as a preprint's theorem, whose proof is not verified here; reproduced computationally only where the Status says so. The survey in [PRIOR_ART.md](PRIOR_ART.md) uses its own markers for literature entries, and its **[lead]** also covers sources located but not yet read.

## Conventions

A **max-network** is a finite directed graph with $n$ vertices and $m$ edges, a nondecreasing map $f_e:[0,\infty]\to[0,\infty]$ on each edge $e:u\to v$, and a floor $\ell_v\ge0$ at each vertex. Its **least solution** is the least $x\in[0,\infty]^V$ with

$$
x_v=\max\Bigl(\ell_v,\ \max_{e:u\to v}f_e(x_u)\Bigr),
$$

equivalently the least $x$ with $x_v\ge\ell_v$ and $x_v\ge f_e(x_u)$ for every edge. In a **min-max network** some vertices take $\min(\mu_v,\min_ef_e(x_u))$ instead, with a ceiling $\mu_v\in[0,\infty]$. These are two-player games in which Max owns the first kind of vertex and Min the second.

A **nonnegative Möbius map** is $y\mapsto(ay+b)/(cy+d)$ with $a,b,c,d\ge0$ and $ad-bc\ge0$. Examples are the scalar Riccati recursion of a Kalman filter, Beverton–Holt population maps, and Bayes updates written in odds. Affine maps $y\mapsto gy+b$ are the case $c=0$, and their gains $g$ may exceed $1$. $L$ is the bit length of the rational data.

---

## Algebra

### <a id="result-1"></a>1. Fixed points of exact algebraic degree $2^k$

**Statement.** Let $f(y)=y(y+5)/(2y+1)$ and $g(y)=(y^2+4y+2)/(5(y+1))$. Both are concave, increasing self-maps of $[0,\infty)$ of the form $ay+b-c/(y+d)$. For every $k\ge1$, $H_k=g\circ f^{\circ(k-1)}$ has a unique positive fixed point, and its minimal polynomial over $\mathbb Q$ has degree exactly $2^k$.

Moreover, for $k$ maps $y\mapsto a_iy+b_i-c_i/(y+d_i)$ with indeterminate coefficients, the fixed-point polynomial of the composite has degree $2^k$ and is irreducible over $\mathbb Q(a_i,b_i,c_i,d_i)$.

*Proof idea.* Write $f^{\circ j}=A_j/B_j$. Modulo $5$, $A_j\equiv y^{2^j}$ and $A_j+B_j\equiv(y+1)^{2^j}$, so the fixed-point polynomial reduces to $2(y+1)^{2^k}-y^{2^k}$. That polynomial is irreducible over $\mathbb F_5$ because $T^{2^k}-2$ is.

**Why it may interest.** It is a clean irreducibility family for composites of *different* quadratic rational maps; the classical results (Odoni; Bousch; Morton) concern iterates of one map. It also gives a complexity consequence: a single cycle of $k$ edges, with constant-size concave data, has a least solution whose exact representation needs $2^k+1$ coefficients. So no exact algorithm for networks of degree-2 concave maps is polynomial in the bit model.

**Status.** **Lean** for both statements. $H_k$ has a unique positive fixed point (`Maths.QuadraticFixedPointDegree.existsUnique_fixedPoint`). The fixed-point polynomial has degree $2^k$ and is irreducible over $\mathbb Q$ (`Maths.QuadraticFixedPointDegree.natDegree_fixedPointPoly`, `Maths.QuadraticFixedPointDegree.irreducible_map_fixedPointPoly`), through its reduction modulo $5$ (`Maths.QuadraticFixedPointDegree.irreducible_X_pow_sub_two`, `Maths.QuadraticFixedPointDegree.irreducible_two_mul_X_add_one_pow_sub`), so the fixed point has degree $2^k$ (`Maths.QuadraticFixedPointDegree.natDegree_minpoly_fixedPoint`). The generic statement is `Maths.QuadraticFixedPointDegree.irreducible_genericFixedPointPoly`. The proof is by Codex. Exact computations also confirm the explicit family for $k\le7$ in the note's checker, and for $k\le8$ independently. **proof** for the passage from the generic statement to rational coefficients outside a thin set, by Hilbert's irreducibility theorem. Details: [piecewise-linear-networks.md](Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md), Proposition Q′.

---

## Algorithms and complexity

### <a id="result-2"></a>2. Strongly polynomial least solutions for nonlinear single-input constraints

**Statement.** For a max-network whose edge maps are nonnegative Möbius maps, possibly clamped, the least solution can be computed with $O(n^3(n+m)^2)$ exact arithmetic operations. The operations act on numbers $p+q\sqrt r$ with rationals of $O(nL)$ bits.

More generally, the method works for edge maps that are nondecreasing, continuous and subhomogeneous, meaning $f(\lambda y)\ge\lambda f(y)$ for $\lambda\le1$. It needs two parts:

- an exact test for "$x^*_v\le\xi$": after a positivity reduction, $n$ rounds of backward relaxation through the maps' upper inverses;
- Megiddo's parametric search over that test.

The mirror image computes greatest solutions of min-networks. Such a test exists exactly when every constraint is a maximum of single-variable maps. Constraints with sums or several inputs admit none.

**Why it may interest.** For affine maps this is the monotone two-variable-per-inequality (TVPI) case, already strongly polynomial (Megiddo; Cohen–Megiddo; Hochbaum–Naor). Möbius constraints have irrational optima and are not linear programs: their feasible regions are not convex. The concave-gain analogue for generalized flow was named open by Olver and Végh.

**Status.** **Lean** for the mathematics the algorithm rests on:

- the threshold property of subhomogeneous maps (`Maths.Subhomogeneous.IsSubhomogeneous.lt_apply_iff_lt_threshold`, `Maths.Subhomogeneous.IsSubhomogeneous.apply_threshold`);
- the decision theorem of the backward relaxation, for any transport with Galois-connected backward maps (`Maths.Transport.backwardRelaxation_eq_iInf`, `Maths.Transport.leastLaxMajorant_le_iff_backwardRelaxation`), and after the positivity reduction for subhomogeneous maps (`Maths.Transport.leastLaxMajorant_le_iff_of_isSubhomogeneous`);
- single-lasso generation with thresholds as seeds (`Maths.Transport.isGreatest_thresholdSeed`);
- the representation of every finite Möbius value through one simple cycle (`Maths.Transport.exists_lasso_of_isNonnegMobius`).

**proof + check** for the operation count, the bit sizes, the symbolic run of the parametric search, and the mirror image. The checker compares every least solution exactly with strategy iteration: 1,102 random networks, 600 clamped and 800 min-coupled in one recorded run. It asserts the $O(nL)$ bit bound and the form $p+q\sqrt r$ of every number on every solve, and requires two broken variants to fail. **proof** for the statement that such a test exists exactly when every constraint is a maximum of single-variable maps (Proposition P11 of the note); the checker replays its counterexample with a sum. The Lean part of this line is the separation of [result 3](#result-3). Details: [strongly-polynomial-networks.md](Applications/RiccatiFiltering/algorithms/strongly-polynomial-networks.md).

### <a id="result-3"></a>3. Where exact strong polynomiality stops

**Statement.**

- **Still strongly polynomial.** Max-networks of concave piecewise-linear maps (minima of nonnegative lines, rational output), of minima of Möbius maps, and of piecewise-Möbius maps with rational breakpoints.
- **Min vertices with one source.** In a min-max network of affine maps, a minimizing vertex whose inputs inside its strongly connected component come from a single source keeps the problem strongly polynomial.
- **Min vertices with two sources.** A second source makes deciding finiteness as hard as mean-payoff games.
- **The dividing fact.** In a one-player network the map from floors to the least solution preserves componentwise maxima. A two-input minimum does not.
- **Outside the bit model:**
  - monomial maps $cy^p$ give least solutions such as $2^{2^L}$;
  - $a\log(1+ky)+b$ and $A(1-e^{-ky})+b$ have only transcendental positive fixed points, by Hermite–Lindemann;
  - degree-2 rational maps give algebraic degree $2^k$ ([result 1](#result-1)).

**Status.** **Lean** for:

- the dividing fact (`Maths.Transport.lfp_bellmanOrderHom_sup`, `Maths.Transport.exists_lfp_minMaxBellmanOrderHom_sup_ne`);
- the single-source reduction when every minimizing vertex has a single source, as an equality of the min-max operator with a max-only operator whose option meets are concave piecewise linear (`Maths.Transport.bellman_singleSourceReduction`, `Maths.Transport.leastLaxMajorant_singleSourceReduction`, `Maths.Transport.minOptionMap_eq_ofPieces`);
- the closure of concave piecewise-linear maps under composition, with their subhomogeneity and upper adjoints (`Maths.ConcavePiecewiseLinear.ofPieces_compPieces`, `Maths.ConcavePiecewiseLinear.exists_ofPieces_eq_comp_card_le`, `Maths.ConcavePiecewiseLinear.isSubhomogeneous_ofPieces`, `Maths.ConcavePiecewiseLinear.upperAdjoint_ofPieces`);
- the monomial blow-up (`Maths.MonomialMap.lfp_blowUpLoop`).

**proof + check** for the strong polynomiality of each family with its operation and bit counts, for the single-source class component by component, and for the hardness and equivalence with two sources. The checker compares 1,100 piecewise-linear networks exactly with three independent ground truths, and 900 networks of the two Möbius families and 200 mixed networks with brute force. It compares 871 single-source min-max networks with brute force over the minimizer's strategies, tests join preservation on 600 networks, checks the mean-payoff encodings and their binarization, and requires broken variants to fail. **proof** for the transcendence of the fixed points of logarithms and saturating exponentials. Details: [piecewise-linear-networks.md](Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md).

### <a id="result-4"></a>4. Two-player affine networks are mean-payoff games

**Statement.** Deciding whether the least solution of a min-max network of affine maps with positive rational data is finite at a vertex is polynomial-time equivalent to deciding the winner of a mean-payoff game.

- **Encoding.** Map weights $w$ to gains $1+\varepsilon w'$, with $w'=(n+1)w+1$ and $\varepsilon=1/(2nW'^2)$, which are $O(\log n+\log W)$-bit gains.
- **Converse.** Round $K\ln g$ to integer weights.
- **Gate lemma.** The winner at one vertex reduces to finiteness at every vertex of a "gated" game with $2n$ vertices.
- **Smoothing.** With gains $\lambda^w$, the finiteness set does not depend on $\lambda>1$, and $(\lambda-1)\,x_v(\lambda)\to-1/\mathrm{val}(v)$ as $\lambda\to1^+$.

**Why it may interest.** It is an exact, small-bit-size bridge between mean-payoff games and nonlinear fixed-point problems with multiplicative gains.

**Status.** **Lean** for the equivalences, the gate lemma and the independence of $\lambda$, stated with the positional value: the minimizer's best positional strategy against the maximizer's best positional reply. This avoids relying on positional determinacy, which is not formalized. In Lean:

- the least solution as a min-max over positional strategies (`Maths.Transport.affineMinMaxValue_eq_iInf_iSup`, `Maths.Transport.affinePairValue_lt_top_iff`);
- the encoding with its bit sizes (`Maths.Transport.affineMinMaxValue_encodingSlope_lt_top_iff`, `Maths.exists_encodingSlope_eq_div`), and its failure without the shift $+1$ (`Maths.Transport.affineMinMaxValue_untied_lt_top_and_positionalValue_eq_zero`);
- the converse (`Maths.Transport.affineMinMaxValue_lt_top_iff_logWeight`);
- the independence of the finiteness set from $\lambda$ (`Maths.Transport.affineMinMaxValue_zpow_lt_top_iff`);
- the gate lemma, and the gated network with $2n$ vertices, $m+2n$ edges and polynomially bounded slopes (`Maths.EdgeGraph.forall_positionalValue_gated_lt_zero_iff`, `Maths.Transport.forall_affineMinMaxValue_gated_lt_top_iff`, `Maths.EdgeGraph.card_gated_vertex`, `Maths.EdgeGraph.card_gated_edge`).

**proof + check** for the limit $\lambda\to1^+$. The checker enumerates positional strategies exactly: 6,000 games for the encoding, with two broken encodings that must fail, 1,500 networks for the converse, 200 games for the gate lemma, and 1,000 games at nine values of $\lambda$ for the limit. The cost of computing either encoding is not formalized. Details: [min-max-networks.md](Applications/RiccatiFiltering/algorithms/min-max-networks.md), Section 4.

### <a id="result-5"></a>5. Two-player networks: small residual means close, exact recovery, and a certificate

**Statement.** Consider a min-max network of nonnegative Möbius maps, including affine maps with any gains. Assume no cycle is an *identity cycle*: all its maps linear with gains multiplying to exactly $1$.

- **Nonexpansive.** In logarithmic coordinates the network's operator is nonexpansive in the sup norm.
- **Residual bound.** A point with residual $\varepsilon$ is within $(1+2\kappa)n\varepsilon$ of the least solution, where $\kappa=2^{O(nL)}$ is built from one cycle per vertex, so the constants do not compound.
- **Exact recovery.** From a close enough point, the exact least solution follows from one max-only solve ([result 2](#result-2)) after choosing the near-tight options of Min.
- **Certificate.** A finite candidate is certified by substitution alone, with no game solver. The test: it is a fixed point, its support is the one predicted by a Boolean sign iteration, and no simple cycle inside its support is an identity cycle.
- **Conditional polynomial time.** If fixed points of sup-norm nonexpansive maps can be approximated in polynomial time, the least solution is computable in polynomial time in the bit model. That is Theorem 8 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI). This route is not strongly polynomial: residual-based methods need precision $\Theta(L)$, shown by $\min(2^L,y+1)$. [Result 6](#result-6) reaches strong polynomiality by another route.

**Why it may interest.** Two-player games with multiplicative gains and nonlinear Shapley operators had no polynomial-time algorithm. The residual-to-distance bound is a global, quantitative uniqueness theorem for such operators.

**Status.** **Lean** for:

- exact recovery from a strategy of Min tight at the least solution, infinite values included (`Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`, `Maths.Transport.isLeast_lfp_strategyBellmanOrderHom`, `Maths.Transport.lfp_minMaxBellmanOrderHom_eq_iInf`);
- the support of the least solution as the least fixed point of the sign iteration (`Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`, `Maths.Transport.IsConcaveOnFinite.setOf_pos_lfp_minMaxBellmanOrderHom`);
- the certificate (`Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`, through the comparison `Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt`);
- the residual bound, through a reduction for all subhomogeneous networks that closes one simple cycle (`Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman`) and the cycle bound for the first case of the constant $\kappa$ (`Maths.Transport.IsConcaveOnFinite.le_pow_mul_of_minMaxBellman_eq_of_residual`).

**proof** for nonexpansiveness, which is classical (Crandall–Tartar; Gunawardena–Keane; Nussbaum). **proof + check** for the other cases of $\kappa$, the choice of near-tight options, finiteness as a mean-payoff game, the algorithm, its operation counts and the precision bound. The checks compare with brute force on networks of up to five vertices: the residual bound and recovery on 750 networks and 24,400 points, finiteness on 1,800 networks, capping on 260, and the whole algorithm on 735. Eight broken variants must fail. **sketch** for the capping lemma for infinite values (Lemma D of the note), whose case analysis is not written out in full. **conditional** for polynomial time, on Theorem 8 of the preprint (a lead). In general it also rests on the capping sketch. When the positive part of the network has no identity cycle, it rests instead on Theorem 8 and a polynomial-time mean-payoff algorithm. Details: [minmax-recovery.md](Applications/RiccatiFiltering/algorithms/minmax-recovery.md).

### <a id="result-6"></a>6. Strongly polynomial two-player networks, given mean-payoff games

**Statement.** Suppose integer mean-payoff games can be solved in time polynomial in their bit size.

- **Möbius networks.** The least solution of a min-max network of nonnegative Möbius maps, including affine maps with any gains, floors, ceilings, zeros and infinite values, is then computable in *strongly* polynomial time. No cycle condition is needed.
- **Converse.** A strongly polynomial algorithm for deciding finiteness in affine networks with gains yields a polynomial-time algorithm for integer mean-payoff games. This direction holds unconditionally.
- **Consequence.** Finiteness in affine two-player networks is strongly polynomial exactly when integer mean-payoff games are polynomial. Theorem 11 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI) claims the latter.

The proof has four ingredients:

- **Cycle signs without logarithms.** An ellipsoid search over the unknown logarithmic rewards decides multiplicative cycle-sign games. It uses only mean-payoff calls on small integer proxy rewards, plus products and comparisons of the real data.
- **Clipped translation games.** These are solved exactly by a parametric search, with roots stored as base and exponent.
- **Halving.** The preprint's policy-halving step carries over to logarithmic coordinates through 1-Lipschitz bounds and an infinitesimal regularization. Any fixed numerical regularization would have to depend on $L$.
- **Scale counting.** A counting of scales for nonlinear maps bounds the number of halvings independently of the data.

**Why it may interest.** It settles the complexity of these nonlinear two-player problems relative to mean-payoff games, which residual-based methods cannot do: by [result 5](#result-5) they need precision $\Theta(L)$.

**Status.** **proof + check**, with three steps a **sketch**. The proof is by Codex, and no literature search was made beyond its sources. An independent verification checked it on paper and every new ingredient numerically, with no counterexample, and found the finiteness criterion and the converse correct. The ingredients checked, in exact or 200-digit arithmetic against brute force on networks with up to six vertices, are:

- the cycle-sign oracle;
- the decision test of clipped translation games;
- the regularization limit;
- the large-error estimates;
- the halving inequality.

A checker reruns them and the converse, with seven deliberately broken variants that must fail. The polynomial bound on the number of rounds rests on the scale-counting argument, which computation at fixed size cannot test. Affine finiteness uses only products, quotients and comparisons of the gains. The three steps argued in outline rather than in full are:

- running the one-player solver over towers of square-root extensions of $\mathbb Q(t)$;
- running the parametric search through the ellipsoid and the external mean-payoff oracle;
- the size accounting through nested corrections.

**Lean** for the mathematical lemmas:

- the scale cover (`Maths.LinearProgramming.exists_log_scale_cover`, `Maths.LinearProgramming.linearIndependent_of_isScaleSeparated`);
- the clipped correction (`Maths.Transport.abs_sub_le_of_clippedTranslation_eq`, `Maths.Transport.sub_le_of_realMinMax_restrictEdges_le`);
- the loss bounds of log-Möbius maps (`Maths.LogMobius.one_sub_slope_le_exp_one_mul_loss`, `Maths.LogMobius.exp_neg_one_mul_loss_le_one_sub_slope`);
- the small-error cycle argument (`Maths.AffineCycleSum.exists_half_mul_le_abs_cycleSum`);
- the cycle-product inequalities (`Maths.MobiusCycleProduct.det_prod_le`, `Maths.MobiusCycleProduct.sub_mul_le_mul`).

Lean does not hold how the proof assembles them, nor the operation counts; the library has no cost model. **conditional** for the algorithm and the consequence, on a polynomial-time algorithm for integer mean-payoff games, which Theorem 11 of the preprint (a lead) claims. Details: [minmax-strong-polynomiality.md](Applications/RiccatiFiltering/algorithms/minmax-strong-polynomiality.md).

### <a id="result-7"></a>7. Howard's policy iteration for max-plus spectral problems, and the library's strategy iteration

**Statement.** Take Howard's algorithm with the two-case rule of Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat, on a graph with $N$ vertices. For *every* admissible run, whatever choices it makes:

- at most $2N-2$ consecutive steps create no new cycle in the policy;
- on a strongly connected graph the largest mean strictly increases within every $2N-1$ steps, so there are fewer than $(2N-1)\,m_c$ iterations, where $m_c$ is the number of distinct simple-cycle means;
- on any graph there are fewer than $N(N(m_c-1)+1)$ iterations;
- if the weights take $d$ distinct values, then $m_c\le\binom{N+d}{d}$, which gives $O(N^{d+1})$ iterations (strongly connected) or $O(N^{d+2})$;
- any family that needs $e^{cN}$ iterations uses $\Omega(N/\log N)$ distinct weights.

Howard's algorithm on deterministic discounted problems is exactly a max-strategy iteration whose general bound is the number of strategies. By the theorem on the lexicographic rule below, that bound cannot be replaced by a polynomial.

**Theorem: the conjecture of Cochet-Terrasson et al. is false.** A gated variant of the Zhong–Ye family has $55d$ vertices, at most three moves per vertex and $E=146d$ finite matrix entries. For every $d\ge2$, from a fixed admissible start, *every* admissible run of the two-case rule takes exactly $6\cdot2^d+3$ improvements, which is $6\cdot2^{E/146}+3$. The algorithm allows an arbitrary initial policy (its Algorithm 4.4), so the worst-case number of iterations is not polynomial in $E$, contrary to the authors' 1998 conjecture. The proof tracks one encoded cycle every three improvements, then six closing improvements.

Two corollaries strengthen it:

- **No early approximation.** Along every admissible run, every vertex's mean stays below $1/(6d)$ for the first $6\cdot2^d-3$ improvements. The optimal mean is $(16+\varepsilon)/18>8/9$ at every vertex. So even halving the initial optimality gap takes exponentially many improvements. This follows from the proof's invariant, since the encoded cycles have means $n/(12d\cdot2^d)$, and from the fact that means never decrease.
- **Positive integer weights, input length.** Runs of the two-case rule are unchanged under $w\mapsto aw+b$ with $a>0$: means become $a\eta+b$ and biases $ax$. Scaling by $d\,2^{d+1}$ and shifting therefore gives strictly positive integer weights of $O(d)$ bits. The input then has length $L=O(d^2)$, so the number of improvements is $2^{\Omega(\sqrt L)}$: not polynomial in the binary input length either.

**Theorem: the lexicographic rule and the library's strategy iteration are exponential.** On the same gated family, Howard's lexicographic rule makes exactly $6\cdot2^d+3$ improvements for every $d\ge2$, and every switching vertex has a unique best move. (Under this rule every vertex switches, maximizing target gain and then appraisal.) The route to the library's solvers takes three steps:

- **Perturbation.** Perturbing the weights by $\delta=1/(1000N^3)$ keeps the whole run and makes every maximizer unique.
- **Discount.** One discount $\gamma=1-2^{-K}$ with $K=O(d)$ then reproduces the run for discounted Howard.
- **Start.** Helper vertices make the all-floor start install the start policy.

Hence, for every $d\ge2$:

- **One player.** From its all-floor start, the library's strategy iteration for max-coupled Möbius networks makes exactly $6\cdot2^d+4$ improvements, for every tie-breaking, on an affine network with $209d$ vertices, $308d$ edges, zero floors, slopes in $(0,1)$, positive shifts and $O(d)$-bit coefficients.
- **Riccati maps.** The same holds on a network of the same size whose maps are all strictly concave Riccati maps.
- **Two players.** The nested two-player solver makes $6\cdot2^d+5$ outer evaluations on a strongly connected affine network under (K) with $55d$ Min vertices, and on a variant in which the minimizer's best responses change.

None of this uses Zhong and Ye's lemmas. Discounting the gated family directly fails for every discount: at the start, a reset and an advance tie under the lexicographic rule, but their discounted values are $-24$ and $-24\gamma$.

Some consequences are immediate:

- Since *every* admissible run has the same length, randomized or history-dependent tie-breaking does not help.
- The same algorithm, applied to generalized cycle ratios or max-plus eigenvectors with unit durations, inherits the bound. Those problems are themselves polynomial (Karp).

Some do not follow:

- The run of the two-case rule itself does not transfer to discounted Howard, to other strategy-iteration rules or to simplex rules: a transfer must preserve the run, and this rule freezes bias improvements whenever a gain improvement exists. The lexicographic rule's run on the same family does transfer, by the theorem above.
- One exact tie occurs, at the first passage, so robustness of the two-case run under small perturbations of the weights is open.

**Status.** *Upper bounds.* **Lean**, stated with the cycle means reached by positional strategies, a subset of the simple-cycle means: steps without creation (`Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`), the bounds for strongly connected graphs and for all graphs (`Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`, `Maths.HowardIteration.IsRun.lt_card_mul_ncard`), and few weights (`Maths.HowardIteration.ncard_cycleMeans_le`, `Maths.HowardIteration.IsRun.lt_card_sq_mul_pow`). **Lean** also for the independence of a run from the normalization of the bias when closed walks have distinct means (`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`), and for Howard's algorithm on deterministic discounted problems being the library's strategy iteration (`Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`). The corresponding bounds for the lexicographic rule, with $N-1$ steps without creation, are **conditional** on lemmas of Zhong and Ye's preprint, a **lead**.

*The refutation.* **Lean** for every $d\ge2$. Every run of the two-case rule from the start strategy follows one forced run, and every run that stops has exactly $6\cdot2^d+3$ improvements (`Maths.HowardGated.exists_isRun_stops`, `Maths.HowardGated.eq_runStrategy_of_isRun`, `Maths.HowardGated.length_eq_of_isRun`). The means stay below $1/(6d)$ for the first $6\cdot2^d-3$ improvements, while the optimal mean is $(16+\varepsilon)/18$ (`Maths.HowardGated.mean_lt_half_of_isRun`, `Maths.HowardGated.isGreatest_cycleMean`). The forced run persists with positive integer weights at most $d\,2^{d+1}(256d+17)+1$ (`Maths.HowardGated.intWeight_le`, `Maths.HowardGated.length_eq_of_isRun_intWeight`). Lean proves the $55d$ vertices and $154d$ moves (`Maths.HowardGated.card_vertex`, `Maths.HowardGated.card_move`); the $146d$ matrix entries and the input length are counted by hand. The proof is by Codex. Every intermediate claim of the written proof (the invariant, the switches of each step, the bias identities and bounds, the gate comparisons, the closing table) also holds exactly along the actual runs for $2\le d\le8$. The counts are reproduced, with every switch forced, for $2\le d\le10$ (3,075 and 6,147 at $d=9$ and $10$) in both the multigraph and the max-plus matrix.

*The lexicographic rule and the library's solvers.* **Lean** for the lexicographic lower bound, for every $d\ge2$: every run of the lexicographic rule from the start strategy follows one run of exactly $6\cdot2^d+3$ improvements, with a unique best move at every switch (`Maths.HowardGated.eq_lexRunData_of_isLexRun`, `Maths.HowardGated.length_eq_of_isLexRun`, `Maths.HowardGated.isStrictLexMax_of_isLexRun`). **Lean** for parts 1 and 2 of the strategy-iteration lower bound, as existence statements: for every $d\ge2$ there are a slope in $(0,1)$ and rewards above $2$ such that, on the subdivided gated network with $209d$ vertices and $308d$ edges, the library's strategy iteration from the all-floor start, with any improvement rule of Howard's kind, strictly raises its iterate exactly $6\cdot2^d+4$ times and then stays put, and the same holds on a network of strictly concave nonnegative Möbius maps in Riccati form (`Maths.HowardGated.exists_subdivisionIterate`, `Maths.HowardGated.exists_conjugateIterate`, `Maths.HowardGated.card_subdivision_vertex`, `Maths.HowardGated.card_subdivision_edge`). They rest on:

- the perturbation lemma, for every small enough perturbation by the tie-breaking weights (`Maths.HowardGated.eventually_isLexRun_perturbedWeight`);
- the transfer from lexicographic to discounted choices, for every discount close enough to $1$ (`Maths.HowardIteration.eventually_isRun_of_lexDominates`);
- the installation gadget, which turns $T$ forced discounted improvements into exactly $T+1$ improvements of the library's strategy iteration (`Maths.Transport.maxStrategyIterate_subdivision_of_isRun`);
- the Riccati conjugation and normal form (`Maths.Transport.maxStrategyIterate_chartConjugate`, `Maths.Transport.exists_riccati_of_pos`).

**proof + check** for what Lean does not give: the sizes $\delta=1/(1000N^3)$ and $K=O(d)$, so the rational coefficients of $O(d)$ bits; the counts of the ties ($16d$, $5$ and $5d$); and the nested two-player count, since Lean has no nested two-player solver. Both proofs are by Codex. Every claim of the proof of the lexicographic lower bound and of the perturbation lemma holds exactly along the runs for $2\le d\le7$. Discounted Howard follows the perturbed run, with a unique maximizer everywhere, at $\gamma=1-2^{-(4d+45)}$ for $2\le d\le7$ and at the proven $K$ for $d=2$. The library's solvers, run on the constructed networks for $2\le d\le5$, make exactly the stated counts along the predicted strategies, with a unique best edge at every step (`howard_strategy_iteration_check.py`). Zhong and Ye's exponential family for the lexicographic rule, a 2026 preprint (**lead**), and the Asadi–Chatterjee–de Raaij family were reproduced exactly. Details: [howard-iterations.md](Applications/DiscreteEventSystems/algorithms/howard-iterations.md).

### <a id="result-8"></a>8. Exact interval analysis without widening

**Statement.** Consider loops whose assignments each read one variable, $x:=ay+b$ or $x:=(ay+b)/(cy+d)$ with nonnegative coefficients, guarded by comparisons with constants. For these, the least fixed point of the interval semantics over the reals is computed exactly in strongly polynomial time, upper and lower bounds included. It uses no widening and no approximation: guard-liveness rounds for the guards, and a mirror image for lower bounds.

Example: `while (*) { assume x <= 100; x := x/2 + 3 }` has exact bound $6$, which Kleene iteration approaches but never reaches.

**Why it may interest.** Exact interval analysis has been strongly polynomial over the integers (Su–Wagner) and exponential over the reals by strategy iteration (Gawlitza–Seidl; Costan et al.). This adds Möbius updates and guards that compare a variable with a constant on the other side, over the reals.

**Status.** **proof + check** for the method, its exactness and its operation count. On 7 examples, 310 random programs and 150 programs with integer data, the checker substitutes every reported box exactly into the interval equations. It reproduces every bound by an independent pipeline with brute-force lasso formulas for upper and lower bounds, compares with Kleene iteration and, on the integer programs, with an integer saturation solver in the style of Su and Wagner, and replays concrete executions. Four broken variants must fail. **Lean** for the reciprocal conjugation behind the mirror image (`Maths.Transport.reciprocal_minMaxBellman`, `Maths.Transport.gfp_minMaxBellmanOrderHom`, `Maths.Transport.gfp_minMaxBellmanOrderHom_min_of_edgeMap_eq_inf`, `Maths.Transport.isConcaveOnFinite_reciprocal_of_isNonnegMobius`). **Lean** also for the guard rounds, which stabilize within the number of guards at the least fixed point, while enabling every guard at once need not (`Maths.LivenessRounds.solve_rounds_card_eq_lfp`, `Maths.LivenessRounds.lfp_le_solve_univ`). The program-semantics instance and the bit and operation counts are not formalized. Details: [exact-intervals.md](Applications/ProgramSemantics/algorithms/exact-intervals.md).

### <a id="result-9"></a>9. Cheapest distinguishing words for weighted automata with letter costs

**Statement.** For weighted automata over a field, or any graph with vector spaces at vertices and linear maps on edges, give each letter a nonnegative integer cost. A minimum-cost word on which two automata differ, or a cheapest walk with nonzero result, is found for all vertices at once with $O(md^3)$ field operations, where $d$ is the dimension. The method is a Dijkstra-ordered greedy that accepts at most $d$ generators per vertex.

**Why it may interest.** It extends Tzeng's basis search for automaton equivalence, which uses unit costs, to letter costs.

**Status.** **Lean** for the correctness criterion: a witness of weight at most $c$ exists exactly when the filtered closure at weight $c$ leaves the kernel of the functional, and the cheapest witness weight is the least such $c$ (`Maths.Transport.isLeast_witnessWeight_iff`, `Maths.Transport.exists_witness_iff_exists_generator`, and with entry weights `Maths.Transport.isLeast_weightedWitnessWeight_iff`). **Lean** also for the graded closure computed by the greedy, with at most $d$ acceptances per vertex (`Maths.Transport.generatorJoin_eq_filteredClosure`, `Maths.Transport.acceptances_le_finrank`). **proof + check** for the algorithm and its operation count. On 400 seeded transports with up to four vertices and fibers of dimension up to three, the checker, with its own linear algebra, compares the results with exhaustive enumeration of every walk up to a cost bound. They include 100 pairs of automata built to be equivalent and 162 distinguished pairs. Details: [cheapest-distinguishing-word.md](Applications/CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md).

---

## Dynamics and equilibrium selection

### <a id="result-10"></a>10. Coupled concave recursions: at most one stable equilibrium, and which one

**Statement.** Let $x_v\leftarrow\max(\ell_v,\max_ef_e(x_u))$ with continuous, concave, nondecreasing $f_e:[0,\infty)\to[0,\infty)$. Examples are scalar Riccati (Möbius) maps, $\sqrt y$, $1-e^{-y}$, $\log(1+y)$, Hill functions and concave piecewise-linear maps. Assume no closed walk of maps tight at an equilibrium has a composite equal to the identity below its value.

- The finite equilibria can be exponentially many, but only the greatest finite equilibrium can be Lyapunov stable; every other one is unstable.
- The greatest is stable exactly when no closed walk inside its zero set has gain, the product of slopes at $0$, above $1$. It then attracts every orbit positive on its support.
- Gain exactly $1$ gives asymptotic but not exponential stability.
- Gains below $1$, with maps Hölder at $0$, give exponential stability.
- The greatest equilibrium is computed without enumerating the others.

Separately, for any monotone network, an equilibrium is exponentially stable when every closed walk of tight maps has multiplier below $1$, and unstable when one has multiplier above $1$.

**Why it may interest.** It selects the observable operating point of coupled Riccati filters, interference-limited power control and population networks. The classical uniqueness results (Krause; Yates) assume away the multiple equilibria that occur here.

**Status.** **Lean** for:

- selection: a finite equilibrium without activating closed walks in its zero set is the greatest finite one (`Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_eqOn_id`, `Maths.Transport.IsConcaveOnFinite.isGreatest_of_eqOn_id`; for Möbius maps `Maths.Transport.IsConcaveOnFinite.isGreatest_of_zeroSet`), with the equality case of the multiplier bound (`Maths.ConcaveCrossing.deriv_eq_one_iff_eqOn_id`);
- global attraction, and unbounded orbits otherwise (`Maths.Transport.IsConcaveOnFinite.tendsto_bellman_iterate`, `Maths.Transport.IsConcaveOnFinite.exists_iSup_bellman_iterate_eq_top`);
- instability (`Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_le`, `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_one_lt_slopeAtZero`);
- Lyapunov and asymptotic stability (`Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_bellman`);
- the degenerate class at gain exactly $1$ (`Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_and_not_isExponentiallyStable_bellman`);
- exponential stability for gains below $1$, with the Hölder condition needed only on some edges, and with the support condition of the note assumed in place of the hypothesis on identity composites (`Maths.Transport.IsConcaveOnFinite.isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one`);
- the greatest equilibrium as the least one joined with activation generators, and at most $2^{|Z(x^*)|}$ finite equilibria, $Z(x^*)$ being the zero set of the least one (`Maths.Transport.IsConcaveOnFinite.isGreatest_leastLaxMajorant_sup_iSup_activationGenerator`, `Maths.Transport.IsConcaveOnFinite.finite_and_natCard_le`);
- the separate statement for monotone networks, which needs no concavity (`Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one`, `Maths.Transport.not_isLyapunovStable_bellman_of_one_lt_walkProd`).

**proof + check** for the derivation of the support condition from the hypothesis on identity composites, for the reachability order of the algorithm, for the decay rate $1/(ct)$ at gain exactly $1$, and for the counterexample without the Hölder condition. The checks run independent strategy enumeration and simulation, which shows algebraic, not geometric, decay at gain one: 27,000 networks in scratch runs, and about 5,000 in the repository checker. Details: [concave-selection.md](Applications/RiccatiFiltering/algorithms/concave-selection.md), [stable-equilibrium.md](Applications/RiccatiFiltering/algorithms/stable-equilibrium.md).

### <a id="result-11"></a>11. All equilibria of coupled Möbius recursions

**Statement.** For $x_v=\max(\ell_v,\max_eT_e(x_u))$ with increasing Möbius maps, every solution in $[0,\infty]^V$ is the least solution joined (componentwise maximum) with generators from an explicit list of at most $2n$, of three kinds:

- a cycle driven to the top value;
- the activation of a dormant cycle whose gain at $0$ exceeds $1$;
- a ray along a cycle with identity composite.

When no ray is live, the solutions correspond one to one with the downsets of the generators' partial order, so they form a finite distributive lattice and can be listed with polynomial delay. Counting them is #P-hard, already for networks of Bayes updates with likelihood ratio $1/2$.

**Why it may interest.** It describes the complete solution set of a nonlinear, non-homogeneous fixed-point problem, with a hardness result for counting it.

**Status.** **Lean** for:

- the change of coordinates to nonnegative Möbius maps, and the fixed points of holonomies that fix $0$ (`Maths.ConcaveCrossing.isNonnegMobius_conj_intervalChart`, `Maths.ConcaveCrossing.IsNonnegMobius.fixedPoints_eq_of_upperRight_eq_zero`);
- which holonomy fixed points occur above the least solution, giving the three kinds (`Maths.Transport.IsConcaveOnFinite.trichotomy_of_isTightAt`, `Maths.Transport.IsConcaveOnFinite.exists_dormant_of_lt`);
- generation (`Maths.Transport.eq_leastLaxMajorant_sup_iSup`, `Maths.Transport.exists_finset_sup_eq`);
- the bound of $2n$ generators (`Maths.Transport.IsConcaveOnFinite.finite_tightRaisedMajorants`);
- the downset correspondence, with at most $2^{2n}$ solutions (`Maths.Transport.fixedPointsOrderIsoLowerSet`, `Maths.Transport.IsConcaveOnFinite.natCard_fixedPoints_le`);
- rays with infinitely many solutions (`Maths.Transport.IsConcaveOnFinite.infinite_fixedPoints_of_walkLabel`).

**proof + check** for the explicit starting value of a ray when the least solution vanishes, and for listing with polynomial delay. An exhaustive checker over strategies and holonomy roots, on 2,790 networks, compares the solution sets, the starting values of rays and the generation formula, and requires three broken variants to fail. **proof** for the #P-hardness, by a reduction from counting the downsets of a poset (Provan and Ball). Details: [mobius-fixed-levels.md](Applications/RiccatiFiltering/algorithms/mobius-fixed-levels.md).

### <a id="result-12"></a>12. Belief in endorsement networks: one stable state, certainty included

**Statement.** Agents hold beliefs in $[0,1]$. Each endorsement passes the endorser's belief through one of four maps:

- a Bayes update with likelihood ratio $L$;
- a binary symmetric relay;
- discounting;
- mixing toward a base rate.

Each agent adopts the most persuasive incoming belief, or its own evidence.

- **The states.** All self-consistent states are generated as in [result 11](#result-11). Counting them is #P-hard.
- **One stable state.** Assume no ring of Bayes updates has likelihood ratios multiplying to exactly $1$. Then at most one state is stable: the least state joined with every activation generator, which may include certainty. Every other state is unstable.
- **Certainty on a ring.** Certainty sustained by a ring of Bayes updates collapses under a little doubt when the ratios multiply to less than $1$, and is stable when they multiply to more.
- **Sensitivity.** Let the parameters depend polynomially on a scalar, each endorsement keeping its kind. Suppose every closed walk of endorsements contains one that is positive at belief $0$, such as a relay with a positive error rate, and none that is constantly $0$, and no agent is certain in the least state. Then the stable state is the only finite one, and its beliefs have one-sided Taylor expansions, computed as in [result 13](#result-13).

**Why it may interest.** It handles cycles in (max, ×) trust propagation, which earlier work assumed away (Theodorakopoulos–Baras) or removed (Jøsang).

**Status.** **Lean**, in odds coordinates on $[0,\infty]$ with certainty as the top value, for:

- the normal form of the endorsements in odds (`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`, `Maths.ConcaveCrossing.isNonnegMobius_conj_of_affine`), and the generation of states of [result 11](#result-11);
- the support of certainty in the least state and in the activation generators (`Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant`, `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activationGenerator`);
- instability of unsupported certainty (`Maths.Transport.not_isLyapunovStable_bellman_of_isUnsupportedTop`);
- the uniqueness of the stable state, every other state being unstable (`Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`, `Maths.Transport.eq_activatedFixedPoint_of_isLyapunovStable`), and its stability when no agent is certain (`Maths.Transport.isLyapunovStable_activatedFixedPoint_of_ne_top`);
- when the stable state is the greatest finite state (`Maths.Transport.isGreatest_activatedFixedPoint_iff`);
- for the expansions, uniqueness of the finite state and the chain rule for germs (`Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`, `Maths.HasRightGerm.comp_contDiffAt`), with the germ theorems of [result 13](#result-13).

**proof + check** for:

- the stability of supported certainty, with its geometric rate and the classification of a stable state with certainty as stable or degenerate;
- the transfer of the stability statements, and the composition of germs, through the odds chart;
- the #P-hardness, whose reduction the checker confirms on 40 posets.

The checker enumerates every state and runs perturbations on 1,827 networks, recovers the expansions exactly on 299 more, and requires six broken variants to fail. Details: [trust-states.md](Applications/WebOfTrust/algorithms/trust-states.md).

---

## Sensitivity

### <a id="result-13"></a>13. Higher-order derivatives of equilibria and game values

**Statement.** Let a max-network or a min-max network have edge maps of class $C^k$ that depend on a parameter $\theta$. Suppose every closed walk of maps tight at $\theta_0$ contracts, with product of slopes below $1$.

- **Expansions.** The least solution has one-sided Taylor expansions to order $k$ on each side of $\theta_0$, and it coincides with the locally unique branch of solutions.
- **How the coefficients are computed.** The order-$j$ coefficients are the unique solutions of min-max affine systems on the maps tight through order $j-1$, with max and min exchanged at odd orders on the left. These systems are deterministic discounted games.
- **Strategy pairs.** Near $\theta_0$, the solution is the min over the minimizer's tight strategies of the max over the maximizer's, and the germs are the lexicographic min-max of the strategy pairs' germs.
- **Converse.** Every deterministic discounted game arises as such a first-order system, so first derivatives are as hard as mean-payoff games. If the 2026 preprint's claim on discounted games holds, they become strongly polynomial once the equilibrium is known.
- **One player.** For max-networks the expansions are computed by Dijkstra or Bellman–Ford over Taylor jets ordered lexicographically.

**Why it may interest.** It gives higher-order, one-sided sensitivity for nonsmooth equilibria and game values, where the literature covers first order (Scholtes; Stechlinski–Khan–Barton; Danskin). The regularity comes from contraction of tight cycles instead of being assumed.

**Status.** **Lean** for:

- first order, with a local implicit function theorem (`Maths.existsUnique_hasRightGerm_of_realMinMax_eq`, `Maths.existsUnique_hasLeftGerm_of_realMinMax_eq`, `Maths.exists_realMinMax_branch_of_walkProd_lt_one`);
- every higher order on both sides (`Maths.exists_hasRightGerm_higherOrder_of_walkProd_lt_one`, `Maths.exists_hasLeftGerm_higherOrder_of_walkProd_lt_one`);
- the identification of the least solution with the local branch, and its expansions of order $k$ (`Maths.exists_lfp_minMaxBellman_eq_branch`, `Maths.exists_lfp_bellman_eq_branch`, `Maths.exists_lfp_minMaxBellman_higherOrderGerm`);
- the strategy-pair representation, with a saddle point and lexicographic min-max germs (`Maths.eventually_exists_strategyPair_saddlePoint`, `Maths.eventually_eq_ciInf_ciSup_strategyPair`, `Maths.exists_hasRightGerm_eq_lexMinMax`, `Maths.exists_hasLeftGerm_eq_lexMinMax`), under two added hypotheses: every vertex has an incoming edge, and the tight edge maps are nondecreasing near the equilibrium;
- every deterministic discounted game as a first-order system, also of the least solution (`Maths.hasRightGerm_discountedGameMap`, `Maths.hasRightGerm_lfp_discountedGameTransport`);
- for one player, the germ of a finite maximum, the lexicographic and alternating comparisons, monotone jet transport at every order, and graph-level germs (`Maths.hasRightGerm_of_eventually_eq_sup'`, `Maths.HasLeftGerm.eventually_lt`, `Maths.HasRightGerm.toLex_le_comp`, `Maths.HasRightGerm.comp_contDiffAt`, `Maths.monotone_jetComp`, `Maths.hasRightGerm_closureValue_of_stable`).

**proof + check** for:

- the reduction from mean-payoff games through Theorem 9 of Zwick and Paterson, which the checker confirms by recovering mean-payoff values from first-order germs;
- left germs at graph level for one player;
- the field of the coefficients: for rational Möbius maps, all coefficients at a vertex lie in one quadratic field. Lean has the part that a tight edge keeps or shrinks the generated field (`Maths.Transport.adjoin_toReal_le_of_isTightAt`, `Maths.Transport.adjoin_toReal_eq_of_isTightAt`).

The checks compare with exact solves at sample points on both sides of $\theta_0$: two-player networks on 3,858 vertices, with six broken variants, and max-only networks on 3,980 vertices. They compare the one-player passes with every walk on 260 networks, with eight counterexamples. **proof** for the round bounds of the one-player passes. **conditional** for the algorithmic consequence, on Theorem 11 of the preprint (a lead). Details: [minmax-sensitivity.md](Applications/RiccatiFiltering/algorithms/minmax-sensitivity.md), [equilibrium-sensitivity.md](Applications/RiccatiFiltering/algorithms/equilibrium-sensitivity.md), [parametric-germs.md](Applications/SwitchedHybridControl/algorithms/parametric-germs.md).

---

## Applied results

### <a id="result-14"></a>14. Switched systems: the least invariant error radius, with worst-case switching certificates

**Statement.** Transitions demand $r_v\ge\min(K_e,a_er_u+b_e)$ above floors, with $a_e,b_e\ge0$. The least radius is computed exactly, with a worst-case switching execution for every mode. That execution is a seed (a floor, a periodic switching cycle, or an unbounded mode) carried along tight transitions.

- **Certificates suffice.** A radius that is invariant, checked by substitution, and attained by an execution at every mode is the least one.
- **Certificates always exist.** This holds for any monotone, continuous, subhomogeneous transitions.
- **Unbounded radii** come only from amplifying cycles.

**Status.** **Lean** for:

- the certificate, sound for any monotone transitions and complete for monotone, continuous, subhomogeneous ones (`Maths.Transport.eq_leastLaxMajorant_of_hasWorstCaseExecution`, `Maths.Transport.eq_leastLaxMajorant_iff_hasWorstCaseExecution`, `Maths.Transport.exists_activatingEntry`);
- tight worst-case executions, with no reset seeds (`Maths.Transport.exists_tight_worstCaseExecution`, `Maths.Transport.exists_tight_seedValue_of_upperClamped`);
- unbounded radii from amplifying simple cycles (`Maths.Transport.exists_unbounded_worstCaseExecution`, `Maths.Transport.exists_amplifying_of_upperClamped`);
- the composition law and thresholds of capped affine maps (`Maths.UpperClampedLine.apply_comp`, `Maths.UpperClampedLine.threshold_apply`);
- the contraction verdict as an equivalence with a contractive gauge (`Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one'`).

**proof + check** for:

- the extraction algorithm and its cost; the checker compares 2,302 instances with brute-force lasso formulas and replays every certificate, with three broken variants;
- the one-sided germs of the radius in a parameter, under contraction; the checker compares 467 instances with exact lassos and exact solves. Lean has the contracting lasso formula they rest on (`Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues_of_forall_lt`);
- static design against adversarial switching, with its trap certificate; the checker enumerates every static design. Lean has the uniqueness comparison, the saddle point and the outer strategy iteration (`Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq`, `Maths.Transport.IsConcaveOnFinite.lfp_strategyPairBellmanOrderHom_saddlePoint`, `Maths.Transport.IsConcaveOnFinite.maxStrategyMinMaxIterate_eq_lfp`).

Details: [least-radius.md](Applications/SwitchedHybridControl/algorithms/least-radius.md), [radius-germs.md](Applications/SwitchedHybridControl/algorithms/radius-germs.md), [design-switching.md](Applications/SwitchedHybridControl/algorithms/design-switching.md).

### <a id="result-15"></a>15. Smaller applied results

- **Worst Kalman-filter covariance under a budget of shared outage causes.** Each cause removes several scans, possibly on several routes. It is solved exactly, with rule-out/require tables in $G+1$ forced sweeps. Earlier work treats one jammed slot at a time (Zhang–Cheng–Shi–Chen; Qin–Li–Shi–Yu).

  *Status.* **proof + check**: the checker enumerates every scenario with at most $K$ causes on 700 instances. **Lean** for the monotonicity and closure under products of nonnegative Möbius maps (`Maths.ConcaveCrossing.IsNonnegMobius.monotoneOn`, `Maths.ConcaveCrossing.IsNonnegMobius.mul`), and for the exchange of suffixes with a maximum over prefixes (`Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`). Details: [outage-budgets.md](Applications/RiccatiFiltering/algorithms/outage-budgets.md).
- **Single crossing.** Running composites of concave nondecreasing maps of $[0,\infty)$ cross at most once, and so do composites of monotone 1-Lipschitz maps such as two-sided clamps against any additive profile. So "first breach" and "peak" queries on storage or population logs take the starting level as the search variable.

  *Status.* **Lean** for concave maps: single crossing (`Maths.ConcaveCrossing.lt_of_lt_of_eq_comp`), the antitone peak time (`Maths.ConcaveWindow.IsConcaveRun.antitoneOn_peakTime`), and the first breach and the shape of the restart set (`Maths.ConcaveWindow.firstBreach_eq_find_breachBy`, `Maths.ConcaveWindow.restartSet_trichotomy`). **Lean** for 1-Lipschitz maps (`Maths.TransferSummary.ClampedAffineSummary.lt_apply_add_of_le`, `Maths.NonexpansiveCrossing.IsNonexpansiveRun.isSingleCrossing`, `Maths.NonexpansiveCrossing.IsNonexpansiveRun.antitone_peakTime`). **proof + check** for the window algorithms and the ratio-profile form: the checkers compare every query with exact replay. Details: [storage-windows.md](Applications/ObstacleProblems/algorithms/storage-windows.md), [concave-windows.md](Applications/RiccatiFiltering/algorithms/concave-windows.md).
- **Budgeted scenario selection under max-merges**, exact for any nondecreasing stage maps; the backward pass extends to max-affine maps by envelopes of lines.

  *Status.* **proof + check**: the checker enumerates every allowed scenario on 654 small instances and replays three counterexamples. **Lean** for the envelopes (`Maths.LineEnvelope.IsEnvelope.comp`, `Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`, `Maths.LineEnvelope.not_isEnvelope_min`). Details: [max-affine-calendars.md](Applications/DiscreteEventSystems/algorithms/max-affine-calendars.md).

---

## External claims recorded and reproduced

- **Zhong and Ye**, *Policy Iteration Is Not Polynomial for Deterministic Markov Decision Processes* (arXiv:2609.40147, preprint). **lead**: their family was reproduced exactly, Lemma 5.2 for $d\le9$ and the iteration counts.
- **OpenAI**, *Strongly polynomial linear programming* and *Superpolynomial graph diameter of simple polytopes* (November 2026 preprints). **lead**: their consequences for the results above are recorded as conditional statements here and in [PRIOR_ART.md](PRIOR_ART.md).
