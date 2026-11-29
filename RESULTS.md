# Results

This file collects results that may interest readers who do not care about the library's unifying framework. Each statement is self-contained.

"New" means that a literature search did not find the result stated elsewhere. That is weaker than knowing it is new. [PRIOR_ART.md](PRIOR_ART.md) records, for every claim, the closest known result and how the claim is checked.

Status tags:

- **Lean**: kernel-checked in this repository, with no `sorry` and only the standard axioms.
- **proof + check**: a written proof, plus an independent exact or exhaustive checker in the repository.
- **written proof, checked**: a proof in the linked note whose intermediate claims were checked by an independent exact computation; not formalized.
- **conditional**: depends on an external theorem, named where used, whose proof is not verified here.

Some proofs were contributed by Codex, OpenAI's coding agent; those results say so.

## Conventions

A **max-network** is a finite directed graph with $n$ vertices and $m$ edges, a nondecreasing map $f_e:[0,\infty]\to[0,\infty]$ on each edge $e:u\to v$, and a floor $\ell_v\ge0$ at each vertex. Its **least solution** is the least $x\in[0,\infty]^V$ with

$$
x_v=\max\Bigl(\ell_v,\ \max_{e:u\to v}f_e(x_u)\Bigr),
$$

equivalently the least $x$ with $x_v\ge\ell_v$ and $x_v\ge f_e(x_u)$ for every edge. In a **min-max network** some vertices take $\min(\mu_v,\min_ef_e(x_u))$ instead, with a ceiling $\mu_v\in[0,\infty]$. These are two-player games in which Max owns the first kind of vertex and Min the second.

A **nonnegative Möbius map** is $y\mapsto(ay+b)/(cy+d)$ with $a,b,c,d\ge0$ and $ad-bc\ge0$. Examples are the scalar Riccati recursion of a Kalman filter, Beverton–Holt population maps, and Bayes updates written in odds. Affine maps $y\mapsto gy+b$ are the case $c=0$, and their gains $g$ may exceed $1$. $L$ is the bit length of the rational data.

---

## Algebra

### 1. Fixed points of exact algebraic degree $2^k$

**Statement.** Let $f(y)=y(y+5)/(2y+1)$ and $g(y)=(y^2+4y+2)/(5(y+1))$. Both are concave, increasing self-maps of $[0,\infty)$ of the form $ay+b-c/(y+d)$. For every $k\ge1$, $H_k=g\circ f^{\circ(k-1)}$ has a unique positive fixed point, and its minimal polynomial over $\mathbb Q$ has degree exactly $2^k$.

Moreover, for $k$ maps $y\mapsto a_iy+b_i-c_i/(y+d_i)$ with indeterminate coefficients, the fixed-point polynomial of the composite has degree $2^k$ and is irreducible over $\mathbb Q(a_i,b_i,c_i,d_i)$.

*Proof idea.* Write $f^{\circ j}=A_j/B_j$. Modulo $5$, $A_j\equiv y^{2^j}$ and $A_j+B_j\equiv(y+1)^{2^j}$, so the fixed-point polynomial reduces to $2(y+1)^{2^k}-y^{2^k}$. That polynomial is irreducible over $\mathbb F_5$ because $T^{2^k}-2$ is.

**Why it may interest.** It is a clean irreducibility family for composites of *different* quadratic rational maps; the classical results (Odoni; Bousch; Morton) concern iterates of one map. It also gives a complexity consequence: a single cycle of $k$ edges, with constant-size concave data, has a least solution whose exact representation needs $2^k+1$ coefficients. So no exact algorithm for networks of degree-2 concave maps is polynomial in the bit model.

**Status.** Lean (`Maths/Recursion/QuadraticFixedPointDegree.lean`). The proof is by Codex. The passage from the generic statement to rational coefficients by Hilbert's irreducibility theorem is not formalized. Details: [piecewise-linear-networks.md](Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md), Proposition Q′.

---

## Algorithms and complexity

### 2. Strongly polynomial least solutions for nonlinear single-input constraints

**Statement.** For a max-network whose edge maps are nonnegative Möbius maps, possibly clamped, the least solution can be computed with $O(n^3(n+m)^2)$ exact arithmetic operations. The operations act on numbers $p+q\sqrt r$ with rationals of $O(nL)$ bits.

More generally, the method works for edge maps that are nondecreasing, continuous and subhomogeneous, meaning $f(\lambda y)\ge\lambda f(y)$ for $\lambda\le1$. It needs two parts:

- an exact test for "$x^*_v\le\xi$": after a positivity reduction, $n$ rounds of backward relaxation through the maps' upper inverses;
- Megiddo's parametric search over that test.

The mirror image computes greatest solutions of min-networks. Such a test exists exactly when every constraint is a maximum of single-variable maps. Constraints with sums or several inputs admit none.

**Why it may interest.** For affine maps this is the monotone two-variable-per-inequality (TVPI) case, already strongly polynomial (Megiddo; Cohen–Megiddo; Hochbaum–Naor). Möbius constraints have irrational optima and are not linear programs: their feasible regions are not convex. The concave-gain analogue for generalized flow was named open by Olver and Végh.

**Status.** Lean for the mathematics: the threshold property, the decision theorem, the positivity reduction, and the representation of values by single cycles. Proof + check for the operation and bit counts. Details: [strongly-polynomial-networks.md](Applications/RiccatiFiltering/algorithms/strongly-polynomial-networks.md).

### 3. Where exact strong polynomiality stops

**Statement.**

- **Still strongly polynomial.** Max-networks of concave piecewise-linear maps (minima of nonnegative lines, rational output), of minima of Möbius maps, and of piecewise-Möbius maps with rational breakpoints.
- **Min vertices with one source.** In a min-max network of affine maps, a minimizing vertex whose inputs inside its strongly connected component come from a single source keeps the problem strongly polynomial.
- **Min vertices with two sources.** A second source makes deciding finiteness as hard as mean-payoff games.
- **The dividing fact.** In a one-player network the map from floors to the least solution preserves componentwise maxima. A two-input minimum does not.
- **Outside the bit model:**
  - monomial maps $cy^p$ give least solutions such as $2^{2^L}$;
  - $a\log(1+ky)+b$ and $A(1-e^{-ky})+b$ have only transcendental positive fixed points, by Hermite–Lindemann;
  - degree-2 rational maps give algebraic degree $2^k$ (result 1).

**Status.** Lean for the join-preservation separation, the single-source reduction, the piecewise-linear closure and the monomial blow-up. Proof + check otherwise. Details: [piecewise-linear-networks.md](Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md).

### 4. Two-player affine networks are mean-payoff games

**Statement.** Deciding whether the least solution of a min-max network of affine maps with positive rational data is finite at a vertex is polynomial-time equivalent to deciding the winner of a mean-payoff game.

- **Encoding.** Map weights $w$ to gains $1+\varepsilon w'$, with $w'=(n+1)w+1$ and $\varepsilon=1/(2nW'^2)$, which are $O(\log n+\log W)$-bit gains.
- **Converse.** Round $K\ln g$ to integer weights.
- **Gate lemma.** The winner at one vertex reduces to finiteness at every vertex of a "gated" game with $2n$ vertices.
- **Smoothing.** With gains $\lambda^w$, the finiteness set does not depend on $\lambda>1$, and $(\lambda-1)\,x_v(\lambda)\to-1/\mathrm{val}(v)$ as $\lambda\to1^+$.

**Why it may interest.** It is an exact, small-bit-size bridge between mean-payoff games and nonlinear fixed-point problems with multiplicative gains.

**Status.** Lean for the equivalences and the gate lemma, stated with the positional value: the minimizer's best positional strategy against the maximizer's best positional reply. This avoids relying on positional determinacy. Proof + check for the limit $\lambda\to1^+$. Details: [min-max-networks.md](Applications/RiccatiFiltering/algorithms/min-max-networks.md), Section 4.

### 5. Two-player networks: small residual means close, exact recovery, and a certificate

**Statement.** Consider a min-max network of nonnegative Möbius maps, including affine maps with any gains. Assume no cycle is an *identity cycle*: all its maps linear with gains multiplying to exactly $1$.

- **Nonexpansive.** In logarithmic coordinates the network's operator is nonexpansive in the sup norm.
- **Residual bound.** A point with residual $\varepsilon$ is within $(1+2\kappa)n\varepsilon$ of the least solution, where $\kappa=2^{O(nL)}$ is built from one cycle per vertex, so the constants do not compound.
- **Exact recovery.** From a close enough point, the exact least solution follows from one max-only solve (result 2) after choosing the near-tight options of Min.
- **Certificate.** A finite candidate is certified by substitution alone, with no game solver. The test: it is a fixed point, its support is the one predicted by a Boolean sign iteration, and no simple cycle inside its support is an identity cycle.
- **Conditional polynomial time.** If fixed points of sup-norm nonexpansive maps can be approximated in polynomial time, the least solution is computable in polynomial time in the bit model. That is Theorem 8 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI). This route is not strongly polynomial: residual-based methods need precision $\Theta(L)$, shown by $\min(2^L,y+1)$. Result 6 reaches strong polynomiality by another route.

**Why it may interest.** Two-player games with multiplicative gains and nonlinear Shapley operators had no polynomial-time algorithm. The residual-to-distance bound is a global, quantitative uniqueness theorem for such operators.

**Status.** Proof + check against brute force on about 2,500 networks, with mutants. Lean for exact recovery from a tight strategy, the support of the least solution, the certificate, and the residual bound for the first case of its constant. The capping lemma for infinite values is a proof sketch. Polynomial time is conditional. Details: [minmax-recovery.md](Applications/RiccatiFiltering/algorithms/minmax-recovery.md).

### 6. Strongly polynomial two-player networks, given mean-payoff games

**Statement.** Suppose integer mean-payoff games can be solved in time polynomial in their bit size.

- **Möbius networks.** The least solution of a min-max network of nonnegative Möbius maps, including affine maps with any gains, floors, ceilings, zeros and infinite values, is then computable in *strongly* polynomial time. No cycle condition is needed.
- **Converse.** A strongly polynomial algorithm for deciding finiteness in affine networks with gains yields a polynomial-time algorithm for integer mean-payoff games. This direction holds unconditionally.
- **Consequence.** Finiteness in affine two-player networks is strongly polynomial exactly when integer mean-payoff games are polynomial. Theorem 11 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI) claims the latter.

The proof has four ingredients:

- **Cycle signs without logarithms.** An ellipsoid search over the unknown logarithmic rewards decides multiplicative cycle-sign games. It uses only mean-payoff calls on small integer proxy rewards, plus products and comparisons of the real data.
- **Clipped translation games.** These are solved exactly by a parametric search, with roots stored as base and exponent.
- **Halving.** The preprint's policy-halving step carries over to logarithmic coordinates through 1-Lipschitz bounds and an infinitesimal regularization. Any fixed numerical regularization would have to depend on $L$.
- **Scale counting.** A counting of scales for nonlinear maps bounds the number of halvings independently of the data.

**Why it may interest.** It settles the complexity of these nonlinear two-player problems relative to mean-payoff games, which residual-based methods cannot do: by result 5 they need precision $\Theta(L)$.

**Status.** Written proof, checked: the proof is by Codex, and every new ingredient was checked numerically, with no counterexample. The ingredients checked, in exact or 200-digit arithmetic against brute force on networks with up to six vertices, are:

- the cycle-sign oracle;
- the decision test of clipped translation games;
- the regularization limit;
- the large-error estimates;
- the halving inequality.

A checker reruns them, with seven deliberately broken variants that must fail. The polynomial bound on the number of rounds rests on the scale-counting argument, which computation at fixed size cannot test. Affine finiteness uses only products, quotients and comparisons of the gains. Three steps are argued in outline rather than in full:

- running the one-player solver over towers of square-root extensions of $\mathbb Q(t)$;
- running the parametric search through the ellipsoid and the external mean-payoff oracle;
- the size accounting through nested corrections.

Lean holds the mathematical lemmas: the scale cover, the clipped correction, the loss bounds of log-Möbius maps, the small-error cycle argument, and the cycle-product inequalities. It does not hold how the proof assembles them, nor the operation counts; the library has no cost model. Conditional on a polynomial-time mean-payoff algorithm. Details: [minmax-strong-polynomiality.md](Applications/RiccatiFiltering/algorithms/minmax-strong-polynomiality.md).

### 7. Howard's policy iteration for max-plus spectral problems, and the library's strategy iteration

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

**Status.** Lean for the upper bounds, stated with the cycle means reached by positional strategies, a subset of the simple-cycle means. Lean for the refutation and both corollaries, for every $d\ge2$: every run of the two-case rule from the start policy follows one forced run, and every run that stops has exactly $6\cdot2^d+3$ improvements; the means stay below $1/(6d)$ for the first $6\cdot2^d-3$ improvements, while the optimal mean is $(16+\varepsilon)/18$; and the forced run persists with positive integer weights at most $d\,2^{d+1}(256d+17)+1$. The sizes of the instance ($55d$ vertices, $154d$ moves, $146d$ matrix entries) and the input length are counted by hand, not in Lean. The proof is by Codex. Every intermediate claim of the written proof (the invariant, the switches of each step, the bias identities and bounds, the gate comparisons, the closing table) holds exactly along the actual runs for $2\le d\le8$. The counts are reproduced, with every switch forced, for $2\le d\le10$ (3,075 and 6,147 at $d=9$ and $10$) in both the multigraph and the max-plus matrix.

The lexicographic half is in Lean for every $d\ge2$: every run of the lexicographic rule from the start policy follows one run of exactly $6\cdot2^d+3$ improvements, with a unique best move at every switch. The strategy-iteration half is a written proof, checked; both proofs are by Codex. Every claim of the proof and of the perturbation lemma holds exactly along the runs for $2\le d\le7$. Discounted Howard follows the perturbed run, with a unique maximizer everywhere, at $\gamma=1-2^{-(4d+45)}$ for $2\le d\le7$ and at the proven $K$ for $d=2$. The library's solvers, run on the constructed networks for $2\le d\le5$, make exactly the stated counts along the predicted strategies, with a unique best edge at every step (`howard_strategy_iteration_check.py`). Lean holds the steps that hold for every graph: lexicographic choices decide discounted ones for some discount close to 1 (no bound on its bits), the installation gadget turns $T$ forced discounted improvements into exactly $T+1$ improvements of the library's strategy iteration, and the Riccati conjugation keeps the run. The perturbation, the bits of the discount and the nested two-player count are not formalized. Zhong and Ye's exponential family for the lexicographic rule, a 2026 preprint, was reproduced exactly. Details: [howard-iterations.md](Applications/DiscreteEventSystems/algorithms/howard-iterations.md).

### 8. Exact interval analysis without widening

**Statement.** Consider loops whose assignments each read one variable, $x:=ay+b$ or $x:=(ay+b)/(cy+d)$ with nonnegative coefficients, guarded by comparisons with constants. For these, the least fixed point of the interval semantics over the reals is computed exactly in strongly polynomial time, upper and lower bounds included. It uses no widening and no approximation: guard-liveness rounds for the guards, and a mirror image for lower bounds.

Example: `while (*) { assume x <= 100; x := x/2 + 3 }` has exact bound $6$, which Kleene iteration approaches but never reaches.

**Why it may interest.** Exact interval analysis has been strongly polynomial over the integers (Su–Wagner) and exponential over the reals by strategy iteration (Gawlitza–Seidl; Costan et al.). This adds Möbius updates and guards that compare a variable with a constant on the other side, over the reals.

**Status.** Proof + check. Lean for the reciprocal conjugation and the guard rounds. Details: [exact-intervals.md](Applications/ProgramSemantics/algorithms/exact-intervals.md).

### 9. Cheapest distinguishing words for weighted automata with letter costs

**Statement.** For weighted automata over a field, or any graph with vector spaces at vertices and linear maps on edges, give each letter a nonnegative integer cost. A minimum-cost word on which two automata differ, or a cheapest walk with nonzero result, is found for all vertices at once with $O(md^3)$ field operations, where $d$ is the dimension. The method is a Dijkstra-ordered greedy that accepts at most $d$ generators per vertex.

**Why it may interest.** It extends Tzeng's basis search for automaton equivalence, which uses unit costs, to letter costs.

**Status.** Lean for the graded closure and the acceptance bound. Proof + check for the algorithm. Details: [cheapest-distinguishing-word.md](Applications/CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md).

---

## Dynamics and equilibrium selection

### 10. Coupled concave recursions: at most one stable equilibrium, and which one

**Statement.** Let $x_v\leftarrow\max(\ell_v,\max_ef_e(x_u))$ with continuous, concave, nondecreasing $f_e:[0,\infty)\to[0,\infty)$. Examples are scalar Riccati (Möbius) maps, $\sqrt y$, $1-e^{-y}$, $\log(1+y)$, Hill functions and concave piecewise-linear maps. Assume no closed walk of maps tight at an equilibrium has a composite equal to the identity below its value.

- The finite equilibria can be exponentially many, but only the greatest finite equilibrium can be Lyapunov stable; every other one is unstable.
- The greatest is stable exactly when no closed walk inside its zero set has gain, the product of slopes at $0$, above $1$. It then attracts every orbit positive on its support.
- Gain exactly $1$ gives asymptotic but not exponential stability.
- Gains below $1$, with maps Hölder at $0$, give exponential stability.
- The greatest equilibrium is computed without enumerating the others.

Separately, for any monotone network, an equilibrium is exponentially stable when every closed walk of tight maps has multiplier below $1$, and unstable when one has multiplier above $1$.

**Why it may interest.** It selects the observable operating point of coupled Riccati filters, interference-limited power control and population networks. The classical uniqueness results (Krause; Yates) assume away the multiple equilibria that occur here.

**Status.** Lean: selection, global attraction, instability, the Lyapunov, asymptotic and exponential stability statements, and the degenerate class. Details: [concave-selection.md](Applications/RiccatiFiltering/algorithms/concave-selection.md), [stable-equilibrium.md](Applications/RiccatiFiltering/algorithms/stable-equilibrium.md).

### 11. All equilibria of coupled Möbius recursions

**Statement.** For $x_v=\max(\ell_v,\max_eT_e(x_u))$ with increasing Möbius maps, every solution in $[0,\infty]^V$ is the least solution joined (componentwise maximum) with generators from an explicit list of at most $2n$, of three kinds:

- a cycle driven to the top value;
- the activation of a dormant cycle whose gain at $0$ exceeds $1$;
- a ray along a cycle with identity composite.

When no ray is live, the solutions correspond one to one with the downsets of the generators' partial order, so they form a finite distributive lattice and can be listed with polynomial delay. Counting them is #P-hard, already for networks of Bayes updates with likelihood ratio $1/2$.

**Why it may interest.** It describes the complete solution set of a nonlinear, non-homogeneous fixed-point problem, with a hardness result for counting it.

**Status.** Lean for generation and the downset correspondence. Proof for the #P-hardness. Details: [mobius-fixed-levels.md](Applications/RiccatiFiltering/algorithms/mobius-fixed-levels.md).

### 12. Belief in endorsement networks: one stable state, certainty included

**Statement.** Agents hold beliefs in $[0,1]$. Each endorsement passes the endorser's belief through one of four maps:

- a Bayes update with likelihood ratio $L$;
- a binary symmetric relay;
- discounting;
- mixing toward a base rate.

Each agent adopts the most persuasive incoming belief, or its own evidence.

- **The states.** All self-consistent states are generated as in result 11. Counting them is #P-hard.
- **One stable state.** Assume no ring of Bayes updates has likelihood ratios multiplying to exactly $1$. Then at most one state is stable: the least state joined with every activation generator, which may include certainty. Every other state is unstable.
- **Certainty on a ring.** Certainty sustained by a ring of Bayes updates collapses under a little doubt when the ratios multiply to less than $1$, and is stable when they multiply to more.

**Why it may interest.** It handles cycles in (max, ×) trust propagation, which earlier work assumed away (Theodorakopoulos–Baras) or removed (Jøsang).

**Status.** Lean for the uniqueness of the stable state, instability of unsupported certainty, and the greatest-finite-state criterion. Proof + check for stability of supported certainty. Details: [trust-states.md](Applications/WebOfTrust/algorithms/trust-states.md).

---

## Sensitivity

### 13. Higher-order derivatives of equilibria and game values

**Statement.** Let a max-network or a min-max network have edge maps of class $C^k$ that depend on a parameter $\theta$. Suppose every closed walk of maps tight at $\theta_0$ contracts, with product of slopes below $1$.

- **Expansions.** The least solution has one-sided Taylor expansions to order $k$ on each side of $\theta_0$, and it coincides with the locally unique branch of solutions.
- **How the coefficients are computed.** The order-$j$ coefficients are the unique solutions of min-max affine systems on the maps tight through order $j-1$, with max and min exchanged at odd orders on the left. These systems are deterministic discounted games.
- **Strategy pairs.** Near $\theta_0$, the solution is the min over the minimizer's tight strategies of the max over the maximizer's, and the germs are the lexicographic min-max of the strategy pairs' germs.
- **Converse.** Every deterministic discounted game arises as such a first-order system, so first derivatives are as hard as mean-payoff games. If the 2026 preprint's claim on discounted games holds, they become strongly polynomial once the equilibrium is known.
- **One player.** For max-networks the expansions are computed by Dijkstra or Bellman–Ford over Taylor jets ordered lexicographically.

**Why it may interest.** It gives higher-order, one-sided sensitivity for nonsmooth equilibria and game values, where the literature covers first order (Scholtes; Stechlinski–Khan–Barton; Danskin). The regularity comes from contraction of tight cycles instead of being assumed.

**Status.** Lean for the expansions of every order, the identification with the least solution, and the strategy-pair representation and discounted-game construction. The algorithmic consequence is conditional. Details: [minmax-sensitivity.md](Applications/RiccatiFiltering/algorithms/minmax-sensitivity.md), [equilibrium-sensitivity.md](Applications/RiccatiFiltering/algorithms/equilibrium-sensitivity.md), [parametric-germs.md](Applications/SwitchedHybridControl/algorithms/parametric-germs.md).

---

## Applied results

### 14. Switched systems: the least invariant error radius, with worst-case switching certificates

**Statement.** Transitions demand $r_v\ge\min(K_e,a_er_u+b_e)$ above floors, with $a_e,b_e\ge0$. The least radius is computed exactly, with a worst-case switching execution for every mode. That execution is a seed (a floor, a periodic switching cycle, or an unbounded mode) carried along tight transitions.

- **Certificates suffice.** A radius that is invariant, checked by substitution, and attained by an execution at every mode is the least one.
- **Certificates always exist.** This holds for any monotone, continuous, subhomogeneous transitions.
- **Unbounded radii** come only from amplifying cycles.

**Status.** Lean for the certificate (sound and complete), the existence of tight executions, and the unbounded case. Proof + check for parametric germs and static design against adversarial switching. Details: [least-radius.md](Applications/SwitchedHybridControl/algorithms/least-radius.md), [radius-germs.md](Applications/SwitchedHybridControl/algorithms/radius-germs.md), [design-switching.md](Applications/SwitchedHybridControl/algorithms/design-switching.md).

### 15. Smaller applied results

- **Worst Kalman-filter covariance under a budget of shared outage causes.** Each cause removes several scans, possibly on several routes. It is solved exactly, with rule-out/require tables in $G+1$ forced sweeps. Earlier work treats one jammed slot at a time (Zhang–Cheng–Shi–Chen; Qin–Li–Shi–Yu). Proof + check. [outage-budgets.md](Applications/RiccatiFiltering/algorithms/outage-budgets.md).
- **Single crossing.** Running composites of concave nondecreasing maps of $[0,\infty)$ cross at most once, and so do composites of monotone 1-Lipschitz maps such as two-sided clamps against any additive profile. So "first breach" and "peak" queries on storage or population logs take the starting level as the search variable. Lean. [storage-windows.md](Applications/ObstacleProblems/algorithms/storage-windows.md).
- **Budgeted scenario selection under max-merges**, exact for any nondecreasing stage maps; the backward pass extends to max-affine maps by envelopes of lines. Proof + check, envelopes in Lean. [max-affine-calendars.md](Applications/DiscreteEventSystems/algorithms/max-affine-calendars.md).

---

## External claims recorded and reproduced

- **Zhong and Ye**, *Policy Iteration Is Not Polynomial for Deterministic Markov Decision Processes* (arXiv:2609.40147, preprint). Their family was reproduced exactly: Lemma 5.2 for $d\le9$, and the iteration counts.
- **OpenAI**, *Strongly polynomial linear programming* and *Superpolynomial graph diameter of simple polytopes* (November 2026 preprints). Their consequences for the results above are recorded as conditional statements in [PRIOR_ART.md](PRIOR_ART.md).
