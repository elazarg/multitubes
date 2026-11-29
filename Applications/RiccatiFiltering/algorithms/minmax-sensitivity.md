# Sensitivity of min-max Möbius equilibria

The [max-only sensitivity note](equilibrium-sensitivity.md) computes exact one-sided Taylor coefficients of the equilibrium of a max-coupled Möbius network as a parameter moves. Here some vertices minimize. A designer picks the better of two sensor updates while an adversary forwards the worse of two prediction routes, or a harvester caps a patch at a quota or at a neighbor's regrowth, as in the [min-max note](min-max-networks.md). When a noise level, a gain or a target moves, the least fixed point $x^*(\theta)$ of such a network moves with one-sided germs of every order, and they are computed the same way, with min at Min vertices. The answers are:

1. **Theorem A.** Under a cycle condition (C) on the edges tight at $\theta_0$, the order-$m$ coefficient is the unique solution of a min-max-affine system on the options still tight through order $m-1$, with max at Max vertices and min at Min vertices. On the left the two operations swap at every vertex at odd orders. The least fixed point is the only fixed point near $x^*(\theta_0)$, with no uniqueness hypothesis. Under the strict cycle condition (K+) it is also the only finite fixed point.
2. **Proposition L.** Near $\theta_0$, $x^*(\theta)$ is the minimum over the minimizer's tight strategies of the maximum over the maximizer's of strategy-pair least fixed points, so its germ is a lexicographic min-max of pair jets.
3. **Hardness.** The linearized systems are deterministic discounted games, and every such game is the first-order system of an all-tight network with known equilibrium. So computing first-order germs is as hard as solving mean-payoff games.
4. **Counterexamples** show that (C) cannot be dropped, that (K) at $\theta_0$ does not persist without (K+), and that three facts of the max-only case fail: Max vertices can have concave kinks, differentiable vertices can disagree at order two, and one tight strategy pair does not determine the germ.

## Model

Each edge $e:u\to v$ carries $T_e(x,\theta)=(a_e(\theta)x+b_e(\theta))/(c_e(\theta)x+d_e(\theta))$, and its coefficients are polynomials in a scalar parameter $\theta$ with rational coefficients. So are the floors $\ell_v(\theta)$ at Max vertices and the ceilings $\mu_v(\theta)$ at Min vertices. A Min vertex may have no ceiling, which means $+\infty$. The operator is

$$
B_\theta(x)_v=\begin{cases}\max\bigl(0,\ \ell_v(\theta),\ \max_{e:u\to v}T_e(x_u,\theta)\bigr), & v\in V_{\max},\\[2pt]
\min\bigl(\max(0,\mu_v(\theta)),\ \min_{e:u\to v}T_e(x_u,\theta)\bigr), & v\in V_{\min},\end{cases}
$$

and $x^*(\theta)$ is its least fixed point in $[0,\infty]^V$. Write $\hat x=x^*(\theta_0)$. The **options** of a Max vertex are the bottom $0$, the floor and its incoming edges. Those of a Min vertex are its ceiling, clipped at $0$, and its incoming edges. An option is **tight** when its value at $(\hat x,\theta_0)$ equals $\hat x_v$, and a strategy of either player is tight when all its options are. The **slope** of an edge is $\lambda_e=\partial_xT_e(\hat x_u,\theta_0)$.

- **(V) Validity.** On both sides of $\theta_0$ every edge map is a nonnegative Möbius map, tested on Taylor coefficients as in the max-only note.
- **(Fin)** $\hat x$ is finite.
- **(C) Contracting tight cycles.** Every simple cycle of edges tight at $\hat x$ has slope product below $1$.
- **(K+) Strict cycle condition.** At $\theta_0$, the composite $h$ of every simple cycle, read from every base, has $h(0)>0$ or $h'(0)<1$.

Condition **(K)** of the min-max note asks $h(0)>0$ or $h(y)<y$ for all $y>0$. Under (K) the finite fixed point is unique and is the least fixed point, and the exact solver of that note applies. The implementation therefore requires (K) at $\theta_0$ to compute $\hat x$. Theorem A does not use (K). The implementation checks (V), (K) at $\theta_0$, (Fin) and (C), and reports (K+).

**Lemma 0 (tight cycles under (K)).** Assume (K) at $\theta_0$ and (Fin). Let $C$ be a simple cycle of tight edges with base $b$, holonomy $h$, and slope product $\Lambda=h'(\hat x_b)$.

1. If $C$ contains an edge whose map is zero at $\theta_0$, then $\Lambda=0$.
2. Otherwise either $\hat x>0$ along $C$, and then $h(0)>0$ and $\Lambda\le1-h(0)/\hat x_b<1$,
3. or $\hat x=0$ along $C$, and then $b_e(\theta_0)=0$ on every edge of $C$ and $\Lambda=\prod_Ca_e/d_e\le1$, where $\Lambda=1$ can occur.

So under (K), (C) fails exactly at tight cycles of the third kind with $\Lambda=1$. (K+) implies (K), and it excludes those cycles, so it implies (C).

*Proof.* By the chain rule, $\Lambda=h'(\hat x_b)$. A zero map has slope $0$. Otherwise every map on $C$ is positive on $(0,\infty)$, since $a_e>0$ or $b_e>0$. Tightness gives $\hat x_{\mathrm{target}}=T_e(\hat x_{\mathrm{source}})$ along $C$, so once a value is positive the next one is too. If $\hat x_b=0$, then $h(0)=0$, so $T_{e_1}(0)=0$ and so on around $C$, which forces every $b_e=0$ and every value $0$. If $\hat x_b>0$, every value on $C$ is positive, and $h(\hat x_b)=\hat x_b$ rules out the second alternative of (K), so $h(0)>0$. The holonomy is concave, so $h'(p)\le(h(p)-h(0))/p=1-h(0)/p$ at $p=\hat x_b$. In the third case $h(y)=\alpha y/(\gamma y+\delta)$ with $\alpha/\delta=\prod a_e/d_e=h'(0)$, and $h(y)<y$ near $0$ requires $h'(0)\le1$. The map $y/(y+1)$ has $h'(0)=1$. If $h(0)=0$ and $h'(0)<1$, concavity gives $h(y)\le h'(0)y<y$, so (K+) implies (K). $\square$

## Theorem A

The **order-$m$ system** on one side is

$$
z_v=\operatorname{opt}_v\Bigl(\{\text{seed coefficients}\}\cup\bigl\{s_e^m+\lambda_e\,z_u:\ e:u\to v\bigr\}\Bigr),
$$

where each option of $v$ contributes only if it is tight through order $m-1$. Here $\operatorname{opt}_v$ is max at Max vertices and min at Min vertices on the right. The seed coefficients are $0$ for the bottom, the order-$m$ Taylor coefficient of $\ell_v$ for the floor, and for a ceiling the order-$m$ coefficient of its one-sided jet: that of $\mu_v$ when $\mu_v>0$ on that side of $\theta_0$, and $0$ otherwise. The shift $s_e^m$ is the order-$m$ coefficient of the jet transport of $(X_u^0,\ldots,X_u^{m-1},0)$, as in the max-only note.

**Theorem A.** Assume (V), (Fin) and (C).

1. On either side, every order-$m$ system has exactly one solution.
2. There are a neighborhood $N$ of $\hat x$ and $\delta>0$ such that for $|\theta-\theta_0|<\delta$, $B_\theta$ has exactly one fixed point $x(\theta)$ in $N$. It equals the least fixed point $x^*(\theta)$ and depends continuously on $\theta$.
3. Every $x^*_v$ has right and left germs of every order at $\theta_0$. The right germ $X$ has $X^0=\hat x$, and $X^m$ is the solution of the order-$m$ system. The left germ solves the same recursion with its own lower coefficients and tight options, with max and min exchanged at every vertex at odd orders.
4. Under (K+), condition (K) holds at every $\theta$ near $\theta_0$, and $x^*(\theta)$ is the unique finite fixed point of $B_\theta$.

The same proof gives an implicit function theorem around any finite fixed point $\hat y$ of $B_{\theta_0}$ satisfying (C): a unique continuous branch of fixed points through $\hat y$, with germs given by the same recursion. Only the identification with the least fixed point needs $\hat y=\hat x$.

*Proof.* **Step 1 (weights).** By (C) there is $\mu<1$ with $\prod_C\lambda_e<\mu^{|C|}$ for every simple cycle $C$ of tight edges. Let $w_v$ be the largest value of $\mu^{-|W|}\prod_W\lambda_e$ over walks $W$ of tight edges ending at $v$, the empty walk included. A walk splits into a walk with distinct vertices and simple cycles, each cycle contributing a factor below $1$, so $w_v$ is finite and at least $1$. For a tight edge $e:u\to v$, $\lambda_ew_u\le\mu w_v$.

**Step 2 (item 1).** Let $\Phi(z)_v$ be a maximum or a minimum of finitely many rows, each a constant or $s+\lambda_ez_u$ for a tight edge $e:u\to v$, with at least one row at every vertex. For the norm $\|z\|_w=\max_v|z_v|/w_v$, $\Phi$ is a $\mu$-contraction: maxima and minima are $1$-Lipschitz for the sup distance, so $|\Phi(z)_v-\Phi(z')_v|\le\max_e\lambda_e|z_u-z'_u|\le\mu w_v\|z-z'\|_w$. By Banach's theorem $\Phi$ has exactly one fixed point. The order-$m$ systems are of this form. Their option sets are nonempty because every vertex has a tight option at the fixed point $\hat x$, and the options attaining order $m-1$ are tight through order $m-1$.

**Step 3 (item 2).** Near $(\hat x,\theta_0)$, options that are not tight stay strictly on the losing side by continuity. So $B_\theta$ agrees there with $\tilde B_\theta$, the operator restricted to tight options. The tight edge maps satisfy $\partial_xT_e(y,\theta)\to\lambda_e$ as $(y,\theta)\to(\hat x_u,\theta_0)$. Fix $\mu'\in(\mu,1)$. Choose $r>0$ and $\delta>0$ such that on $N=\{x\in[0,\infty)^V:\|x-\hat x\|_w\le r\}$ and for $|\theta-\theta_0|<\delta$: $B_\theta=\tilde B_\theta$, $\tilde B_\theta$ is a $\mu'$-contraction, and $\|\tilde B_\theta(\hat x)-\hat x\|_w\le(1-\mu')r$. This is possible because $\tilde B_{\theta_0}(\hat x)=\hat x$. Then $\tilde B_\theta$ maps $N$ into itself, as it preserves nonnegativity, and has one fixed point $x(\theta)$ there, continuous in $\theta$. It is the only fixed point of $B_\theta$ in $N$.

For the least fixed point, the Kleene iterates $B_\theta^k(0)$ increase to $x^*(\theta)$, since the maps are continuous. They are finite, because a Min vertex without incoming edges or ceiling would make $\hat x$ infinite. At $\theta_0$ they increase to a fixed point below $\hat x$, which is $\hat x$. Choose $k$ with $B_{\theta_0}^k(0)\ge\hat x-(r/2)w$. By continuity in $\theta$, $B_\theta^k(0)\ge\hat x-rw$ for $\theta$ near $\theta_0$. The least fixed point lies below every fixed point, so

$$
\hat x-rw\ \le\ B_\theta^k(0)\ \le\ x^*(\theta)\ \le\ x(\theta)\ \le\ \hat x+rw.
$$

Hence $x^*(\theta)\in N$, and $x^*(\theta)=x(\theta)$. This local sandwich uses neither (K) nor any uniqueness of finite fixed points.

**Step 4 (existence of germs).** By Proposition L below, on the right of $\theta_0$, $x^*(\theta)$ is a finite min-max of functions $P_{\sigma,\tau}(\theta)$ that are analytic on a neighborhood of $\theta_0$. Each clipped ceiling is replaced on that side by the polynomial it equals there. The right germ of a maximum of finitely many functions with right germs is the lexicographic maximum of their germs. If $f_i=p_i+o(t^k)$ and the truncated jet $p_i$ is lexicographically below $p^*$, then $p^*-p_i\ge ct^j$ for some $j\le k$ and $c>0$, so $f_i$ lies below the functions with jet $p^*$ for small $t>0$. The same holds for minima. So every $x^*_v$ has right germs of every order, and left germs likewise, in the alternating order.

**Step 5 (the recursion, item 3).** Near $\theta_0$, $x^*_v(\theta)=\operatorname{opt}$ over tight options of their values at $(x^*(\theta),\theta)$, by Step 3. The germ of an option is the seed jet, or $J_e(X_u)$ by the chain rule for germs. The germ of a finite maximum or minimum is the lexicographic maximum or minimum of the germs, truncation to order $j$ is monotone, and $J_e(X)^{\le j}$ depends only on $X^{\le j}$. So the options attaining $X_v^{\le m-1}$ are exactly those tight through order $m-1$. They share their coefficients below order $m$, so $X_v^m$ is the maximum (at Max vertices) or minimum (at Min vertices) of their order-$m$ coefficients $s_e^m+\lambda_eX_u^m$ and seed coefficients. Thus $X^m$ solves the order-$m$ system, which by item 1 has no other solution. On the left the comparison key at order $m$ is $(-1)^mX^m$, so at odd orders the maximum becomes a minimum and the minimum a maximum, at every vertex.

**Step 6 (item 4).** At $\theta_0$, (K+) implies (K) by Lemma 0. A cycle with $h(0,\theta_0)>0$ keeps $h(0,\theta)>0$ nearby. A cycle with $h(0,\theta_0)=0$ has $h'(0,\theta_0)<1$, so nearby either $h(0,\theta)>0$, or $h(0,\theta)=0$ with $h'(0,\theta)<1$ by continuity, and then $h(y,\theta)<y$ for $y>0$ by concavity. There are finitely many cycles and bases, so (K) holds on a neighborhood. By the Corollary to Theorem U of the min-max note, $B_\theta$ then has at most one finite fixed point, and $x^*(\theta)$ is finite by item 2. $\square$

## Proposition L: tight strategy pairs

For a pair of tight strategies $(\sigma,\tau)$, let $P_{\sigma,\tau}(\theta)$ be the fixed point in $N$ of the pair operator $\tilde B_{\theta,\sigma,\tau}$, which follows $\sigma$ at Max vertices and $\tau$ at Min vertices. Its graph is functional, and its cycles are tight, so by (C) the Jacobian $I-\Lambda_{\sigma,\tau}$ is invertible. By the analytic implicit function theorem, $P_{\sigma,\tau}$ is the analytic branch through $\hat x$.

**Proposition L.** Assume (V), (Fin) and (C). For $\theta$ near $\theta_0$,

$$
x^*(\theta)=\min_\tau\max_\sigma P_{\sigma,\tau}(\theta)=\max_\sigma\min_\tau P_{\sigma,\tau}(\theta)
$$

coordinatewise, where $\sigma$ and $\tau$ range over the strategies of the two players made of options tight at $\hat x$. Hence the right germ of $x^*_v$ is the lexicographic minimum over $\tau$ of the lexicographic maximum over $\sigma$ of the jets of $P_{\sigma,\tau,v}$, and the left germ is the same in the alternating order.

*Proof.* On $N$ and for $\theta$ near $\theta_0$, $\tilde B_\theta=\min_\tau\tilde B_{\theta,\tau}$ pointwise, where $\tilde B_{\theta,\tau}$ follows $\tau$ at Min vertices. Each $\tilde B_{\theta,\tau}$ is a monotone $\mu'$-contraction of $N$ into itself, because $\tilde B_{\theta_0,\tau}(\hat x)=\hat x$ for a tight $\tau$. Let $x_\tau(\theta)$ be its fixed point in $N$. From $\tilde B_\theta\le\tilde B_{\theta,\tau}$ we get $x(\theta)\le\tilde B_{\theta,\tau}(x(\theta))$, and the iterates of the monotone contraction from $x(\theta)$ increase to $x_\tau(\theta)$, so $x(\theta)\le x_\tau(\theta)$. A $\tau$ attaining the minimum in $\tilde B_\theta(x(\theta))$ has $\tilde B_{\theta,\tau}(x(\theta))=x(\theta)$, so $x_\tau(\theta)=x(\theta)$. Thus $x=\min_\tau x_\tau$, and in the same way $x_\tau=\max_\sigma P_{\sigma,\tau}$. The max-min form follows symmetrically from $\tilde B_\theta=\max_\sigma\tilde B_{\theta,\sigma}$. The analytic branch stays in $N$ near $\theta_0$, and fixed points in $N$ are unique, so the two descriptions of $P_{\sigma,\tau}$ agree. $\square$

Strategies with options that are not tight must be excluded. A Min vertex with ceiling $1$ and the loop $(1-\theta)y+1$ has $x^*=1$ near $\theta_0=0$. The pair that follows the loop has value $\infty$ at $\theta_0$ and $1/\theta$ for $\theta>0$, which has no germ at $\theta_0$.

## Work and hardness

After the change of variables $z_v=w_vz'_v$, the order-$m$ system becomes $z'_v=\operatorname{opt}(s/w_v+(\lambda_ew_u/w_v)z'_u)$. That is a deterministic discounted game: at $v$ its owner picks an option, collects the reward $s/w_v$, and moves to $u$ with discount $\lambda_ew_u/w_v\le\mu<1$, or stops at a seed. With one player the system is a linear program, as in the max-only note.

**Nested strategy iteration.** The implementation solves each system as the solver of the min-max note does: the maximizer's ascent, with each strategy answered by the minimizer's descent. A pair of strategies is evaluated by giving the base of each cycle of its functional graph the value $A/(1-B)$ of its affine composite, where $B<1$, and propagating. For a fixed maximizer strategy $\sigma$, switching the minimizer to strictly smaller rows at the current value $z$ gives an operator with $\Phi'(z)\le z$, strictly at switched vertices. Iterating that monotone contraction from $z$ decreases to its fixed point, so the value strictly decreases at switched vertices and no strategy repeats. The descent ends at the fixed point of $\Phi_\sigma$. Switching the maximizer to strictly larger rows at that point gives $\Phi'_{\sigma'}(z)\ge z$, strictly at switched vertices, so the outer values strictly increase and no maximizer strategy repeats. At the end no row improves at either player, and the value solves the system, uniquely by Theorem A. The iteration counts are bounded only by the numbers of strategies. In the checks below no system needed more than 4 outer iterations or 6 evaluations.

**Proposition H (first-order germs are mean-payoff hard).** Every deterministic discounted game in which every vertex has a move, with discounts $\lambda_e\in[0,1)$ and rational rewards $s_e$, is the first-order system of a network satisfying (V), (Fin), (C) and (K+) whose equilibrium at $\theta_0$ is known. Give the network the game's vertices and players, and for each move $v\to u$ the edge $u\to v$ with $T_e(y,\theta)=\lambda_ey+(1-\lambda_e)+s_e\theta$, with no floors or ceilings and $\theta_0=0$. Then $\hat x=(1,\ldots,1)$, every edge is tight with slope $\lambda_e$ and first-order shift $s_e$, and the right derivative of $x^*$ is the vector of values of the game.

*Proof.* Every constant term $1-\lambda_e$ is positive at $\theta_0$, so (V) holds near $0$, every cycle composite has $h(0)>0$, and (K+) and (K) hold. Every vertex has a move, hence an incoming edge, without which a Max vertex would keep only the bottom $0$. Every edge has value $\lambda_e+1-\lambda_e=1$ at the all-ones family, which is therefore a finite fixed point, the least one by Theorem U of the min-max note, and every edge is tight. Products of discounts below $1$ give (C). The first-order system is $z_v=\operatorname{opt}_e(s_e+\lambda_ez_u)$, whose unique solution is the vector of values of the discounted game. $\square$

By Theorem 9 of Zwick and Paterson, *The complexity of mean payoff games on graphs* (TCS 1996), a discounted game with discount $\lambda$ and rewards $(1-\lambda)w_e$ has values within $2n(1-\lambda)W$ of the mean-payoff values for weights $|w_e|\le W$. With $\lambda=1-1/(4n^3W)$ the error is at most $1/(2n^2)$, and mean-payoff values are rationals with denominator at most $n$, which differ pairwise by at least $1/n^2$. So the nearest such rational to a first-order coefficient is the mean-payoff value. The rewards have polynomially many bits. Computing first-order germs of min-max networks in polynomial time would therefore solve mean-payoff games in polynomial time, even with $x^*(\theta_0)$ known and affine edge maps. In particular, no polynomial bound on the nested strategy iteration is claimed.

The reduction also runs the other way. After the gauge rescaling at the start of this section, each order-$m$ system is a deterministic discounted game with real rewards and discounts at most $\mu<1$, whose stopping moves are the seeds. Theorem 11 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI, [README](https://github.com/openai/math/blob/main/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md); a lead in [PRIOR_ART.md](../../../PRIOR_ART.md), proofs not verified here) claims such games in strongly polynomial time. If it holds, the right and left germs of every order are computable in strongly polynomial time once $\hat x$ and its tight edges are known, and Proposition H is an equivalence with a polynomially solvable problem rather than a hardness result. Computing $\hat x$ itself for Möbius maps is not covered.

## Counterexamples

**CE1 (a degenerate tight cycle).** One vertex with the loop $T(y,\theta)=(y+\theta^2)/(y+1)$, at $\theta_0=0$. At $\theta_0$ the loop is $y/(y+1)$, so (K) holds and (K+) fails. Its fixed points satisfy $y^2=\theta^2$, so $x^*(\theta)=|\theta|$, with right germ $(0,1,0,\ldots)$ and left germ $(0,-1,0,\ldots)$. The loop is tight at $\hat x=0$ with slope $1$, so (C) fails. The first-order system is $z=\max(0,0+z)$ for a Max vertex and $z=0+z$ for a Min vertex with ceiling $1$, and both have a ray of solutions. The germs exist, but the recursion does not determine them. Lemma 0 shows that under (K) this degenerate case is the only way (C) can fail.

**CE2 ((K) at $\theta_0$ does not persist).** A Min vertex with ceiling $1$ and the loop $(1+\theta)y/(y+1)$. At $\theta_0=0$, (K) holds and (K+) fails. For small $\theta>0$ the loop has $h'(0)=1+\theta>1$, (K) fails, and $B_\theta$ has the two finite fixed points $0$ and $\theta$, for example $0$ and $1/100$ at $\theta=1/100$. Item 4 of Theorem A therefore needs (K+), not just (K) at $\theta_0$. The tight loop at $0$ has slope $1$, so the implementation reports a degenerate tight cycle.

**CE3 (max-only facts that fail).**

- *Concave kinks at Max vertices.* In the max-only case $x^*_v$ is a maximum of smooth functions, so $\delta^+_v\ge\delta^-_v$. In the *designer link* demonstration, a Max vertex $A$ with floor $1/2$ receives $((1+\theta)/2)y+(1+\theta)$ from a Min vertex $B$. That vertex takes the better of the routes $y/2+1$ and $2y/3+2/3$ from $A$. At $\theta_0=0$ both routes are tight and $A=B=2$. Following the slow route gives $A=6(1+\theta)/(3-\theta)$, the fast one $A=4(1+\theta)/(2-\theta)$, and the Min vertex takes the smaller, so $x^*_A$ is the minimum of the two. The right coefficients are $c_j=2\cdot3^{-j}+2\cdot3^{1-j}$ and the left ones $c_j=2\cdot2^{-j}+2\cdot2^{1-j}$, so $\delta^+_A=8/3<3=\delta^-_A$. The checks found 67 concave kinks at Max vertices and 109 convex kinks at Min vertices.
- *A differentiable vertex differing at order two.* In the max-only case a differentiable vertex agrees with itself through order two. Take Max vertices $s$ with floor $1$ and $a$ with floor $1+\theta$, the edge $s\to a$ with map $(1-\theta)y$, and a Min vertex $b$ with ceiling $1+\theta+\theta^2$ fed by the identity from $a$. Then $x^*_a=1+|\theta|$ and $x^*_b=\min(1+\theta+\theta^2,1+|\theta|)$. Vertex $b$ has right germ $(1,1,0)$ and left germ $(1,1,1)$, so it is differentiable at $0$, and its sides differ at order two. The checks found 54 such vertices.
- *One tight pair is not enough.* Differentiating along a single strategy pair tight at $\theta_0$ gives the germ of one $P_{\sigma,\tau}$. Proposition L needs the lexicographic min-max over all tight pairs. The checker requires this broken variant to fail.

## Exact arithmetic

The solver of the min-max note returns values $p+q\sqrt r$, one quadratic field per closed walk. The implementation works in the field generated by the equilibrium values, exactly as the max-only note does. Lemma 3 of that note holds with the same proof, which follows tight and attaining options backwards and never uses the player of a vertex. So all germ coefficients of one vertex lie in one quadratic field, and the checker asserts this.

## Algorithm and complexity

1. Check (V) from Taylor coefficients and (K) at $\theta_0$ by the Bellman–Ford test of the min-max note.
2. Solve at $\theta_0$ with the min-max note's nested strategy iteration. Stop if no finite fixed point exists.
3. Build the field, and mark the options tight at order $0$ by exact comparison. Check (C) by multiplicative Bellman–Ford on the tight edges of positive slope. A cycle with product at least $1$ is reported as a degenerate tight cycle.
4. For each side and $m=1,\ldots,k$, form the system over the options tight through order $m-1$, solve it by nested strategy iteration, and keep the options attaining the solution.
5. Report both germs, differentiability, the order through which the two sides agree, the tight and attaining options, whether (K+) holds, and the iteration counts.

The jet transports cost $O(k^3m)$ field operations on one side, and one strategy evaluation costs $O(n+m)$. The solve at $\theta_0$ and the systems use nested strategy iteration, with no polynomial bound claimed. By Proposition H, such a bound for the systems would put mean-payoff games in polynomial time.

## Examples

```sh
python3 minmax_sensitivity.py
```

- **Designer link** ($\theta_0=0$, order $3$). As in CE3: $A$ has right coefficients $8/3,8/9,8/27$ and left coefficients $3,3/2,3/4$, a concave kink at a Max vertex. $B$ attains its right germ through the slow route and its left germ through the fast one.
- **Duel** ($\theta_0=0$, order $3$). Three Riccati loops $a$, $b$, $c$ with squared gain $2$, observation noise $1$ and process noise $1+\theta$, $1+\theta+\theta^2$ and $1-\theta$ all sit at $\sqrt2/2$. An adversary forwards the worse of $a$ and $b$ after an outage step $y+1$, and a designer the better of $a$ and $c$. An archive, a Min vertex with ceiling $2$, takes the better of the update with gain $1$, process noise $1/2$ and observation noise $2$ applied to the adversary's value, and the designer's value. At $\theta_0$ the adversary and the designer both sit at $1+\sqrt2/2$, and the archive at $(38+8\sqrt2)/47$ through the adversary. The adversary is differentiable, with $b$ winning at order two. The designer has right slope $(1-\sqrt2)/4$ from $c$ and left slope $(\sqrt2-1)/4$ from $a$.
- **Unstocked** ($\theta_0=0$, order $4$). A Max vertex $u$ receives $y/2+\theta^2$ from a Min vertex $v$ with ceiling $3$, which takes the smaller of $y$ and $y/(y+1)$ from $u$. The tight cycle through both players sits at $0$ with slope product $1/2$, the second alternative of (K). Both vertices have the germ $(0,0,2,0,\cdot)$ on both sides, with fourth coefficients $-4$ at $u$ and $-8$ at $v$.
- **Degenerate.** CE1 is reported as a degenerate tight cycle.

## Run the examples and checks

```sh
python3 minmax_sensitivity.py
python3 minmax_sensitivity.py network.json --order 3
python3 minmax_sensitivity_check.py            # about 270 s
python3 minmax_sensitivity_check.py --quick    # about 40 s
```

The input format is that of the [max-only sensitivity note](equilibrium-sensitivity.md), with `min_vertices` and `ceilings` as in the [min-max note](min-max-networks.md). A ceiling may be a polynomial, or `"infinity"` for none, and floors are given at Max vertices only. The output gives, for every vertex, its player, the exact and approximate right and left coefficients, differentiability, the order through which the sides agree, and the tight and attaining options. It also gives the status (`finite`, `no finite equilibrium`, `hypothesis fails` with the cycle violating (K), or `degenerate tight cycle` with the cycle violating (C)), whether (K+) holds, the field's generators, and the outer and inner iterations per order. [Implementation](minmax_sensitivity.py), [checker](minmax_sensitivity_check.py).

The checker never forms jets, tight options or linearized systems. Its ground truth is exact two-player equilibria at $\theta_0\pm jh$, $j=1,\ldots,7$, $h=10^{-7}$, from the min-max solver, each confirmed as a fixed point by substitution in 140-digit decimals. Under (K) at the sample point the finite fixed point is unique, so the substitution certifies it. One-sided coefficients $c_1,\ldots,c_4$ come from the $7\times7$ Vandermonde system of the samples on each side and must agree to relative $10^{-10}$. The networks come from these families.

- *Designed.* Prescribed polynomial trajectories, with ties at both players that persist through order $0$ to $3$ and break at the next order.
- *Copies.* Copies of one two-player component agreeing to a chosen order, feeding a common Max sink and a common Min chooser.
- *Generic.* Random two-player networks with floors and ceilings that cross zero.
- *Zero cycles.* Tight cycles at value $0$ through both players, the second alternative of (K).
- *Discounted games.* All-tight networks whose first-order system is an arbitrary discounted game, compared with the game values by enumeration of positional strategies. Encodings of mean-payoff games with the discount of Zwick and Paterson must recover the mean-payoff values by rounding.

The checker also compares Proposition L, computed from its own power series, on every instance with at most 400 tight pairs. It checks (C) by brute force over the simple cycles of the tight edges, compares the all-Max case with the [max-only solver](equilibrium_sensitivity.py), and compares the test of (K+) with brute force over every simple cycle and base. It replays CE1, CE2, the closed forms of the designer link and the status tests. Six broken variants must be caught: max at every vertex, no refinement, no swap on the left, a swap at Max vertices only, a swap at Min vertices only, and one strategy pair. One full run printed:

```text
Checked in 270.3s (solver 14.7s):
  Max vertices tied through order 4 on a side: 131
  Max vertices with a concave kink: 67
  Max vertices with a convex kink: 504
  Max vertices without a derivative: 571
  Min vertices tied through order 4 on a side: 122
  Min vertices with a concave kink: 412
  Min vertices with a convex kink: 109
  Min vertices without a derivative: 521
  all-Max coefficients compared: 12016
  all-Max instances compared with equilibrium_sensitivity: 360
  counterexample 1: degenerate tight cycle, x* = |theta|, ray of solutions: 2
  counterexample 2: (K) at theta0, two finite fixed points at theta0 + 1/100: 1
  differentiable, sides first differ at order 2: 54
  differentiable, sides first differ at order 3: 414
  differentiable, sides first differ at order 4: 53
  discounted games vs enumeration: 400
  discounted games: most outer iterations: 4
  mean-payoff games recovered from first-order germs: 100
  most evaluations in one system: 5
  most outer iterations in one system: 4
  most tight strategy pairs in one instance: 216
  mutant caught: max everywhere: 566
  mutant caught: no refinement: 657
  mutant caught: no swap on the left: 570
  mutant caught: one strategy pair: 704
  mutant caught: swap at Max vertices only: 429
  mutant caught: swap at Min vertices only: 451
  pair-germ formula (lexmin-lexmax over tight strategy pairs) checked: 993
  strict cycle tests: 2000
  tight simple cycles at value 0: 319
  tight simple cycles checked for contraction: 3264
  tight simple cycles through both players: 1199
  vertices: 3858
All checks passed.
```

## Related work

- **First order, in general form.** Marginal values of matrix games go back to Mills (1956, *Marginal values of matrix games and linear programs*, read through the secondary sources below). Rosenberg and Sorin, *An operator approach to zero-sum repeated games* (Israel J. Math. 121, 2001), extend Mills's formula, by which the derivative of the value along a perturbation is the value of the perturbation over the optimal strategy sets, to compact games. Attia, Oliu-Barton and Saona, *Marginal values of a stochastic game* ([Math. Oper. Res.](https://doi.org/10.1287/moor.2023.0297)), compute first-order marginal values of discounted stochastic games under perturbations of payoffs and transitions. Akian, Gaubert and Nussbaum ([arXiv:1201.1536](https://arxiv.org/abs/1201.1536), Trans. AMS 2016) work with semidifferentials of nonexpansive maps at their fixed points, motivated by Shapley operators. Gaubert, Katz and Sergeev, *Tropical linear-fractional programming and parametric mean payoff games* (J. Symbolic Comput., 2012), treat mean payoff games over germs: first-order perturbations of the weights, compared lexicographically, for deterministic game values. Theorem A at order one is an instance of this body of work.
- **Nested refinement in the discount parameter.** Veinott's sensitive discount optimality, Federgruen (*On the functional equations in undiscounted and sensitive discounted stochastic games*, Mathematisch Centrum, 1977), and Bewley and Kohlberg's asymptotic theory of stochastic games refine strategies order by order on successively restricted sets of optimal actions. That is the pattern of the recursion here, but in the discount factor rather than in a data parameter.
- **The max-only case** and its references to nonsmooth implicit functions are in the [max-only note](equilibrium-sensitivity.md). Strategy iteration for the systems follows the [min-max note](min-max-networks.md), and the reduction from mean-payoff games to discounted games is that of Zwick and Paterson.

No source checked states higher-order one-sided germs of min-max Möbius equilibria in a data parameter through contracting min-max-affine systems with the odd-order swap. The same holds for hypothesis (C) and CE1–CE3, the local sandwich without (K), the representation by tight strategy pairs, and the mean-payoff hardness of the first-order system. These are unreferenced in the sources checked, which is weaker than knowing they are new.

## Formalization

**Status.** Theorem A, Proposition L and Proposition H are the two-player part of [result 13](../../../RESULTS.md#result-13) of the results list; the one-player parts are in the [max-only sensitivity note](equilibrium-sensitivity.md#formalization) and the [parametric germs note](../../SwitchedHybridControl/algorithms/parametric-germs.md#formalization). **[Lean](../../../RESULTS.md#status-tags)**, with the declarations below, for first order, with a local implicit function theorem; every higher order on both sides; the identification of the least fixed point with the local branch, and its expansions of order $k$ (Theorem A); the strategy-pair representation, with a saddle point and lexicographic min-max germs (Proposition L), under two added hypotheses: every vertex has an incoming edge, and the tight edge maps are nondecreasing near the equilibrium; and every deterministic discounted game as a first-order system, also of the least fixed point (Proposition H). **proof + check** for the reduction from mean-payoff games through Theorem 9 of Zwick and Paterson, which the checker confirms by recovering the mean-payoff values of 100 games from first-order germs. The checker above compares with exact solves at sample points on both sides of $\theta_0$ on two-player networks with 3,858 vertices in all, and requires six broken variants to fail. **conditional** for the algorithmic consequence, strongly polynomial germs once the equilibrium is known, on Theorem 11 of the 2026 preprint, a **lead** in [PRIOR_ART.md](../../../PRIOR_ART.md).

The statements the note reuses are formalized. The germ of a finite maximum on both sides is [`hasRightGerm_of_eventually_eq_sup'`, `hasLeftGerm_of_eventually_eq_sup'`](../../../Maths/Recursion/OneSidedGerm.lean), and the minimum is its order dual. The chain rule that defines the jet transport is [`HasRightGerm.comp_contDiffAt`](../../../Maths/Recursion/GermComposition.lean). The comparison behind uniqueness under (K) is formalized in [`MinMaxBellman`](../../../Maths/Multitubes/MinMaxBellman.lean). First order is formalized for both players and both sides, with weaker hypotheses than above: each tight edge map differentiable at one point, the others continuous, no monotonicity, and any family of fixed points converging to x̂. The first-order system on the tight edges is a weighted contraction, so it has a unique solution, and the right (left) germ of every vertex is that solution with the players as given (exchanged); under strict differentiability a locally unique branch of fixed points through x̂ exists ([`existsUnique_realMinMax_eq`, `existsUnique_hasRightGerm_of_realMinMax_eq`, `existsUnique_hasLeftGerm_of_realMinMax_eq`, `exists_realMinMax_branch_of_walkProd_lt_one`](../../../Maths/Multitubes/MinMaxGerm.lean)). Orders two and above are formalized too: the order-`m + 1` coefficient is the unique solution of the min-max affine system on the edges tight through order `m`, with the players exchanged at odd orders on the left, for the locally unique branch and for any convergent family of fixed points ([`exists_hasRightGerm_higherOrder_of_walkProd_lt_one`, `exists_hasLeftGerm_higherOrder_of_walkProd_lt_one`, `exists_realMinMax_branch_higherOrder`](../../../Maths/Multitubes/MinMaxGermHigher.lean)). The least fixed point is the local branch: under continuity in the parameter its Kleene iterates converge, and for a finite least fixed point satisfying the cycle condition the least fixed points near the base parameter are finite, converge, and carry the first-order germs ([`lfp_minMaxBellmanOrderHom_eq_iSup_iterate`, `exists_lfp_minMaxBellman_eq_branch`, `exists_lfp_bellman_eq_branch`](../../../Maths/Multitubes/MinMaxLeastFixedPoint.lean)). Combining the higher orders with this identification gives Theorem A(3) for the least fixed point: when every tight edge map is $C^k$ at the base point, the least fixed point has right and left germs of order $k$ at every vertex, and its coefficients solve the order-by-order systems, on the left with the players exchanged at odd orders ([`Maths.exists_lfp_minMaxBellman_higherOrderGerm`](../../../Maths/Multitubes/MinMaxLeastFixedPoint.lean)). Proposition L is formalized in both min-max forms, with a saddle point of tight strategy pairs: for $\theta$ near $\theta_0$ some tight strategy $s$ has $P_{\sigma,s}\le x\le P_{s,\tau}$ for all tight $\sigma,\tau$, with $x=P_{s,s}$, for any fixed points and any fixed points of the pair operators that tend to $\hat x$ ([`Maths.eventually_exists_strategyPair_saddlePoint`, `Maths.eventually_eq_ciInf_ciSup_strategyPair`](../../../Maths/Multitubes/MinMaxStrategyGerm.lean)). The right germ is the lexicographic min-max of the jets of the tight pairs and the left germ the same in the alternating order, at order $k$ on both sides when the tight edge maps are $C^k$, with $C^k$ local branches of the pairs in place of analytic ones ([`Maths.hasRightGerm_of_strategyPair`, `Maths.hasLeftGerm_of_strategyPair`, `Maths.exists_strategyPair_branch`, `Maths.exists_hasRightGerm_eq_lexMinMax`, `Maths.exists_hasLeftGerm_eq_lexMinMax`](../../../Maths/Multitubes/MinMaxStrategyGerm.lean)), from the germs of finite min-max values ([`Maths.hasRightGerm_of_eventually_eq_ciInf_ciSup`, `Maths.hasLeftGerm_of_eventually_eq_ciInf_ciSup`](../../../Maths/Multitubes/MinMaxStrategyGerm.lean)). Two hypotheses are added: every vertex has an incoming edge, and the tight edge maps are nondecreasing in the state on a common ball around the source values of $\hat x$, for all $\theta$ near $\theta_0$. Under (V) every edge map is a nonnegative Möbius map, so the second holds, but it cannot be dropped in general. A Min vertex $u$ with the options $-y_v/2$ and the constant $-\theta/2$, fed by a Max vertex $v$ with the single option $-y_u/2+\theta$, has every option tight at $\hat x=0$ for $\theta_0=0$. For $\theta>0$ the fixed point near $0$ has $x_v=4\theta/3$, while the minimum over $\tau$ of the pair values at $v$ is $5\theta/4$. Proposition H is formalized with real rewards, for games in which every vertex has a move: the edge maps are nonnegative Möbius maps near $0$, the all-ones family is a fixed point at which every edge is tight, the map of every nonempty walk is positive at $0$, so (K) and (K+) hold, and (C) holds ([`Maths.eventually_isNonnegMobius_discountedGameMap`, `Maths.realMinMax_discountedGameMap_one`, `Maths.tightEdges_discountedGameMap`, `Maths.walkMap_discountedGameMap_pos`, `Maths.walkProd_discountedGameDeriv_lt_one`](../../../Maths/Multitubes/MinMaxStrategyGerm.lean)). The real fixed point is unique for every $\theta$, its right germ at $0$ is $(1,\delta)$ with $\delta$ the values of the game, its left germ is the same with the players exchanged, and near $0$ it is the least fixed point on $[0,\infty]$ ([`Maths.existsUnique_realMinMax_discountedGameMap`, `Maths.hasRightGerm_discountedGameMap`, `Maths.eventually_lfp_discountedGameTransport`, `Maths.hasRightGerm_lfp_discountedGameTransport`](../../../Maths/Multitubes/MinMaxStrategyGerm.lean)). The reduction from mean-payoff games through Theorem 9 of Zwick and Paterson is not formalized. Of Lemma 0, cases 2 and 3 are formalized for the holonomy as a nonnegative Möbius map: at a positive fixed point $h(0)>0$ and the multiplier is at most $1-h(0)/p<1$, at the fixed point $0$ the upper right entry vanishes and the multiplier is at most $1$, and $y/(y+1)$ attains $1$ ([`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_holonomyCondition`, `Maths.ConcaveCrossing.IsNonnegMobius.entry_01_eq_zero_of_mobius_zero_eq_zero`, `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_zero_le_one`, `Maths.ConcaveCrossing.exists_holonomyCondition_deriv_mobius_zero_eq_one`](../../../Maths/Multitubes/MobiusTightCycle.lean)). So are the dichotomy along a tight closed walk of nonzero maps, positive everywhere or zero everywhere with $b_e=0$, and the implications from (K+) to (K) and to (C) ([`Maths.Transport.tightCycle_pos_or_eq_zero`, `Maths.ConcaveCrossing.IsNonnegMobius.holonomyCondition_of_strictHolonomyCondition`, `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_lt_one_of_strictHolonomyCondition`](../../../Maths/Multitubes/MobiusTightCycle.lean)). The chain rule $\Lambda=\prod_C\lambda_e$, the formula $h'(0)=\prod_Ca_e/d_e$, and case 1 at the level of the cycle are not formalized. CE1 is formalized for the Max vertex, with the fixed point $|\theta|$, its germs, and the ray of solutions of the first-order system, but not for the Min vertex ([`Maths.realMinMax_degenerateLoopMap_eq_iff`, `Maths.hasRightGerm_abs`, `Maths.hasLeftGerm_abs`, `Maths.realMinMax_firstOrder_degenerateLoopMap_eq_iff`](../../../Maths/Multitubes/MinMaxGermExamples.lean)). CE2 is formalized ([`Maths.unstableLoopMap_zero_lt`, `Maths.not_unstableLoopMap_holonomyCondition`, `Maths.exists_ne_realMinMax_unstableLoopMap`, `Maths.hasDerivAt_unstableLoopMap`](../../../Maths/Multitubes/MinMaxGermExamples.lean)). CE3 is formalized at first order: the designer link satisfies the network equations near $0$ with right germ $(2,8/3)$ and left germ $(2,3)$ at $A$, and the fast pair, tight at $0$, has right germ $(2,3)$, so one tight pair is not enough ([`Maths.designerA_eq`, `Maths.hasRightGerm_designerA`, `Maths.hasLeftGerm_designerA`, `Maths.hasRightGerm_designerFast`](../../../Maths/Multitubes/MinMaxGermExamples.lean)). The order-two example is formalized through its explicit value $\min(1+\theta+\theta^2,\max(1+\theta,1-\theta))$, not as the least fixed point of its network ([`Maths.orderTwoValue`, `Maths.hasRightGerm_orderTwoValue`, `Maths.hasLeftGerm_orderTwoValue`](../../../Maths/Multitubes/MinMaxGermExamples.lean)). The higher coefficients $c_j$ of the designer link are not formalized. The remark on strategies that are not tight is formalized: the loop is not tight, and the pair following it has the fixed point $1/\theta$, which has no right germ ([`Maths.realMinMax_nonTightLoopMap_eq_iff`, `Maths.realMinMax_trueLoopChoice_nonTightLoopMap_eq_iff`, `Maths.not_hasRightGerm_one_div`](../../../Maths/Multitubes/MinMaxGermExamples.lean)).
