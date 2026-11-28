# Min-max networks: generation, uniqueness and strategy iteration

The [least-fixed-point note](max-coupled-networks.md) and the [fixed-level note](mobius-fixed-levels.md) treat networks coupled by maxima only. Here a second player is added. Some vertices take the worst case over their incoming routes and others the best. A designer picks the better of two sensors while an adversary picks the worse of two prediction routes, or a harvester caps a patch at a quota or at a neighbour's regrowth. The three questions are whether holonomy generation, uniqueness and the exact algorithm survive. The answers are:

1. **Generation survives, but only relative to one player's strategy.** Every fixed point is the least lax majorant of the floors joined with its values on the cycles of a tight strategy pair. The majorant is taken for the max operator obtained by fixing the minimizer's choices. Dually, it is the greatest lax minorant for the min operator obtained by fixing the maximizer's choices. Through the full min-max operator the statement is false, and fixed points are closed neither under joins nor under meets.
2. **Uniqueness survives, with a hypothesis that differs from the max-only one.** For concave nondecreasing edge maps, suppose every cycle composite $h$ has $h(0)>0$ or $h(y)<y$ for all $y>0$. Then every finite post-fixed point lies below every pre-fixed point, so the finite fixed point is unique and is the least fixed point. The max-only theorem also accepts cycles with $h(0)=0$ and no positive fixed point. With minimizing vertices that escape fails: $x\mapsto\min(1,2x)$ fixes both $0$ and $1$.
3. **An exact algorithm** for min-max networks of nonnegative Möbius maps uses nested strategy iteration. The maximizer's strategies ascend, and each one is answered by the minimizer's best response. That response descends from a strategy with finite value, computed by a combinatorial pass. The result is the unique finite fixed point, or a proof that none exists. Iteration counts are finite, and no polynomial bound is claimed. Section 4 encodes mean-payoff games in polynomial size, so such a bound would solve them in polynomial time.

Each claim below has a proof. The checker tests every claim by brute force on finite chains, and with exact arithmetic on random Möbius networks.

## Model

Let $V=V_{\max}\sqcup V_{\min}$ be a finite vertex set, with finitely many edges $e:u\to v$, chain fibers $L_v$, and monotone edge maps $T_e:L_u\to L_v$. A Max vertex has a floor $\ell_v$ and a Min vertex a ceiling $\mu_v$. The operator is

$$
B(x)_v=\begin{cases}\ell_v\vee\max_{e:u\to v}T_e(x_u), & v\in V_{\max},\\[2pt] \mu_v\wedge\min_{e:u\to v}T_e(x_u), & v\in V_{\min}.\end{cases}
$$

This is a deterministic min-max function in the sense of Gunawardena and Olsder, without additive homogeneity. Stochastic averaging is excluded. An **option** at $v$ is its constant (floor or ceiling) or one incoming edge. A Max strategy $\sigma$ picks one option at each Max vertex and a Min strategy $\tau$ one at each Min vertex. Write $B_\tau$ for the operator with Min vertices restricted to $\tau$ (a max operator), $B_\sigma$ for the operator with Max vertices restricted to $\sigma$ (a min operator), and $B_{\sigma,\tau}$ for the operator with both restricted. The graph of $B_{\sigma,\tau}$ is functional: every vertex has at most one predecessor. Pointwise, $B=\min_\tau B_\tau=\max_\sigma B_\sigma$, and both extremes are attained. On a complete chain, Tarski's theorem gives the identities $\operatorname{lfp}B=\min_\tau\operatorname{lfp}B_\tau$ and $\operatorname{lfp}B_\sigma=\min_\tau\operatorname{lfp}B_{\sigma,\tau}$. The bound $\le$ holds because $B\le B_\tau$, and a $\tau$ attaining the minimum at $\operatorname{lfp}B$ gives equality.

An option is **tight** at $y$ when its value at $y$ equals $B(y)_v$. A strategy pair is tight at $y$ when every chosen option is.

## 1. Generation relative to one player

**Theorem G.** Let $y$ be a fixed point of $B$. Tight options exist at every vertex. For every pair $(\sigma,\tau)$ tight at $y$, let $C$ be the set of vertices on cycles of the functional graph of $B_{\sigma,\tau}$. Let $s$ equal $y$ on $C$ and $\bot$ elsewhere, and let $s'$ equal $y$ on $C$ and $\top$ elsewhere. Then:

- the value $y_b$ at every $b\in C$ is a fixed point of the holonomy of its cycle, a composite of edge maps that may pass through vertices of both players;
- $y$ is the least fixed point of $x\mapsto B_\tau(x)\vee s$, that is, the least lax majorant of the floors and $s$ for the max operator $B_\tau$;
- $y$ is the greatest fixed point of $x\mapsto B_\sigma(x)\wedge s'$.

*Proof.* At each vertex $B(y)_v$ is a maximum or minimum over finitely many options on a chain, so it is attained. Fix a tight pair. Tightness around a cycle of the functional graph gives $h(y_b)=y_b$. Since $\tau$ is tight, $B_\tau(y)=B(y)=y$. With $y\ge s$, this makes $y$ a fixed point of $B_\tau\vee s$, so the least fixed point $z$ satisfies $z\le y$. Conversely $z\ge s$ gives $z\ge y$ on $C$. Every other vertex lies on a tree of the functional graph, hanging from a constant or from $C$. Induct along the tree. If the chosen option is a constant, then $z_v\ge B_\tau(z)_v\ge$ that constant $=y_v$. At a Max vertex this uses $\ell_v\le B_\tau(z)_v$. At a Min vertex with $\tau(v)$ the ceiling, $B_\tau(z)_v=\mu_v$. If the chosen option is an edge from $u$, then $z_v\ge T_e(z_u)\ge T_e(y_u)=y_v$. Here a Max vertex needs only its chosen edge, and a Min vertex has only that edge in $B_\tau$. The dual statement follows by reversing the order. $\square$

This is the max-only theorem ([`leastLaxMajorant_sup_tightCycleSeed`](../../../Maths/Multitubes/HolonomyGeneration.lean)) applied to $B_\tau$. The checker confirms both forms for **every** tight pair of every fixed point it enumerates.

**Counterexample C1 (generation through the full operator fails).** Take the chain $\{0,1,2\}$ and a Min vertex $v$ with ceiling $1$ and a loop $T=(0\mapsto0,\ 1\mapsto2,\ 2\mapsto2)$. The fixed points are $0$ and $1$. At $y=1$ the only tight option is the ceiling, since $T(1)=2$. Every tight pair therefore has no cycle, the seed is empty, and the least fixed point of $B\vee s=B$ is $0\ne y$. The same happens with a Max vertex $w$ in the loop, using $v=\min(1,T(w))$ and $w=\max(0,v)$. Here $y=(1,1)$ is a fixed point and $(0,0)$ the least one. So $y$ is generated by $B_\tau$, in which $v$ is pinned to its ceiling, but not by $B$ and any seed of tight cycles. The checker found 432 fixed points of this kind among 37,885.

**Counterexample C2 (no join or meet closure).** On $\{0,1\}$ let $a,b$ be Max vertices with floor $0$ and identity loops, and let $v$ be a Min vertex with ceiling $1$ fed by identity edges from $a$ and $b$. Then $(a,b,v)=(1,0,0)$ and $(0,1,0)$ are fixed, but their join $(1,1,0)$ is not. The mirror network, with $a,b$ Min vertices of ceiling $1$ and $v$ a Max vertex with floor $0$, has fixed points $(1,0,1)$ and $(0,1,1)$ whose meet is not fixed. The max-only join closure ([`isFixedPt_bellman_sup`](../../../Maths/Multitubes/HolonomyGeneration.lean)) and the join-prime structure of the [fixed-level note](mobius-fixed-levels.md) therefore have no min-max analogue. Of the fixed points that do exist, $B=\min_\tau B_\tau$ shows only that each is a fixed point of some max operator $B_\tau$, so the fixed-point set is the union over tight $\tau$ of subsets of max-only fixed-point lattices.

## 2. Uniqueness for concave networks

Fibers are $[0,\infty]$. On finite values every edge map is a concave nondecreasing self-map of $[0,\infty)$, extended monotonically to $\infty$. Floors are finite, and ceilings may be $\infty$. Composites of such maps are again concave and nondecreasing. Condition **(K)** says that the composite $h$ of every simple cycle, read from any base, satisfies

$$
h(0)>0\qquad\text{or}\qquad h(y)<y\ \text{ for all } y>0.
$$

**Scalar lemma.** If $h$ satisfies (K), $y,z\in[0,\infty)$, $y\le h(y)$ and $h(z)\le z$, then $y\le z$. When $h(0)>0$ this is [`le_of_le_apply_of_apply_le`](../../../Maths/Recursion/ConcaveCrossing.lean): $g=h-\mathrm{id}$ is concave with $g(0)>0$, and $z<y$ would force $g(z)>0$. In the other case $y\le h(y)$ forces $y=0$.

**Theorem U.** Under (K), every finite post-fixed point $y\le B(y)$ lies below every pre-fixed point $B(z)\le z$, finite or not.

*Proof.* The direct approach, which fixes a Min strategy tight at $y$, fails. The fixed point is then a fixed point of $B_\tau$, but $B_\tau\ge B$, so $z$ need not be pre-fixed for $B_\tau$. So fix instead a Min strategy $\tau$ attaining the minimum at $z$. Then $B_\tau(z)=B(z)\le z$, so $z$ is pre-fixed for the max operator $B_\tau$. Also $y\le B(y)\le B_\tau(y)$, so $y$ is post-fixed for it. Now repeat the max-only argument for a *post-fixed* $y$. At each vertex pick an option of $B_\tau$ attaining $B_\tau(y)_v\ge y_v$: the argmax at a Max vertex, $\tau(v)$ at a Min vertex. Following these options backwards either stops at a constant or closes a simple cycle. A constant gives $y_v\le\ell_v\le B_\tau(z)_v\le z_v$, or $y_v\le\mu_v=B(z)_v\le z_v$. On a cycle with base $b$, monotonicity along the cycle gives $y_b\le h(y_b)$ and $z_b\ge h(z_b)$. If $z_b=\infty$ there is nothing to show. Otherwise the scalar lemma gives $y_b\le z_b$. Propagating forward with $y_v\le T_e(y_u)\le T_e(z_u)\le z_v$ covers the cycle and the trees. $\square$

**Corollary.** Under (K), $B$ has at most one finite fixed point. If it exists, it is the least fixed point, the least pre-fixed point, and the greatest finite post-fixed point. It exists iff some finite pre-fixed point exists.

Positive pre-fixed points also behave as in the max-only case. By [`le_of_le_apply_of_apply_le_of_not_eqOn`](../../../Maths/Recursion/ConcaveCrossing.lean), the same proof shows that if no holonomy is the identity on an interval $[0,p]$ with $p>0$, two finite fixed points that are positive at every vertex coincide. This needs no (K).

**Counterexample C3 (the max-only escape clause fails).** The formalized max-only theorem ([`IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`](../../../Maths/Multitubes/ConcaveBellman.lean)) also allows cycles with $h(0)=0$ and no positive fixed point. Its proof needs only $h$-*fixed* values at tight cycles, and such a holonomy fixes only $0$. Theorem U needs $h$-*post-fixed* values, and $x\mapsto2x$ has every value post-fixed. A Min vertex with ceiling $1$ and loop $2x$ has the two finite fixed points $0$ and $1$. Of the random Möbius networks violating (K), 140 had two or more finite fixed points. Of those, 31 satisfy the max-only hypothesis and have a Min vertex. No max-only network did, as the formal theorem predicts.

**Sharpness, cycle by cycle.** If a cycle composite $h$ violates (K), then $h(0)=0$ and $h(p)\ge p$ for some $p>0$. Make the base of that cycle a Min vertex with ceiling $p$, and make the other cycle vertices Max vertices with floor $0$. The network then has the two finite fixed points $0$ and the propagation of $p$. So (K) cannot be weakened cycle by cycle. A given network may of course still have a unique fixed point when (K) fails.

**Saddle point.** Suppose (K) holds and $y$ is the finite fixed point, with $(\sigma^*,\tau^*)$ tight at $y$. Then for all $\sigma,\tau$,

$$
\operatorname{lfp}B_{\sigma,\tau^*}\ \le\ y\ \le\ \operatorname{lfp}B_{\sigma^*,\tau}.
$$

The left inequality holds because $B_{\sigma,\tau^*}\le B_{\tau^*}$ and $y$ is a fixed point of $B_{\tau^*}$. For the right one, $y$ is a finite fixed point of $B_{\sigma^*}$, which satisfies (K). So $\operatorname{lfp}B_{\sigma^*}\le y$ is finite and equals $y$, and $\operatorname{lfp}B_{\sigma^*,\tau}\ge\operatorname{lfp}B_{\sigma^*}$. Positional strategies are thus optimal for both players in the game whose payoff is the least fixed point of a strategy pair.

## 3. Exact algorithm for min-max Möbius networks

Edges carry nonnegative Möbius maps $T(y)=(ay+b)/(cy+d)$ with $a,b,c\ge0$, $d>0$ and $ad\ge bc$, as in the [least-fixed-point note](max-coupled-networks.md). Every such map is concave, and the bounded intervals of the [fixed-level note](mobius-fixed-levels.md) reduce to this form by its Lemma 0. An edge is **bounded** when $T(\infty)<\infty$, that is, when $c>0$ or $a=0$. Values are exact numbers $p+q\sqrt r$.

**Testing (K).** A composite has $h(0)=0$ exactly when every edge has $b=0$. A zero constant edge makes the composite zero at the bases where it acts last, and positive at the others, so it never violates (K). On the edges with $b=0<a$, a composite is $\alpha y/(\gamma y+\delta)$ with slope $\alpha/\delta=\prod a_e/d_e$ at $0$. It lies below the identity on $(0,\infty)$ iff the product is below $1$, or equals $1$ with $\gamma>0$, which means some edge has $c>0$. Multiplicative Bellman–Ford on these edges either returns a cycle with product above $1$, or returns a potential $\pi$ with $\pi_v\ge(a_e/d_e)\pi_u$. A product-one cycle uses only edges where equality holds, so (K) fails iff those edges with $c=0$ contain a cycle. This takes $O(nm)$ exact operations.

**Evaluating a strategy pair.** $\operatorname{lfp}B_{\sigma,\tau}$ sets each functional cycle's base to the least fixed point in $[0,\infty]$ of its holonomy, a root of a quadratic or $\infty$, and propagates along the chosen edges. This takes $O(n)$ operations.

**Best response of the minimizer.** For fixed $\sigma$, $B_\sigma$ is a min operator satisfying (K).

1. *Finite start.* Mark a vertex finite if it keeps a finite constant or a bounded edge. A Max vertex counts only its option $\sigma(v)$, while a Min vertex may use any finite ceiling or any bounded incoming edge. Then repeatedly mark a vertex finite when one of its options (any option at a Min vertex) comes from a finite vertex. Every remaining edge is affine with $a>0$. Among the remaining vertices, look for a cycle whose product of slopes $a/d$ is below $1$ by multiplicative Bellman–Ford. Mark it finite, with $\tau$ following it, and resume the marking. When no such cycle remains, the unmarked vertices are exactly those where $\operatorname{lfp}B_\sigma=\infty$. For every $\tau$, the functional path from such a vertex stays unmarked, because no option leads out. It ends in a cycle of unbounded affine edges whose product is at least $1$. By (K) such a cycle has $h(0)>0$, hence no finite fixed point, and $\infty$ propagates along unbounded edges. Conversely, the recorded $\tau_0$ makes $\operatorname{lfp}B_{\sigma,\tau_0}$ finite on the marked vertices. Each marked vertex has its chosen predecessor marked earlier, or lies on a found cycle with a finite holonomy fixed point, or uses a bounded edge or a constant.
2. *Descent.* Let $z_j=\operatorname{lfp}B_{\sigma,\tau_j}$. At each Min vertex where some option is strictly smaller at $z_j$, switch to the smallest. Then $z_j$ is pre-fixed for the new operator, so $z_{j+1}\le z_j$, with strict inequality at a switched vertex. Hence no $\tau$ repeats. When nothing switches, $z$ is a finite fixed point of $B_\sigma$, and by the Corollary it equals $\operatorname{lfp}B_\sigma$.

Without the finite start, descent can stop at a fixed point with infinite values. A Min vertex with loops $2y+1$ and $(y+2)/2$, started on the first loop, sits at $\infty$, because both options give $\infty$ there. The finite answer is $2$. This is the locally minimal fixed point phenomenon of policy iteration from above ([Adjé, Gaubert and Goubault](https://arxiv.org/abs/0806.1160)). Here (K) makes every *finite* stopping point global.

**Max-strategy improvement.** Start with every Max vertex on its floor. Repeat: compute $x_k=\operatorname{lfp}B_{\sigma_k}$ by the best response. If it is infinite somewhere, stop. Otherwise switch every Max vertex at which some option is strictly larger at $x_k$ to the largest.

*Correctness.* After a switch, $x_k\le B_{\sigma_{k+1}}(x_k)$, with strict inequality at the switched vertices. By Theorem U applied to $B_{\sigma_{k+1}}$, the finite post-fixed point $x_k$ lies below its finite fixed point $x_{k+1}$. Equality is impossible at a switched vertex. The iterates therefore strictly increase, no $\sigma$ repeats, and the loop terminates. At termination $x$ is a finite fixed point of $B$, the unique one by the Corollary. If a best response is infinite at $v$, then $\operatorname{lfp}B\ge\operatorname{lfp}B_\sigma$ is infinite at $v$, so no finite fixed point exists. The final strategies are tight at the answer and form the saddle point above.

*Cost.* One evaluation takes $O(n)$ exact operations, and each finite-start pass takes $O(nm)$. The numbers of outer and inner iterations are bounded only by the numbers of strategies, $\prod_{v\in V_{\max}}(1+\deg^-v)$ and $\prod_{v\in V_{\min}}(1+\deg^-v)$. Bit sizes grow as in the least-fixed-point note. This is the template of [Gawlitza and Seidl](https://doi.org/10.1007/978-3-540-71316-6_21): max-strategy improvement with an inner solver for the min-systems. Their inner step computes least solutions of min-systems in general. The inner step here is a descent that is valid only because (K) makes the finite fixed point unique. The same template underlies policy iteration for min-max functions ([Cochet-Terrasson, Gaubert and Gunawardena](https://doi.org/10.1080/026811199281967)) and Hoffman–Karp iteration for games.

*No complexity claim.* No polynomial bound on the numbers of outer and inner iterations is claimed. Section 4 shows that such a bound would put mean-payoff games in polynomial time.

## 4. Mean-payoff games

A mean-payoff game is played on a directed multigraph whose vertices belong to Max or to Min, with a move $v\to u$ of integer weight $w$, $|w|\le W$, and at least one move at every vertex. The value $\mathrm{val}(v)$ is the mean weight of the cycle reached from $v$ under optimal play. Positional strategies are optimal, and $\mathrm{val}(v)=\max_\sigma\min_\tau$ of that mean $=\min_\tau\max_\sigma$ (Ehrenfeucht and Mycielski). Max wins at $v$ when $\mathrm{val}(v)\ge0$ and Min wins when $\mathrm{val}(v)<0$. The *encoding* turns each move $v\to u$ of weight $w$ into the network edge $u\to v$ with the map $y\mapsto gy+1$. Max vertices take the maximum and Min vertices the minimum, with floor $0$ and no ceiling. Every offset is positive, so every cycle composite has $h(0)>0$ and (K) holds.

**Lemma P (positional values).** For slopes $g_e>0$ and offsets $b_e>0$, $\operatorname{lfp}B=\min_\tau\max_\sigma\operatorname{lfp}B_{\sigma,\tau}$. A pair value at $v$ is infinite exactly when the slopes around the cycle reached from $v$ multiply to at least $1$.

*Proof.* The identity $\operatorname{lfp}B=\min_\tau\operatorname{lfp}B_\tau$ is stated under Model. For fixed $\tau$, $B_\tau$ has only maxima. Policy iteration of the [least-fixed-point note](max-coupled-networks.md) ends at a $\sigma$ whose iterate is $\operatorname{lfp}B_\tau$, the least fixed point of $B_{\sigma,\tau}$ above the previous iterate. Every edge value is at least $b_e>0$, above the floor $0$, so the final $\sigma$ chooses an edge at every vertex. On a cycle of slope product $\lambda<1$, a post-fixed point lies below the unique finite fixed point of $h(y)=\lambda y+c$. On one with $\lambda\ge1$, $h(y)>y$ for every finite $y$ since $c>0$. So that least fixed point above the previous iterate is $\operatorname{lfp}B_{\sigma,\tau}$, and $\operatorname{lfp}B_\tau=\max_\sigma\operatorname{lfp}B_{\sigma,\tau}$. The pair value at $v$ follows the play, $b_1+g_1b_2+g_1g_2b_3+\cdots$, which is finite exactly when the cycle's slopes multiply to less than $1$. $\square$

**Result A1 (a polynomial encoding).** Put $w'=(n+1)w+1$, $W'=\max|w'|$, $\varepsilon=1/(2nW'^2)$ and $g=1+\varepsilon w'$. Then $\operatorname{lfp}B$ is finite at $v$ exactly when $\mathrm{val}(v)<0$. Every slope has $O(\log n+\log W)$ bits.

*Proof.* A simple cycle of length $k\le n$ has $\sum w'=(n+1)\sum w+k$. That is at least $1$ when $\sum w\ge0$, and at most $-(n+1)+k\le-1$ when $\sum w\le-1$. Since $|\varepsilon w'|\le1/(2nW')\le1/2$ and $x-x^2\le\ln(1+x)\le x$ there, $\sum\ln g$ lies within $\varepsilon^2\sum w'^2\le\varepsilon^2nW'^2=\varepsilon/2$ below $\varepsilon\sum w'$. So the product of slopes exceeds $1$ when $\sum w'\ge1$, and is below $1$ when $\sum w'\le-1$. A pair value is therefore infinite exactly when the mean of the cycle reached is $\ge0$. By Lemma P, $\operatorname{lfp}B$ is infinite at $v$ exactly when every $\tau$ admits a $\sigma$ with an infinite pair value, that is, with a cycle of mean $\ge0$. That says $\min_\tau\max_\sigma(\text{mean})\ge0$, which is $\mathrm{val}(v)\ge0$ by positional determinacy. $\square$

Slopes $2^w$ satisfy the same equivalence, which this note's checker confirms on 3,000 games, but they have exponentially many bits. A1 is a polynomial reduction.

**Result A2 (the converse).** Take a min-max network of maps $y\mapsto g_ey+b_e$ on a game graph, with rational $g_e>0$ and $b_e>0$ whose numerators and denominators have at most $\beta$ bits. Give the move behind each edge the weight $w_e=\operatorname{round}(K\ln g_e)+n$ with $K=(n^2+1)2^{\beta n+2}$. Then $\operatorname{lfp}B$ is finite at $v$ exactly when Min wins at $v$. The weights have $O(\beta n+\log n)$ bits and are computable in polynomial time.

*Proof.* Let a simple cycle of length $k\le n$ have slope product $\Pi$. If $\Pi\ge1$, then $K\sum\ln g\ge0$, and rounding errors of at most $1/2$ give $\sum w\ge-k/2+nk>0$. If $\Pi<1$, then $\Pi=P/Q$ with integers $1\le P<Q\le2^{\beta n}$, so $\ln\Pi\le-1/Q\le-2^{-\beta n}$. Then $\sum w\le-4(n^2+1)+k/2+nk<0$. No cycle has weight $0$, and positive weight means $\Pi\ge1$. The proof of A1 then applies with the offsets $b_e$. $\square$

So deciding, at each vertex, whether the least fixed point of a min-max affine network with positive rational data is finite is polynomial-time equivalent to deciding the winners of mean-payoff games.

**Lemma G (one vertex from all vertices).** Given a game $G$ and a vertex $t$, build $G_t$ by giving every vertex $x$ a Min gate $g_x$. Every move into $x$ now enters $g_x$. The gate moves on to $x$ with weight $0$, or resets to $t$ with weight $nW+1$. Then Min wins at $t$ in $G$ exactly when Min wins from every vertex of $G_t$.

*Proof.* A simple cycle of $G_t$ has at most $n$ moves of $G$, so one through a reset has positive weight. Suppose Min wins at $t$ with a positional $\tau$, and let $R$ be the set of vertices reachable from $t$ under $\tau$, against every move of Max. In $G_t$, let Min follow $\tau$ on $R$, move each gate of a vertex of $R$ on to it, and send every other gate to $t$. From any start, the play enters $R$ after at most one reset and stays there, and its cycles are cycles of $G$ under $\tau$ with zero-weight gates inserted, all negative. Conversely, suppose Min wins from every vertex of $G_t$, in particular at $t$, with a positional strategy. A reset used from $t$ would return to $t$ and lie on the cycle reached, whose weight would be positive. So the plays from $t$ never reset, and dropping the gates gives a winning strategy at $t$ in $G$. $\square$

$G_t$ has $2n$ vertices and weights of $O(\log n+\log W)$ bits. The solver of Section 3 returns *finite* exactly when the least fixed point is finite at every vertex. On the encoding of $G_t$, that happens exactly when Min wins at $t$.

**Consequence.** Suppose the nested strategy iteration of Section 3 took a number of evaluations polynomial in its input size. Then mean-payoff games would be solvable in polynomial time. Each evaluation and each finite-start pass takes polynomially many operations. Their numbers have polynomially many bits, because a pair value is a sum of at most $n$ products of at most $n$ slopes, divided by one minus such a product. With one player the encoded network is a monotone system with two variables per inequality. When only Max moves, $\operatorname{lfp}B$ is the least solution of $x_v\ge gx_u+1$. When only Min moves, the finite fixed point, unique under (K), is when it exists the greatest solution of $x_v\le gx_u+1$. Least and greatest solutions of such monotone systems are computable in strongly polynomial time (Cohen and Megiddo, Hochbaum and Naor). The Max case is also Corollary C6 of the [strongly polynomial note](strongly-polynomial-networks.md). This matches the polynomial solvability of one-player mean-payoff games by Karp's minimum cycle mean, so the line falls between one player and two. Nothing here shows that mean-payoff games are in polynomial time, and no hardness is claimed for the solver. In the checker's runs on encodings of random games with up to 7 vertices, the solver never needed more than 5 outer iterations and 8 evaluations.

**Result B (smoothing does not help).** Take the slopes $\lambda^{w}$ with $\lambda>1$, offsets $1$, and write $y(\lambda)=\operatorname{lfp}B$.

1. *Independence of $\lambda$.* $y_v(\lambda)$ is finite exactly when $\mathrm{val}(v)<0$, for every $\lambda>1$, since a cycle's slope product $\lambda^{\sum w}$ is below $1$ exactly when $\sum w<0$.
2. *Near $\lambda=1$.* $(\lambda-1)\,y_v(\lambda)\to-1/\mathrm{val}(v)$ as $\lambda\to1^+$.
3. *Large $\lambda$.* $\log_\lambda y_v(\lambda)\to\hat E(v)$ as $\lambda\to\infty$, where $\hat E(v)=\min_\tau\max_\sigma$ of the largest prefix sum of the play, $\infty$ when its cycle is not negative. Moreover $\lambda^{\hat E(v)}\le y_v(\lambda)$.
4. *Germ.* $y_v(1+\varepsilon)$ has a Laurent expansion in $\varepsilon$ at $0^+$. It is the lexicographic min-max, over strategy pairs, of the expansions of the pair values, and its leading coefficient, that of $\varepsilon^{-1}$, is $-1/\mathrm{val}(v)$.

*Proof.* (1) is A1's argument. For (2) and (4), take a pair whose play from $v$ reaches a cycle of length $k$ and weight $S<0$. Its value is a rational function of $\varepsilon=\lambda-1$. The base of the cycle has value $\sum_{j<k}\lambda^{t_j}/(1-\lambda^S)$ with partial sums $t_j$, and the prefix adds a bounded term times a power of $\lambda$. Since $1-\lambda^S=-S\varepsilon+O(\varepsilon^2)$ and the numerator tends to $k$, the leading coefficient is $-k/S=-1/\text{mean}$. Pairs with nonnegative cycles are infinite for every $\lambda>1$. Finitely many distinct rational functions are ordered, for small $\varepsilon>0$, by the lexicographic order of their expansions. So the min-max of Lemma P is attained by one pair near $0^+$, the lexicographic min-max. Its leading coefficient is the min-max of $-1/\text{mean}$, which is $-1/\mathrm{val}(v)$ because $\mu\mapsto-1/\mu$ increases on $(-\infty,0)$. For (3), a pair value is $\sum_{j\ge0}\lambda^{s_j}$ over the prefix sums $s_j$ of the infinite play. It lies between $\lambda^{\max s_j}$ and a constant times that power, and min-max commutes with the monotone limit. $\square$

So no choice of $\lambda$ makes finiteness easier to decide. The germ at $\lambda=1^+$, the analogue of a vanishing discount, carries the value of the game in its leading coefficient. Computing it, as the one-sided jets of [`OneSidedGerm`](../../../Maths/Recursion/OneSidedGerm.lean) would, is at least as hard as solving the game.

**Remark C (fixed feedback sets).** If a set of $k$ vertices meets every cycle through a Max vertex, for example a feedback vertex set, the winners can be found in polynomial time for fixed $k$. This is known. Auger, Coucheney and Strozecki solve simple stochastic games with a feedback vertex set of bounded size in polynomial time, and Zwick and Paterson reduce mean-payoff games to discounted games and those to simple stochastic games. A direct method instead binary-searches the integer credits of the energy game on the $k$ vertices, nested $k$ deep. It relies on the energy operator satisfying $F(x+d)\le F(x)+d$, and needs at most $(\log_2(knW)+3)^k$ evaluations of a polynomial inner solver. That bound is exponential in $k$, so it does not make the problem fixed-parameter tractable, and this note neither proves nor implements it. The direct method and its bound are unreferenced in the sources checked.

```sh
python3 mean_payoff_encoding.py              # a four-vertex example
python3 mean_payoff_encoding.py game.json
python3 mean_payoff_encoding_check.py        # about 15 s
python3 mean_payoff_encoding_check.py --quick
```

A game lists `vertices`, `min_vertices` and `edges`, each edge a move with `source`, `target` and an integer `weight`. The script prints the slopes of A1, the network in the input format of this note's solver, the winners found by that solver on the encodings of the gated games, and, for small games, the values by enumeration. The checker enumerates positional strategies with exact rationals. It runs these checks.

- A1 on 6,000 random games with up to 7 vertices and $W$ up to $10^9$, with slopes of up to 70 bits, and with slopes $2^w$ when $W\le6$. The enumerated least fixed point is substituted into $B$, and the solver's verdict is compared on a quarter of the games.
- Two broken variants must misclassify a two-move cycle and some random games: slopes $1+\varepsilon w$ without the shift misread the cycle $(+1,-1)$, and $\varepsilon=1/(2W')$ misreads $(+2,-2)$.
- A2 on 1,500 random networks, including cycles whose slopes multiply to exactly $1$.
- Lemma G by enumeration on 200 games, where a reset of weight $0$ must fail somewhere. The solver run on gated encodings must return every winner on 600 games.
- Result B on 1,000 games at nine values of $\lambda$, with germs computed exactly to five coefficients.

[Implementation](mean_payoff_encoding.py), [checker](mean_payoff_encoding_check.py). References: Zwick and Paterson, *The complexity of mean payoff games on graphs* (TCS 1996), and [Auger, Coucheney and Strozecki](https://arxiv.org/abs/1402.0471). Allamigeon, Benchimol, Gaubert and Joswig relate mean-payoff games to linear programming over fields of Puiseux series, the closest prior use of a parametric field (abstract read).

**Sensitivity.** When the coefficients depend polynomially on a parameter, the [min-max sensitivity note](minmax-sensitivity.md) computes exact one-sided germs of the least fixed point to any order. Each coefficient solves a contracting min-max-affine system on the tight options, a deterministic discounted game, and computing first-order germs is as hard as solving mean-payoff games. Its local argument needs no (K): if every tight closed walk contracts, the least fixed point is the only fixed point near its base value.

## Examples

```sh
python3 min_max_networks.py
python3 min_max_networks.py network.json
python3 min_max_networks_check.py            # about 25 s
python3 min_max_networks_check.py --quick    # about 3 s
```

The input format is the [least-fixed-point solver's](max-coupled-networks.md) plus `min_vertices`, a list of names, and `ceilings`, which map Min vertices to rationals or `"infinity"` (the default). `floors` apply to Max vertices only. The output is the status (`finite`, `no finite fixed point`, or `condition fails` with a violating cycle), the exact values, each vertex's optimal option, and the iteration counts. The built-in demonstrations print:

- **Sensor choice.** An adversary routes the prediction into a hub and a relay, and a designer picks between a radar and a camera update at the estimator. The answer is hub $4$, relay $7$, estimator $15/17$ (camera) and backup $2$, after 2 outer iterations and 3 evaluations.
- **Harvest.** A quota vertex takes the minimum of a ceiling of $30$, the south patch, and half the north patch plus $5$. The answer is north $201/2+50\sqrt{40801/10000}\approx201.496$, south $77/2$ and quota $30$.
- **Stall.** The descent counterexample above is solved directly, with answer $2$.
- **Two fixed points.** $\min(1,2y)$ is rejected with the violating cycle.
- **No finite fixed point.** A Min vertex fed only by $2y+1$ from a Max vertex in a loop gives this status.

## Checks

The checker shares no arithmetic with the solver. It has its own exact arithmetic in quadratic fields.

**Part A, finite chains with arbitrary monotone maps.** It covers every one-vertex network on chains of length 2–4 with up to two loops, and every two-vertex network on $\{0,1\}$ with any edge set and maps, of either player and with any constants: 9,860 networks. It adds 20,000 random networks with up to 4 vertices, chains of length up to 4 and up to 7 edges. All fixed points are enumerated by brute force. For each one, every tight strategy pair (112,956 pairs) is checked against Theorem G: the holonomy fixes the cycle values, $\operatorname{lfp}(B_\tau\vee s)=y$ and $\operatorname{gfp}(B_\sigma\wedge s')=y$. It also counts the fixed points that no tight pair generates through the full operator (432 of 37,885), and the pairs whose join (7) or meet (8) is not fixed. It fails if a max-only network loses join closure or a min-only network loses meet closure.

**Part B, Möbius networks.** It draws 4,000 random networks with up to 4 vertices and 6 edges, mixing saturating, affine, linear and constant maps, random players, floors and ceilings, plus the targeted examples. It tests (K) by enumerating every simple cycle in every rotation and compares the verdict with the solver's Bellman–Ford test. It enumerates every fixed point exactly: every strategy pair, every holonomy fixed point in $[0,\infty]$ at the cycle bases, propagation, and an exact test of $B(y)=y$. Networks with an identity holonomy, which violates (K), are skipped (200). On the 3,286 networks satisfying (K) it checks the following.

- There is at most one finite fixed point. There were 2,400 with one and 886 with none.
- The solver agrees exactly, including the verdict that none exists, and its answer lies below every fixed point.
- The solver's strategies evaluate to the answer, and no deviation, single or by a whole strategy of either player, beats it: 30,716 deviations.
- Every rational post-fixed point lies below every rational pre-fixed point. There were 456,183 pairs, drawn from a grid and from Kleene iterates.

On the 517 networks violating (K) it counts multiplicity, as in C3, and checks that no two finite fixed points are positive everywhere. Two broken solvers must be caught: the inner descent started from the all-constant Min strategy (caught on 55 networks), and the finite-start pass without its contracting-cycle step (caught on 248). The mean-payoff equivalence is checked on 3,000 random games by enumerating positional strategies. Solver time over all of Part B was 0.7 s. The largest instance needed 4 outer iterations and 6 evaluations. One full run printed `All checks passed.` after about 25 s.

## Related work

- **Yates's standard interference functions.** A map $I$ with $I(p)>0$, monotone, and $\alpha I(p)>I(\alpha p)$ for $\alpha>1$ has at most one fixed point, and iteration converges to it when it exists. This is Yates (1995), stated as Definition 1 and Proposition 3 of [Feyzmahdavian, Johansson and Charalambous](https://arxiv.org/abs/1201.3740). Pointwise minima and maxima of such maps are again standard, directly from the definition. A concave $T$ with $T(0)>0$ is scalable. So when *every* edge map (and every constant) is positive at $0$, the uniqueness in Theorem U already follows from Yates. What is added here is the cyclewise condition (K), which allows edges with $T(0)=0$ such as linear gains and unstocked growth, values $0$ and $\infty$, and ceilings. Also added are the comparison of post-fixed with pre-fixed points, its failure under the max-only escape clause, and the cyclewise sharpness.
- **Nonlinear Perron–Frobenius theory.** Concave maps with $T(0)\ge0$ are subhomogeneous, so min-max networks are nonexpansive in Thompson's metric on the open cone. [Akian, Gaubert and Nussbaum](https://arxiv.org/abs/1201.1536) derive uniqueness of fixed points of such nonexpansive maps from the semidifferential at the fixed point, motivated by Shapley operators. Krause's concave Perron–Frobenius theory (cited in [`ConcaveBellman`](../../../Maths/Multitubes/ConcaveBellman.lean)) covers concave maps, which minima preserve but maxima do not. Neither gives a cycle-by-cycle test or handles boundary values in this way.
- **Min-max functions and strategy iteration.** Policy iteration for additively homogeneous min-max functions ([Cochet-Terrasson, Gaubert and Gunawardena](https://doi.org/10.1080/026811199281967)), max-strategy improvement for least solutions of systems with $\max$, $\min$, $+$ and positive scalings ([Gawlitza and Seidl, ESOP 2007](https://doi.org/10.1007/978-3-540-71316-6_21)), and policy iteration from above returning locally minimal fixed points ([Adjé, Gaubert and Goubault](https://arxiv.org/abs/0806.1160)) are the algorithmic ancestors. The algorithm here is a specialization of the max-strategy improvement template.
- **Generation.** Holonomy generation for max operators is in [`HolonomyGeneration`](../../../Maths/Multitubes/HolonomyGeneration.lean) and generalizes critical-column generation of max-plus eigenspaces (Butkovič). No source checked states a generation theorem for min-max operators relative to one player's tight strategy, together with the failure through the full operator.

Searches on min-max functions, Shapley operators, standard interference functions, and uniqueness for monotone subhomogeneous maps found the results above. None states Theorem G, Theorem U under (K) with its counterexamples, or the finite-start inner step. These are unreferenced in the sources checked, which is weaker than knowing they are new. The special case with every edge positive at $0$ is referenced, to Yates.

## Formalization

Theorem G, the comparison of Theorem U, uniqueness under (K) and its positive variant, and counterexample C3 are formalized ([`MinMaxBellman`](../../../Maths/Multitubes/MinMaxBellman.lean)). The outer ascent of the solver is formalized: evaluated above the current iterate, max strategies increase, stay below the least fixed point, stop exactly at it, and under (K) with a finite least fixed point reach it within the number of strategies ([`maxStrategyMinMaxIterate_succ_eq_iff`, `IsConcaveOnFinite.maxStrategyMinMaxIterate_eq_lfp`](../../../Maths/Multitubes/MaxStrategyIteration.lean)). So are the dual generation statement (through the order dual of the transport), the saddle point, the inner descent with the role of the finite start (the stall example is formalized), and counterexamples C1 and C2 ([`MinMaxDuality`](../../../Maths/Multitubes/MinMaxDuality.lean)). The mixed-player variant of C1 is not.
