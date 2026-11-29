# Sensitivity of max-coupled Möbius equilibria

A network of estimators that bounds each variance by the worst of its incoming prediction–update routes settles at the finite fixed point of a max-coupled network of nonnegative Möbius maps. So does a set of transmitters that each meets a signal-to-interference target against its strongest interferer. When a noise level, a gain or a target moves, the equilibrium moves too, but not smoothly. Where two routes deliver the same value, it has a kink, and its derivative from the right differs from its derivative from the left. This note computes the exact one-sided Taylor coefficients of the equilibrium, to any order, from the equilibrium at one parameter value. Each coefficient is the unique fixed point of a max-affine system on the edges still tight at the orders below it, with min in place of max on the left at odd orders. The coefficients are exact numbers $p+q\sqrt r$.

The cost is one least-fixed-point solve, then $2k$ max- or min-affine systems for $k$ orders, each solved exactly by strategy iteration, plus $O(k^3m)$ field operations on $m$ edges for the jet transports.

## Model

Each edge $e:u\to v$ carries $T_e(x,\theta)=(a_e(\theta)x+b_e(\theta))/(c_e(\theta)x+d_e(\theta))$ and each vertex a floor $\ell_v(\theta)$. All are polynomials in a scalar parameter $\theta$ with rational coefficients. The equilibrium $x^*(\theta)$ is the least fixed point in $[0,\infty]^V$ of

$$
B_\theta(x)_v=\max\Bigl(0,\ \ell_v(\theta),\ \max_{e:u\to v}T_e(x_u,\theta)\Bigr),
$$

as in the [least-fixed-point note](max-coupled-networks.md). Values live in $[0,\infty]$, so a floor that changes sign acts through $\max(0,\ell_v)$, and the bottom value $0$ counts as an option of its own. Three hypotheses are used at the base point $\theta_0$, and the implementation checks all three.

- **(V) Validity.** On both sides of $\theta_0$ every edge map is a nonnegative Möbius map: $a_e,b_e,c_e\ge0$, $d_e>0$ and $a_ed_e-b_ec_e\ge0$. A polynomial is nonnegative on a right neighborhood when its first nonzero Taylor coefficient at $\theta_0$ is positive. On a left neighborhood that coefficient, times $(-1)^j$ at its order $j$, must be positive.
- **(Y) Yates class.** The holonomy $h_C$ of every simple cycle $C$, read from every base, has $h_C(0)>0$ at $\theta_0$. It holds when $b_e(\theta_0)>0$ on every edge, which is the case of Yates's standard interference functions. In general (Y) says that no closed walk consists of edges with $b_e(\theta_0)=0$, and that no edge which is the zero map at $\theta_0$ lies on a closed walk. A walk from $0$ becomes positive at an edge with $b_e>0$ and returns to $0$ only through a zero map. Two depth-first searches decide (Y).
- **(Fin)** $x^*(\theta_0)$ is finite. The least-fixed-point solver decides this.

Under (Y) a finite fixed point is unique ([`eq_leastLaxMajorant_of_bellman_eq`](../../../Maths/Multitubes/ConcaveBellman.lean)). Step 1 of the proof below shows that (Y) and finiteness persist near $\theta_0$.

## The lasso formula

Fix $\theta$. A **lasso** into $v$ is a walk with distinct vertices from a vertex $s$ to $v$, together with a seed at $s$. The seed is either the floor value $\max(0,\ell_s)$, or the fixed point $p_C$ of the holonomy of a simple cycle $C$ based at $s$. The lasso's value is the walk map applied to the seed.

**Lemma 1 (lasso formula).** Assume (Y) and $x^*$ finite. Then the holonomy of every simple cycle has exactly one fixed point $p_C$ in $[0,\infty)$, it is positive, and for every vertex

$$
x^*_v=\max\Bigl(\max_{P:\,s\to v}W_P\bigl(\max(0,\ell_s)\bigr),\ \max_{C,\ P:\,\mathrm{base}(C)\to v}W_P(p_C)\Bigr),
$$

where $P$ runs over walks with distinct vertices, $C$ over simple cycles, and $W_P$ is the walk map. The family of lassos is finite.

*Proof.* Every holonomy is concave and nondecreasing on $[0,\infty)$, and $h_C(0)>0$ by (Y). Laxity of $x^*$ along $C$ gives $h_C(x^*_c)\le x^*_c$ at the base $c$, so $h_C-\mathrm{id}$ is positive at $0$, nonpositive at $x^*_c$, and has a zero in between. A concave function positive at $0$ has at most one zero on $[0,\infty)$. A fixed point of a concave map positive at $0$ lies below every pre-fixed point ([`le_of_le_apply_of_apply_le`](../../../Maths/Recursion/ConcaveCrossing.lean)), so $p_C\le x^*_c$, and laxity along $P$ gives $W_P(p_C)\le x^*_v$. In the same way $W_P(\max(0,\ell_s))\le x^*_v$.

Conversely, at each vertex pick an option attaining $B(x^*)_v=x^*_v$: the bottom, the floor, or a tight edge. Follow the chosen tight edges backwards from $v$. Either this stops at a vertex that takes its floor or the bottom, along a walk with distinct vertices, or it closes a simple cycle $C$ of tight edges. At the base of $C$, $x^*_c=h_C(x^*_c)$, so $x^*_c=p_C$, and the rest of the trace is a walk with distinct vertices to $v$. This is the tracing step of holonomy generation ([`leastLaxMajorant_sup_tightCycleSeed`](../../../Maths/Multitubes/HolonomyGeneration.lean)). $\square$

The cycle seeds are what make the parametric problem finite. Along a closed walk the path closure of the floors is reached only as a limit of ever longer walks. So the finite-support hypothesis (F) of the [one-pass parametric germs](../../SwitchedHybridControl/algorithms/parametric-germs.md) fails for these networks, and that pass cannot be applied. The lasso formula replaces the infinitely many walks with finitely many lassos whose seeds are holonomy fixed points.

## One-sided germs

A function $f$ has **right germ** $(c_0,\ldots,c_k)$ at $\theta_0$ when $f(\theta_0+t)=\sum_jc_jt^j+o(t^k)$ as $t\downarrow0$. It has **left germ** $(c_0,\ldots,c_k)$ when the same holds as $t\uparrow0$. Right germs compare lexicographically. On the left the comparison uses the alternating jet $(c_0,-c_1,c_2,-c_3,\ldots)$, because $t^j$ is negative for odd $j$.

The **jet transport** $J_e$ sends the right germ $X$ of a function $\varphi$ to the right germ of $\theta\mapsto T_e(\varphi(\theta),\theta)$. It is computed by truncated products and one division of power series in $t=\theta-\theta_0$, and the same formula serves the left germs. Its order-$m$ coefficient is affine in the top coefficient of its input:

$$
J_e(X)^m=s_e^m\bigl(X^0,\ldots,X^{m-1}\bigr)+\lambda_eX^m,\qquad
\lambda_e=\partial_xT_e(X^0,\theta_0)=\frac{a_ed_e-b_ec_e}{(c_eX^0+d_e)^2}\Big|_{\theta_0}.
$$

The **shift** $s_e^m$ is the order-$m$ coefficient of the transport of $(X^0,\ldots,X^{m-1},0)$, and the **slope** $\lambda_e$ depends only on $X^0$. The options of $v$ are the bottom, with jet $0$; the floor, with the Taylor coefficients $\ell_v^{(j)}$ of $\ell_v$ at $\theta_0$; and the edges into $v$, with jets $J_e(X_u)$. An option is **tight through order $j$** when its coefficients agree with those of $v$ up to order $j$.

**Theorem 2 (one-sided germs).** Assume (V), (Y) and (Fin). Every $x^*_v$ has right and left germs of every order at $\theta_0$. The right germ $X$ has $X^0=x^*(\theta_0)$, and for $m=1,\ldots,k$, $X^m$ is the unique solution $z$ of

$$
z_v=\max\Bigl(\{0\}\cup\{\ell_v^{(m)}\}\cup\bigl\{s_e^m+\lambda_e\,z_u:\ e:u\to v\bigr\}\Bigr),
$$

where each set contributes only if the bottom, the floor or the edge is an option of $v$ tight through order $m-1$, and the shifts use the coefficients $X^{<m}$ already found. The left germ comes from the same recursion with $\min$ in place of $\max$ at odd $m$, using the left germ's own lower coefficients and tight options. Every system has exactly one solution, because every closed walk of edges tight at $\theta_0$ has slope product below one. $x^*_v$ is differentiable at $\theta_0$ exactly when its two first-order coefficients agree.

At order one the theorem reads as follows. The right derivative $\delta^+$ is the unique solution of

$$
\delta_v=\max\Bigl(\{0:\text{bottom tight}\}\cup\{\ell_v'(\theta_0):\text{floor tight}\}\cup\bigl\{\partial_\theta T_e+\partial_xT_e\,\delta_u:\ e:u\to v\text{ tight}\bigr\}\Bigr),
$$

with the partial derivatives at $(x^*_u(\theta_0),\theta_0)$. The left derivative $\delta^-$ solves the same system with min.

*Proof.* **Step 1 (a finite maximum of smooth functions).** The finitely many conditions $h_C(0,\theta)>0$ are continuous in $\theta$, so (Y) holds near $\theta_0$, and (V) keeps every edge map a nonnegative Möbius map there. At $\theta_0$, Lemma 1 gives each simple cycle a fixed point $p=p_C(\theta_0)>0$. Concavity gives $h_C'(p)\le(h_C(p)-h_C(0))/p=1-h_C(0)/p<1$, so by the implicit function theorem $p_C(\theta)$ extends to an analytic function near $\theta_0$, which is the unique fixed point there. In the Yates class, $x^*(\theta)$ is finite exactly when every simple-cycle holonomy has a finite fixed point. Strategy iteration, as in the least-fixed-point note, sets the base of each strategy cycle to the least fixed point of its holonomy above the previous iterate, which is $p_C$, since a post-fixed point of a concave map positive at $0$ lies below its fixed point. So $x^*(\theta)$ is finite near $\theta_0$, and Lemma 1 applies at every such $\theta$. Each lasso value is analytic near $\theta_0$. The maps extend monotonically to a neighborhood of $[0,\infty)$, so a floor seed $W_P(\max(0,\ell_s))$ is the maximum of the two analytic functions $W_P(0)$ and $W_P(\ell_s)$. Hence $x^*_v$ agrees near $\theta_0$ with the maximum of finitely many analytic functions. Such a maximum has right and left germs of every order: the lexicographic maximum of their Taylor germs, in the alternating order on the left ([`hasRightGerm_of_contDiffOn`, `hasRightGerm_of_eventually_eq_sup'`, `hasLeftGerm_of_eventually_eq_sup'`](../../../Maths/Recursion/OneSidedGerm.lean)).

**Step 2 (the jet Bellman equation).** For $\theta$ near $\theta_0$, $x^*_v(\theta)=\max(0,\ell_v(\theta),\max_eT_e(x^*_u(\theta),\theta))$. Each term has a right germ: $0$, the Taylor coefficients of $\ell_v$, and $J_e(X_u)$ by the chain rule for germs ([`HasRightGerm.comp_contDiffAt`](../../../Maths/Recursion/GermComposition.lean)). The germ of a finite maximum is the lexicographic maximum of the germs, so $X_v$ is the lexicographic maximum of the option jets. Truncation to order $j$ is monotone for the lexicographic order, and $J_e(X)^{\le j}$ depends only on $X^{\le j}$. So $X_v^{\le j}$ is the lexicographic maximum of the truncated option jets.

**Step 3 (contracting tight closed walks).** By the chain rule, a closed walk of edges tight at $\theta_0$ with base $c$ has slope product $h'(x^*_c)$, where $h$ is its holonomy at $\theta_0$. Since $x^*_c=h(x^*_c)\ge h(0)>0$, concavity gives $h'(x^*_c)\le1-h(0)/x^*_c<1$.

**Step 4 (order by order).** Suppose $X^{<m}$ is known. By Step 2, the options attaining the lexicographic maximum to order $m-1$ are exactly those tight through order $m-1$, and all others have smaller truncations. So $X_v^m$ is the maximum, over the options tight through order $m-1$, of their order-$m$ coefficients $s_e^m+\lambda_eX_u^m$, or the seed coefficients. Thus $X^m$ solves the system. The system's edges are tight at $\theta_0$, so its closed walks have slope products below one by Step 3. Suppose $z$ and $z'$ both solve it and $D=\{v:z_v>z'_v\}$ is nonempty. At $v\in D$, $z_v$ is attained by an edge, because a seed coefficient would give $z_v\le z'_v$. Then $0<z_v-z'_v\le\lambda_e(z_u-z'_u)$, so $\lambda_e>0$ and $u\in D$. Following such edges backwards closes a closed walk inside $D$ around which $z-z'$ is multiplied by a product below one, which is impossible. For a min system, take the edge attaining $z'_v$ instead. On the left, the comparison key at order $m$ is $(-1)^mX^m$, so the maximum becomes a minimum at odd orders. A function with equal one-sided derivatives is differentiable. $\square$

The solutions exist because strategy iteration stops at one. The proof never uses strict monotonicity. An edge whose map is constant at $\theta_0$ has slope $0$. A lasso through it can attain $x^*_v(\theta_0)$ without being tight before it, but Step 2 argues through the Bellman equation, not through lassos, so such edges need no care.

**Consequences.**

- *Only convex kinks.* Because $x^*_v$ is a maximum of smooth functions, $\delta^+_v\ge\delta^-_v$.
- *A differentiable vertex agrees to order two.* If $\delta^+_v=\delta^-_v$, every function active at $\theta_0$ in Step 1 has the same derivative. Both sides then maximize the second coefficient over the same functions, so the sides first differ, if at all, at order three. The checks found 349 such vertices, all first differing at order three.
- *One strategy is not enough.* Following tight edges from $v$ along any single strategy that attains the Bellman operator at $\theta_0$ traces one active lasso. Differentiating along that strategy gives a value between $\delta^-_v$ and $\delta^+_v$, which is correct exactly at the differentiable vertices.
- *The refinement matters.* Drawing the order-$m$ options from the order-$0$ tight subgraph instead of the options tight through order $m-1$ gives wrong coefficients from order two on. Using max on the left at odd orders gives wrong left coefficients. The checker requires both variants to fail.

**Two players.** The [min-max sensitivity note](minmax-sensitivity.md) extends Theorem 2 to networks with minimizing vertices. The order-$m$ coefficient solves a min-max-affine system on the options still tight, with max at Max vertices and min at Min vertices, swapped at every vertex on the left at odd orders. The Yates hypothesis is replaced by the condition that every tight closed walk has slope product below one, and the least fixed point is then the only fixed point nearby. With two players, Max vertices can have concave kinks, differentiable vertices can differ at order two, and first-order germs are as hard to compute as mean-payoff games.

## Exact arithmetic

The least-fixed-point solver returns values $p+q\sqrt r$, and the radicand $r$ differs from one closed walk to another.

**Lemma 3 (one quadratic field per vertex).**

1. If $e:u\to v$ is tight at $\theta_0$ and $T_e(\cdot,\theta_0)$ is not constant, then $\mathbb Q(x^*_u)=\mathbb Q(x^*_v)$. If it is constant, $x^*_v$ is rational. In particular, the values on each strongly connected class of tight edges generate a single field $\mathbb Q(\sqrt r)$.
2. On either side, all germ coefficients of $x^*_v$ lie in one field $\mathbb Q(\sqrt{r_v})$. It differs from $\mathbb Q(x^*_v)$ only when $x^*_v$ is rational.

*Proof.* (1) $x^*_v=T_e(x^*_u)$ for a Möbius map with rational coefficients, so $\mathbb Q(x^*_v)\subseteq\mathbb Q(x^*_u)$. A nonconstant such map is invertible over $\mathbb Q$, which gives equality, and a constant one has a rational value. Two vertices joined both ways by tight walks therefore generate the same field, even through constant edges. (2) Write $F_v=\mathbb Q(X_v^0,\ldots,X_v^m)$. Let an option from $u$ attain the order-$m$ coefficient at $v$. It is tight through order $m-1$, so $X_v^j$ for $j<m$ is a rational expression in $x^*_u$ and $X_u^{\le j}$, and $X_v^m=s^m+\lambda X_u^m$. Hence $F_v\subseteq F_u$. Following attaining options backwards ends either at a seed, which is rational, or in a closed walk of attaining options, around which the inclusions force a single field $F$. That walk's order-$m$ value is $A/(1-B)$, with $A$ and $B$ computed from lower orders, so by induction $F=\mathbb Q(x^*_c)$ at its base. $\square$

So every coefficient is stored as $p+q\sqrt r$. Different fields can still meet in a comparison. An edge whose map is constant at $\theta_0$ but not nearby, such as $x\mapsto(\theta-\theta_0)^2x+\beta$, carries $x^*_u$ into the order-2 shift at a vertex with a rational value. Two such edges from different fields then compete at the same vertex.

The implementation therefore works in the field $\mathbb Q(\sqrt{r_1},\ldots,\sqrt{r_g})$ generated by the equilibrium values. The radicands are kept independent modulo squares by testing whether $r\cdot P_S$ is a rational square for every product $P_S$ of a subset of the earlier ones. An element is a sparse map from subsets $S$ to rationals over the basis $\sqrt{P_S}$, with $\sqrt{P_S}\sqrt{P_T}=P_{S\cap T}\sqrt{P_{S\triangle T}}$. To find a sign, split $x=u+v\sqrt{r_i}$ at the highest generator present. If $u$ and $v$ have the same sign, that is the sign. Otherwise the sign is that of $u$ times the sign of $u^2-r_iv^2$, which has one generator fewer. An inverse multiplies by the conjugate in the same way. The representation is canonical, because the square roots of independent radicands are linearly independent, so equality is exact. By Lemma 3, stored numbers have at most two terms. The larger field appears only inside comparisons at the vertices where fields meet, and it costs a recursion over the generators present there.

## Algorithm and complexity

1. Check (V) from Taylor coefficients and (Y) by two depth-first searches.
2. Solve at $\theta_0$ with the [least-fixed-point solver](max-coupled-networks.md). Stop if a value is infinite.
3. Build the field, and mark the options tight at order $0$ by exact comparison.
4. For each side and $m=1,\ldots,k$, form the system over the options tight through order $m-1$, solve it by strategy iteration, and keep the options attaining the solution.
5. Report both germs, differentiability, and the tight and attaining options of every vertex.

**Strategy iteration for a contracting system.** A strategy picks one option per vertex. Its graph is functional. Evaluate it by giving each closed walk's base the value $A/(1-B)$ of its affine composite $z\mapsto A+Bz$, where $B<1$ by Step 3, and propagating along the trees. Then switch every vertex where some option is strictly better: larger for max, smaller for min. Repeat until no option is better. The new strategy's operator $B'$ satisfies $B'(z)\ge z$ at the old value $z$, strictly at switched vertices, and iterating $B'$ from $z$ increases to its value. So values strictly increase at switched vertices, no strategy repeats, and the final value solves the system, uniquely by Theorem 2.

The jet transport of one edge at order $j$ costs $O(j^2)$ field operations, so all transports on one side cost $O(k^3m)$ on $m$ edges. One strategy evaluation and improvement costs $O(n+m)$ field operations. The number of improvements is finite but has no proved polynomial bound. In the checks below no system needed more than 3. Each system is also a linear program: for max, the least $z$ with $z_v$ at least every option value; for min, the greatest $z$ with $z_v$ at most every option value. With rational data, polynomial time is therefore available through linear programming. The solve at $\theta_0$ has the iteration bound of its note.

## Examples

**Fusion of three sensors.** Three sensors $a$, $b$, $c$ each run a prediction–update loop with squared gain $2$, observation noise $1$ and process noise $q(\theta)$: $1+\theta$ for $a$, $1+\theta+\theta^2$ for $b$ and $1-\theta$ for $c$. A fusion center takes the worst of the three predictions forwarded by an outage step $y\mapsto y+1$, and an archive applies an update with gain $1$, process noise $1/2$ and observation noise $2$ to the fusion value. At $\theta_0=0$ every sensor sits at $\sqrt2/2$, and the fusion center at $1+\sqrt2/2$ with all three routes tight. On the right, $a$ and $b$ tie at order one, and $b$ wins at order two through the extra $\theta^2$. On the left, $c$ is the only minimizer at order one.

| Vertex | Value | Right germ $c_1,c_2,c_3$ | Left germ $c_1,c_2,c_3$ | Attaining (right / left) |
| --- | --- | --- | --- | --- |
| $a$ | $\tfrac{\sqrt2}{2}$ | $\tfrac{\sqrt2-1}{4},\ -\tfrac{\sqrt2}{32},\ \tfrac{\sqrt2}{64}$ | same | loop |
| $b$ | $\tfrac{\sqrt2}{2}$ | $\tfrac{\sqrt2-1}{4},\ \tfrac{7\sqrt2}{32}-\tfrac14,\ -\tfrac{3\sqrt2}{64}$ | same | loop |
| $c$ | $\tfrac{\sqrt2}{2}$ | $\tfrac{1-\sqrt2}{4},\ -\tfrac{\sqrt2}{32},\ -\tfrac{\sqrt2}{64}$ | same | loop |
| fusion | $1+\tfrac{\sqrt2}{2}$ | $0.103553,\ 0.059359,\ -0.066291$ (from $b$) | $-0.103553,\ -0.044194,\ -0.022097$ (from $c$) | $b$ / $c$ |
| archive | $\tfrac{38+8\sqrt2}{47}$ | $0.023402,\ 0.012839,\ -0.015627$ | $-0.023402,\ -0.010564,\ -0.005500$ | fusion / fusion |

The fusion center and the archive have a kink with $\delta^+=-\delta^-$. Without the refinement, the left second-order coefficient of the fusion center would be the largest second coefficient among all three tight routes, $b$'s $0.059359$, instead of $c$'s $-0.044194$. Strategy iteration needed one improvement on each side.

**Power control against the strongest interferer.** Transmitters $A$ and $B$ interfere with each other with cross gain $1/2$, noise $1$ and unit direct gains. $A$ has target $1+\theta$ and $B$ target $1$, and every transmitter has minimum power $1/2$. So $p_A=\max(1/2,(1+\theta)(1+p_B/2))$ and $p_B=\max(1/2,1+p_A/2)$. Transmitter $C$ meets target $1$ against the stronger of $A$ and $B$ with cross gain $1/4$. At $\theta_0=0$, $p_A=p_B=2$ and $p_C=3/2$, with both interferers tight at $C$.

| Vertex | Value | Right $c_1,c_2$ | Left $c_1,c_2$ | Attaining (right / left) |
| --- | --- | --- | --- | --- |
| $A$ | $2$ | $8/3,\ 8/9$ | $8/3,\ 8/9$ | $B\to A$ |
| $B$ | $2$ | $4/3,\ 4/9$ | $4/3,\ 4/9$ | $A\to B$ |
| $C$ | $3/2$ | $2/3,\ 2/9$ | $1/3,\ 1/9$ | $A\to C$ / $B\to C$ |

Raising $A$'s target raises both interferers, but $A$ faster, so $C$'s power has slope $2/3$ to the right and $1/3$ to the left. Indeed $p_A=6(1+\theta)/(3-\theta)$ exactly.

## Run the examples and checks

```sh
python3 equilibrium_sensitivity.py
python3 equilibrium_sensitivity.py network.json --order 3
python3 equilibrium_sensitivity_check.py            # about 80 s
python3 equilibrium_sensitivity_check.py --quick    # about 17 s
```

The input format is the [least-fixed-point solver's](max-coupled-networks.md), with three changes. Every coefficient, in `map: [a, b, c, d]`, `riccati: [g, q, r]` or `beverton_holt: [R, M, q]`, and every floor may be a list `[p0, p1, p2, ...]` standing for $p_0+p_1\theta+p_2\theta^2+\cdots$. A plain number is a constant. `theta0` gives the base point, default $0$, and `order` the highest order $k$, default $2$, overridden by `--order`. A floor may be negative near $\theta_0$, since it acts through $\max(0,\ell_v)$. A Beverton–Holt step with capacity $M$ is scaled to the matrix $(RM+q,\ qM,\ 1,\ M)$, so $M$ may depend on $\theta$ too. The output gives, for every vertex, the exact and approximate right and left coefficients $c_0,\ldots,c_k$, whether it is differentiable, the order through which the two sides agree, its options tight at $\theta_0$, and the options attaining the top order on each side. It also lists the field's generators and the strategy improvements per order. A request violating (V) is rejected. One violating (Y), or with an infinite equilibrium, gets that status and a reason. [Implementation](equilibrium_sensitivity.py), [checker](equilibrium_sensitivity_check.py).

The checker shares no germ computation with the solver. For each network it solves exactly at $\theta_0\pm jh$, $j=1,\ldots,6$, $h=10^{-7}$, with the least-fixed-point solver, and confirms each solution by substitution in 140-digit decimals. Under (Y) the finite fixed point is unique, so substitution certifies it. It recovers $c_1,c_2,c_3$ on each side from the $6\times6$ Vandermonde system of the samples and requires agreement to relative $10^{-10}$. It also checks Lemma 3 on every coefficient. The networks come from five families.

- *Designed.* Prescribed polynomial trajectories $P_v$, with edge maps solved so that $T_e(P_u(t),t)$ equals $P_v(t)$ exactly, or $P_v(t)$ minus a deviation starting at order $1$, $2$ or $3$. These give ties that persist through order $0$, $1$ or $2$ and break at the next order, and nonzero base points exercise the Taylor shift.
- *Copies.* Two or three disjoint copies of an irrational component, equal at $\theta_0$ and agreeing in $\theta$ up to a chosen order, all feeding common vertices.
- *Generic.* Random networks with constant edges and floors that cross zero.
- *Mixed fields.* Loops whose equilibria lie in different quadratic fields, meeting through edges constant at $\theta_0$.
- *Yates test.* Small graphs on which the test of (Y) is compared with brute force over every simple cycle and base.

Targeted cases cover both demonstrations, a rejected invalid edge, the two statuses, and a floor $\theta$ switched on at $\theta_0=0$, with right germ $(0,1,0)$ and left germ $(0,0,0)$. One run printed:

```text
Checked in 77.9s (solver 11.9s):
  Yates tests: 2000
  Yates tests failing the hypothesis: 1186
  differentiable, sides first differ at order 3: 349
  instances: copies: 200
  instances: demo fusion: 1
  instances: demo power: 1
  instances: designed: 500
  instances: generic: 200
  instances: mixed fields: 60
  most strategy improvements in one system: 3
  mutant caught: max on the left: 611
  mutant caught: no refinement: 679
  vertices: 3980
  vertices comparing options from two quadratic fields: 60
  vertices tied through order 3 on a side: 326
  vertices with several tight options: 1637
  vertices without a derivative: 1326
All checks passed.
```

## Related work

- At first order the theorem is an instance of directional derivatives of nonsmooth, piecewise smooth, implicit functions. This is the setting of Scholtes's piecewise differentiable equations (S. Scholtes, *Introduction to Piecewise Differentiable Equations*, Springer, 2012), and of the lexicographic directional derivatives of nonsmooth implicit functions used by Stechlinski, Khan and Barton (SIAM J. Optim., 2018). What holonomy generation adds is threefold. Unique solvability of the linearized equation follows from contracting tight closed walks, with no separate regularity assumption. The computation is combinatorial on the tight subgraph. Higher-order one-sided coefficients come from the order-by-order refinement.
- Germs of finite maxima are the higher-order, finite-index form of Danskin's theorem ([`OneSidedGerm`](../../../Maths/Recursion/OneSidedGerm.lean)). The [one-pass parametric germs](../../SwitchedHybridControl/algorithms/parametric-germs.md) apply them when finitely many walks attain the closure. The lasso formula supplies such a finite family here, with holonomy fixed points as seeds.
- Yates's standard interference functions have a unique fixed point ([Yates](https://doi.org/10.1109/49.414651)). Searches on the sensitivity of standard-interference equilibria found only monotonicity in the signal-to-interference targets.

No source checked states the higher-order refinement or the sensitivity of max-coupled interference equilibria. First order is known in general form, and the rest is unreferenced in the sources checked, which is weaker than knowing it is new.

## Formalization

**Status.** The max-only germs and the field of their coefficients are part of [result 13](../../../RESULTS.md#result-13) of the results list, whose two-player part is in the [min-max sensitivity note](minmax-sensitivity.md#formalization). **[Lean](../../../RESULTS.md#status-tags)** for the germs of every order on both sides, as the max-only case of the two-player theorem, and for the identification of the least fixed point with the local branch, with the declarations below. **proof + check** for the field of the coefficients, Lemma 3: for rational Möbius maps all coefficients at a vertex lie in one quadratic field. Lean has the part that a tight edge keeps or shrinks the generated field (Lemma 3(1), below); that the field is quadratic, and Lemma 3(2), are not formalized. The checker above compares with exact solves at sample points on both sides of $\theta_0$ on max-only networks with 3,980 vertices in all, including 60 vertices comparing options from two quadratic fields, and requires two broken variants to fail.

The two halves of the lasso formula rest on formalized statements. Tracing tight edges back from a fixed point is holonomy generation ([`leastLaxMajorant_sup_tightCycleSeed`](../../../Maths/Multitubes/HolonomyGeneration.lean)), and the comparison of holonomy fixed points with pre-fixed points is [`le_of_le_apply_of_apply_le`](../../../Maths/Recursion/ConcaveCrossing.lean). Uniqueness of the finite fixed point is formalized ([`eq_leastLaxMajorant_of_bellman_eq`](../../../Maths/Multitubes/ConcaveBellman.lean)). So are the germ of a finite maximum on both sides ([`hasRightGerm_of_eventually_eq_sup'`, `hasLeftGerm_of_eventually_eq_sup'`](../../../Maths/Recursion/OneSidedGerm.lean)) and the chain rule that defines the jet transport ([`HasRightGerm.comp_contDiffAt`](../../../Maths/Recursion/GermComposition.lean)). The lasso formula itself is formalized, in the stronger form needing positivity at 0 only on simple cycles ([`exists_lasso_of_bellman_eq`, `IsConcaveOnFinite.isGreatest_lassoValues`](../../../Maths/Multitubes/LassoFormula.lean)). The first-order part is formalized as the max-only case of the two-player theorem: unique solvability of the first-order system on the tight edges, the one-sided germs, and a locally unique branch ([`existsUnique_hasRightGerm_of_realMinMax_eq`, `exists_realMinMax_branch_of_walkProd_lt_one`](../../../Maths/Multitubes/MinMaxGerm.lean)). Orders two and above and the identification of the least fixed point with the local branch are formalized in the same way ([`exists_hasRightGerm_higherOrder_of_walkProd_lt_one`](../../../Maths/Multitubes/MinMaxGermHigher.lean), [`exists_lfp_bellman_eq_branch`](../../../Maths/Multitubes/MinMaxLeastFixedPoint.lean)). Together they give the least fixed point itself right and left germs of order $k$ whenever the tight edge maps are $C^k$, computed by the order-by-order recursion; the max-only case is the one where every vertex maximizes ([`Maths.exists_lfp_minMaxBellman_higherOrderGerm`](../../../Maths/Multitubes/MinMaxLeastFixedPoint.lean)). Lemma 3(1) is formalized for edge maps given on finite values by rational matrices, with a vanishing determinant in place of a constant map. Along a tight edge from a finite value the generated field can only shrink. It is kept when the edge is a nonnegative Möbius map with nonzero determinant, the target value is rational when the determinant vanishes, and two vertices joined both ways by tight walks carry values generating the same field, through constant edges included ([`Maths.Transport.adjoin_toReal_le_of_isTightAt`, `Maths.Transport.adjoin_toReal_eq_of_isTightAt`, `Maths.Transport.exists_rat_toReal_of_isTightAt`, `Maths.Transport.adjoin_toReal_eq_of_linkedTo`](../../../Maths/Multitubes/MobiusTightField.lean)). A Möbius map taking two values has nonzero determinant ([`Maths.MobiusField.det_ne_zero_of_mobius_ne`](../../../Maths/Recursion/MobiusField.lean)). That this common field is a quadratic field $\mathbb Q(\sqrt r)$ is not formalized, and neither is Lemma 3(2).
