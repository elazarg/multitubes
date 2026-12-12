# Self-consistent belief states of an endorsement network

Agents endorse one another's beliefs about one proposition, such as "this key belongs to Alice" or "this claim is true". An endorsement can carry a likelihood ratio, pass through an introducer who errs, or lose strength. When endorsements run in circles, the beliefs that the network can sustain are no longer fixed by the direct evidence. A dormant echo chamber can sit at zero belief or amplify a trace of belief to a definite level. A closed walk of Bayes updates can hold certainty with no evidence behind it. This note lists **every self-consistent belief state** as a join of the least state with a downset of generators. It decides which state, if any, is a **stable equilibrium**, now including states in which some agents are certain. When every closed walk of endorsements passes through a fallible relay, it gives the **one-sided Taylor germs** of the unique equilibrium in a parameter such as an introducer's error rate. Arithmetic is exact. The generators cost at most $2n+1$ least-fixed-point solves on $n$ agents; counting the states is #P-hard, and they are listed with polynomial delay.

The work is a change of coordinates followed by three existing tools. The odds chart turns every endorsement into a nonnegative Möbius map. Then the [fixed-level solver](../../Networks/algorithms/mobius-fixed-levels.md) gives the states, the [stability note](../../Networks/algorithms/stable-equilibrium.md) classifies those without certainty, and the [sensitivity solver](../../Networks/algorithms/equilibrium-sensitivity.md) gives the germs. Two things are new here: the linearization at certain agents in probability coordinates (Proposition 1′), and a selection theorem over all states (Theorem C). Theorem C corrects the reading "the stable state is the greatest finite fixed point": that holds only when the stable state has no certain agent.

## Model

Agent $v$ holds a belief $p_v\in[0,1]$. Each endorsement $e:u\to v$ carries an increasing map $T_e$ of $[0,1]$, and each agent has direct evidence $\ell_v\in[0,1]$, with $\ell_v=0$ when it has none. A **self-consistent state** is a fixed point of

$$
B(p)_v=\max\Bigl(\ell_v,\ \max_{e:u\to v}T_e(p_u)\Bigr).
$$

The four kinds of endorsement are:

- `bayes` $L$, with $L>0$: $p\mapsto Lp/((L-1)p+1)$. The endorser's belief, read as a prior, is updated by likelihood ratio $L$. With $L>1$ an endorsement adds weight, and with $L<1$ the target is skeptical of it.
- `flip` $e$, with $0\le e\le 1/2$: $p\mapsto e+(1-2e)p$. This is an introducer who passes on the wrong verdict with probability $e$, a binary symmetric relay.
- `discount` $k$, with $0\le k\le1$: $p\mapsto kp$. This is attenuation or forgetting toward disbelief.
- `forget` $[t,a]$: $p\mapsto tp+(1-t)a$. This mixes toward a base rate $a$ with retention $t$. `flip` is `forget` $[1-2e,1/2]$ and `discount` is `forget` $[k,0]$. On projected probabilities, Jøsang's trust discounting of subjective logic is this map, with $t$ the projected trust in the advisor and $a$ the base rate (see Related work).

A closed walk of endorsements is called a *ring* in the trust readings below; the statements say *closed walk*.

**Aggregation is the most persuasive chain.** An agent adopts the belief that its single most persuasive source supports. Two independent endorsers do not corroborate each other, so this is a worst-case or credulous reading rather than evidence fusion. Fusing independent evidence would multiply odds, $y_v=\prod_e L_e\,y_{u_e}$, an edge with several inputs. Proposition P11 of the [strongly polynomial note](../../Networks/algorithms/strongly-polynomial-networks.md) shows that lax sections below a ceiling are closed under joins exactly when every right-hand side is a maximum of single-input maps. The join-closure that every result below rests on therefore fails for fusion, and fusion lies outside this note. So do linear aggregation as in EigenTrust, cryptographic validity and Sybil resistance, as the [application README](../README.md) says.

## The odds chart

Put $y=p/(1-p)\in[0,\infty]$, so that $p=\varphi(y)=y/(1+y)$ is the interval chart of $[0,1]$, with certainty $p=1$ at $y=\infty$.

**Lemma 0 (normal form of an endorsement).** If $T(p)=(ap+b)/(cp+d)$, then $\varphi^{-1}\circ T\circ\varphi$ has the matrix

$$
S=\bigl(a+b,\ b,\ c+d-a-b,\ d-b\bigr).
$$

For the four kinds the entries are nonnegative, with $d-b>0$ and nonnegative determinant. The one exception is `forget` $[0,1]$, the constant $1$, which acts as evidence $1$. Moreover

1. $S$ fixes $0$ exactly when $T(0)=0$, and fixes $\infty$ exactly when $T(1)=1$;
2. on an edge with $T(0)=0$, the gain $a_S/d_S$ of the [stability note](../../Networks/algorithms/stable-equilibrium.md) is $T'(0)$;
3. on an edge with $T(1)=1$, the inverse gain $d_S/a_S$ is $T'(1)$.

*Proof.* The chart has matrix $(1,0,1,1)$ and its inverse the adjugate $(1,0,-1,1)$, so $S=\mathrm{adj}(\varphi)\,M\,\varphi$ multiplies out as stated. $S(0)=b/(d-b)$ is the odds of $T(0)=b/d$, and $S(\infty)=(a+b)/(c+d-a-b)$ is the odds of $T(1)$. For (2), $\varphi'(0)=1$. For (3), $T(1)=1$ means $c+d=a+b$, so $d-a-b=-c$ and $(d-b)(a+b)=ad+b(d-a-b)=ad-bc$, which gives $T'(1)=(ad-bc)/(a+b)^2=(d-b)/(a+b)$. The general statement, including the bijection of fixed points, is Lemma 0 of the [fixed-level note](../../Networks/algorithms/mobius-fixed-levels.md). $\square$

| Endorsement | Odds map $(a,b,c,d)$ | $T(0)$ | $T(1)$ | Class | $T'(0)$ | $T'(1)$ |
| --- | --- | --- | --- | --- | --- | --- |
| `bayes` $L$ | $(L,0,0,1)$ | $0$ | $1$ | Bayes-linear | $L$ | $1/L$ |
| `flip` $e>0$ | $(1-e,e,e,1-e)$ | $e$ | $1-e$ | fallible | | |
| `discount` $k<1$ | $(k,0,1-k,1)$ | $0$ | $k$ | disbelief-preserving | $k$ | |
| `forget` $[t,a]$ | $(t+(1-t)a,\ (1-t)a,\ (1-t)(1-a),\ 1-(1-t)a)$ | $(1-t)a$ | $t+(1-t)a$ | by $a$, below | $t$ if $a=0$ | $t$ if $a=1$ |

The classes are those of the fixed-level note. **Certainty-preserving** endorsements ($T(1)=1$, the arcs $E_{\mathrm{top}}$) are the Bayes updates and `forget` toward $a=1$. **Disbelief-preserving** endorsements ($T(0)=0$, the arcs $E_0$) are the Bayes updates, `discount`, and `forget` toward $a=0$. Their intersection $E_{\mathrm{lin}}$ is exactly the Bayes updates: an increasing Möbius self-map of $[0,1]$ fixing both ends is linear in odds. Its likelihood ratio is its gain. A **fallible relay** has $T(0)>0$ and $T(1)<1$: it can create belief from disbelief, and it cannot pass on certainty. Examples are an erring introducer, or mixing toward a base rate strictly between $0$ and $1$.

## Every self-consistent state

By Theorem B of the fixed-level note, every state is the least state $x^*$ joined with a downset of join-prime generators. Read in trust terms, the pieces are as follows.

- **The least state** $x^*$ is the belief that evidence earns through chains of endorsement, with no belief taken on faith. One least-fixed-point solve computes it exactly.
- **A certainty generator** is the least state in which a closed walk of certainty-preserving endorsements is certain. There is one for each strongly connected component of such endorsements that contains a closed walk. It exists whatever the likelihood ratios are, because no finite likelihood ratio undoes certainty. A ring of skeptical Bayes updates, with $\prod L<1$, can still certify itself.
- **An activation generator** is the least state that is positive somewhere on a **dormant echo chamber**. Such a chamber is a strongly connected component of disbelief-preserving endorsements among agents with zero least belief, containing a closed walk whose derivatives at zero multiply to more than one, that is $\prod L\prod k>1$. Zero belief is self-consistent there, and so is a positive level, the attracting fixed point $(\alpha-\delta)/\gamma$ of the holonomy. The level is certainty when the chamber is pure Bayes, so that $\gamma=0$. The Lean name of such a closed walk is a [dormant closed walk](../../../Maths/Networks/MobiusFixedLevels.lean).
- **A ray** comes from a closed walk of Bayes updates whose likelihood ratios multiply to exactly one, such as reciprocal endorsements $L$ and $1/L$. Every belief level above a starting value is then self-consistent: a continuum.

When no ray is live, the states correspond one to one with the downsets of the generators. If $k$ agents meet every directed cycle, at most $3^k$ states occur. Disbelief, intermediate belief and certainty at those agents determine the order of the states by the [feedback comparison](../../Networks/algorithms/equilibrium-count.md). They are listed with polynomial delay along a linear extension.

**Counting is #P-hard, already for skeptical Bayes updates.** Take a finite poset. Give each element an agent with a self-endorsement `bayes` $1/2$ and no evidence, and add `bayes` $1/2$ from $j$ to $i$ whenever $i<j$. Then $x^*=0$. The certainty generator of $i$ makes exactly the elements below $i$ certain, so the generators are ordered like the poset. There are no activations and no rays, because every gain is $1/2$. The states are therefore the downsets of the poset, the self-consistent sets of certain agents, and counting downsets is #P-complete ([Provan and Ball, 1983](https://doi.org/10.1137/0212053)). The checker confirms the count on 40 random posets. In this family every certainty state is unstable (Theorem C), so all of them except $x^*=0$ are self-consistent but fragile.

## Stability in probability coordinates

The [stability note](../../Networks/algorithms/stable-equilibrium.md) classifies **finite** fixed points, those with no value at $\infty$ in normal form, which here means no certain agent. On finite values the odds chart is a diffeomorphism, so multipliers of closed walks, and with them the classes, are the same in probabilities as in odds. Certainty is the top of $[0,1]$, a legitimate belief, and a ring of endorsements can hold it stably. It needs its own linearization, made in the **doubt** coordinate $z=1/y=(1-p)/p$, which is a diffeomorphism of a neighborhood of $p=1$ onto a neighborhood of $z=0$.

Fix a fixed point $y$. Let $I$ be its certain agents and $F$ the rest. Call $H$ the set of certainty-preserving endorsements between agents of $I$. Every edge of $H$ is tight, since it carries certainty to certainty. A certain agent is **supported** when it is reached along $H$ from an agent with evidence $1$ or from a closed walk of $H$ whose derivatives $T'(1)$ multiply to less than one, equivalently whose gains multiply to more than one; for Bayes updates this is $\prod L>1$. It is **weakly supported** when it is reached only from closed walks with product exactly one. It is **unsupported** otherwise. Every certain agent without evidence $1$ has a tight certainty-preserving endorsement from a certain agent, so following them backwards ends at evidence $1$ or in a closed walk of $H$. Hence the three cases exhaust the certain agents.

**Proposition 1′ (linearization with certainty).** Suppose every closed walk of edges tight at $y$ inside $F$ has multiplier below one, and every certain agent is supported. Then $y$ is locally asymptotically stable for $p\leftarrow B(p)$, with a geometric rate. Suppose instead that some closed walk tight inside $F$ has multiplier above one, or some certain agent is unsupported. Then $y$ is unstable: arbitrarily small perturbations that keep beliefs in $[0,1]$ leave a fixed neighborhood of $y$. In every other case $y$ is called degenerate.

*Proof.* Near $y$, a certain agent $v$ is fed with values close to $\infty$ only by tight edges of $H$, or by evidence $1$. Every other option is bounded away from $\infty$: evidence below $1$, edges from uncertain agents, and edges with $c>0$, which send $\infty$ to $a/c$. In the doubt coordinate an edge of $H$ with odds map $(\alpha,\beta,0,\delta)$ acts by

$$
g(z)=\frac{\delta z}{\alpha+\beta z},\qquad \tfrac{\delta}{\alpha}z\,(1-\tfrac{\beta}{\alpha}z)\le g(z)\le\tfrac{\delta}{\alpha}z .
$$

So the doubts of the certain agents evolve autonomously as $z_v\leftarrow\min(\{0:\ell_v=1\}\cup\{g_e(z_u):e:u\to v\in H\})$, the maximum in $p$ becoming a minimum in $z$. By Lemma 0(3), $\delta/\alpha=T_e'(1)$.

*Stability of the certain block.* For each supported agent, choose one option, evidence $1$ or an edge of $H$, so that the chosen options lead backwards from every agent to evidence $1$ or to a closed walk with derivative product below one. The chosen options form a functional graph, and their linear map $P$ has spectral radius $\rho<1$. Hence $w=\sum_k\rho'^{-k}P^k\mathbf 1$, with $\rho<\rho'<1$, is positive and satisfies $Pw\le\rho'w$. The upper bound on $g$ gives $z\leftarrow\min(\cdots)\le Pz$ exactly, so $\max_v z_v/w_v$ shrinks by $\rho'$ at every step.

*Instability of the certain block.* Let $v$ be unsupported. Every walk of $H$ into $v$ comes from unsupported agents, since support flows forward, and no evidence $1$ reaches $v$. A walk of length $t$ into $v$ splits into a path with distinct vertices and simple cycles, each with derivative product at least $\mu^{\text{length}}$ for some $\mu>1$. So every such walk has product at least $c\mu^t$. Start with doubt $\varepsilon$ at every certain agent. While all doubts stay below $\eta$, the lower bound on $g$ gives $z_v(t)\ge c\,((1-C\eta)\mu)^t\varepsilon$ with $C=\max\beta/\alpha$. Choosing $(1-C\eta)\mu>1$ forces some doubt past $\eta$.

*The uncertain block.* Linearize as in Proposition 1 of the stability note. The certain endorsers add terms $-\lambda z_u$ with $\lambda\ge0$, through tight edges with $c>0$, and these vanish as $z\to0$. If the uncertain block contracts a weighted norm with rate $\rho<1$, the perturbation obeys $\|\varepsilon(t+1)\|\le\rho\|\varepsilon(t)\|+K\|z(t)\|+o(\cdot)$ with $z(t)\to0$ geometrically, so it converges. If a tight closed walk in $F$ has multiplier above one, perturb along it and leave the certain agents exactly certain. Each keeps a tight option from certain agents, so they stay certain, and the perturbation grows by Proposition 1 there. $\square$

For a Bayes ring the test reads: **certainty sustained by circular endorsement is stable when the likelihood ratios around the ring multiply to more than one, and collapses under a little doubt when they multiply to less.** A single agent with evidence $1/10$ and a self-endorsement `bayes` $2$ has certainty as its only state, with $T'(1)=1/2$, and it is stable. With `bayes` $1/2$ it has states $1/10$ and $1$, and certainty is unstable, since $T'(1)=2$.

**Lemma S (support of certainty).** Let $g$ be the least fixed point $x^*$ or an activation generator. Every agent certain in $g$ is supported or weakly supported in $g$.

*Proof.* Suppose the set $U$ of unsupported certain agents of $g$ is nonempty. Support flows forward along $H$, so no edge of $H$ enters $U$ from outside $U$, and every closed walk of $H$ inside $U$ has gain product below one. Every other input to an agent $u\in U$ is finite at $g$: evidence below $1$, edges from uncertain agents, and edges with $c>0$. Let $F_u$ be their maximum. The system $z_u=\max(F_u,\max_{e\in H|_U}T_e(z_{u'}))$ has affine maps whose closed walks all have slope product below one. It therefore has a finite lax section $\lambda w$ for a positive $w$ with $(\alpha_e/\delta_e)w_s<w_t$ and large $\lambda$, and hence a finite least fixed point $\hat z$. Replacing $g$ on $U$ by $\hat z$ gives a lax section $g''\le g$ with $g''\ne g$. Edges into $U$ are covered by $F$ and the system, and edges out of $U$ by monotonicity.

This contradicts the minimality of $g$. The least fixed point is the least lax section. An activation generator $G_b(s)$ is the least lax section with value at least $s$ at $b$. If $b\notin U$ this is immediate. If $b\in U$ and $s$ is finite, raise $F_b$ to $s$ first. If $s=\infty$, then $b$ lies on a closed walk of Bayes updates with gain product above one (fixed-level note: $\gamma_C=0$ forces every edge of the growth closed walk into $E_{\mathrm{lin}}$), and that walk supports $b$. $\square$

The argument fails for a certainty generator $G_b(\infty)$, whose own closed walk may have gain below one. That is exactly why such generators can be unstable.

**Theorem C (selection among all states).** Assume no live ray. Let $y_{\mathrm{act}}=x^*\vee\bigvee_K G_K^+$ be the **activated state**: the least state joined with every activation generator, finite or not.

1. Every state other than $y_{\mathrm{act}}$ is unstable.
2. $y_{\mathrm{act}}$ is never unstable. It is stable exactly when its zero set contains no closed walk of disbelief-preserving endorsements with gain product exactly one, and every certain agent is supported. Otherwise it is degenerate.
3. $y_{\mathrm{act}}$ is the greatest finite state exactly when it has no certain agent. Otherwise the greatest finite state, if any, is unstable. So at most one state is stable, and when it exists it is $y_{\mathrm{act}}$.

*Proof.* **The uncertain block of $y_{\mathrm{act}}$.** A closed walk of disbelief-preserving edges with gain product above one inside $Z(y_{\mathrm{act}})\subseteq Z(x^*)$ would lie in an activation component $K$. But $y_{\mathrm{act}}\ge G_K^+$, which is positive on $K$. Corollary 3 of the stability note uses only edges between finite values and the absence of live rays, so it applies to the uncertain block of any state. It gives a stable block, or a degenerate one exactly when $Z(y_{\mathrm{act}})$ holds a closed walk of gain product one.

**The certain block of $y_{\mathrm{act}}$.** A certain agent of $y_{\mathrm{act}}$ is certain in $x^*$ or in some $G_K^+$. Its support there, from Lemma S, consists of edges of $H$ between agents certain in $y_{\mathrm{act}}$, which remain tight. So no agent is unsupported. This proves (2).

**Other states.** Let $y\ne y_{\mathrm{act}}$.

- *(a) Some $G_K^+\not\le y$.* Then $y$ vanishes on $K$ (fixed-level Lemma 1). Edges between zero values are tight, so a closed walk of $K$ with gain product above one is a tight closed walk with multiplier above one, and $y$ is unstable.
- *(b) Otherwise $y\ge y_{\mathrm{act}}$.* Some generator below $y$ is not below $y_{\mathrm{act}}$. It is a certainty generator $G_b(\infty)$ with $b$ certain in $y$ but not in $y_{\mathrm{act}}$. We show that every support of $b$ in $y$ forces $b$ to be certain in $y_{\mathrm{act}}$, a contradiction. Then $b$ is unsupported and $y$ is unstable.
  - *Evidence $1$.* It is certain in $x^*$, and the path of $H$ to $b$ carries certainty into $y_{\mathrm{act}}$.
  - *A closed walk $C$ of $H$ with gain product $k\ge1$ and holonomy $y\mapsto ky+m$.* If $m>0$, laxity of $x^*$ forces $x^*=\infty$ on $C$. If $m=0$ and $k>1$, then $C$ consists of Bayes updates and $x^*\in\{0,\infty\}$ on it. If $x^*=0$ there, $C$ lies in an activation component, whose generator is infinite on $C$. If $m=0$ and $k=1$, $C$ is an identity closed walk. A gain above one in its strongly connected class of Bayes updates reduces to the previous case. Otherwise $C$ lies in a critical class whose ray, not being live, starts at $\infty$, which by its definition means $x^*=\infty$ or $G_K^+=\infty$ there.

  In every case $C$ is certain in $y_{\mathrm{act}}$ and carries certainty along $H$ to $b$.

This proves (1). For (3), $y_{\mathrm{act}}$ is the join of $x^*$ with all activation generators, and the finite generators are activation generators (stability note, Theorem 4). Hence $y_{\mathrm{act}}$ equals the greatest finite state when it is finite, and otherwise differs from it, which is then unstable by (1). $\square$

**What is and is not covered.**

- Theorem 4 of the stability note covers states without certain agents: it selects the greatest finite state and tests it by its zero set. Theorem C contains it and adds certainty. In the checker's random networks, 207 of 1827 have a stable state with certain agents above an unstable greatest finite state. Such a state comes from a pure Bayes echo chamber, which runs to certainty.
- Covered: every state, in probability coordinates, on intervals bounded above, which here is $[0,1]$. Every state other than $y_{\mathrm{act}}$ is strictly unstable, so a degenerate class can occur only at $y_{\mathrm{act}}$.
- Not covered:
  - live rays (reciprocal Bayes endorsements with $\prod L=1$), where no selection is claimed and every point of a ray is degenerate;
  - the nonlinear behavior of a degenerate $y_{\mathrm{act}}$, which is linearly neutral but may attract. A zero-set closed walk of `bayes` $2$ and `discount` $1/2$ has holonomy $y/(1+y)$, and a ring of `forget` $[1/2,1]$ and `bayes` $1/2$ acts on doubt as $z/(1+z/2)$; both attract slowly;
  - basins of attraction, since all statements are local;
  - intervals unbounded above, which have no original coordinate at $+\infty$.

## Sensitivity of the equilibrium

Every parameter, $L$, $e$, $k$, $t$, $a$ and every evidence level, may be a polynomial in a scalar $\theta$. The hypotheses of the [sensitivity note](../../Networks/algorithms/equilibrium-sensitivity.md), read in trust terms, are these.

- **(V)** Every endorsement stays of its kind on both sides of $\theta_0$. Sufficient conditions are $L(\theta_0)>0$, $0<e(\theta_0)<1/2$, $0<k(\theta_0)<1$, and evidence in $[0,1)$ that stays nonnegative.
- **(Y) Every closed walk of endorsements contains a fallible relay.** Equivalently, it contains an endorsement with $T(0)>0$, and no endorsement that is constantly $0$ lies on a closed walk. This is the Yates condition of the normal form, since $b_S=b$.
- **(Fin)** No agent is certain in the least state.

Under (Y) no closed walk is disbelief-preserving. So there are no activation generators and no rays, and $y_{\mathrm{act}}=x^*$. By Theorem C, **the equilibrium is the unique stable state, and every certainty state is unstable**. Certainty states remain possible only through rings containing `forget` toward $a=1$. Under (Fin) the finite equilibrium is unique ([`eq_leastLaxMajorant_of_bellman_eq`](../../../Maths/Networks/ConcaveBellman.lean)).

**Chart composition.**

- *Endorsements.* Each one goes to the sensitivity solver as its odds matrix $S(\theta)$ from Lemma 0, which is polynomial in $\theta$.
- *Constant evidence* $p$ becomes the odds floor $p/(1-p)$.
- *Evidence that varies with $\theta$* has no polynomial odds form. It enters through an auxiliary agent with odds floor $1$ and no inputs, with an edge $y\mapsto p\,y/(1-p)$, matrix $(p,0,0,1-p)$. This edge is valid under (V), and at $y=1$ it is an option equal to the floor.
- *Germs back to beliefs.* Theorem 2 of the sensitivity note gives the right and left germs of the odds $y_v(\theta)$. The chart $\varphi$ is analytic at finite odds, so the germ of $p_v=\varphi(y_v)$ is the composition of Taylor series, the chain rule for germs ([`HasRightGerm.comp_contDiffAt`](../../../Maths/Recursion/GermComposition.lean)). It is computed by the solver's own jet transport with the matrix $(1,0,1,1)$. Since $\varphi'>0$, kinks stay convex: $\partial^+p_v\ge\partial^-p_v$.

A perfect introducer, $e(\theta_0)=0$, violates (V) on the left, because a negative error rate is not a relay, and (Y) on the closed walks through it. One-sided germs at $e=0$ are therefore not provided.

## Reading the results in trust terms

- **Self-consistent state.** Every agent believes exactly what its most persuasive source supports: its evidence, or the best incoming endorsement.
- **Activation.** A dormant echo chamber wakes. Its members can consistently hold zero belief, but around the closed walk the endorsements multiply a small belief by more than one ($\prod L\prod k>1$). A trace of belief from noise, a rumor or one error grows to the activation level. That level is finite if the chamber forgets or attenuates, and certainty if it is pure Bayes.
- **Certainty.** Some agents are certain. Bayes updates cannot undo certainty, so any closed walk of certainty-preserving endorsements can hold it with no evidence: circular certification.
- **Stable.** After a small disturbance the beliefs return: a little doubt, a little credence, small noise. A certain agent is stably certain when it rests on direct certainty or on a ring whose likelihood ratios multiply to more than one. Zero belief is stable only where no dormant echo chamber can wake.
- **Unstable.** Some arbitrarily small disturbance grows. This covers zero belief in a dormant echo chamber, and certainty propped up only by skeptical circular endorsement ($\prod L<1$).
- **Degenerate.** The linear test is inconclusive, because a product equals one exactly.
- **Sensitivity.** When every ring passes through a fallible relay, beliefs depend smoothly on parameters except at ties between equally persuasive chains. There the right and left derivatives differ, and the one-sided germs say which chain wins on each side.

## Algorithm and complexity

1. **Normalize** each endorsement by Lemma 0, in $O(m)$.
2. **Run the fixed-level analysis.** One least-fixed-point solve gives $x^*$, and at most $2n$ more give the generators. Each is exact policy iteration in quadratic surds, which terminates with only an exponential bound known on its iterations.
3. **List states** as downsets of the generators, with polynomial delay. Count them, which is #P-hard.
4. **Classify each listed state** with $O(nm)$ exact operations.
   - The uncertain block uses the stability note's multiplier test.
   - The certain block uses Tarjan's algorithm on $H$, then multiplicative Bellman–Ford on the gains of each component, which decides whether a closed walk has product above one or exactly one (the cycle test of the stability note), then one forward propagation of support.
5. **Form $y_{\mathrm{act}}$** as the join of $x^*$ with the activation generators. Classify it, and also the greatest finite state with its zero-set test. No enumeration is needed for the selection.
6. **Germs.** Under (V), (Y) and (Fin), run the sensitivity solver on the odds network with $2k$ max- or min-affine systems. Compose the germs with the chart in $O(k^2)$ field operations per agent.

## Examples

**Echo chambers.** Six agents.

- Alice and Bob form a dormant echo chamber: Alice to Bob with `bayes` $3$, Bob to Alice with `discount` $9/10$, gain $27/10$ at zero.
- Carol and Dave form a pure Bayes ring: `bayes` $2$ and `bayes` $3/4$, with $\prod L=3/2$.
- Frank has evidence $1/5$ and a skeptical self-endorsement, `bayes` $1/2$.
- Erin hears Bob through an introducer with error $1/10$, Carol through `discount` $4/5$, and Frank through `bayes` $2$.

The least state is $(0,0,0,0,1/3,1/5)$ for Alice, Bob, Carol, Dave, Erin and Frank. There are three generators:

- the activation of Alice–Bob, at $(17/20, 17/18)$;
- the Carol–Dave ring, both an activation and a certainty generator, which makes Carol and Dave certain;
- Frank's certainty, which also makes Erin certain.

The generators are pairwise incomparable, so all eight downsets are states.

| State | Alice, Bob, Carol, Dave, Erin, Frank | Class | Reason |
| --- | --- | --- | --- |
| least | $0,0,0,0,1/3,1/5$ | unstable | Alice–Bob chamber at $0$, multiplier $27/10$ |
| greatest finite | $17/20,17/18,0,0,77/90,1/5$ | unstable | Carol–Dave ring at $0$, multiplier $3/2$ |
| activated | $17/20,17/18,1,1,77/90,1/5$ | **stable** | certainty supported by $\prod L=3/2$ |
| with Frank certain | $\ldots,1,1$ | unstable | Frank and Erin unsupported, $T'(1)=2$ |

The other four states are unstable for the same reasons. The stability note alone would report the greatest finite state as unstable and stop there. Theorem C identifies the stable state, in which the runaway ring is certain. [`stable_equilibrium.py`](../../Networks/algorithms/stable_equilibrium.py) reports no stable state for this network.

**Analysts.** This is the four-agent demonstration of the fixed-level note, written with trust endorsements. Its convex self-map $x/(2-x)$ is `bayes` $1/2$. There are six states. The activation $(17/20,17/18,77/90,1/10)$ is the stable state, and every state containing a certainty is unstable, because every certainty-preserving ring has $\prod L=1/2$.

**Introducers.** An owner with evidence $3/5$ is vouched for by two introducers. Owner to introducer 1 is `flip` $1/10+\theta$, owner to introducer 2 is `flip` $1/10$, and the introducers relay to each other with `flip` $1/5$. Introducer 1 endorses the owner back with `bayes` $3/2$, and a verifier hears both introducers through `bayes` $3/2$. Every closed walk passes through a flip, so (Y) holds.

At $\theta_0=0$ the circular endorsement lifts the owner from $3/5$ to $(3+\sqrt{105})/16\approx0.8279$. Both introducers sit at $(5+\sqrt{105})/20\approx0.7623$, and the verifier at the owner's value, with both chains tight.

| Agent | Belief | Right $c_1,c_2,c_3$ | Left $c_1,c_2,c_3$ | Chain (right / left) |
| --- | --- | --- | --- | --- |
| owner | $0.827934$ | $-1.390258,\ 3.495071,\ -1.220487$ | same | introducer 1 |
| introducer 1 | $0.762348$ | $-1.768075,\ 5.576572,\ -7.966531$ | same | owner |
| introducer 2 | $0.762348$ | $-1.112206,\ 2.796057,\ -0.976390$ | same | owner |
| verifier | $0.827934$ | $-0.874540,\ 1.846455,\ 0.860905$ | $-1.390258,\ 3.495071,\ -1.220487$ | intro 2 / intro 1 |

The first coefficients are exact:

- owner, and the verifier on the left: $-125/32+55\sqrt{105}/224$;
- introducer 1: $-5/2+\sqrt{105}/14$;
- introducer 2: $-25/8+11\sqrt{105}/56$;
- the verifier on the right: $-5675/1024+3265\sqrt{105}/7168$.

A worse introducer 1 lowers everyone's belief, including the owner's, through the circular endorsement. It also moves the verifier onto the other introducer's chain. The verifier's belief has a convex kink in the error rate.

**Reciprocal.** Left and right endorse each other with `bayes` $2$ and `bayes` $1/2$, and left has evidence $1/3$. Every belief $p\ge1/3$ at left gives a state, so the analysis reports a continuum and claims no selection.

## Run the examples and checks

```sh
python3 trust_states.py
python3 trust_states.py network.json --limit 100 --order 3
python3 trust_states_check.py            # about 3 minutes
python3 trust_states_check.py --quick    # about 25 s
```

**Input format.**

- `agents` lists names.
- `evidence` maps names to levels in $[0,1]$.
- `endorsements` lists objects with `from`, `to`, an optional `id`, and exactly one of `bayes: L`, `flip: e`, `discount: k` or `forget: [t, a]`.
- Any number may be a rational string or a list `[p0, p1, ...]` meaning $p_0+p_1\theta+\cdots$.
- `theta0` (default $0$) and `order` (default $3$) request germs. Germs are also computed whenever some value varies with $\theta$.

**Output.**

- Each endorsement with its probability and odds maps, class, and derivatives at $0$ and $1$.
- The least state, the generators, and every state up to `--limit` with its certain and disbelieving agents.
- For each state, its class and witness: a growth closed walk with its multiplier, or the certainty support, meaning direct certainty, the amplifying closed walks with their gains, and the unsupported agents.
- The greatest finite state with the zero-set test, the activated state, the stable state or `null`, and the germs.

The modules of the RiccatiFiltering dossier are imported, not copied. [Implementation](trust_states.py), [checker](trust_states_check.py).

The checker never uses the odds chart, the generators or the selection theorem. It works in probability coordinates with its own exact arithmetic in $\mathbb Q(\sqrt r)$.

- **Enumeration.** It enumerates every policy: evidence or one incoming endorsement per agent. It takes every fixed point in $[0,1]$ of every policy cycle, propagates, and keeps the vectors that satisfy the max equation exactly. Against the solver it compares the set of states, the count, the least state, and the greatest state without certainty.
- **Brute-force classes.** On uncertain agents it takes the largest derivative product over tight simple cycles. On certain agents it decides reachability from evidence $1$ or from a tight simple cycle whose derivatives at $p=1$ multiply to less than one. It compares these classes with the solver's.
- **Theorem C.** Every state other than the solver's activated state must be unstable, and the stable state must be unique and the solver's.
- **Perturbation runs.** It iterates $p\leftarrow B(p)$ in 50-digit decimals from perturbations of size about $10^{-12}$, moving certain agents down and disbelieving agents up. A state counts as returned below $10^{-30}$ and escaped above $10^{-5}$, and the outcome must agree with every non-degenerate class. These runs cover every state of the targeted cases, of a third of the random networks and of half of the networks built from dormant, runaway, skeptical and gain-one closed walks.
- **Germs.** On networks satisfying (Y), it solves exactly at $\theta_0\pm jh$ ($j\le6$, $h=10^{-7}$) by its own policy iteration and confirms each solution by exact substitution. It recovers $c_1,c_2,c_3$ on each side from the Vandermonde system, for beliefs and for odds, and requires relative agreement $10^{-10}$.
- **Networks.**
  - The demonstrations and targeted cases: direct certainty, supported certainty, drift toward certainty with gain below one and with gain exactly one, and a degenerate dormant closed walk.
  - 1,200 random networks with up to five agents and eight endorsements, and 600 networks of weakly linked dormant, runaway, skeptical and gain-one closed walks. Those with a lossless Bayes ring are skipped.
  - 40 posets from the hardness reduction, and the continuum, confirmed by substitution along the family.
  - For germs, 200 random fallible-relay networks with one parameter (an error rate, likelihood ratio, retention or evidence level, at $\theta_0\in\{0,1/7\}$), and 120 pairs of copies of an owner–relay component that tie at a common agent through order $0$, $1$ or $2$, or at every order.

Six broken variants must each be caught: certainty always classified stable, certainty gains inverted, the greatest finite state offered as the stable state, certainty generators dropped, evidence read as odds, and odds germs reported as belief germs. One run printed:

```text
Checked in 196.3s (states 179.9s):
  continuum networks confirmed: 1
  germ agents: 1398
  germ agents differentiable, sides differing at order 3: 27
  germ agents without a derivative: 27
  germ networks: 299
  germ networks with a certain agent: 22
  mutant caught: certainty always stable: 549
  mutant caught: certainty gains inverted: 1167
  mutant caught: certainty generators dropped: 564
  mutant caught: evidence read as odds: 794
  mutant caught: greatest finite state selected: 918
  mutant caught: odds germs as belief germs: 158
  networks: 1827
  networks skipped (lossless Bayes ring): 21
  networks with 1 states: 961
  networks with 2 states: 601
  networks with 3 states: 47
  networks with 4 states: 148
  networks with 5+ states: 70
  poset reductions: 40
  simulations: escaped: 574
  simulations: returned: 652
  stable state above an unstable greatest state without certainty: 207
  stable state with certainty: 918
  stable state without certainty: 804
  states with certainty: degenerate: 58
  states with certainty: stable: 918
  states with certainty: unstable: 1435
  states without certainty: degenerate: 47
  states without certainty: stable: 804
  states without certainty: unstable: 265
All checks passed.
```

## Related work

- **Richardson, Agrawal and Domingos** ([ISWC 2003](https://doi.org/10.1007/978-3-540-39718-2_23)) merge beliefs along trust paths with an aggregation operator, commutative and associative, and a concatenation operator, associative and distributing over aggregation. They show that local iteration computes the path-algebra result. Cycles are handled by *cycle indifference* (their Proposition 1, for which max qualifies), so only the finitely many paths without repeated vertices matter. Their probabilistic interpretation is a random surfer, a linear system with a unique solution. Trusts and beliefs lie in $[0,1]$ and concatenate by product or minimum, so no endorsement amplifies. Multiple fixed points, stability and sensitivity are not discussed. With amplification ($L>1$), cycle indifference fails, and that failure is what creates the dormant echo chambers above.
- **Theodorakopoulos and Baras** come closest. In their MTNS 2006 paper "Linear iterations on ordered semirings for trust metric computation and attack resiliency evaluation" they compute trust as $t=tW$ over $(\max,\times)$. They note, from max-plus spectral theory, that the eigenvectors are generated by critical circuits and can be many. They remove the extra ones by assuming no cycle of complete mutual trust, and they bound the edge weights that keep an optimal path optimal (semiring tolerances). In their JSAC paper ([2006](https://doi.org/10.1109/JSAC.2005.861390)) concatenation may not increase trust and cyclic paths are discarded. In the linear max-times case, the critical circuits they assume away are the gain-one Bayes rings that give rays here. Amplifying rings, certainty, the stability of states, and derivatives of the equilibrium do not appear there.
- **Trust structures** of Carbone, Nielsen and Sassone, as described by Krukow and Twigg ([ICDCS 2005](https://www.cs.ox.ac.uk/people/andy.twigg/pubs/2005-ICDCS05.pdf)), define global trust as the information-least fixed point of mutually referring policies. They note that general policies may have several fixed points or none. Two principals delegating to each other resolve to "unknown", which is the least state of a dormant echo chamber. The other fixed points are not described.
- **Jøsang's subjective logic** ([Jøsang, Hayward and Pope, ACSC 2006](https://folk.universitetetioslo.no/josang/papers/JHP2006-ACSC.pdf)) analyzes trust networks only after simplifying them to directed series-parallel graphs. It removes cycles because they "could result in inconsistent calculative results". Its discounting, in both the 2006 form and the uncertainty-favoring form of [Jøsang, Ivanovska and Muller (FUSION 2015)](https://www.mn.uio.no/ifi/english/people/aca/josang/publications/jim2015-fusion.pdf), maps the projected probability $P$ to $tP+(1-t)a$. That is the `forget` endorsement, with `flip` at $a=1/2$ and `discount` at $a=0$. The identity follows from the stated operators; neither paper states it in this form. Its consensus operator fuses evidence and is multi-input.
- **EigenTrust** ([Kamvar, Schlosser and Garcia-Molina, WWW 2003](https://doi.org/10.1145/775152.775242)) is linear. The global trust vector is the left principal eigenvector of a row-normalized local-trust matrix, an aggregation that sums over every input, with damping toward pre-trusted peers making the chain irreducible and aperiodic so that the solution is unique. It is multi-input, so P11 places it outside this theory, and its uniqueness leaves nothing to select. [Guha, Kumar, Raghavan and Tomkins (WWW 2004)](https://doi.org/10.1145/988672.988727) propagate trust and distrust by matrix powers, and DeMarzo, Vayanos and Zwiebel's persuasion bias ([QJE 2003](https://doi.org/10.1162/00335530360698469)) is linear averaging with double counting and a unique consensus. Both are linear.
- **Evidence-based subjective logic** (Škorić, de Hoogh and Zannone, [arXiv:1402.3319](https://arxiv.org/abs/1402.3319)) poses existence and uniqueness of the fixed point on cyclic networks and leaves uniqueness open. It rules out amplification explicitly. Golbeck's TidalTrust (thesis, 2005) avoids cycles by searching shortest paths. Maurer's probabilistic PKI model (ESORICS 1996) was checked in abstract only.

So multiplicity of trust fixed points has been seen before: as critical-circuit eigenvectors in linear max-times trust, and as non-least fixed points of trust structures. In both it is assumed away or settled by choosing the least. Every source checked excludes amplification by axiom. None describes all fixed points as a lattice generated by echo-chamber activations and certainty, counts them, gives a stability or selection criterion, or computes one-sided derivatives of the equilibrium. These results are unreferenced in the sources checked, which is weaker than knowing they are new. The mathematical ingredients belong to the RiccatiFiltering notes, and their related work applies.

## Formalization

**Status** of [result 12](../../../RESULTS.md#result-12) of the results list. **[Lean](../../../RESULTS.md#status-tags)**, in odds coordinates on $[0,\infty]$ with certainty as the top value, for the normal form of the endorsements in odds and the generation of states of [result 11](../../../RESULTS.md#result-11); the support of certainty in the least state and in the activation generators (Lemma S); the instability of unsupported certainty; the uniqueness of the stable state, every other state being unstable, and its stability when no agent is certain (Theorem C(1) and (3), and part of (2)); when the stable state is the greatest finite state; and, for the expansions, uniqueness of the finite state under (Y) and the chain rule for germs, with the germ theorems of [result 13](../../../RESULTS.md#result-13). The declarations are listed below. **proof + check** for the stability of supported certainty, with its geometric rate and the classification of a stable state with certainty as stable or degenerate (the stable half of Proposition 1′ and the rest of Theorem C(2)); for the transfer of the stability statements, and the composition of germs, through the odds chart; and for the #P-hardness of counting, whose reduction the checker confirms on 40 posets. The checker above enumerates every state and runs perturbations on 1,827 networks, recovers the expansions exactly on 299 more, and requires six broken variants to fail.

**Formalized ingredients.**

- Lemma 0 on finite values ([`isNonnegMobius_conj_intervalChart`](../../../Maths/Recursion/MobiusConjugation.lean)), and its odds-chart form: the conjugate matrix $S$ with its determinant, items (1)–(3), the linearity in odds of the maps fixing both ends, and nonnegativity of the conjugates of affine endorsements other than the constant $1$ ([`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`, `Maths.ConcaveCrossing.det_adjugate_intervalChart_zero_one_mul_mul`, `Maths.ConcaveCrossing.mobius_conj_zero_eq_zero_iff`, `Maths.ConcaveCrossing.conj_one_zero_eq_zero_iff`, `Maths.ConcaveCrossing.conj_div_eq_deriv_zero`, `Maths.ConcaveCrossing.conj_div_eq_deriv_one`, `Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul_of_fixes_ends`, `Maths.ConcaveCrossing.isNonnegMobius_conj_of_affine`](../../../Maths/Recursion/UnitIntervalChart.lean)).
- The classification of holonomy fixed points above the least fixed point and the dormant-activation corollary ([`trichotomy_of_isTightAt`, `exists_dormant_of_lt`](../../../Maths/Networks/MobiusFixedLevels.lean)).
- Generation and the downset isomorphism ([`exists_finset_sup_eq`, `fixedPointsOrderIsoLowerSet`](../../../Maths/Multitubes/RaisedMajorants.lean)), with the activation threshold ([`ofReal_le_of_isLaxSection`](../../../Maths/Networks/MobiusFixedLattice.lean)).
- Closure of fixed points under joins ([`isFixedPt_bellman_sup`](../../../Maths/Multitubes/HolonomyGeneration.lean)).
- The zero-set criterion for the greatest finite fixed point ([`IsConcaveOnFinite.isGreatest_of_zeroSet`](../../../Maths/Networks/MobiusSelection.lean)).
- Uniqueness under (Y) ([`eq_leastLaxMajorant_of_bellman_eq`](../../../Maths/Networks/ConcaveBellman.lean)).
- The germ of a finite maximum and the chain rule for germs ([`hasRightGerm_of_eventually_eq_sup'`](../../../Maths/Recursion/OneSidedGerm.lean), [`HasRightGerm.comp_contDiffAt`](../../../Maths/Recursion/GermComposition.lean)).
- Supported, weakly supported and unsupported certain agents, and the exhaustion of the three cases at a fixed point ([`Maths.Transport.IsSupportedTop`, `Maths.Transport.IsWeaklySupportedTop`, `Maths.Transport.IsUnsupportedTop`, `Maths.Transport.exists_topReaches_of_bellman_eq`, `Maths.Transport.IsUnsupportedTop.exists_cycle`](../../../Maths/Networks/MobiusTopValues.lean)).
- Lemma S ([`Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant`, `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activationGenerator`](../../../Maths/Networks/MobiusTopValues.lean)).
- The instability half of Proposition 1′. An unsupported certain agent makes a family unstable, with no fixed-point hypothesis ([`Maths.Transport.not_isLyapunovStable_bellman_of_isUnsupportedTop`](../../../Maths/Networks/MobiusTopValues.lean)), and so does a tight closed walk through finite values with multiplier above one ([`Maths.Transport.not_isLyapunovStable_bellman_of_one_lt_walkProd`](../../../Maths/Networks/Linearization.lean)).
- Theorem C(1) and (3), with the activated state as the least fixed point joined with the activation generators at the bases of closed walks whose holonomy rises above the identity, and with no live ray. Every other fixed point is unstable, so a stable fixed point is the activated state ([`Maths.Transport.activatedFixedPoint`, `Maths.Transport.IsConcaveOnFinite.bellman_activatedFixedPoint`, `Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`, `Maths.Transport.eq_activatedFixedPoint_of_isLyapunovStable`](../../../Maths/Networks/MobiusActivated.lean)). The activated state is the greatest finite state exactly when it has no certain agent, and otherwise the greatest finite state, if any, is unstable ([`Maths.Transport.isGreatest_activatedFixedPoint_iff`, `Maths.Transport.not_isLyapunovStable_of_isGreatest_of_eq_top`](../../../Maths/Networks/MobiusActivated.lean)).
- Of Theorem C(2): every certain agent of the activated state is supported or weakly supported, and an activated state with no certain agent is Lyapunov stable, hence never unstable ([`Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activatedFixedPoint`, `Maths.Transport.isLyapunovStable_activatedFixedPoint_of_ne_top`](../../../Maths/Networks/MobiusActivated.lean)).

These statements are made in odds coordinates on $[0,\infty]$, where certainty is the top value $\infty$. The odds chart is a homeomorphism of $[0,1]$ onto $[0,\infty]$, and they are read in probabilities through it.

**Not formalized.** The stable half of Proposition 1′, the stability of the certain block with a geometric rate. Hence also the rest of Theorem C(2): that an activated state with certain agents is never unstable, and its classification as stable or degenerate. The transfer of the stability statements through the odds chart and the chart composition of germs are not formalized either. They rest on the proofs above and on the checker.
