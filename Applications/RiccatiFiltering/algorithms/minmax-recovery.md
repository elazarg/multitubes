# Two-player networks from approximate fixed points

The [min-max note](min-max-networks.md) computes least fixed points of two-player networks of nonnegative Möbius maps by nested strategy iteration, with no polynomial bound, and shows that deciding finiteness is polynomial-time equivalent to mean-payoff games. Its remark on a 2026 claim notes that networks with slopes below one are deterministic discounted games, and leaves open two cases: Möbius maps, and affine maps whose closed walks can have gain products of at least one. This note treats both with one method.

Three results are unconditional:

- In logarithmic coordinates the network operator is nonexpansive in the sup norm. A point with small residual is close to $x^*$, with condition number $2^{O(nL)}$, unless the network has an *identity cycle* (Proposition R). Condition (K) is not needed.
- From a close enough point, $x^*$ is recovered exactly by one strongly polynomial max-only solve (Lemmas T and S).
- A finite candidate is certified by substitution alone, with no game solver, whenever the network has no identity cycle on the support of $x^*$, in particular under (K) (the certificate in Section 5).

Conditionally on Theorem 8 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI, a lead in [PRIOR_ART.md](../../../PRIOR_ART.md), proofs not verified here), which approximates fixed points of nonexpansive maps in polynomial bit time, these give a polynomial-time algorithm in the bit model for every such network (Theorem A). It is not strongly polynomial. Every claim below is labelled as proved, conditional, or a sketch.

## Model

As in the min-max note: a Max vertex $v$ takes $\max(\ell_v,\max_eT_e(x_u))$ and a Min vertex takes $\min(\mu_v,\min_eT_e(x_u))$, with $T_e(y)=(ay+b)/(cy+d)$ nonnegative Möbius, $\ell_v\in\mathbb Q_{\ge0}$ and $\mu_v\in\mathbb Q_{\ge0}\cup\{\infty\}$. The object is $x^*=\operatorname{lfp}B$ on $[0,\infty]^V$. Affine maps are the case $c=0$, with gains $g_e=a/d$ of any size. Write $n$ and $m$ for the numbers of vertices and edges, and $L$ for the bit length of the numerators and denominators.

## 1. Logarithmic coordinates

**Lemma 1 (classical).** Let $G$ be order-preserving and subhomogeneous on $(0,\infty)^V$, meaning $G(\lambda y)\ge\lambda G(y)$ for $\lambda\le1$. Then $F(z)=\ln G(e^z)$ satisfies $F(z+c)\le F(z)+c$ for constants $c\ge0$, and is therefore nonexpansive in the sup norm. Nonnegative Möbius maps, constants, maxima, minima, the clamp $\min(M,\max(m,\cdot))$ and scaling by $1-\eta$ all satisfy the hypothesis, and it is preserved under composition.

This is the Thompson-metric nonexpansiveness of order-preserving subhomogeneous maps (Crandall and Tartar 1980; Gunawardena and Keane 1995; Nussbaum 1988; Lemmens and Nussbaum 2012).

The box cannot simply include $0$. A loop $\min(1,2y)$ has $x^*=0$, but its clamped logarithmic operator on $[10^{-30},10]$ has the single fixed point $1$ (example E3). Zeros are therefore removed first.

**Lemma 2 (positivity, two players; proved).** $P=\{x^*>0\}$ is the least Boolean fixed point of the following rule. A Max vertex is positive when some option is positive, and a Min vertex when every option is. An edge is positive when $b>0$, or when $a>0$ and its source is in $P$, and a constant when it is positive. On $P$, $x^*$ is the least fixed point of the network $N_P$ in which every edge from outside $P$, and every constant map ($a=0$), becomes the constant $b/d$ at its target.

*Proof.* The sign pattern of $B(x)$ depends only on that of $x$, so the supports of the Kleene iterates are the Boolean iterates. $x^*|_P$ is a fixed point of $B_P$, so $\operatorname{lfp}B_P\le x^*|_P$. Extended by $0$ off $P$, $\operatorname{lfp}B_P$ is a pre-fixed point of $B$. This takes $O(nm)$ operations. It is Lemma L2 of the [strongly polynomial note](strongly-polynomial-networks.md) with a clause for Min vertices. $\square$

## 2. Small residual means close: Proposition R

An **identity cycle** is a simple cycle whose holonomy is the identity. For nonnegative Möbius maps this happens exactly when every edge on it is linear ($b=c=0$) and the gains multiply to $1$. Condition (K) excludes identity cycles. The converse fails: $\max(1,2y/(y+1))$ violates (K) and has no identity cycle.

For each simple cycle $C$, read from each of its vertices as base, let its holonomy have matrix $(\alpha,\beta,\gamma,\delta)$ and threshold $\pi$ (T1 of the strongly polynomial note). Define $\kappa_C$ and $\mathrm{room}_C$ by cases.

| Case | $\kappa_C$ | $\mathrm{room}_C$ |
| --- | --- | --- |
| $\beta>0$, $\pi<\infty$ | $2\pi/h(0)$ | $\min(\ln(1+h(0)/(2\pi)),\ln2)$ |
| $\beta>0$, $\pi=\infty$ | — | $-\ln(1-r_C/(2h(M)))$, $r_C=\min(h(0),h(M)-M)$ |
| $\beta=0<\gamma$, $\alpha>\delta$ | $\alpha/(\alpha-\delta)$ | $-\ln(1-(\alpha-\delta)/(2\alpha))$ |
| $\beta=0<\gamma$, $\alpha\le\delta$ | — | $\ln(1+m\gamma/(2\delta))$ |
| $\beta=\gamma=0$, $\alpha\ne\delta$ | — | $\tfrac12\lvert\ln(\alpha/\delta)\rvert$ |

Put $\kappa=\max(1,\max_C\kappa_C)$ and $\varepsilon_0=\min_C\mathrm{room}_C/n$. All of these are $2^{\pm O(nL)}$, and those involving $M$ are $2^{\pm O(nL+q)}$ when $M=2^q$.

**Proposition R (proved).** Let the edges be nonnegative Möbius maps with $a>0$ and the constants as above, let $\tilde B=\min(M,\max(m,B))$ with $0<m<M$, and suppose there is no identity cycle. Let $x\in[m,M]^V$ be a fixed point of $\tilde B$ and $y\in[m,M]^V$ satisfy $\|\ln\tilde B(y)-\ln y\|_\infty\le\varepsilon\le\varepsilon_0$. Then

$$
\|\ln y-\ln x\|_\infty\ \le\ n\varepsilon+\max\bigl\{\ln(1+\kappa(e^{n\varepsilon}-1)),\ -\ln(1-\kappa(1-e^{-n\varepsilon}))\bigr\},
$$

which is at most $(1+2\kappa)n\varepsilon$ when $\kappa n\varepsilon\le1/4$. In particular $\tilde B$ has exactly one fixed point in the box. Condition (K) is not used.

*Proof of the upper bound.* Choose $\tau$ attaining the Min choices at $x$, the cap counting as a Min option. Then $\tilde B\le\tilde B_\tau$ and $\tilde B_\tau(x)=x$, so every option $o$ of the max operator $\tilde B_\tau$ at an uncapped vertex has $o(x)\le x_v$. From $y\le e^\varepsilon\tilde B_\tau(y)$, follow the options attaining this bound backwards from $v$. The walk either stops at a constant $c$, where $y\le e^\varepsilon c\le e^\varepsilon x$, or at a capped vertex, or closes a simple cycle of length $k\le n$. On the cycle, subhomogeneity gives $y_b\le\lambda h(y_b)$ with $\lambda=e^{k\varepsilon}$, while $h(x_b)\le x_b$.

- If $\beta>0$, then $x_b\ge\pi$. The concave map $\lambda h-\mathrm{id}$ is positive at $0$, so $y_b\le\pi(\lambda h)$. The tangent at $\pi$ gives $\pi(\lambda h)\le\pi(1+(\lambda-1)/(1-\lambda h'(\pi)))$. With $h'(\pi)\le1-\theta$ for $\theta=h(0)/\pi$, this is at most $x_b(1+\kappa_C(\lambda-1))$ when $\lambda-1\le\theta/2$.
- If $\beta=0<\gamma$ and $\alpha>\delta$, then $x_b\ge(\alpha-\delta)/\gamma$ and $y_b\le(\lambda\alpha-\delta)/\gamma$.
- If $\beta=0<\gamma$ and $\alpha\le\delta$, then $y_b<m$, which is impossible.
- If $\beta=\gamma=0$, then $\lambda\alpha\ge\delta\ge\alpha$. The only way out is $\alpha=\delta$, an identity cycle. This is the only place the hypothesis is used.

Forward along the walk, $y_v\le e^\varepsilon T(y_u)\le e^\varepsilon(1+\rho)T(x_u)\le e^\varepsilon(1+\rho)x_v$, by subhomogeneity, for at most $n$ steps.

*Proof of the lower bound.* It is dual, with $\sigma$ attaining the Max choices at $x$.

- If $\beta>0$ and $\pi<\infty$, then $x_b\le\pi$, and the chord from $0$ to $\pi$ gives $\pi(\lambda'h)\ge\pi(1-\kappa_C(1-\lambda'))$.
- If $\beta>0$ and $\pi=\infty$, then $h-\mathrm{id}\ge r_C$ on $[0,M]$, which contradicts $\lambda'h(y)\le y$.
- If $\beta=0<\gamma$, then $\alpha>\delta$ and $y_b\ge(\lambda'\alpha-\delta)/\gamma$.
- If $\beta=\gamma=0$, the case is excluded as before.

Taking $\varepsilon=0$ gives uniqueness. $\square$

Each vertex involves only one cycle, so the condition numbers do not compound across the network. Proposition R is a global, quantitative version of the proof of Theorem U of the min-max note.

**E1 (an identity cycle; exact).** Take a Min vertex $v_0=\min(5,x_1)$ and a Max vertex $v_1=\max(1,x_0)$, with identity edges. Then $x^*=(1,1)$, and every $(t,t)$ with $t\in[1,5]$ is a fixed point. At $(5,5)$ the residual is $0$, yet the distance in logarithms is $\ln5$. Recovery from $(5,5)$ picks the ceiling as the tight option and returns the wrong value $(5,5)$. With the perturbation $1-\eta$, $\eta=10^{-3}$, the fixed point becomes unique, $(998001/10^6,\,999/1000)$, only the edge is tight there, and recovery returns $(1,1)$.

**E2 (residual far below distance, with $O(L)$ bits).** For $\min(2^L,y+1)$ at $y=2^{L-1}$, the ratio of distance to residual is $89$, $2.3\cdot10^4$, $1.5\cdot10^9$ and $6.4\cdot10^{18}$ for $L=8,16,32,64$. For $\max(0,(1-2^{-L})y+1)$ at twice $x^*$ the ratios are $3.5\cdot10^2$, $9.1\cdot10^4$ and $6.0\cdot10^9$ for $L=8,16,32$, against $\kappa=5.1\cdot10^2$, $1.3\cdot10^5$ and $8.6\cdot10^9$. So the dependence on $\kappa$ is sharp, and the precision must grow at least linearly in $L$. The approach therefore cannot give strong polynomiality.

## 3. Exact recovery

**Lemma T (proved).** If $\tau$ is tight at $x^*$ at every Min vertex, infinite values included, then $\operatorname{lfp}B_\tau=x^*$.

*Proof.* $B\le B_\tau$ gives $\ge$, and $x^*$ is a fixed point of $B_\tau$, which gives $\le$. $\square$

So no strategy pair is needed. Evaluating a pair through its functional graph fails in two ways. An identity cycle leaves every value fixed (E1). A tight cycle with $h(0)=0$ has two fixed points (E5): $\max(1,2y/(y+1))$ has $x^*=1$, but the pair that follows the loop evaluates to its least root $0$. One max-only solve by T5B of the strongly polynomial note handles both.

**Lemma S (separation; proved).** By Lemma T and Lemma B of the strongly polynomial note, every finite $x^*_v$ and every option value at $x^*$ has the form $p+q\sqrt r$ with rationals of $O(nL)$ bits. A nonzero difference of two such numbers is a root of an integer polynomial of degree $4$ with $O(nL)$-bit coefficients. Cauchy's bound therefore gives $|\ln o(x^*)-\ln x^*_v|\ge g_0=2^{-O(nL)}$ for every option $o$ that is not tight. Selecting the options within $g_0/2$ of the best at $y$ is exact once $\|\ln y-\ln x^*\|<g_0/4$ on the finite positive vertices.

## 4. Infinite values

**Lemma D (sketch; a gap).** Let $\tilde x$ be the fixed point of $\tilde B=\min(M,\max(m,(1-\eta)B_P))$, $J=\{x^*=\infty\}$ and $F=P\setminus J$.

1. $\tilde x\le x^*$.
2. On $J$, $\tilde x\ge2^{-O(nL)}\min(M,1/\eta)$.
3. On $F$, $|\ln\tilde x-\ln x^*|\le2^{O(nL)}(\eta+1/M)$.

*Sketch.* Write $\tilde x$ as the minimum over $\tau'$ of the least fixed points of max-only operators, and compare their threshold lassos (T3) with those of $B_\tau$.

- The perturbation costs a factor $(1-\eta)^{2n}$ along walks and a relative change $O(\kappa\eta)$ in thresholds.
- An expanding threshold either stays $\infty$ or becomes at least $2^{-O(nL)}/\eta$.
- A path through a capped vertex is worth at least $2^{-2nL}M$ along affine edges, the only ones $\infty$ propagates through, or within $2^{O(nL)}/M$ of $T(\infty)$ along bounded composites.

The case analysis is not written out in full. The checks below measure it: over 260 networks with infinite values, the least value of $\tilde x/M$ on $J$ was $0.25$, and $M$ times the largest error on $F$ was at most $3.67$. Over 34 networks with identity cycles, the distance from $x^*_\eta$ to $x^*$ divided by $\eta$ was at most $4.0$.

Consequence: at Min vertices in $F$, options from $J$ along affine edges are huge and never near tight. Bounded edges from $J$ come within $2^{O(nL)}/M$ of their value $T(\infty)$, and at Min vertices in $J$ every option is tight. So $J$ never has to be computed.

**E4 (the cap must be large).** Take $v_0=\max(0,2x_0+1)$, so $x^*_0=\infty$, and $v_1=\min(14/5,\,3x_0/(x_0+1))$. With $M=10$ the capped point is $(10,30/11)$, and recovery returns $(\infty,3)$, which is wrong. With $M=10^6$ it returns $(\infty,14/5)$.

**Proposition F (finiteness as a game; conditional on a mean-payoff solver).** On $N_P$, replace every bounded edge ($c>0$ or $a=0$) by the constant $T(\infty)$. This does not change $J$, because scaling $x^*$ on $F$ by a large $\lambda$ gives a finite pre-fixed point. Build a game on $P$ with two absorbing positions, *win* with a loop of weight $+1$ and *lose* with a loop of weight $-1$. A finite constant moves to *lose*, and an infinite ceiling to *win*.

At $v$ the owner moves along a reversed affine edge with weight $w'_e=(2n+1)\sum_j\alpha_{e,j}\operatorname{round}(K\ln q_j)+[b_e>0]$. Here $q_j$ is a coprime base of the numerators and denominators of the gains, $g_e=\prod_jq_j^{\alpha_{e,j}}$, and $K=(\beta n+1)2^{\beta n+1}$. With this base, the cycle sums of $\sum_j\alpha_j\operatorname{round}(K\ln q_j)$ vanish exactly when the gain product is $1$.

Then $x^*_v=\infty$ exactly when the game value at $v$ is positive. The proof applies T3 to each $B_\tau$ and uses positional determinacy. The weights have $O(\beta n+\log\beta n)$ bits, and the coprime base takes polynomial time by factor refinement. Under (K), the plain weights $\operatorname{round}(K\ln g_e)+n$ of Result A2 of the min-max note are already exact, because cycles with zero offsets have gain products below one.

With a polynomial mean-payoff solver, claimed by Theorem 11 of the preprint, or by Theorem 8 through the reduction of Zwick and Paterson, Proposition F computes $J$ and replaces Lemma D whenever $N_P$ has no identity cycle.

## 5. The algorithm

**Algorithm A.**

1. Compute $P$ and form $N_P$ (Lemma 2).
2. Put $q=c\,nL$, $M=2^q$, $m=\eta=2^{-q}$ and $\tilde B=\min(M,\max(m,(1-\eta)B_P))$. After this scaling there is no identity cycle, because a linear cycle with gain product above $1$ has product at least $1+2^{-nL}>(1-\eta)^{-n}$.
3. Apply Theorem 8, in its nonexpansive version, to $f(u)=\tfrac1q\log_2\tilde B(2^{qu})$ on $[-1,1]^P$ with accuracy $k=c'nL$. The oracle costs time polynomial in $n$, $m$, $L$ and the bits requested. It evaluates logarithms, exponentials and Möbius maps whose elasticities lie in $[0,1]$, so relative errors do not grow.
4. Select the Min options within $g_0/2$ of the best at the returned point. Outside $P$, take an option of value $0$.
5. Return $\hat x=\operatorname{lfp}B_\tau$, computed by T5B.

**Theorem A (conditional on Theorem 8; complete except Lemma D).** Algorithm A returns $x^*$ exactly for every two-player network of rational nonnegative Möbius maps, affine maps with any gains included. Condition (K) is not assumed. The bit complexity is polynomial in $n$, $m$ and $L$.

*Proof.* Proposition R applies to $\tilde B$ with constants $2^{\pm O(nL+q)}$. Lemma D makes $\tilde x$ close to $x^*$ on $F$ and the options from $J$ not tight. Choosing $c$, and then $c'$, large makes the total error below $g_0/4$. Selection is then exact, and Lemma T gives $\hat x=x^*$. The costs are $O(nm)$ for step 1, polynomial in $n$ and $k$ for Theorem 8, and $O(n^3(n+m)^2)$ operations on surds of $O(nL)$ bits for T5B. $\square$

When $N_P$ has no identity cycle, in particular under (K), the cap and the perturbation are not needed once $J$ is known. With $J$ from Proposition F, $x^*|_F$ is a fixed point of the clamped operator in a box of $2^{\pm O(nL)}$, and Proposition R alone controls the error. Theorem A then holds without Lemma D, conditionally on Theorem 8 and a polynomial mean-payoff solver.

**E6 (not a discounted game).** A Min vertex $v_0=\min(10,\,2x_0+1,\,x_1)$ with a loop of gain $2$, and a Max vertex $v_1=\max(1,\,x_0/2+1)$, have $x^*=(2,2)$. Min avoids the expanding loop. The network has no contractive gauge, so it is not a discounted game. Recovery from $(2.0000001,\,1.9999999)$ is exact.

**Theorem A′ (unconditional reduction).** Computing $x^*$ reduces in deterministic polynomial time to one instance of the following problem: find a point with residual at most $2^{-k}$ for a sup-norm nonexpansive self-map of the cube, given by an evaluation oracle, with dimension at most $n$ and $k=O(nL)$. The rest is a Boolean pass and one strongly polynomial T5B solve. This is complete as stated when $N_P$ has no identity cycle and $J$ is supplied. In general it rests on Lemma D.

**The certificate (proved).** Suppose $\hat x$ is finite, $B(\hat x)=\hat x$, $\{\hat x>0\}=P$, and $N_P$ has no identity cycle, which Bellman–Ford on the linear edges decides. Then $\hat x=x^*$. Indeed $\hat x\ge x^*$ makes $x^*$ finite, and Proposition R with $\varepsilon=0$ makes positive finite fixed points unique. This always applies under (K) when $x^*$ is finite. The output of Algorithm A can therefore be checked exactly by substitution, whatever produced it.

**Not strongly polynomial.** By E2, any method built on Proposition R needs precision $\Theta(L)$. The device of Section 9.3 of the preprint does not transfer verbatim. It splits the transition rows linearly ($B_a\le P_a$) and uses strict contraction. Here the logarithmic operator is only nonexpansive, and gain products of at least one forbid a contracting gauge. Strong polynomiality is now claimed, conditionally on a polynomial-time algorithm for integer mean-payoff games (which Theorem 11 of the preprint would supply), by the [strong polynomiality note](minmax-strong-polynomiality.md): a written proof by Codex, verified computationally there, not formalized, with three steps argued too briefly. It uses no residuals. It applies the clipped update of Section 9.3 to an infinitesimally regularized game, which is a contraction in logarithmic coordinates, decides multiplicative cycle signs through small integer mean-payoff games, and counts width scales to bound the number of halvings. Residual-based methods, this note's included, still need precision $\Theta(L)$.

## Run the checks

All checks compare with brute force: $x^*$ is the coordinatewise minimum, over the Min strategies $\tau$, of $\operatorname{lfp}B_\tau$, each computed by the exact solver of the [least-fixed-point note](max-coupled-networks.md). Networks therefore have at most five vertices. Theorem 8 itself is not implemented. The checks feed recovery with points certified by their residual, Kleene iterates from both ends, Halpern iterates and adversarial searches.

```bash
python3 minmax_recovery_check.py   # about six minutes
```

| Script | What it checks |
| --- | --- |
| `minmax_recovery_examples.py` | E1–E6, asserted exactly |
| `minmax_recovery_check_finiteness.py` | Proposition F on 1,800 networks: no errors, no mismatched cycle signs |
| `minmax_recovery_check_a2.py` | The plain A2 weights: right on all 1,082 networks with (K), wrong on 78 of 718 without |
| `minmax_recovery_check_residual.py` | Proposition R and recovery on 750 networks, 24,400 points |
| `minmax_recovery_check_capping.py` | Capping instead of a finiteness oracle, 260 networks with infinite values |
| `minmax_recovery_check_pipeline.py` | Algorithm A with $M=10^{30}$, $m=\eta=10^{-30}$, 735 networks |
| `minmax_recovery_check_precision.py` | Precision needed against $nL$, $L\in\{4,8,16\}$, $n\le5$ |

The residual check covers Möbius networks, affine networks with gains up to $3$, and networks prone to identity cycles. Proposition R held at all 22,231 points with residual at most $\varepsilon_0$. The worst ratio of distance to residual, divided by $n(1+\kappa)$, was $0.64$. All 20,285 recoveries from points within a quarter of the gap were exact. Seventy-five of the reduced networks contain a closed walk of gain at least one that is not an identity cycle, so they are not discounted games. The precision needed stayed below $0.71\,nL$ bits.

Broken variants that must fail, and do:

- a tolerance of three times the gap, picking the largest tolerated option;
- precision of twice the gap;
- evaluation of a tight pair by its functional graph;
- no perturbation when there is an identity cycle (E1);
- no positivity reduction (E3);
- a small cap (E4);
- A2 weights without exact ties;
- the finiteness game with bounded edges dropped.

## Related work

- **Logarithmic nonexpansiveness** is classical; the sources are under Lemma 1. Akian, Gaubert and Nussbaum (Trans. AMS 2016) give local uniqueness of fixed points through semidifferentials, not a quantitative bound. Min-max functions go back to Gunawardena and to Olsder.
- **Proposition R** was not found in the sources checked. The closest are separation-bound analyses of value iteration by Allamigeon, Gaubert, Katz and Skomra ([arXiv:1802.07712](https://arxiv.org/abs/1802.07712), [arXiv:2206.09044](https://arxiv.org/abs/2206.09044)), which concern escape rates, not fixed points. "Not found" is weaker than "new", and an expert may find it routine once stated.
- **Computing fixed points of contractions.** Chen, Li and Yannakakis ([STOC 2024, arXiv:2403.19911](https://arxiv.org/abs/2403.19911)) use polynomially many queries for sup-norm contractions and leave polynomial time open. Theorem 8 of the preprint claims it.
- **Games with gains and nonlinear Shapley operators.** No polynomial algorithm was known; one would have put mean-payoff games in P (Result A1 and Lemma G of the min-max note). Related known results:
  - entropy games, polynomial for a fixed number of Despot positions (Akian, Gaubert, Grand-Clément and Guillaud, STACS 2017);
  - min/max probabilistic polynomial systems, with one player in P (Etessami, Stewart and Yannakakis, Math. Oper. Res. 2020);
  - strategy iteration for systems that include affine maps with gains (Gawlitza and Seidl, ESOP 2007), with no polynomial bound.

  Theorem A is not referenced in the sources checked, and it rests on an unverified preprint. That mean-payoff games are in P given Theorem 8 is not a new consequence: it already follows from the reduction of Zwick and Paterson and the contraction part of Theorem 8.

## Open questions

- A full proof of Lemma D, or Proposition F together with a separate treatment of identity cycles.
- A complete proof of strong polynomiality for two-player Möbius networks, and for affine networks with gains. The [strong polynomiality note](minmax-strong-polynomiality.md) claims it given a polynomial mean-payoff algorithm, which its converse shows cannot be avoided, and three of its steps remain to be written out in full.
- Whether the precision must be $\Theta(nL)$ or only $\Theta(L)$.

## Formalization

**Status** of [result 5](../../../RESULTS.md#result-5) of the results list. **[Lean](../../../RESULTS.md#status-tags)** for exact recovery from a strategy of Min tight at the least fixed point, infinite values included (Lemma T); the support of $x^*$ as the least fixed point of the sign iteration (Lemma 2, support half); the certificate; and the residual bound of Proposition R, through the reduction for all subhomogeneous networks that closes one simple cycle and the cycle bound for the first case of $\kappa$. The declarations are listed below. **proof** for the nonexpansiveness of Lemma 1, which is classical (Crandall–Tartar; Gunawardena–Keane; Nussbaum). **proof + check** for the other cases of $\kappa$, the choice of near-tight options (Lemma S), finiteness as a mean-payoff game (Proposition F), Algorithm A, its operation counts and the precision bound. The checks above compare with brute force on networks of up to five vertices: Proposition R and recovery on 750 networks and 24,400 points, Proposition F on 1,800 networks, capping on 260, and Algorithm A on 735; eight broken variants must fail. **sketch** for Lemma D, the capping lemma for infinite values, whose case analysis is not written out in full. **conditional** for polynomial time (Theorem A), on Theorem 8 of the 2026 preprint *Strongly polynomial linear programming*, a **lead** in [PRIOR_ART.md](../../../PRIOR_ART.md). In general Theorem A also rests on the sketch of Lemma D; when $N_P$ has no identity cycle it rests instead on Theorem 8 and a polynomial-time mean-payoff algorithm.

The unconditional core is in [`MinMaxRecovery`](../../../Maths/Multitubes/MinMaxRecovery.lean).

- **Lemma T**, for monotone transports on complete lattices, infinite values included: a strategy of the minimizer that is tight at the least fixed point pins it, and the least fixed point is the least, and the meet, of the pinned least fixed points (`Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`, `Maths.Transport.isLeast_lfp_strategyBellmanOrderHom`, `Maths.Transport.lfp_minMaxBellmanOrderHom_eq_iInf`).
- **Lemma 2**, the support half, for edge maps positive at every positive input or vanishing there: the support of $x^*$ is the least fixed point of the sign operator (`Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`, and for concave transports continuous at $\infty$ `Maths.Transport.IsConcaveOnFinite.setOf_pos_lfp_minMaxBellmanOrderHom`). That $x^*$ on $P$ is the least fixed point of $N_P$ is not formalized; the certificate does not need it.
- **The certificate**, in a stronger form: a finite fixed point whose support lies in the least fixed point of the sign operator is the least fixed point, when no *simple* cycle inside its support has a real holonomy equal to the identity on an interval (`Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`). It rests on a comparison that needs the holonomy hypothesis only on closed walks inside the set where a post-fixed point exceeds a pre-fixed point (`Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt`). The earlier uniqueness theorem for families positive at every vertex, [`Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq_of_pos`](../../../Maths/Multitubes/MinMaxBellman.lean), excludes identity holonomies on all closed walks, which is stronger than excluding identity cycles: two linear cycles of gains $2$ and $1/2$ through one vertex compose to an identity closed walk.
- **Proposition R, partly.** The network reduction is general: for monotone subhomogeneous edge maps on $[0,\infty]$ and finitely many vertices and edges, if $a\le\lambda B(a)$, $B(b)\le\lambda'b$, and $a\le\rho b$ holds on every simple cycle inside $\{a>\rho b\}$, then $a\le(\lambda\lambda')^n\rho\,b$. The proof traces backwards and closes one simple cycle, so constants do not compound (`Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman`). The cycle bound is formalized for concave holonomies with a positive point below the identity's crossing, which covers the first row of the table, $\beta>0$, $\pi<\infty$, with $\kappa=2\pi/h(0)$ (`Maths.Transport.IsConcaveOnFinite.le_pow_mul_of_minMaxBellman_eq_of_residual`). The other rows, and the clamp $\min(M,\max(m,\cdot))$, are not formalized.

Not formalized: Lemma S, Lemma D, Proposition F, the algorithm, and the operation counts.
