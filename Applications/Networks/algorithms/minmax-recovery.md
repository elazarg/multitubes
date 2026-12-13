# Two-player networks from approximate fixed points

A single approximate fixed point on a logarithmic box suffices to recover the
least fixed point of a rational two-player Möbius network exactly, including
zeros, infinite coordinates, identity cycles and rational edge clamps. The reduction uses a Boolean
support pass, one approximate call and one [one-player solve](strongly-polynomial-networks.md).
It complements the [nested strategy iteration](min-max-networks.md) approach.

Theorem A′ gives the unconditional reduction. Lemma D controls a discounted,
clipped residual directly and permits approximate minimizing choices.
Direct option ranking requires this order of precision even after
arbitrary positive diagonal scaling. On some strongly connected graphs,
interval propagation takes exponentially many rounds to eliminate one option.
Proposition R and the substitution certificate are separate results for the
case without identity cycles.

Polynomial bit time for the entire algorithm remains **conditional** on a
polynomial-time solver for the stated nonexpansive fixed-point problem.
Theorem 8 of the 2026 preprint *Strongly polynomial linear programming*
(OpenAI) is an unverified lead in [PRIOR_ART.md](../../../PRIOR_ART.md).

## Model

A Max vertex $v$ takes $\max(\ell_v,\max_eT_e(x_u))$ and a Min vertex takes $\min(\mu_v,\min_eT_e(x_u))$. The map $T_e(y)=(ay+b)/(cy+d)$ has rational coefficients $a,b,c\ge0$, $d>0$, $ad\ge bc$ and takes its limiting value at infinity. The data satisfy $\ell_v\in\mathbb Q_{\ge0}$ and $\mu_v\in\mathbb Q_{\ge0}\cup\{\infty\}$. The object is $x^*=\operatorname{lfp}B$ on $[0,\infty]^V$. Affine maps are the case $c=0$, with gains $g_e=a/d$ of any size. Write $n$ for the number of vertices and $L$ for the bit length of the numerators and denominators.

## 1. Logarithmic coordinates

**Lemma 1 (classical).** Let $G$ be order-preserving and subhomogeneous on $(0,\infty)^V$, meaning $G(\lambda y)\ge\lambda G(y)$ for $\lambda\le1$. Then $F(z)=\ln G(e^z)$ satisfies $F(z+c)\le F(z)+c$ for constants $c\ge0$, and is therefore nonexpansive in the sup norm. Nonnegative Möbius maps, constants, maxima, minima, the clamp $\min(M,\max(m,\cdot))$ and scaling by $1-\eta$ all satisfy the hypothesis, and it is preserved under composition.

This is the Thompson-metric nonexpansiveness of order-preserving subhomogeneous maps (Crandall and Tartar 1980; Gunawardena and Keane 1995; Nussbaum 1988; Lemmens and Nussbaum 2012).

The box cannot simply include $0$. A loop $\min(1,2y)$ has $x^*=0$, but its clamped logarithmic operator on $[10^{-30},10]$ has the single fixed point $1$ (example E3). Zeros are therefore removed first.

**Lemma 2 (positivity, two players; proved).** $P=\{x^*>0\}$ is the least Boolean fixed point of the following rule. A Max vertex is positive when some option is positive, and a Min vertex when every option is. An edge is positive when $b>0$, or when $a>0$ and its source is in $P$, and a constant when it is positive. On $P$, $x^*$ is the least fixed point of the network $N_P$ in which every edge from outside $P$, and every constant map ($ad=bc$), becomes the constant $b/d$ at its target.

*Proof.* The sign pattern of $B(x)$ depends only on that of $x$, so the supports of the Kleene iterates are the Boolean iterates. $x^*|_P$ is a fixed point of $B_P$, so $\operatorname{lfp}B_P\le x^*|_P$. Extended by $0$ off $P$, $\operatorname{lfp}B_P$ is a pre-fixed point of $B$. This takes $O(n(n+|E_{\rm graph}|))$ operations by scanning all vertices and edges per round. It is Lemma L2 of the [strongly polynomial note](strongly-polynomial-networks.md) with a clause for Min vertices. $\square$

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

Put $\kappa=\max(1,\max_C\kappa_C)$ and $\varepsilon_0=\min_C\mathrm{room}_C/n$. Take the empty minimum as infinity. The finite positive cycle constants are $2^{\pm O(nL+q)}$ for $m=2^{-q}$ and $M=2^q$, with $\kappa\le2^{O(nL)}$.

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

*Proof of the lower bound.* It is dual, with $\sigma$ attaining the Max choices at $x$ and $\lambda^\prime=e^{-k\varepsilon}$. Follow a discrepancy only while $x>y$, stopping if order is restored. On a cycle $x_b\le h(x_b)$ and $\lambda^\prime h(y_b)\le y_b$.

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

**Lemma S (uniform separation).** Work on $P$ and assume $n\ge1$, $L\ge2$.
Put $U=2^{1000nL}$, a deliberately loose bound. For **every** Min strategy $\tau$,
each positive finite coordinate of $y^\tau=\operatorname{lfp} B_\tau$ lies in
$[1/U,U]$. The same holds for $x^*$ by Lemma T. Two distinct finite values in this
list differ by at least $1/U$. In particular a strict increase from one positive
finite value to another has ratio at least $1+1/U^2$.

*Proof.* Clear the four denominators separately for each edge by multiplying by
their product. Each integer matrix entry is at most $2^{4L}$. Products along at
most $2n$ edges have entries at most $Z=2^{10nL}$, including the empty product.
Consequently every nonzero entry ratio and every positive difference of a gain
from one lies between $1/Z$ and $Z$. The same bounds apply to the reciprocal of
a nonzero entry ratio. A positive finite threshold of a simple cycle solves
$c t^2+(d-a)t-b=0$ for its product matrix. The identity has threshold zero.
Cauchy's bound applied in both directions, after removing zero roots, bounds
positive finite thresholds between $1/(2Z)$ and $2Z$.

For the value bound, write $A=2^{4L}$. Every finite constant after support
reduction is an input constant, a clamp endpoint or a ratio of entries of one
edge matrix. All have height at most $A$, where height at most $B$ means
satisfying a nonzero integer polynomial of degree at most two and coefficients
of magnitude at most $B$. We use height one for infinity by recording its real
part as zero and treating infinity separately in comparisons. Pinning keeps
the edge bounds and uses only these data or zero as lower data. Thus the
[one-player height bound](strongly-polynomial-networks.md) gives height
$$
 N=(6 A^2)^{2n} A\le 2^{24nL}
$$
uniformly for every finite strategy value, also when the edges are clamped.
A nonzero root of height $N$ has magnitude between $1/(2N)$ and $2N$ by
bounding its leading term and applying the same argument to its reciprocal.

For clarity, the separation estimate also works for repeated or shared roots.
Let $x,y$ solve integer quadratics $at^2+bt+c$ and $dt^2+et+f$ of height
$N$. Multiply linear equations by $t$ to ensure $ad\ne0$. At $z=x-y$
the first polynomial and the second evaluated at $t-z$ have a common root.
Writing $X=ad$, $Y=ae-bd$, $Z'=af-cd$, $T=bf-ce$ and $W=2cd-be$,
elimination gives
$$
 (Z'-ae z+Xz^2)^2-(Y-2Xz)(T+Wz+bd z^2)=0.
$$
The coefficients of degrees one through four have magnitude at most
$14N^4,13N^4,4N^4,N^4$, respectively, with leading term $X^2\ne0$.
For $0<|z|\le1$, divide out all powers of $z$ at zero. The nonzero integer
constant term has magnitude at least one, while the remaining terms together
have magnitude at most $32 N^4|z|$. Thus the absolute gap is at least
$1/(32N^4)$, and the ratio of two distinct positive values, larger over
smaller, is at least $1+1/(64N^5)$. This proves Lemma S with room to spare.
In particular truncation at $D\ge4N$ preserves a strict increase from a
finite value even after the smaller value is multiplied by a factor below
$1+1/(64N^5)$. $\square$

## 4. Infinite values

Write $B=B_P$, $a_0=1-\eta$ with $0<\eta<1$, and
$\widetilde B=\min(M,\max(m,a_0 B))$, where $0<m<M$.
Let $J=\{v:x^*_v=\infty\}$ and $F=P\setminus J$.
The argument works directly with an approximate point. It never needs a
condition number for a cycle of the perturbed network.

**Lemma D (clipped residual and policy recovery).** Suppose $w\in[m,M]^P$,
$\lambda,\beta\ge1$ and
$$
 w\le\lambda\widetilde B(w),\qquad \widetilde B(w)\le\lambda w,\qquad
 B_\tau(w)\le\beta B(w).
$$
The last inequality permits approximate minimizing choices among the original
options. An exact choice always exists with $\beta=1$. Assume
$\lambda m\le1/U$, $\lambda a_0<1$ and, writing
$r=\beta\lambda/a_0$, $\delta=1-1/r$, assume $E=\delta+1/M\le U^{-10}$.
Then $w\le x^*$ and **the chosen strategy recovers the exact least fixed point**,
$y^\tau=x^*$. Moreover
$$
 w_j\ge \frac{1}{16U^3 E}\quad(j\in J),\qquad
 0\le\ln(x^*_i/w_i)\le64U^3 E\quad(i\in F).
$$
In particular, taking $\lambda=\beta=1$ gives the fixed-point estimates
$2^{-O(nL)}\min(M,1/\eta)$ on $J$ and $2^{O(nL)}(\eta+1/M)$ on $F$.
A clipped fixed point exists by monotonicity on the box. The estimates apply
to every such point, including when the original network has identity cycles.

*Proof of the upper bound.* If $w\not\le x^*$, choose $i$ maximizing
$R=w_i/x^*_i>1$ over $F$. Then $w\le R x^*$ everywhere, also on $J$.
Monotonicity and subhomogeneity give $B(w)_i\le R x^*_i=w_i$. Hence
$w_i\le\max(\lambda m,\lambda a_0 w_i)<w_i$, a contradiction.
Strictness matters. At $\lambda a_0=1$ the point $(5,5)$ of E1 meets both
residual inequalities for a sufficiently wide box and can give the wrong policy.

*Reduction to two scalar estimates.* Put
$$
 H=\frac1{8U^2 E},\qquad D=H/U,\qquad K=1+32U^3 E.
$$
We have $\lambda H\le M$ and $1\le r\le K$. Whenever $w_i<H$,
$\widetilde B(w)_i\le\lambda w_i<M$, so $B_\tau(w)_i\le r w_i$.
The pinned network is a maximum of the retained edges and lower data,
including a chosen constant at a Min vertex. Write $y=y^\tau$. We will show
$$
 \min(D,y_v)\le K r^{2n} w_v. \tag{1}
$$
Two tests on the original maps suffice.

1. For every walk map $f$ of length at most $2n$,
   $\min(D,f(\infty))\le K f(H)$.
2. For every simple cycle of length $k$ based at $i$, with holonomy $h$ and
   threshold $\pi$, if $t=w_i<H$ and $h(t)\le r^k t$, then $\pi\le Kt$.

To see this, realize $y_v$ by a simple path from lower data or a threshold,
using T3. In the threshold case prepend one turn of the cycle. The new walk
still gives at least $y_v$ from the same seed because a positive threshold
is fixed, including an infinite threshold, and $h(0)\ge0$. Its length is at
most $2n$. If a visited vertex has $w_i\ge H$, take the suffix after the
last such visit. With suffix map $f$ and length $l$, monotonicity gives
$y_v\le f(\infty)$ and $f(H)\le r^l w_v$. The second inequality follows by
induction since each later target is below $H$ and each edge satisfies
$T(r^j z)\le r^j T(z)$. Test 1 gives (1), even for the empty suffix.
Otherwise every visited vertex is below $H$. The lower data at the start
are at most $r w_i$, and one turn of a seed cycle gives $h(w_i)\le r^k w_i$.
Thus either seed is at most $K w_i$ by Test 2 or $r\le K$.
Propagate along the original path to obtain (1). Only one factor $K$ is used.

*Test 1.* Write $f(t)=(at+b)/(ct+d)$. If $c>0$,
$$
 f(H)\ge (1-d/(cH)) f(\infty)\ge(1-8U^3 E) f(\infty).
$$
If $c=0<a$, then $f(H)\ge H/U=D$. Constant maps satisfy the test directly.

*Test 2.* Set $s=r^{-k}$, so $1-s\le n\delta$ and $s\ge1/2$.
We have $s h(t)\le t$ and $t>0$. Write $(a,b,c,d)$ for the cycle matrix.
Thresholds at most $t$ already pass, including the zero threshold of an identity.

- For $t<\pi<\infty$ and $b>0$, concavity gives
  $h(t)\ge t+(1-t/\pi)h(0)$. Hence
  $1-t/\pi\le(1-s)\pi/(s h(0))\le2U^3 E$.
- For $t<\pi<\infty$ and $b=0$, necessarily $c>0$ and $a>d$.
  Cancelling $t$ gives $t\ge(sa-d)/c=\pi-(1-s)a/c$, so
  $1-t/\pi\le(1-s)a/(a-d)\le U^2 E$.
- An infinite threshold requires $h(t)=g t+z$. If $g>1$, the entry bounds
  give $g-1\ge1/U$ and $g\le U$, hence $sg>1$, impossible.
  Otherwise $g=1$ and $z>0$. Then $t\ge sz/(1-s)\ge1/(2U^2 E)>H$,
  also impossible.

These estimates prove the tests since $(1-8U^3 E)^{-1}\le K$.

*Separation.* Bernoulli's inequality gives
$r^{2n}\le(1-2n\delta)^{-1}$, so $K r^{2n}\le1+64U^3 E<1+1/U^2$.
Pinning only increases the least fixed point, hence $y\ge x^*$.
At a finite coordinate $i$, (1) and $w_i\le x^*_i$ exclude $y_i=\infty$
because $D>2U$. Since $D>U$, Lemma S excludes any strict finite increase
as well. At infinite coordinates equality is automatic. Thus $y=x^*$,
and (1) gives both estimates. $\square$

For example, take $x_0=\max(1,x_0+1)$ and an outgoing map $t/(1+t)$.
When $M>1/\eta$ and $m$ is small, the clipped source equals $(1-\eta)/\eta$
for $\eta<1/2$. The outgoing option differs from its limit by exactly $\eta$.
This explains why $1/M$ alone cannot control bounded edges from $J$.
The policy argument avoids identifying $J$ or reconstructing every tie.

**Edge clamps.** Lemma D and Theorem A′ also hold when each original edge
has its own rational clamp $t\mapsto\min(u,\max(l,T(t)))$, with
$0\le l\le u\le\infty$ and endpoints counted in $L$.
These clamps remain part of the option scores in step 4. For the sign pass,
use the clamped value at zero and whether the map is positive on positive
arguments. Replace edges from outside $P$ by their clamped value at zero.
An infinite constant is an infinite datum. For the pinned one-player solve,
replace any infinite lower datum by a floor of one and a self-loop $t+1$,
which still forces infinity. The height estimate above already allows clamps.

Here is why the two scalar tests need only the underlying Möbius maps.
Let $f$ be the composition without clamps along a walk and $g$ the actual
walk map. Then
$$
 g(t)=\min(g(\infty),\max(g(0),f(t))).
$$
Induct on the walk, using preservation of minima and maxima by the next
monotone map and composing the two resulting clamps. Test 1 is preserved
by any common clamp, since $K\ge1$ and multiplying the clamped value by
$K$ scales both endpoints as well.

For Test 2 let $t>0$, $g(t)\le r^k t$ and write $l'=g(0)$, $u'=g(\infty)$.
We have $r^k\le K$ since $k\le n$ and $r^n\le(1-n\delta)^{-1}$.
If $u'\le r^k t$, then $K t$ is pre-fixed for $g$. Otherwise
$l'\le r^k t$ and $f(t)\le r^k t$. The unclamped test gives
$\pi(f)\le K t$. By continuity and the threshold theorem,
$f(Kt)\le Kt$, hence $g(Kt)\le Kt$ here as well. This proves
$\pi(g)\le Kt$. The entire argument uses the original vertex count.
The final one-player solve uses T5B with the clamped extension T8 in
[the same note](strongly-polynomial-networks.md).

**E4 (the cap must be large).** Take $v_0=\max(0,2x_0+1)$, so $x^*_0=\infty$, and $v_1=\min(14/5,\,3x_0/(x_0+1))$. With $M=10$ the capped point is $(10,30/11)$, and recovery returns $(\infty,3)$, which is wrong. With $M=10^6$ it returns $(\infty,14/5)$.

**Proposition F (finiteness as a game; conditional on a mean-payoff solver).** On $N_P$, replace every bounded edge ($c>0$ or $a=0$) by the constant $T(\infty)$. This does not change $J$, because scaling $x^*$ on $F$ by a large $\lambda$ gives a finite pre-fixed point. Build a game on $P$ with two absorbing positions, *win* with a loop of weight $+1$ and *lose* with a loop of weight $-1$. A finite constant moves to *lose*, and an infinite ceiling to *win*.

At $v$ the owner moves along a reversed affine edge with weight $w'_e=(2n+1)\sum_j\alpha_{e,j}\operatorname{round}(K\ln q_j)+[b_e>0]$. Here $\beta$ in Proposition F bounds the sum of bit lengths of a reduced gain numerator and denominator, $q_j$ is a coprime base of the numerators and denominators of the gains, $g_e=\prod_jq_j^{\alpha_{e,j}}$, and $K=(\beta n+1)2^{\beta n+1}$. With this base, the cycle sums of $\sum_j\alpha_j\operatorname{round}(K\ln q_j)$ vanish exactly when the gain product is $1$.

Then $x^*_v=\infty$ exactly when the game value at $v$ is positive. The proof applies T3 to each $B_\tau$ and uses positional determinacy. The weights have $O(\beta n+\log\beta n)$ bits, and the coprime base takes polynomial time by factor refinement. Under (K), the plain weights $\operatorname{round}(K\ln g_e)+n$ of Result A2 of the min-max note are already exact, because cycles with zero offsets have gain products below one.

With a polynomial mean-payoff solver, claimed by Theorem 11 of the preprint, or by Theorem 8 through the reduction of Zwick and Paterson, Proposition F computes $J$ and replaces Lemma D whenever $N_P$ has no identity cycle.

## 5. The algorithm

**Theorem A′ (unconditional reduction).** Computing $x^*$ for rational nonnegative
Möbius maps, including rational edge clamps, reduces in deterministic polynomial time to at most one call for a
point of sup-norm residual at most $2^{-k}$ of a sup-norm nonexpansive self-map
of $[-1,1]^P$, with $k=O(nL)$. The map is supplied by a polynomial-time
approximate evaluation oracle. This holds for arbitrary gains, zero and infinite
values, and identity cycles.

**Explicit precision on the positive support.** We give a direct bound for
policy recovery. It does not require the distance estimates of Lemma D.
Take $n=|P|$ after reduction, bound the cleared integer edge entries by
$A\ge1$ and the heights of the data and clamp endpoints by $B_0\ge A$. Put
$$
 N=(6A^2)^{2n}B_0,\qquad S=1024N^5,\qquad
 0<\eta\le\frac{1}{128(n+1)S^4},\qquad \lambda=1+\eta/4.
$$
Let $F(w)=\min(1/\eta,\max(\eta,(1-\eta)B(w)))$. For **any** positive
finite $w$, the three coordinatewise inequalities
$$
 w\le\lambda F(w),\qquad F(w)\le\lambda w,\qquad
 B_\tau(w)\le\lambda B(w)
$$
imply $\operatorname{lfp}B_\tau=x^*$. The original solution may have
infinite coordinates. Only the first two comparisons use the discount
and the artificial clamps.

*Proof.* Set $K=1+1/S$, $H=S^2$, $D=4N$, $r=1+4\eta$ and $R=r^{2n}$.
Bernoulli's inequality gives
$R\le(1-8n\eta)^{-1}\le1+1/(8S^4)\le K$.
We have $\lambda(1-\eta)<1$, $\lambda^2\le(1-\eta)r$,
$\lambda H\le1/\eta$ and $\lambda\eta\le1/(2N)\le x_i^*$.
Thus the upper comparison in Lemma D gives $w\le x^*$ and the pinned
inequality below $H$ holds with this $r$.

Products along at most $2n$ edges have integer entries bounded by
$(2A)^{2n}\le N$. For Test 1, write the unclamped product map as
$f(t)=(at+b)/(ct+d)$. If $c>0$, then
$f(\infty)\le(1+d/(cH))f(H)\le Kf(H)$ since $N\le(K-1)H$.
If $c=0$ and $a>0$, then $f(H)\ge H/N\ge D$. Constant maps are immediate.

For Test 2 assume $0<t<H$ and $f(t)\le Rt$. If $f(Kt)>Kt$, divide the
two inequalities by $t$ and $Kt$ respectively and subtract to get
$$
 (K-1)(ct+b/(Kt))<(R-1)(ct+d).
$$
For $b>0$ we have $b/(Kt)\ge1/(2H)$. For $b=0$, the strict inequality
$f(Kt)>Kt$ forces $a-d\ge1$ by integrality. Thus
$Rct\ge1-(R-1)d\ge1/2$ and $ct\ge1/4$. In both cases
$ct+d\le(1+4HN)(ct+b/(Kt))$, contradicting
$(R-1)(1+4HN)\le K-1$. Hence $Kt$ is pre-fixed.

Both tests pass through the edge clamps as above. Applying (1) gives
$\min(D,y_i^\tau)\le KR x_i^*$. If $x_i^*$ is finite, the right side is
strictly below $D$ since $x_i^*\le2N$ and $KR<1+1/(64N^5)$.
The relative gap of Lemma S excludes a strict increase. At infinity,
$y_i^\tau\ge x_i^*$ already gives equality. $\square$

**Algorithm A.**

1. Compute $P$ and form $N_P$. If $P$ is empty return zero.
2. Use $A=B_0=2^{4L}$ and $S$ from the explicit precision bound above.
   Take $q=\lceil\log_2(128(n+1)S^4)\rceil$, $M=2^q$, $m=\eta=2^{-q}$
   and $k=2q$. Lemma S gives $q=O(nL)$.
3. Request a point $u$ of residual at most $2^{-k}$ for
   $f(u)=q^{-1}\log_2\widetilde B(2^{qu})$. Write $w=2^{qu}$.
4. At each Min vertex in $P$ minimize the **original** option scores at $w$,
   including the original upper data. Use natural logarithms accurate to
   $\eta/16$ in absolute error, treating infinity separately. Any minimizer
   of the computed scores suffices. Neither artificial clamp is a choice.
5. Solve the pinned network on $P$ once by [T5B](strongly-polynomial-networks.md)
   and return zero on the other vertices.

*Proof.* Lemma 1 gives the nonexpansive self-map. Since $q\ge4$ we have
$q2^{-q}\le1/4$. Convexity gives $2^t\le1+t$ on
$[0,1]$, so the residual factor $2^{q2^{-k}}$ is at most $1+\eta/4$.
Comparing two scores incurs log error at most $\eta/8$, so the strategy
factor is at most $\exp(\eta/8)\le1+\eta/4$. Every finite Min option
on the positive box is positive by Lemma 2. If all are infinite any
choice works. The explicit precision bound proves exact recovery.

The Boolean pass takes at most one scan per original vertex. For rational cube inputs, evaluate
the logarithms of positive numerator and denominator terms separately,
using $\log(\exp u+\exp v)=\max(u,v)+\log(1+\exp(-|u-v|))$.
Zero terms and infinite options are handled symbolically. For clamped
edges take minima and maxima with the endpoint logs before ranking. The logarithms
have magnitude $O(q+L)$ before the final division. Range reduction and
Taylor series on bounded intervals give polynomial cost in the requested
precision, $q$, $L$ and the query length. Normalize a positive rational to
$[1,2]$ and expand its logarithm in $(x-1)/(x+1)\le1/3$. For exponentials
divide the argument by a power of two, use the factorial series and square
back with $O(q+L)$ guard bits. Maxima, minima and log-sums of exponentials
are nonexpansive in their log inputs. A rational oracle answer can be rounded
to $O(k)$ bits with a constant increase in the requested $k$ by nonexpansiveness.
T5B uses $O(n^3(n+|E_{\rm graph}|)^2)$ operations on quadratic surds of
$O(nL)$ bits. No finiteness oracle or Proposition R is required. $\square$

A contraction oracle also suffices. Set $\epsilon=2^{-k}$ and
$g=(1-\epsilon/4)f$. This is a cube self-map with contraction factor
$1-\epsilon/4$. A point within $\epsilon/4$ of its fixed point has
$g$-residual at most $\epsilon/2$ and hence $f$-residual at most
$3\epsilon/4$. This uses $k+2$ bits for both the contraction gap and
the distance tolerance.

**Theorem A (conditional).** If the approximate fixed-point problem in A′
has a polynomial bit-time algorithm in this oracle model, Algorithm A computes
$x^*$ in polynomial bit time. The proposed application of Theorem 8 in the
2026 preprint remains conditional on that external claim and its oracle model.

**Sharp precision for Algorithm A.** For a single common integer $q\ge1$ with
$m=\eta=2^{-q}$, $M=2^q$, a guarantee for **every** permitted residual answer
and approximate choice requires $k=\Omega(nL)$ in the worst case. This holds
even with exact option comparisons, on a **strongly connected affine graph**.
This first example uses one scale throughout. The next example permits
arbitrary positive diagonal scaling.

Take $A=2^l$ with $l\ge3$ and $d\ge2$. Connect a chain to the two vertices
of E1 by the following equations.
$$
 z_0=\max(1,x_1/8),\quad z_i=A z_{i-1}\ (1\le i\le d),\quad
 u=\min(z_d,2z_{d-1}),\quad
 x_0=\min(5,x_1,u),\quad x_1=\max(1,x_0).
$$
The chain vertices are Max vertices with zero lower data after $z_0$.
The edges through $z_0,\ldots,z_d,u,x_0,x_1,z_0$ visit all vertices in a
single cycle. The least solution has $x_0=x_1=z_0=1$, $z_i=A^i$ and
$u=2A^{d-1}$. These values satisfy the equations, and the two lower data
force the indicated lower bounds along the chain and back to $x_0$.
Here $n=d+4$, $L=\Theta(l)$. Put $Q=(l-1)(d-1)$. In both cases below
the return input to $z_0$ stays below one. Use the exact clipped update for
$u$ on the displayed chain values.

- If $q\le Q$, even the exact clipped fixed point ranks the wrong option.
  Take $(w_{x_0},w_{x_1})=(\max(m,a_0^2),a_0)$.
  With $a_0=1-\eta$, the chain has $w_{z_i}=\min(M,a_0^{i+1}A^i)$.
  For $q=1$ the first step already reaches the cap. For $q\ge2$,
  $a_0^d 2^{d-1}\ge(3/4)^d 2^{d-1}>1$. Hence $w_{z_{d-1}}=w_{z_d}=M$ and $w_u=a_0M\ge1$, as required at $x_0$.
  Min strictly prefers $M$ to $2M$ although $A^d>2A^{d-1}$.
- If $q>Q$, use the same clipped chain formula and $(5,5+\eta)$ at $(x_0,x_1)$.
  Now $a_0\ge7/8$ and $M\ge8$, so $w_{z_{d-1}}\ge(7/8)^2\,8>6$
  and $w_{z_d}\ge8$. Thus $w_u\ge7$, leaving the upper datum available.
  Both entries of the pair are in the box since $q\ge3$. Their image is
  $(5a_0,5a_0)$, so the cube residual is at most
  $\log_2(1+2\eta)/q<4\eta$. Min strictly prefers the upper datum $5$,
  returning $(5,5)$ instead of $(1,1)$. Thus $k\le q-2$ fails.

In both cases strict preference and slack in the residual bound allow
rational approximations of the cube points. This proves the matching order of precision, even though the constant
in the sufficient bound is very loose.

**Arbitrary diagonal scaling.** The $\Omega(nL)$ precision obstruction
persists even if every vertex has its own positive scale $s_i$, chosen with
full knowledge of the instance. Apply Algorithm A to the conjugated map
$y\mapsto s^{-1}B(sy)$, with multiplication and division coordinatewise.
In physical coordinates $w_i=s_i2^{q u_i}$, the box is
$[s_i2^{-q},s_i2^q]$ at vertex $i$. Each option at a given target is divided
by the same positive number, preserving its ranking. The following family
works for every $q\ge1$ and all such scales, even $s=x^*$.

Let $A=2^\ell$, $\ell\ge3$, $d\ge1$. Use the Max chain
$z_0=\max(2,3h)$, $z_i=A z_{i-1}$ for $1\le i\le d$ and the Min vertices
$$
 p_0=\min(1,z_0),\qquad
 p_i=\min((A/2)z_{i-1},z_i)\quad(1\le i\le d),
$$
$$
 b=\min(z_d,A z_{d-1}+1),\qquad c=\min(A z_{d-1},z_d+1).
$$
Close the graph by $h=\min(1,\min_{t\in\{p_0,\ldots,p_d,b,c\}}2t)$.
Every vertex is reachable from $z_0$ and returns to it. The graph has
$n=2d+5$ vertices and $L=\Theta(\ell)$ bits per coefficient.
Every edge can be uniquely optimal at its target for some positive input.
For instance, any chosen return edge wins at $h$ if its source alone is
below $1/2$, and $3h$ wins at $z_0$ for $h>2/3$.
At a solution, $z_0\ge2$ forces $p_0=1$ and $p_i,b,c\ge1$. Therefore
$h=1$ and $z_i=3A^i$. These values determine a unique solution, and at
each Min vertex the first option is uniquely tight. Substituting these
bounds can simplify the graph. Removing the hub and setting $z_0=3$
also gives an acyclic example.

For any physical point at which each correct option is still a minimizer,
the comparisons force
$$
 w_{z_0}\ge1,\qquad w_{z_i}\ge(A/2)w_{z_{i-1}},\qquad
 |w_{z_d}-A w_{z_{d-1}}|\le1.
$$
Thus the last coordinate must be both large and within a fixed absolute
tolerance of a different coordinate. Start from any exact fixed point $w$
of the discounted operator clipped to the physical box. If a correct option
already loses strictly, we are done. Otherwise put $\epsilon=2^{-k}$,
$r=\epsilon/2$ and suppose $0\le k\le(\ell-1)d-3$. Then
$r w_{z_d}\ge r(A/2)^d\ge4$. Multiply or divide just $w_{z_d}$ by $1+r$.
At least one direction stays in the box since its endpoint ratio is
$2^{2q}\ge4>(1+r)^2$. In either direction the change exceeds two,
so one of $b,c$ now strictly prefers the wrong option.

Write $F$ for the physical clipped operator. If the perturbed point $v$
is above $w$, then $w\le v\le(1+r)w$ and the same inequalities hold
for $F(v)$ by monotonicity and subhomogeneity. The downward case uses
$w/(1+r)\le v,F(v)\le w$. In either case the scaled cube residual is at
most $\log_2(1+r)/q<\epsilon$. Strict slack permits a rational cube point.
Pinning the wrong option makes the original solution fail its pinned
equation. This proves the lower bound even for exact comparisons, regardless
of how ties are resolved. The argument concerns direct option ranking
from an arbitrary admissible oracle answer. It leaves open algorithms that
use additional symbolic comparisons, graph simplification or multiple calls.

**Slow interval propagation.** Consider preprocessing by iterating the
original Bellman map synchronously from zero and from infinity. After each
round, delete any option that cannot win anywhere in the product of the
current coordinate intervals. Ignore the implicit neutral data $0$ at Max
and $\infty$ at Min. On a finite continuous network with a unique fixed
point the two sequences converge to that point by monotonicity and
continuity. Every strictly inferior option is therefore eventually excluded.
How long can the first deletion take?

There are strongly connected affine networks with a unique positive finite
solution and a strict winner in every row where **every listed option can
still win strictly after $2^{\Omega(nL)}$ rounds**. This holds even if the
upper endpoint is set to the exact solution from the outset.

Let $A=2^\ell$, $\ell\ge3$, $d\ge2$. Use the following equations.
$$
\begin{aligned}
 z_0&=\min(4,r_1/A,4p_0+2), & p_0&=\min(1,z_0),\\
 z_i&=\max(Az_{i-1},r_i/8), & p_i&=\min((A/2)z_{i-1},z_i)
        &&(1\le i\le d),\\
 b&=\min(z_d,Az_{d-1}+1), & c&=\min(Az_{d-1},z_d+1),\\
 r_i&=\min(r_{i+1}/A,4p_i+2) && &&(1\le i<d),\\
 r_d&=\min(z_d+1,4p_d+2,2b+2,2c+2).
\end{aligned}
$$
The $z$ chain reaches every vertex and the $r$ chain provides a path
back to $z_0$. Every dependency lies on a cycle and every row has at least
two options. There are $n=3d+4$ vertices and $L=\Theta(\ell)$.

*Solution.* At any fixed point, even allowing infinity, $z_0\le4$,
$z_i\ge A^i z_0$, $p_i=(A/2)z_{i-1}$ for $i\ge1$ and $b,c\ge A^d z_0$.
Consequently $r_d\ge A^d z_0+1$ and backwards induction gives
$r_i\ge A^i z_0+A^{i-d}$ since $4p_i+2\ge2A^i z_0+2$.
Both $r_1/A$ and $4\min(1,z_0)+2$ exceed $z_0$, forcing $z_0=4$.
Now $r_i\le 2Az_{i-1}+2$ forces $z_i=Az_{i-1}$ successively.
Evaluating the remaining equations gives the unique solution
$$
 z_i=4A^i,\quad p_0=1,\quad p_i=2A^i,\quad
 b=c=4A^d,\quad r_i=4A^i+A^{i-d}\quad(1\le i\le d).
$$
The first option in every row wins strictly.

*Delay.* Give $z_i,p_i,r_i$ level $i$ and give $b,c$ level $d$.
Starting from zero, every lower endpoint at level $i$ after $t$ rounds
is at most $tA^{i-d}$. Induct on $t$. Both terms in the Max row obey
the bound. Use $r_1/A$ at $z_0$, $z_i$ at $p_i$, $z_d$ at $b$,
$Az_{d-1}$ at $c$, $r_{i+1}/A$ at $r_i$ and $z_d+1$ at $r_d$.
Thus through round $A^d/8$ each lower endpoint is at most $A^i/8$.

Each row uses distinct sources. To make a chosen option win, move its
source to its favorable endpoint and all competitors to their opposite
endpoints. Constants stay fixed. With the exact solution as upper endpoint,
the following inequalities make all these comparisons strict.

* At $z_i$ for $i\ge1$, both high scores are at least $A^i/2$ and both
  low scores at most $A^i/8$.
* At $p_i$ for $i\ge1$, the low scores are at most $A^i/8$ and the high
  scores at least $2A^i$. At $b,c$ the bounds are $A^d/8+1$ and $4A^d$.
* At each $r_i$ the low scores are at most $A^i/2+2$ and the high scores
  at least $4A^i$.
* At $z_0$ the two variable scores start below $4$ and reach
  $4+A^{-d}$ and $6$. At $p_0$ the interval for $z_0$ extends strictly
  to both sides of $1$.

This proves the delay even with repeated deletion tests. In particular,
polynomially many rounds leave all the comparisons at $p_0,p_i,b,c$
intact for sufficiently large instances. Their necessary inequalities
are exactly those in the diagonal scaling proof. Hence for every scaling
and $q\ge1$, a residual answer with $k\le(\ell-1)d-3$ can still make
direct ranking fail after this preprocessing. This conclusion for arbitrary scales
requires the answer to lie in the scaled oracle box.

**A wrong decision inside the intervals.** For the centered scaling $s=x^*$,
the answer can even pass a separate check against the propagated intervals
with exact upper endpoints. Take $0\le k\le\ell d-1$, $\epsilon=2^{-k}$
and $q\ge k+3$, so $\eta\le\epsilon/8$. Set $v=x^*$ except for
$v_{z_d}=4A^d/(1+\epsilon/4)$. This lies in both boxes through round
$A^d/8$. The decrease is $4A^d\epsilon/(4+\epsilon)\ge8/5$, so the
second option at $c$ now wins strictly.

Monotonicity and subhomogeneity put $v$ and $B(v)$ between
$x^*/(1+\epsilon/4)$ and $x^*$. Discounting and clipping in the centered
box gives a residual factor at most
$(1+\epsilon/4)/(1-\epsilon/8)<1+\epsilon/2$.
Thus the cube residual is strictly below $\epsilon$. The unchanged log
coordinates are zero, so the remaining log coordinate can be rounded
to a nearby rational while preserving both the inequalities and the wrong
decision. This example still permits symbolic simplifications. For example,
substituting $z_i\ge Az_{i-1}$ immediately resolves $p_i$.

**Symbolic pruning by all one-sided inequalities.** The previous family
leaves a natural objection. Each Max equation implies every incoming lower
bound, and each Min equation implies every incoming upper bound. Even short
chains of these implications can eliminate options that interval propagation
misses. Consider the following stronger deletion test for an option in row $v$.

1. Impose the propagated interval bounds and **all** inequalities
   $x_u\ge f(x)$ for every option $f$ in each Max row $u$, and
   $x_u\le f(x)$ in each Min row.
2. Require the option under test to win at $v$ and the equation at $v$ to
   hold with this option. Delete it if this system is infeasible.

This includes all consequences of the one-sided inequalities, regardless
of path length. Requiring a non-strict win makes deletion safe in the
presence of ties. The examples below pass even with strict wins.

**Claim.** There are strongly connected affine networks with unique
positive finite solutions and unique winners where this test deletes
nothing through $A^d/8$ synchronous interval rounds, even given the exact
solution as upper bounds. Direct ranking after these tests still requires
$\Omega(nL)$ bits under every positive diagonal scaling.

*Construction.* Use two sides $X,Y$. In the equations for either side a
bar denotes the opposite side. Take $A=2^\ell\ge8$ and $d\ge2$ as above.
$$
\begin{aligned}
 z_0&=\min(4,r_1/A,4p_0+2), & p_0&=\min(1,z_0),\\
 z_i&=\max(Az_{i-1},r_i/2), & p_i&=\min((A/2)z_{i-1},\bar z_i)
       &&(1\le i\le d),\\
 b&=\min(z_d,A\bar z_{d-1}+1), & c&=\min(A\bar z_{d-1},z_d+1),\\
 r_i&=\min(r_{i+1}/A,16p_i+2) && &&(1\le i<d),\\
 r_d&=\min(\bar z_d+1,16p_d+2,8b+2,8c+2).
\end{aligned}
$$
The two chains and their crossed returns form a directed cycle through all
$z,r$ vertices. Every other vertex is reachable from this cycle and returns
to it. There are $n=6d+8$ vertices and $L=\Theta(\ell)$.

*Uniqueness.* Let $m$ be the smaller of the two $z_0$ values at a fixed
point, so $m\le4$. On both sides $z_i\ge A^i m$, $p_i\ge A^i m/2$
for $i\ge1$ and $b,c\ge A^d m$. Backwards induction gives
$r_i\ge A^i m+A^{i-d}$. On the side attaining $m$, both $r_1/A$ and
$4\min(1,m)+2$ exceed $m$. Hence both starting values equal four.

All coordinates are finite since $r_i\le16p_i+2\le8Az_{i-1}+2$
bounds the next step successively on each side. Let $Z$ be the larger of
the two $z_d$ values. Then $r_i\le (Z+1)A^{i-d}$ on both sides.
Expanding the Max chain gives $Z\le\max(4A^d,(Z+1)/2)$, so $Z=4A^d$.
This fixes every $z_i=4A^i$. Substitution gives the previous solution
on each side, with the first option uniquely winning in every row.

*Witnesses.* The level bound $tA^{i-d}$ for the lower iteration still holds,
using $\bar z_d+1$ at the end of each return chain. Thus it suffices to
work in a smaller box with lower bounds $A^i/8$ and the exact upper bounds.
Divide each level-$i$ variable by $A^i$, with $b,c$ at level $d$.
In these units the conditions at positive levels include
$$
 z_i\ge\max(z_{i-1},r_i/2),\quad
 p_i\le\min(z_{i-1}/2,\bar z_i),\quad
 r_i\le16p_i+2/A^i,\quad r_i\le r_{i+1}\ (i<d).
$$
The terminal inequalities are
$$
 b\le\min(z_d,\bar z_{d-1}+A^{-d}),\quad
 c\le\min(\bar z_{d-1},z_d+A^{-d}),\quad
 r_d\le\min(\bar z_d+A^{-d},8b+2/A^d,8c+2/A^d).
$$
At level zero replace $r_1/A$ by the normalized $r_1$.

The exact solution witnesses every first option. Use two starting tuples,
identical on the two sides. In the small tuple all $z,r$ are $1/4$ and
all $p,b,c$ are $1/8$. In the large tuple $z_0=1$, $p_0=1/8$,
all positive-level $z,r$ are $3$, all positive-level $p$ are $1/4$,
and $b=c=1/2$. Both satisfy the displayed bounds and level-zero
inequalities. In each row below make the edits on the tested side unless
marked with a bar. Finally set the target to the last column. Entries
like $z_{i:d}$ denote all indices from $i$ through $d$.

| Target and winning option | Start | Edits | Tight target |
| --- | --- | --- | --- |
| $z_0$, second | small | none | $1/4$ |
| $z_0$, third | large | none | $5/2$ |
| $p_0$, second | small | none | $1/4$ |
| $p_i$, second | small | $z_{i-1:d}=1$, also $r_{1:d}=\bar z_d=1$ if $i=1$ | $1/4$ |
| $z_i$, second | small | $z_{i:d}=r_{i:d}=\bar z_d=3/4$ | $3/8$ |
| $b$, second | small | $z_d=1$ | $1/4+A^{-d}$ |
| $c$, second | small | $\bar z_{d-1:d}=1$ | $1/4+A^{-d}$ |
| $r_i$, option from $p_i$ | large | $r_{1:i}=1$, $p_i=1/8$ | $2+2/A^i$ |
| $r_d$, option from $u\in\{b,c\}$ | large | $r_{1:d}=1$, $u=1/8$ | $1+2/A^d$ |

For the small tuple the raised tails preserve the order of the $z$ and
$r$ chains. At a tested Max row $3/8>1/4$ and the next $z$ is at least
$3/8$. The opposite terminal value pays for the raised return chain.
At $p_1$ the change to $\bar z_d$ leaves $\bar z_1$ alone because $d\ge2$.
At $b,c$ the new score is below one. In the large tuple the raised
$z_0$ fits below both $z_1$ and $r_1$. At the tested return row the new
value lies between one and three, all competing scores are at least
three, and $z_i=3$ absorbs the change. The remaining inequalities follow
by substitution. Each witness satisfies the full box, with a strict
winner and equality at the tested row. No first deletion is possible.

*Precision.* Correct rankings at both $p_0$ and all $p_i$ force
$w_{z_0}\ge1$ and $w_{\bar z_i}\ge(A/2)w_{z_{i-1}}$. Alternating sides
gives $w_{z_d}\ge(A/2)^d$ on each side. Rows $b,c$ force
$|w_{z_d}-A w_{\bar z_{d-1}}|\le1$. The one-coordinate perturbation in
the diagonal scaling proof therefore applies unchanged for every scaling.

For the centered scaling even an answer checked against **all one-sided
inequalities** can mislead. Use the same $\epsilon,k,q$ as in the
preceding centered example. Divide every coordinate of $x^*$ by
$1+\epsilon/4$ except $z_1,\ldots,z_d$ on side $Y$. Every Min inequality
survives because its target is scaled down and the option scores decrease
by at most the same factor. The Max inequalities on $X$ scale uniformly
and those on $Y$ keep their original targets. All values remain in the
box. The residual estimate is unchanged, and $c$ on side $X$ now strictly
prefers its second option. Rounding the common logarithmic decrement
within the strict margin preserves these comparisons.

The deletion test enforces equality in one row at a time. It leaves open
tests imposing several equations jointly, feeding tightened bounds back
into propagation, or using a different recovery procedure.

**E6 (not a discounted game).** A Min vertex $v_0=\min(10,\,2x_0+1,\,x_1)$ with a loop of gain $2$, and a Max vertex $v_1=\max(1,\,x_0/2+1)$, have $x^*=(2,2)$. Min avoids the expanding loop. The network has no contractive gauge, so it is not a discounted game. Recovery from $(2.0000001,\,1.9999999)$ is exact.

**The certificate (proved).** Suppose $\hat x$ is finite, $B(\hat x)=\hat x$,
$\{\hat x>0\}=P$, and $N_P$ has no identity cycle. Then $\hat x=x^*$.
Indeed $\hat x\ge x^*$ makes $x^*$ finite. Enclose both positive restrictions
in one box and apply Proposition R with $\varepsilon=0$. Condition (K)
suffices for the cycle hypothesis. The hypothesis is separate from substitution.
Detecting a cycle of gain at least one alone does not decide whether some
simple cycle has gain exactly one.

The [strong polynomiality note](minmax-strong-polynomiality.md) investigates
a different algorithm conditional on a polynomial integer mean-payoff solver.
Its clipped updates do not require a residual oracle.

## Run the checks

The randomized checks compare with brute force. $x^*$ is the coordinatewise minimum, over the Min strategies $\tau$, of $\operatorname{lfp}B_\tau$, each computed by the exact solver of the [least-fixed-point note](max-coupled-networks.md). These randomized networks have at most five vertices. The precision lower bound also uses longer deterministic chains. The numerical pipeline tests use a fixed scale and choose the residual and log-score tolerances $\eta/4$ and $\eta/8$ from the discount alone. The exact precision tests cover both uniform and vertex-dependent scales. Theorem 8 itself is not implemented. The checks feed recovery with points certified by their residual, Kleene iterates from both ends, Halpern iterates and adversarial searches.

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
| `minmax_recovery_check_pipeline.py` | Algorithm A with $M=10^{30}$, $m=\eta=10^{-30}$, 732 networks, 2,852 recoveries |
| `minmax_recovery_check_perturbation.py` | Exact rational bounds, nonzero residuals, 360 capped chains and 96 identity-cycle probes on strongly connected affine graphs |
| `minmax_recovery_check_scaling.py` | 240 exact diagonal scaling cases with 202 bad fixed points and 38 strict reversals by a one-coordinate change |
| `minmax_recovery_check_propagation.py` | Exact solution, strict winners, strong connectivity and survival of every option through 8, 64, 512 and 512 rounds on four graphs, with 39 strict reversals inside the intervals |
| `minmax_recovery_check_symbolic.py` | All 516 options on six doubled graphs have strict, tight witnesses satisfying every one-sided inequality. Six centered residuals reverse the choice at $c$ |
| `minmax_recovery_check_clamps.py` | Compare pinned clamped solves with explicit Min and Max vertices on 72 networks, including 16 ties and 18 irrational least solutions |
| `minmax_recovery_check_precision.py` | Precision needed against $nL$, $L\in\{4,8,16\}$, $n\le5$ |

The residual check covers Möbius networks, affine networks with gains up to $3$, and networks prone to identity cycles. Proposition R held at all 22,231 points with residual at most $\varepsilon_0$. The worst ratio of distance to residual, divided by $n(1+\kappa)$, was $0.64$. All 20,285 recoveries from points within a quarter of the gap were exact. Seventy-five of the reduced networks contain a closed walk of gain at least one that is not an identity cycle, so they are not discounted games. On this random sample the precision needed stayed below $0.71\,nL$ bits.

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

Slow bound propagation also occurs for integer constraints.
[The Complexity of Integer Bound Propagation](https://arxiv.org/abs/1401.3887)
studies the cost of computing a common propagation fixed point. The examples
here concern real affine equations, the first option deletion and the
precision of subsequent ranking.

- **Logarithmic nonexpansiveness** is classical; the sources are under Lemma 1. Akian, Gaubert and Nussbaum (Trans. AMS 2016) give local uniqueness of fixed points through semidifferentials, not a quantitative bound. Min-max functions go back to Gunawardena and to Olsder.
- **Proposition R** was not found in the sources checked. The closest are separation-bound analyses of value iteration by Allamigeon, Gaubert, Katz and Skomra ([arXiv:1802.07712](https://arxiv.org/abs/1802.07712), [arXiv:2206.09044](https://arxiv.org/abs/2206.09044)), which concern escape rates, not fixed points. "Not found" is weaker than "new", and an expert may find it routine once stated.
- **Computing fixed points of contractions.** Chen, Li and Yannakakis ([STOC 2024, arXiv:2403.19911](https://arxiv.org/abs/2403.19911)) use polynomially many queries for sup-norm contractions and leave polynomial time open. Theorem 8 of the preprint claims it.
- **Games with gains and nonlinear Shapley operators.** No polynomial algorithm was known; one would have put mean-payoff games in P (Result A1 and Lemma G of the min-max note). Related known results:
  - entropy games, polynomial for a fixed number of Despot positions (Akian, Gaubert, Grand-Clément and Guillaud, STACS 2017);
  - min/max probabilistic polynomial systems, with one player in P (Etessami, Stewart and Yannakakis, Math. Oper. Res. 2020);
  - strategy iteration for systems that include affine maps with gains (Gawlitza and Seidl, ESOP 2007), with no polynomial bound.

  Theorem A is not referenced in the sources checked, and it rests on an unverified preprint. That mean-payoff games are in P given Theorem 8 is not a new consequence: it already follows from the reduction of Zwick and Paterson and the contraction part of Theorem 8.

## Open questions

- A complete proof of strong polynomiality for two-player Möbius networks, and for affine networks with gains. The [strong polynomiality note](minmax-strong-polynomiality.md) claims it given a polynomial mean-payoff algorithm, which its converse shows cannot be avoided, and three of its steps remain to be written out in full.
- Can preprocessing that imposes several rows jointly or multiple residual calls reduce precision while keeping the total number of operations polynomial?

## Formalization

**Status** of [result 5](../../../RESULTS.md#result-5).
**[Lean](../../../RESULTS.md#status-tags)** covers the network comparisons,
height and separation of policy values, recovery with explicit precision
on positive support including clamped edges, the gain-chain obstruction,
support, the substitution certificate and part of Proposition R.
**Proof + check** covers the distance estimates of Lemma D, Theorem A′,
the sharp precision families, the propagation delay and the symbolic pruning test. The checkers exercise small instances and
the policy step. They do not implement the nonexpansive oracle or certify
the asymptotic complexity. **Conditional** applies to Theorem A alone among
the two algorithm statements.

The original comparison and support results are in [`MinMaxRecovery`](../../../Maths/Networks/MinMaxRecovery.lean).

- **Lemma T**, for monotone transports on complete lattices, infinite values included: a strategy of the minimizer that is tight at the least fixed point pins it, and the least fixed point is the least, and the meet, of the pinned least fixed points (`Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`, `Maths.Transport.isLeast_lfp_strategyBellmanOrderHom`, `Maths.Transport.lfp_minMaxBellmanOrderHom_eq_iInf`).
- **Lemma 2**, the support half, for edge maps positive at every positive input or vanishing there: the support of $x^*$ is the least fixed point of the sign operator (`Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`, and for concave transports continuous at $\infty$ `Maths.Transport.IsConcaveOnFinite.setOf_pos_lfp_minMaxBellmanOrderHom`). That $x^*$ on $P$ is the least fixed point of $N_P$ is not formalized; the certificate does not need it.
- **The certificate**, in a stronger form: a finite fixed point whose support lies in the least fixed point of the sign operator is the least fixed point, when no *simple* cycle inside its support has a real holonomy equal to the identity on an interval (`Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`). It rests on a comparison that needs the holonomy hypothesis only on closed walks inside the set where a post-fixed point exceeds a pre-fixed point (`Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt`). The earlier uniqueness theorem for families positive at every vertex, [`Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq_of_pos`](../../../Maths/Networks/MinMaxBellman.lean), excludes identity holonomies on all closed walks, which is stronger than excluding identity cycles: two linear cycles of gains $2$ and $1/2$ through one vertex compose to an identity closed walk.
- **Proposition R, partly.** The network reduction is general: for monotone subhomogeneous edge maps on $[0,\infty]$ and finitely many vertices and edges, if $a\le\lambda B(a)$, $B(b)\le\lambda'b$, and $a\le\rho b$ holds on every simple cycle inside $\{a>\rho b\}$, then $a\le(\lambda\lambda')^n\rho\,b$. The proof traces backwards and closes one simple cycle, so constants do not compound (`Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman`). The cycle bound is formalized for concave holonomies with a positive point below the identity's crossing, which covers the first row of the table, $\beta>0$, $\pi<\infty$, with $\kappa=2\pi/h(0)$ (`Maths.Transport.IsConcaveOnFinite.le_pow_mul_of_minMaxBellman_eq_of_residual`). The full proof of Proposition R, including all rows and the clamp $\min(M,\max(m,\cdot))$, is not formalized.
- **Lemma D and recovery.** [ClippedUpper](../../../Maths/Networks/ClippedUpper.lean)
  proves the upper comparison with any positive pre-fixed point
  (`Maths.Transport.le_of_clipped_minMaxBellman`).
  [ClippedRecovery](../../../Maths/Networks/ClippedRecovery.lean)
  proves (1) from the two tests for one player, a chosen strategy and two players
  (`Maths.Transport.min_leastLaxMajorant_le_of_clipped`,
  `Maths.Transport.min_lfp_strategyBellman_le_of_clipped`,
  `Maths.Transport.min_lfp_minMaxBellman_le_of_clipped`).
  For continuous monotone subhomogeneous maps,
  `Maths.Transport.lfp_strategy_eq_of_clipped_residual` then proves exact
  recovery with approximate minimizing choices under a gap hypothesis.
  [ClippedComparison](../../../Maths/Recursion/ClippedComparison.lean)
  includes the real tail estimates, the chord estimate, the root shift and the
  affine growth estimates used to discharge the two tests.

- **Lemma S.** The [height bound for both players](../../../Maths/Networks/MinMaxMobiusHeight.lean)
  uses the integer bounds $A,B$ and height $(6A^2)^{2n} B$
  (`Maths.Transport.isQuadRoot_toReal_lfp_strategyBellmanOrderHom_clampedMobius` and
  `Maths.Transport.isQuadRoot_toReal_lfp_minMaxBellmanOrderHom_clampedMobius`).
  [Quadratic bounds](../../../Maths/Recursion/QuadRootBounds.lean) and
  [separation](../../../Maths/Recursion/QuadRootSeparation.lean) give the absolute
  and relative gaps (`Maths.MobiusField.IsQuadRoot.separation` and
  `Maths.MobiusField.IsQuadRoot.ratio_separation`).
- **Clamped recovery.** [ClampedWalk](../../../Maths/Networks/ClampedWalk.lean)
  gives the endpoint identity (`Maths.Transport.clampedMobius_walkMap_eq_inf_sup`).
  [Möbius recovery](../../../Maths/Networks/MobiusRecovery.lean) proves
  `Maths.Transport.mul_lt_min_lfp_strategy_clampedMobius` and
  `Maths.Transport.lfp_strategy_eq_of_clampedMobius_residual`.
  The latter takes the two tests on the underlying unclamped walk maps as hypotheses.
  It derives the strategy gap and the transfer through every edge clamp.
- **Explicit precision.** [Tail comparison](../../../Maths/Networks/MobiusTailComparison.lean)
  proves `Maths.Transport.min_top_walkMap_le_mul_ofMobius`.
  [Cycle comparison](../../../Maths/Recursion/MobiusCycleComparison.lean) proves
  `Maths.ConcaveCrossing.mobius_mul_le_of_div_le_mul`.
  [Powers](../../../Maths/Recursion/RecoveryPowers.lean) and
  [the precision bound](../../../Maths/Recursion/RecoveryBudget.lean) give
  `Maths.RecoveryPowers.budget`. [Recovery](../../../Maths/Networks/MobiusPrecision.lean)
  proves `Maths.Transport.threshold_le_mul_ofMobius` and
  `Maths.Transport.lfp_strategy_eq_of_clampedMobius_precision`.
  The latter derives both tests and the gap from the integer matrix and data bounds.
- **Scaling.** [ScalingPrecision](../../../Maths/Networks/ScalingPrecision.lean)
  proves `Maths.exists_residual_of_gain_chain`. Given the box, a fixed point,
  order and multiplicative comparison, and the three necessary inequalities
  on good points, it produces a point with residual factor $1+r$ violating
  the good-point predicate.

Clearing denominators, restricting to the positive support, converting to
cube bits, the graph constructions and their propagation bounds, Proposition F,
the oracle reduction and the operation counts remain written proofs.
