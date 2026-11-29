# The stable equilibrium of a max-coupled network of concave maps

The [stability note](stable-equilibrium.md) shows that among the finite fixed points of a max-coupled network of increasing Möbius maps, of which there can be exponentially many, at most one can be stable: the greatest. Its proof leans on Möbius algebra throughout, from the classification of holonomy fixed points to explicit activation thresholds and derivative formulas. This note proves the selection theorem for networks whose edge maps are arbitrary continuous, concave, nondecreasing self-maps of $[0,\infty)$. Examples are square roots, saturating exponentials, logarithms, Hill functions with exponent at most one, Möbius maps, affine maps and minima of affine pieces. No smoothness and no finite parametrization is needed. The Möbius structure is replaced by one hypothesis: no closed walk tight at a finite fixed point has a holonomy equal to the identity below its base value. A graph condition implies it.

Under that hypothesis, at most one finite fixed point has no closed walk of gain above one inside its zero set, and it is the greatest finite fixed point $y_{\max}$. Every other finite fixed point is unstable. $y_{\max}$ is exponentially stable when every closed walk in its zero set has gain below one, provided the maps are Hölder at $0$, as every family here is. It is unstable when one has gain above one. When the largest gain is exactly one, it is asymptotically stable but not exponentially stable, with perturbations decaying like $1/t$ in the typical case. $y_{\max}$ is the least fixed point joined with one seeded raised majorant per activation component, so it costs at most $|Z(x^*)|+1$ least-fixed-point solves and no enumeration, and there are at most $2^{|Z(x^*)|}$ finite fixed points. Finally, every orbit positive on the support of $y_{\max}$ converges to it when it is stable, and every orbit positive on a growth walk of its zero set is unbounded when it is not.

## Model

Each vertex $v$ of a finite directed multigraph has a floor $\ell_v\ge0$, and each edge $e:u\to v$ carries a map $f_e:[0,\infty)\to[0,\infty)$ that is continuous, concave and nondecreasing. Concavity already gives continuity on $(0,\infty)$; continuity at $0$ is an assumption, since $f(0)=0$ and $f=1$ on $(0,\infty)$ is concave and nondecreasing. Extend each map to $[0,\infty]$ by its limit at infinity. The Bellman operator is

$$
B(x)_v=\max\Bigl(\ell_v,\ \max_{e:u\to v}f_e(x_u)\Bigr),
$$

and $x^*$ is its least fixed point, the least lax majorant of the floors. A **lax section** is a family $y\in[0,\infty]^V$ with $B(y)\le y$, and a **finite fixed point** is a fixed point with every coordinate finite. An edge is **tight** at $y$ when $f_e(y_u)=y_v$. The **holonomy** $h_W$ of a closed walk $W$ with base $b$ is the composite of its edge maps from $b$ around to $b$, again continuous, concave and nondecreasing. $Z(y)=\{v:y_v=0\}$ is the **zero set** and $\operatorname{supp}y$ its complement.

An edge **fixes 0** when $f_e(0)=0$. Its **gain** is then $g_e=\lim_{t\to0^+}f_e(t)/t\in[0,\infty]$, its right slope at $0$. The **gain** of a closed walk of such edges is the product of their gains, with $0\cdot\infty=0$. An edge is **linear near 0** when $f_e(t)=g_et$ on some $[0,\varepsilon]$. A closed walk $W$ in $Z(y)$ is **activating** for $y$ when $h_W$ has a positive fixed point $p$ and is not the identity on $[0,p]$. For $p\in[0,\infty]$ and a vertex $b$, $G_b(p)$ is the **raised majorant**: the least lax section with value at least $p$ at $b$.

The following facts are used throughout.

- **(F0)** Composites of continuous concave nondecreasing self-maps of $[0,\infty)$ are of the same kind. For such $h$, the set $\{t>0:h(t)>t\}$ is an initial segment of $(0,\infty)$. A map vanishing at one positive input vanishes identically, so a map other than the zero map sends positive values to positive values. If $f(0)=0$, then $f(t)/t$ is nonincreasing, so the gain exists, $f(t)\le g_ft$ for all $t$, and the gain of a map other than the zero map is positive. The gain of a closed walk of edges fixing $0$ is the right slope of its holonomy at $0$. If $h(0)=0$ and $h(p)=p>0$, then $h\ge\mathrm{id}$ on $[0,p]$, because $h$ lies above its chord.
- **(F1)** If a closed walk $W$ at $b$ has $h_W(p)\ge p$, then $G_b(p)$ is a fixed point. Write $y=G_b(p)$. Laxity along $W$ gives $B(y)_b\ge h_W(y_b)\ge h_W(p)\ge p$, so the raised floor is not needed.
- **(F2)** Joins of fixed points are fixed points, and joins of lower data give joins of least lax majorants. Every fixed point is the least lax majorant of the floors joined with its own values at the vertices of its tight closed walks (holonomy generation). Hence $y=x^*\vee\bigvee_bG_b(y_b)$ over those vertices.

## The hypothesis

**(NR) at a finite fixed point $w$.** No closed walk $W$ tight at $w$ with base $b$ and $w_b>0$ has $h_W=\mathrm{id}$ on $[0,w_b]$.

**(NR0).** No simple cycle of edges that fix $0$ and are linear near $0$ has gain product exactly $1$.

**Lemma 0 (linear factors).**

1. If $g\circ f=\mathrm{id}$ on $[0,p]$, $p>0$, for continuous concave nondecreasing $f,g$, then $f(t)=\lambda t$ on $[0,p]$ and $g(s)=s/\lambda$ on $[0,\lambda p]$ for some $\lambda>0$.
2. NR0 implies NR at every finite fixed point.
3. Under NR0, a closed walk in the zero set of a lax section whose holonomy is the identity near $0$ contains a simple cycle of gain above one.

*Proof.* (1) If $f(0)>0$, then $g$ vanishes at a positive input and is the zero map, which is impossible. So $f(0)=g(0)=0$ and $f>0$ on $(0,p]$. For $t\in(0,p]$, $1=\frac{g(f(t))}{f(t)}\cdot\frac{f(t)}{t}$. Both factors are positive and nonincreasing in $t$, by (F0) and because $f$ is nondecreasing, so both are constant.

(2) Let $W$ be tight at $w$ with $w_b>0$ and $h_W=\mathrm{id}$ on $[0,w_b]$. Applying (1) edge by edge, after rescaling, shows that every edge $e:u\to v$ of $W$ is linear on $[0,w_u]$ with positive gain. Every closed walk contains a simple cycle $C$ made of consecutive edges. Its edges are tight and linear on the relevant intervals, and its values are positive, so $h_C(t)=\operatorname{gain}(C)\,t$ on $[0,w_c]$ and $h_C(w_c)=w_c>0$. Then $\operatorname{gain}(C)=1$, against NR0.

(3) By (1), every edge of the walk is linear near $0$ and the gains multiply to one around it. The walk decomposes into simple cycles whose gains multiply to one, and none has gain exactly one by NR0. $\square$

NR0 is decided exactly from rational gains. On each strongly connected component of the edges that fix $0$ and are linear near $0$, multiplicative Bellman–Ford decides whether the largest cycle product is below one, above one or exactly one, and the same test on reciprocal gains does this for the smallest. A product exactly one at the top or the bottom violates NR0. Only a component with products on both sides of one needs a search over its simple cycles. The PL loop $\min(x,\,x/2+1/2)$ violates NR0. With floor $0$, every point of $[0,1]$ is a fixed point.

## Multipliers and the zero set

At a tight closed walk $W$ with base $b$, the **multiplier** is the left derivative $D^-h_W(y_b)$ when $y_b>0$. When $y_b=0$ it is the right derivative at $0$, because deviations at a zero value are nonnegative. By the chain rule for one-sided derivatives, it is the product of the left slopes $D^-f_e(y_u)$ along $W$, with right slopes at zero values. For differentiable maps it is the derivative.

**Lemma S2 (multiplier bound).** Let $y$ be a finite lax section.

1. On an edge $e:u\to v$ with $y_u>0$, $D^-f_e(y_u)\le(f_e(y_u)-f_e(0))/y_u\le y_v/y_u$.
2. If $W$ is tight at a fixed point $y$ with base value $p=y_b>0$, then $D^-h_W(p)\le1-h_W(0)/p$. Equality $D^-h_W(p)=1$ holds exactly when $h_W=\mathrm{id}$ on $[0,p]$. So under NR at $y$ the multiplier is below one.
3. Every closed walk through positive values, tight or not, has left-slope product at most one. Equality holds only for a tight walk whose holonomy is the identity on $[0,y_b]$.

*Proof.* (1) The left derivative of a concave map at $y_u$ is at most the slope of any chord ending there, in particular the chord from $0$. Then use $f_e(0)\ge0$ and laxity. (2) The same bound for $h_W$, with $h_W(p)=p$, gives the inequality. If $D^-h_W(p)=1$, then $h_W(0)=0$, and the left derivative at $p$ equals the chord slope $s$ from $0$. For $t\in(0,p)$, $(h(p)-h(t))/(p-t)\ge D^-h(p)=s$ gives $h(t)\le h(0)+st$. Concavity gives $h(t)\ge h(0)+st$. So $h$ is affine on $[0,p]$, here the identity. (3) The bounds of (1) multiply to one around the walk. Equality forces each edge to fix $0$, to be tight, and to have left slope equal to its chord slope, hence to be linear on $[0,y_u]$. Then the holonomy is linear with slope one on $[0,y_b]$. $\square$

The Möbius version of (2) is formalized with the inequality ([`le_one_sub_div_of_hasDerivAt`](../../../Maths/Recursion/ConcaveMultiplier.lean)). The equality case above replaces the Möbius computation of `IsNonnegMobius.deriv_mobius_eq_one_iff`.

**Lemma 2 (zero-set structure).** Let $y$ be a finite lax section.

1. Every edge into $Z(y)$ is tight, since its value is at most $0$.
2. An edge from a positive value into $Z(y)$ is the zero map, by (F0).
3. Every edge inside $Z(y)$ fixes $0$, and its right slope at $0$ is its gain. Every closed walk inside $Z(y)$ is tight.
4. Let $y$ be a fixed point. A tight closed walk lies in $Z(y)$, and then its multiplier is its gain; or it lies in $\operatorname{supp}y$, and then its multiplier is below one under NR, by S2; or it contains an edge from $\operatorname{supp}y$ into $Z(y)$, a zero map, and its multiplier is $0$.

A tight closed walk can pass through a zero value without fixing $0$ edge by edge. The map $x\mapsto x+1$ followed by the zero map makes $(0,1)$ a fixed point with both edges tight and multiplier $0$.

## Stability

A finite fixed point $y$ of $x\leftarrow B(x)$ is **stable** when every neighborhood of $y$ contains a neighborhood whose orbits stay in it, and **unstable** otherwise. It is **asymptotically stable** when it is stable and attracts a neighborhood. It is **exponentially stable** when it is stable and there are a neighborhood $N$, $C>0$ and $\rho<1$ with $|B^t(x)-y|\le C\rho^t$ for $x\in N$. Maps with infinite slope at $0$, such as $\sqrt x$, rule out the Lipschitz form $C\rho^t|x-y|$, but not this one.

**Proposition S1 (linearization, differentiable case).** Let $y$ be a finite fixed point, and let every edge tight at $y$ be differentiable at $y_u$, with a finite right derivative when $y_u=0$. If every tight closed walk has multiplier below one, $y$ is exponentially stable. If one has multiplier above one, $y$ is unstable.

*Proof.* This is Proposition 1 of the [stability note](stable-equilibrium.md). Its proof uses only differentiability of the tight edges at the point and continuity of the others. $\square$

**Proposition 3′ (stability from the zero set).** Let $y$ be a finite fixed point.

1. If some closed walk $K$ in $Z(y)$ has gain above one, $y$ is unstable. Let $b$ be its base, $L$ its length, and $p\in(0,\infty]$ the positive fixed point of $h_K$, or $\infty$ if there is none. Then $B^{kL}(y+\delta\mathbf 1_b)_b\ge h_K^k(\delta)$, which tends to $p$ for every $\delta\in(0,p)$.
2. Assume NR at $y$, and that no closed walk in $Z(y)$ has a holonomy equal to the identity near $0$. By Lemma 0(3), NR0 gives the second condition when every gain in $Z(y)$ is at most one. If every closed walk in $Z(y)$ has gain at most one, $y$ is asymptotically stable.
3. If moreover every such gain is below one, and every edge whose source lies in $Z(y)$ is Hölder at $0$, meaning $f_e(t)-f_e(0)\le Ct^\alpha$ near $0$ for some $\alpha>0$, then $y$ is exponentially stable. Here NR serves only to give, by S2, that every tight closed walk through positive values has left-slope product below one, and that condition can replace it. Every family in the vocabulary below is Hölder at $0$.
4. If the largest gain in $Z(y)$ is exactly one, $y$ is not exponentially stable. Perturbations at the base of a gain-one walk decay more slowly than every geometric sequence, like $1/(ct)$ when its holonomy is $t-ct^2+o(t^2)$ with $c>0$.

*Proof.* **The zero set evolves alone.** Floors on $Z(y)$ are $0$, and edges from $\operatorname{supp}y$ into $Z(y)$ are zero maps (Lemma 2). So for every $x$, the coordinates of $B(x)$ on $Z=Z(y)$ depend only on $x|_Z$, through $F(d)_v=\max_{e:u\to v,\,u\in Z}f_e(d_u)$, or $0$ if there is no such edge. $F$ is monotone and continuous with $F(0)=0$, and its maps fix $0$ with $f_e(t)\le g_et$.

(1) By monotonicity $F^{kL}(\delta\mathbf 1_b)_b\ge h_K^k(\delta)$. By (F0), $h_K>\mathrm{id}$ on $(0,p)$, so the iterates increase to $p$.

(2) *The zero set.* Let $Z'$ be the edges inside $Z$ other than zero maps. On a strongly connected component of $Z'$, gains are finite, since an infinite gain would lie on a closed walk of infinite gain. All cycle products there are at most one, so there are weights $w>0$ with $g_ew_u\le w_v$, and $F$ does not expand $\max_v d_v/w_v$ on the component. The edges between components are continuous with value $0$ at $0$, and the components are ordered acyclically. Induction along that order gives a modulus $\omega$, with $\omega(r)\to0$ as $r\to0$, such that $\sup_t|F^t(d)|\le\omega(|d|)$. For attraction, let $m_t=\sup_{s\ge t}F^s(d)$ coordinatewise, which decreases to some $m$. Since $F(m_t)\ge\sup_{s\ge t}F^{s+1}(d)=m_{t+1}$, continuity gives $m\le F(m)$. If $m\ne0$, pick $v$ with $m_v>0$ and an edge $u\to v$ in $Z$ with $m_v\le f_e(m_u)$, so $m_u>0$. Repeating this closes a closed walk $W$ in $Z$ with base $c$ and $h_W(m_c)\ge m_c>0$. Its gain is at most one, so $h_W(t)\le t$. Hence $h_W(m_c)=m_c$, and by (F0) $h_W=\mathrm{id}$ on $[0,m_c]$, which is excluded. So $F^t(d)\to0$.

*The support.* Near $y$, only tight edges and tight floors attain the maxima on $P=\operatorname{supp}y$. For a tight edge inside $P$, $|f_e(y_u+\delta)-f_e(y_u)|\le(D^-f_e(y_u)+\eta)|\delta|$ for small $|\delta|$, because the left derivative is left-continuous and dominates the right one. By S2 and NR, every tight closed walk inside $P$ has left-slope product below one. So the max-times spectral radius of these slopes is below one, and there are weights $w>0$ and $\rho<1$ with $(D^-f_e(y_u)+\eta)w_u\le\rho w_v$. A tight floor bounds deviations from below, and tight edges from $Z$ into $P$ contribute $f_e(d_u)-f_e(0)$, which tends to $0$ with $d_u$. So $\|d_P(t+1)\|_w\le\max(\rho\|d_P(t)\|_w,\kappa(|d_Z(t)|))$ with $\kappa(r)\to0$ as $r\to0$. Together with the zero set this gives stability and attraction.

(3) With gains below one, the weights give a contraction factor $\rho_0<1$ on each component of $Z'$. A Hölder edge turns a geometric bound $C\rho^t$ into $C'\rho^{\alpha t}$, and there are at most $n$ components in a chain. So $d_Z$, and then $d_P$, decay geometrically.

(4) Let $W$ have gain one, length $L$ and base $b$. Then $h_W(t)/t\to1$. Given $\rho<1$, choose $\rho'\in(\rho^L,1)$ and $t_0>0$ with $h_W(t)\ge\rho't$ on $(0,t_0]$. Then $F^{kL}(\delta\mathbf 1_b)_b\ge h_W^k(\delta)\ge\rho'^k\delta$, which is not $O(\rho^{kL})$. If $h_W(t)=t-ct^2+o(t^2)$, then $1/h_W^k(\delta)=ck+O(\log k)$. $\square$

The stability note calls the gain-one case *degenerate*. Proposition 3′ shows that such a point is asymptotically stable but not exponentially stable. Without the Hölder condition, (3) fails. Take a loop $x\mapsto x/2$ at $u$ and an edge from $u$ to $v$ with $f(t)=1/\log(1/t)$ near $0$. Every zero-set gain is $1/2$, yet a perturbation $\delta$ at $u$ gives $v$ the value $1/(t\log2+\log(1/\delta))$ after $t+1$ steps.

**Corollary 4 (multipliers are read off the zero set).** Assume NR at a finite fixed point $y$. The largest multiplier over the tight closed walks of $y$ is above one, exactly one, or below one, exactly as the largest gain over the closed walks in $Z(y)$ is. An infinite gain counts as above one. In particular, the multiplier class of Proposition S1 and the zero-set class of Proposition 3′ agree.

*Proof.* By Lemma 2(3) every closed walk in $Z(y)$ is tight, with multiplier equal to its gain. By Lemma 2(4) the other tight closed walks have multiplier below one. $\square$

## Selection

**Theorem C (order-theoretic core).** Let $w$ be a finite fixed point satisfying NR, and let $y\in[0,\infty]^V$ be a lax section whose zero set contains no activating closed walk. Then $w\le y$.

*Proof.* By holonomy generation, $w$ is the least lax majorant of $\ell$ joined with $w_b\mathbf 1_b$ over the vertices $b$ of closed walks tight at $w$. Since $y$ is a lax section above $\ell$, it suffices to show $w_b\le y_b$ at each such $b$. Let $W$ be a tight closed walk at $b$ and put $p=w_b$, so $h_W(p)=p$, while laxity gives $h_W(y_b)\le y_b$. If $p=0$ there is nothing to show. If $y_b>0$, then [`le_of_le_apply_of_apply_le_of_not_eqOn`](../../../Maths/Recursion/ConcaveCrossing.lean) gives $p\le y_b$, unless $h_W=\mathrm{id}$ on $[0,p]$, which NR excludes. If $y_b=0<p$, follow $W$ backwards. Its last edge $u\to b$ has $f_e(w_u)=p>0$, so it is not the zero map, and $f_e(y_u)\le y_b=0$. By [`eq_zero_of_apply_eq_zero`](../../../Maths/Recursion/ConcaveCrossing.lean), $y_u=0$, and then $w_u>0$, because $f_e(0)\le y_b=0<f_e(w_u)$. Induction around $W$ puts it inside $Z(y)$, where its holonomy fixes $0$, has the positive fixed point $p$, and is not the identity on $[0,p]$ by NR. So $W$ is activating, a contradiction. $\square$

**Theorem S3 (selection).** Assume NR at every finite fixed point, which NR0 guarantees, and that $x^*$ is finite. By Theorem T below, a greatest finite fixed point $y_{\max}$ then exists.

1. A finite fixed point whose zero set contains no closed walk of gain above one equals $y_{\max}$. So at most one finite fixed point has no such walk.
2. Every finite fixed point other than $y_{\max}$ is unstable, robustly as in Proposition 3′(1).
3. Under NR0, $y_{\max}$ is exponentially stable when every closed walk in $Z(y_{\max})$ has gain below one, given Hölder edge maps. It is asymptotically but not exponentially stable when the largest gain is exactly one, and unstable when some gain exceeds one.

*Proof.* (1) An activating walk has gain above one. Its holonomy $h$ fixes $0$ and has $h\ge\mathrm{id}$ on $[0,p]$, with $h(t_0)>t_0$ somewhere, since $h$ is not the identity there. Because $h(t)/t$ is nonincreasing, the gain is at least $h(t_0)/t_0>1$. So the zero set of such a $y$ has no activating walk, and Theorem C gives $w\le y$ for every finite fixed point $w$. (2) By (1), every other finite fixed point has a zero-set closed walk of gain above one, so Proposition 3′(1) applies. (3) This is Proposition 3′. $\square$

Among possibly exponentially many operating points, at most one can therefore be observed as a stable state. A fixed point that leaves a growth walk at zero is unstable whenever that walk could invade. The greatest one is unstable only when its own zero set holds a growth walk.

**Remark (bounded coordinates).** Theorem S3 concerns finite fixed points. On an interval bounded above, such as a probability in $[0,1]$ mapped to $[0,\infty]$ by the odds chart, the top of the interval is a legitimate value, and the top can be the stable state. For Möbius endorsement networks, Theorem C of the [trust-state note](../../WebOfTrust/algorithms/trust-states.md) proves selection over all fixed points, top values included. The stable state is the activated state $y_{\mathrm{act}}=x^*\vee\bigvee_KA_K$, joined over all activation generators, finite or not. It equals $y_{\max}$ exactly when no activation reaches the top. When some growth walk in $Z(y_{\max})$ activates to the top, $y_{\max}$ is unstable and the stable state is $y_{\mathrm{act}}$, with top coordinates. Theorem G(2) below is this case, seen in $[0,\infty)$ coordinates.

## Computing $y_{\max}$: Theorem T

Let $E_0(Z)$ be the edges other than zero maps with both ends in $Z(x^*)$; they fix $0$ by Lemma 2. An **activation component** is a strongly connected component $K$ of $E_0(Z)$ that contains a closed walk of gain above one. Such a walk is a **growth walk**.

**Theorem T (generators).** Assume NR at every finite fixed point and $x^*$ finite.

1. For every activation component $K$, there is a least lax section $A_K$ that is positive somewhere on $K$. It is a fixed point, positive on all of $K$. For every growth walk $C$ in $K$ with base $c$, and every $s>0$ with $h_C(s)>s$, $A_K=G_c(s)$. Also $A_K=G_c(s)$ for every $s\in(0,(A_K)_c]$.
2. Every finite fixed point $y$ equals $x^*\vee\bigvee\{A_K: A_K\text{ finite},\ A_K\le y\}$, and $A_K\le y$ exactly when $y$ is positive somewhere on $K$.
3. Every such join is a finite fixed point. The finite fixed points correspond one to one with the downsets of the finite generators. These are ordered by $A_{K'}\le A_K$ exactly when $K'$ is reachable from $K$ in $E_0(Z)$. So the finite fixed points form a distributive lattice with at most $2^k\le2^{|Z(x^*)|}$ elements, where $k$ is the number of finite generators.
4. $y_{\max}=x^*\vee\bigvee_{A_K\text{ finite}}A_K$ is the greatest finite fixed point.

*Proof.* (1) Since the gain of $C$ is the right slope of $h_C$ at $0$, some $s>0$ has $h_C(s)>s$. Fix one and put $z=G_c(s)$. It is a fixed point by (F1) and positive on $K$, because maps other than the zero map carry positive values to positive values. Let $y$ be a lax section with $y_v>0$ for some $v\in K$. Then $y>0$ on $K$, by strong connectivity. If $y_c<s$, then $h_C(y_c)>y_c$, because $\{h_C>\mathrm{id}\}$ is an initial segment ([`lt_apply_of_le_of_lt_apply`](../../../Maths/Recursion/ConcaveCrossing.lean)). That contradicts laxity, so $y_c\ge s$ and $y\ge z$. Hence $z$ is the least lax section positive on $K$, independently of $C$, $c$ and $s$. For $s'\in(0,(A_K)_c]$, $G_c(s')\le A_K$ since $A_K$ is lax with value at least $s'$ at $c$, and $G_c(s')\ge A_K$ since it is lax and positive at $c$.

(2) By (F2), $y=x^*\vee\bigvee_bG_b(y_b)$ over the vertices $b$ of closed walks tight at $y$. Take such a $b$, rotate a tight closed walk $W$ to start at $b$, and put $p=y_b$. If $p\le x^*_b$, then $G_b(p)=x^*$. If $x^*_b>0$, then $h_W(p)=p$, $h_W(x^*_b)\le x^*_b$ and NR give $p\le x^*_b$ by `le_of_le_apply_of_apply_le_of_not_eqOn`. If $x^*_b=0<p$, the backward induction of Theorem C, applied to the lax section $x^*$, puts $W$ inside $Z(x^*)$. Its edges are tight with positive values, so they are not zero maps, and $W$ lies in one component $K$ of $E_0(Z)$. By NR and the proof of S3(1), $W$ is a growth walk, so $K$ is an activation component, and $h_W>\mathrm{id}$ on $(0,p)$. Laxity of $A_K$ at $b$ gives $(A_K)_b\ge p$, so $G_b(p)=A_K$ by (1), and $A_K\le y$ is finite. For the equivalence, $A_K\le y$ forces $y>0$ on $K$, and conversely by (1).

(3) Joins of fixed points are fixed points. By (2), $A_{K'}$ lies below $x^*\vee\bigvee_{K\in S}A_K$ exactly when some $A_K$, $K\in S$, is positive somewhere on $K'$, because $x^*$ vanishes on $K'$. Write $A_K=G_c(s)=x^*\vee K(s)$, where $K(s)_v$ is the supremum over walks $c\to v$ of the seed transported along them. A vertex of $Z(x^*)$ is positive in $K(s)$ exactly when it is reached from $K$ along $E_0(Z)$: a walk from $K$ that passed through $\operatorname{supp}x^*$, or through a zero map, and still delivered a positive value would make $x^*$ positive at its end. So $A_{K'}\le A_K$ exactly when $K'$ is reachable from $K$, the generators below the join form the downset generated by $S$, and every finite fixed point arises in this way by (2). Every element is a join of join-prime elements: if $A_K\le y\vee y'$, then $y$ or $y'$ is positive on $K$. So the lattice is distributive. Its size is at most the number of subsets of the finite generators, and there is at most one generator per vertex of $Z(x^*)$. (4) follows from (2) and (3). $\square$

So $y_{\max}$ costs one least-fixed-point solve for $x^*$, plus one solve with a single raised floor per activation component. The seed needs no threshold. The Möbius generator was raised to the explicit fixed point $(\alpha-\delta)/\gamma$ of its holonomy. Here any seed with $h_C(s)>s$ works, and halving $s$ finds one, because $h_C(s)/s$ increases to the gain as $s\to0$.

## Global behaviour: Theorem G

**Theorem G.** Assume NR0 and $x^*$ finite.

1. If every closed walk in $Z(y_{\max})$ has gain at most one, every orbit from a finite $x_0$ that is positive on every activation component with a finite generator converges to $y_{\max}$. This holds in particular when $x_0$ is positive on $\operatorname{supp}y_{\max}$.
2. If some growth walk $C$ lies in $Z(y_{\max})$, every orbit from an $x_0$ positive at a vertex of $C$ is unbounded.

*Proof.* (1) *Upper bound.* The coordinates on $Z=Z(y_{\max})$ evolve alone under $F$, as in Proposition 3′. They are bounded, and they tend to $0$ by the limsup argument there, which by Lemma 0(3) needs only NR0 and gains at most one. Fix $T$ with $x_t|_Z$ small for $t\ge T$, and $\lambda\ge2$ with $x_T\le\lambda y_{\max}$ on $P=\operatorname{supp}y_{\max}$. A concave map with $f(0)\ge0$ has $f(\lambda t)\le\lambda f(t)$ for $\lambda\ge1$. Edges from $Z$ into $P$ give at most $f_e(0)+o(1)\le y_v+o(1)\le\lambda y_v$. So $x_t\le\lambda y_{\max}$ on $P$ for $t\ge T$. As before, $m=\limsup x_t$ satisfies $m\le B(m)$, with $m|_Z=0$ and $m\le\lambda y_{\max}$. Its orbit increases to a finite fixed point, which lies below $y_{\max}$ by Theorem T. So $m\le y_{\max}$.

*Lower bound.* Let $x_0>0$ on every finite activation component $K$. Every vertex of $K$ has an incoming edge from $K$ that is not a zero map, so $x_t>0$ on $K$ for all $t$. A growth walk splits into simple cycles whose gains multiply to its gain, so $K$ contains a simple cycle $C_K=(c_0,\ldots,c_L=c_0)$ of gain above one. Take $s\le(A_K)_{c_0}$ so small that $h_{C_K}(s)>s$. Put $q_{c_i}$ equal to $s$ transported along $C_K$ to $c_i$, and $q=0$ elsewhere, choosing $s$ so small that $q\le x_1$ for every $K$. Then $q\vee\ell\le x_1$ and $B(q\vee\ell)\ge q\vee\ell$. So $B^t(q\vee\ell)$ increases to the least fixed point above $q\vee\ell$. That fixed point is at least $x^*\vee\bigvee A_K=y_{\max}$, being positive on each $K$, and at most $y_{\max}$, which lies above $q\vee\ell$. Hence $\liminf x_t\ge y_{\max}$.

(2) Take that vertex of $C$ as its base $b$, let $L$ be the length of $C$, and take $s\le(x_0)_b$ so small that $h_C(s)>s$. Put $M=\sup_tB^t(s\mathbf 1_b)$, and suppose it is finite. $B$ commutes with suprema of bounded families, because each $f_e$ is continuous and nondecreasing. So $B(M)=\sup_{t\ge1}B^t(s\mathbf 1_b)$, which is at least $s\mathbf 1_b$, since $B^L(s\mathbf 1_b)_b\ge h_C(s)>s$. Hence $B(M)=M$, a finite fixed point positive at $b\in Z(y_{\max})$, against Theorem T. So the orbit of $s\mathbf 1_b$ is unbounded, and $x_t\ge B^t(s\mathbf 1_b)$. $\square$

Positivity at a single vertex of a component does not suffice in (1). On the two-cycle $u\rightleftarrows v$ with both maps $2x/(1+x)$, $y_{\max}=(1,1)$, but the orbit from $(1/2,0)$ alternates and approaches the period-two orbit $\{(1,0),(0,1)\}$.

## The nonsmooth case, and why NR is needed

Nothing above uses derivatives beyond one-sided ones. At a positive value, the bound of S2 and the contraction of Proposition 3′ use left slopes, which dominate right slopes. At a zero value only right slopes at $0$, the gains, enter. A PL edge may therefore have a kink exactly at the fixed point, and the checker plants such points.

NR cannot be dropped. With floor $1$, the loop $\min(x,\,x/2+1/2)$ has the unique fixed point $1$. Its tight loop has left slope $1$ there, so the multiplier test reports $1$, and the zero set is empty. Yet the point is exponentially stable: the floor absorbs downward perturbations and the right slope $1/2$ contracts upward ones. So "every multiplier below one" is not necessary for stability once NR fails. With floor $0$, the same loop has every point of $[0,1]$ as a fixed point. A positive point has an empty zero set, but none is asymptotically stable, so the zero-set test is not sufficient either. Both networks violate NR and NR0.

## The Möbius proof and its replacements

| Step in the Möbius proof | Replacement for concave maps |
| --- | --- |
| Theorem A of the [fixed-level note](mobius-fixed-levels.md): which holonomy fixed points occur above $x^*$ | Not needed. Theorem T compares directly with the least lax section positive on a component |
| Activation threshold: a lax section positive on $K$ lies above $G_K^+$, at the explicit level $(\alpha-\delta)/\gamma$ | The positive set of $h-\mathrm{id}$ is an initial segment (`lt_apply_of_le_of_lt_apply`), and a positive pre-fixed point lies above every post-fixed point of a holonomy that is not the identity (`le_of_le_apply_of_apply_le_of_not_eqOn`) |
| A nonnegative Möbius map vanishing at a positive point is the zero map | `eq_zero_of_apply_eq_zero` |
| Activating walk: walk label with $P_{10}>0$ and $P_{00}>P_{11}$ | Holonomy with a positive fixed point $p$, not the identity on $[0,p]$ |
| No live ray | NR, implied by the graph condition NR0 (Lemma 0) |
| `deriv_mobius_le`, `deriv_mobius_eq_one_iff` | `le_one_sub_div_of_hasDerivAt` and the tangent-equals-chord step of Lemma S2, with left derivatives |
| Corollary 3: class from the zero set, via rays | Corollary 4, via NR |
| Degenerate class | Asymptotically, not exponentially, stable (Proposition 3′) |
| Generators by one solve at an explicit holonomy fixed point | Seeded raised majorants with any seed below it, certified by $h_C(s)>s$ |
| Exact surd arithmetic for every value | Exact zero sets, gains and classes; positive values certified numerically |

## Algorithm and complexity

1. Check NR0 exactly. If it fails, report a witness cycle and make no selection claim.
2. Compute $Z(x^*)$ combinatorially. It is the set of vertices not reached, along edges other than zero maps, from a positive floor or from the target of an edge with $f_e(0)>0$.
3. Compute $x^*$ by the policy iteration of the [least-fixed-point note](max-coupled-networks.md). The evaluation of a policy takes, on each new cycle, the least fixed point of its composite above the current base value. That value is $\infty$ exactly when the product of the asymptotic slopes along the cycle is at least one, an exact test. Otherwise it is bracketed by doubling, narrowed by bisection, and refined by Newton's method from the right with left derivatives, which is monotone for concave maps. A policy cycle is a simple cycle. If its composite were the identity on an interval $[a,b]$, concavity with a nonnegative value at $0$ would make it the identity on $[0,b]$, and Lemma 0(1) would make its edges linear near $0$ with gain product one, against NR0. So under NR0 it has at most two fixed points in $[0,\infty)$, and the termination argument of that note applies. If $x^*$ is infinite somewhere, report that there is no finite fixed point.
4. Find the activation components: the strongly connected components of $E_0(Z)$ with a growth walk. An infinite gain on an edge inside a component gives one at once. Otherwise exact multiplicative Bellman–Ford on the rational gains returns a predecessor cycle of product above one.
5. For each component, halve $s$ from $1$ until $h_C(s)\ge s(1+\min(g-1,1)/2)$, where $g$ is the gain of the growth walk, and solve with the floor of its base raised to $s$. The result is $A_K$, finite or not.
6. $y_{\max}$ is the join of $x^*$ with the finite $A_K$. $Z(y_{\max})$ is $Z(x^*)$ minus the vertices reached in $E_0(Z)$ from finite components.
7. **Zero-set test.** Run the exact multiplicative Bellman–Ford of the [stability note](stable-equilibrium.md) on the gains of the edges inside $Z(y_{\max})$, with its critical-subgraph test for a product exactly one, after handling infinite gains as in step 4. This gives the class of $y_{\max}$ and a witness closed walk with its exact gain.
8. **Multiplier test**, as a numerical cross-check: tight edges with left slopes at positive values and exact gains at zero values, by Corollary 4.
9. Optionally, list the finite fixed points as the joins over downsets of the finite generators, with polynomial delay, each classified by the zero-set test.

Everything except positive values is exact: NR0, zero sets, activation components, gains, finiteness, and the classes. Positive values are computed in 50-digit decimals with fixed tolerances, all relative to $\max(1,|x|)$:

- a policy switches only on an improvement above $10^{-42}$;
- cycle roots are refined until the Newton step is below $10^{-45}$;
- every reported fixed point ($x^*$, each finite $A_K$, $y_{\max}$) must have Bellman residual $|B(x)-x|$ at most $10^{-40}$, or the solver stops with an error;
- the decimal zero sets must equal the combinatorial ones;
- in the multiplier test, an edge is tight within $10^{-35}$, and products within $10^{-30}$ of one count as one;
- two computed fixed points are the same within $10^{-30}$.

The exact zero set identifies the computed point. By Theorem T(2), the only finite fixed point with zero set $Z(x^*)$ is $x^*$, and the only one with zero set $Z(y_{\max})$ is $y_{\max}$, so only the digits of the positive values are approximate. The residual is not an interval enclosure. The error of a positive value is about the residual divided by $1-\mu$, where $\mu$ is the largest multiplier of a tight closed walk through positive values. By Lemma S2, $\mu\le1-h(0)/p$.

NR0 and the zero-set test take $O(nm)$ exact operations, except that NR0 searches simple cycles in a component whose cycle products lie on both sides of one. There are at most $|Z(x^*)|+1$ solves, each a policy iteration with $O(n+m)$ map evaluations per round plus root finding on new cycles. As in the least-fixed-point note, only an exponential bound on the number of rounds is known. Listing all finite fixed points is optional and can take exponential time; for Möbius networks, counting them is #P-hard.

## Examples

**Two regions.** A north pair of patches exchanges $3(\sqrt{x+1}-1)$, with gain $3/2$, and the Hill map $6\sqrt x/(\sqrt2+\sqrt x)$, with infinite gain. A south pair exchanges $4(1-e^{-x/2})$, with gain $2$, and $\tfrac32\log(1+x)$, with gain $3/2$. A weak Möbius step $(x/4)/(x+1)$ leads from north to south. Floors are $0$. There are three finite fixed points.

| Fixed point | $n_1,n_2,s_1,s_2$ | Class | Witness |
| --- | --- | --- | --- |
| extinction | $0,0,0,0$ | unstable | north loop, gain $\infty$ |
| south only | $0,0,1.837340,2.403802$ | unstable | north loop, gain $\infty$ |
| both (greatest) | $3.366652,3.268960,1.837340,2.403802$ | exponentially stable | |

**Runaway.** The same regions with a fifth patch whose only map is $x\mapsto2x$. Its generator is infinite, and $y_{\max}$ is still the third row with $0$ appended. Its zero set holds the loop of gain $2$, so there is no stable finite equilibrium.

**Gain exactly one.** A loop $\log(1+x)$ with floor $0$ has the single fixed point $0$. It is asymptotically stable but not exponentially stable, and a perturbation decays like $2/t$. In a second network, a patch with floor $1$ and loop $2(1-e^{-x})+1/2$ sits at $2.299352$, beside a dormant loop $x/(1+x)$. The greatest finite fixed point equals the least, $(2.299352,0)$, and is asymptotically stable with decay $1/t$.

**Kinks.** Two patches exchange $\min(x/2+1/2,\,x/8+7/8)$ and $\min(x/2+1/2,\,x/4+3/4)$. Both have their kink at the fixed value $1$, with left slopes $1/2$ and right slopes $1/8$ and $1/4$. A third patch has the loop $\min(3x,\,x/2+1)$ and feeds the first through $\min(x/2,1/2)$. The fixed points are $(1,1,0)$, unstable through the loop of gain $3$, and $(1,1,2)$, exponentially stable.

**Identity near 0.** The loop $\min(x,\,x/2+1/2)$ with floor $1$ violates NR0, and the solver makes no selection claim (see above).

## Run the examples and checks

```sh
python3 concave_selection.py
python3 concave_selection.py network.json --limit 100
python3 concave_selection_check.py            # about 3 minutes
python3 concave_selection_check.py --quick    # about 10 s
python3 concave_selection_check.py --seed 7 --count 3000 --workers 4
```

A network is a JSON object with `edges`, optional `floors` (vertex to value, missing means $0$) and optional `vertices`. Parameters are rationals, written as integers or strings such as `"3/2"`. Each edge has `id`, `source`, `target` and one map:

| Key | Map | Conditions | Gain when $f(0)=0$ | Hölder exponent at 0 |
| --- | --- | --- | --- | --- |
| `sqrt: [a, s, b]` | $a(\sqrt{x+s^2}-s)+b$ | $a,s,b\ge0$ | $a/(2s)$; $\infty$ if $s=0$ | $1/2$ if $s=0$, else $1$ |
| `exp: [a, k, b]` | $a(1-e^{-kx})+b$ | $a,k,b\ge0$ | $ak$ | $1$ |
| `log: [a, k, b]` | $a\log(1+kx)+b$ | $a,k,b\ge0$ | $ak$ | $1$ |
| `hill: [a, K, h, b]` | $ax^h/(K^h+x^h)+b$ | $K>0$, $0<h\le1$, $a,b\ge0$ | $a/K$ if $h=1$; $\infty$ if $h<1$ | $h$ |
| `mobius: [a, b, c, d]` | $(ax+b)/(cx+d)$ | $a,b,c\ge0$, $d>0$, $ad\ge bc$ | $a/d$ | $1$ |
| `affine: [a, b]` | $ax+b$ | $a,b\ge0$ | $a$ | $1$ |
| `pl: [[a1, b1], ...]` | $\min_i(a_ix+b_i)$ | $a_i,b_i\ge0$ | $\min\{a_i:b_i=0\}$ | $1$ |
| `beverton_holt: [R, M, q]` | $Rx/(1+x/M)+q$, or $Rx+q$ if `M` is `null` | $R,q\ge0$, $M>0$ | $R$ | $1$ |

The zero-preserving variant of each family is $b=0$; for `pl`, a piece with $b_i=0$; for `beverton_holt`, $q=0$. Edges linear near $0$ are `affine` with $b=0$, `mobius` with $b=c=0$, `pl` with a piece $b_i=0$, and `beverton_holt` with $q=0$ and no capacity. Only these enter NR0. The output gives the status (`finite`, `no finite fixed point` or `NR0 fails`, the last with a witness cycle) and $x^*$. It gives each activation component with its growth walk, exact gain, certified seed and generator, or `finite: false`. For the greatest finite fixed point it gives its values, its zero set, the zero-set test with a witness closed walk and its exact gain product, and the numerical multiplier test. It then gives the stable equilibrium or `null`, the residuals, and up to `--limit` finite fixed points with their classes. Classes are `exponentially stable`, `asymptotically stable, not exponentially` and `unstable`. [Implementation](concave_selection.py), [checker](concave_selection_check.py).

The checker never uses policy iteration, generators, Bellman–Ford or the zero-set theorem to find or classify points. For each random network it enumerates every policy, a floor or one incoming edge per vertex. It solves each policy cycle's composite for all its fixed points by bracketing, cross-checked by a dense logarithmic sign scan of $h-\mathrm{id}$, and refines them by Newton's method in 50-digit decimals. It propagates along the trees, and keeps a point when its Bellman residual is at most $10^{-40}$. It classifies each point by the one-sided slope products of all simple cycles of edges tight at it, and by simulation from perturbations of relative size $10^{-40}$ in deviation coordinates, where $x=y+d$ is evaluated without cancellation, with an occasional direct simulation in decimals. It then checks the following.

- The solver's $x^*$, greatest finite fixed point, list of finite fixed points, and both tests agree with the enumeration, at every point.
- Every generator is reproduced from two other seeds in $(0,(A_K)_c]$, and $A_K\le y$ exactly when $y$ is positive on $K$.
- There are at most $2^{\#\text{finite generators}}\le2^{|Z(x^*)|}$ finite fixed points, closed under joins.
- The multiplier bound S2 holds at every base of every tight simple cycle through positive values. Lemma 2(1) holds on all simple cycles through positive values, and mixed tight cycles contain a zero map. The multiplier class equals the zero-set class (Corollary 4).
- The simulation of every point outside the gain-one class agrees with its class. Every point other than the greatest is unstable, with an activating witness: a growth walk in its zero set that is tight and positive at the greatest.
- At gain exactly one, a perturbation at the base of the gain-one walk shrinks between $2{,}500$, $10{,}000$ and $40{,}000$ sweeps, by a ratio between $1.2$ and $8$ over the last stage, with norm above $10^{-12}$. That is algebraic, not geometric, decay.
- From three random positive starts, orbits converge to the greatest point when it is stable, come closer to it between $25{,}000$ and $50{,}000$ sweeps when its largest zero-set gain is one, and diverge or keep growing when it is unstable (Theorem G).

Targeted cases cover the demonstrations and both NR counterexamples. They also cover $2\sqrt x$, with infinite gain; the zero-map closed walk; an unbounded least fixed point; the alternating two-cycle; and the $1/\log(1/t)$ edge, which decays like $1/t$ beside a $\sqrt x$ edge that decays geometrically. The random networks mix all families, weakly linked dormant saturating cycles, some uncapped and some of gain exactly one, PL networks with planted kinks at the fixed point, and Möbius networks. Networks violating NR0, or with a zero-preserving cycle gain within $6\%$ of one but not one, which simulate too slowly, are redrawn. Three broken variants must be caught: slopes taken at $0$ instead of at the point, a zero-set test that ignores gain exactly one, and the least fixed point offered instead of the greatest. One run printed:

```text
Checked in 182.9s:
  Hoelder edge (sqrt): geometric decay: 1
  NR counterexample: continuum: 1
  NR counterexample: multiplier 1, stable: 1
  alternating orbit from one positive vertex of a 2-cycle: 1
  cycle composites tangent to the identity at 0: 1060
  degenerate decay runs: 298
  demos as described: 5
  finite fixed points: 7456
  finite fixed points: exponentially stable: 3947
  finite fixed points: gain one: 298
  finite fixed points: unstable: 3211
  generators reproduced from another seed: 4510
  greatest finite fixed point = x* joined with seeded raised majorants: 4587
  greatest finite fixed point: exponentially stable: 3947
  greatest finite fixed point: gain one: 298
  greatest finite fixed point: unstable: 342
  multiplier bound S2 checked (cycle, base): 11480
  mutant caught: gain exactly one ignored: 298
  mutant caught: least fixed point offered: 1601
  mutant caught: slopes at 0: 2940
  networks: 5007
  networks with 1 finite fixed points: 2986
  networks with 2 finite fixed points: 1070
  networks with 3 finite fixed points: 147
  networks with 4+ finite fixed points: 384
  networks without a finite fixed point: 420
  networks: dormant: 1825
  networks: dormant gain one: 1
  networks: kinks: 1
  networks: log loop: 1
  networks: mixed: 1422
  networks: mobius: 326
  networks: pl: 288
  networks: plkink: 401
  networks: regions: 1
  networks: runaway: 1
  networks: smooth: 738
  networks: sqrt loop: 1
  networks: zero-map closed walk: 1
  non-Hoelder edge: decay like 1/t with every zero-set gain below one: 1
  other points with an activating witness: 2869
  policies enumerated: 201495
  random positive orbits (greatest exponentially stable): converged to the greatest: 11841
  random positive orbits (greatest gain one): slowly approaching the greatest: 894
  random positive orbits (greatest unstable): diverged: 987
  random positive orbits (greatest unstable): still growing: 39
  sign scans agreeing with bracketing: 12133
  simple cycles through positive values (all edges) checked: 14538
  simulations agreeing (decimal): 436
  simulations agreeing (deviation coordinates): 7158
  solver lists agreeing with enumeration: 4587
  tight edges at a kink: 1290
  tight simple cycles inside the zero set: 6644
  tight simple cycles through positive values: 8347
All checks passed.
```

In the output, `gain one` is the class that is asymptotically but not exponentially stable. Every gain-one point was a greatest finite fixed point, and in every network with several finite fixed points the stable one, when there was one, was the greatest. A second run with `--seed 7 --count 3000` checked 3,007 networks and 4,560 finite fixed points, also without a mismatch.

## Related work

- Hirsch and Smith's review of monotone maps ([*J. Difference Equ. Appl.* 11 (2005)](https://escholarship.org/uc/item/4tq7r9q4)), Section 6, treats continuous monotone maps of a cone that are strongly sublinear, a form of concavity, under an irreducibility condition: some iterate maps nonzero points into the interior. By Theorem 6.3 there is then, besides $0$, at most one fixed point, interior, and every nonzero orbit is unbounded, tends to $0$, or tends to it. Theorem 6.5 trades strong sublinearity for strong monotonicity, with the positive fixed points on a ray. Reducible networks, whose boundary fixed points form a lattice, are not treated. A 1996 paper of Jiang was checked only through its abstract.
- Akian, Gaubert and Nussbaum (*Trans. Amer. Math. Soc.*, 2016) give uniqueness and convergence criteria for fixed points of nonexpansive maps through their semidifferentials. Gaubert and Gunawardena's nonlinear Perron–Frobenius theorem ([2004](https://doi.org/10.1090/S0002-9947-04-03470-1)) concerns homogeneous monotone maps. Max-coupled concave networks are neither homogeneous nor irreducible in general.
- The [stability note](stable-equilibrium.md) is the Möbius case, with exact surd arithmetic, and the [fixed-level note](mobius-fixed-levels.md) lists all fixed points there, including the top.

No source checked states a selection theorem among the boundary fixed points of a reducible max-coupled concave network, the zero-set gain criterion, or the asymptotic stability of the gain-one case. These results are unreferenced in the sources checked, which is weaker than knowing they are new.

## Formalization

**Status** of [result 10](../../../RESULTS.md#result-10) of the results list, whose Möbius case is the [stability note](stable-equilibrium.md). **[Lean](../../../RESULTS.md#status-tags)**, with the declarations below, for:

- selection: a finite fixed point without activating closed walks in its zero set is the greatest finite one (Theorem C, and for Möbius maps Theorem 4 of the stability note), with the equality case of Lemma S2;
- global attraction, and unbounded orbits otherwise (Theorem G);
- instability (Theorem S3(2), Proposition 3′(1));
- Lyapunov and asymptotic stability (Proposition 3′(2));
- the degenerate class at gain exactly one, asymptotically but not exponentially stable (Proposition 3′(4) with (2));
- exponential stability for gains below one (Proposition 3′(3)), with the Hölder condition needed only on some edges, and with the support condition assumed in place of the hypothesis NR on identity composites;
- the greatest finite fixed point as the least one joined with activation generators, and at most $2^{|Z(x^*)|}$ finite fixed points (Theorem T, apart from the reachability order);
- Proposition S1 for monotone networks, which needs no concavity (Proposition 1 of the stability note).

**proof + check** for the derivation of the support condition from NR, for the reachability order of the algorithm, for the decay rate $1/(ct)$ at gain exactly one, and for the counterexample without the Hölder condition. The checks run independent strategy enumeration and simulation, which shows algebraic, not geometric, decay at gain one: 27,000 networks in scratch runs, and about 5,000 in the repository checker (the run above; a second run with `--seed 7` checked 3,007 more). The checks of the Möbius case are in the stability note.

The scalar ingredients are formalized. Composites of concave nondecreasing self-maps are again concave ([`IsConcaveMonotoneSelfMap.comp`](../../../Maths/Recursion/ConcaveCrossing.lean)). The positive set of $h-\mathrm{id}$ is an initial segment, a map vanishing at a positive input vanishes identically, and a positive pre-fixed point lies above every post-fixed point of a map that is not the identity below it ([`lt_apply_of_le_of_lt_apply`, `eq_zero_of_apply_eq_zero`, `le_of_le_apply_of_apply_le_of_not_eqOn`](../../../Maths/Recursion/ConcaveCrossing.lean)). So are the derivative bound of Lemma S2(2) for a differentiable holonomy ([`le_one_sub_div_of_hasDerivAt`](../../../Maths/Recursion/ConcaveMultiplier.lean)), holonomy generation, and closure of fixed points under joins ([`leastLaxMajorant_sup_tightCycleSeed`, `isFixedPt_bellman_sup`](../../../Maths/Multitubes/HolonomyGeneration.lean)). For Möbius networks, Theorem C and its consequence that a finite fixed point without activating closed walks is the greatest, and the only one, are formalized as well ([`IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_zeroSet`, `IsConcaveOnFinite.isGreatest_of_zeroSet`, `IsConcaveOnFinite.eq_of_zeroSet`](../../../Maths/Multitubes/MobiusSelection.lean)). Theorem C is formalized, for any transport concave on finite values, with its corollaries that a finite fixed point without activating closed walks in its zero set is the greatest finite fixed point and that two such points coincide ([`IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_eqOn_id`, `IsConcaveOnFinite.isGreatest_of_eqOn_id`, `IsConcaveOnFinite.eq_of_eqOn_id`](../../../Maths/Multitubes/ConcaveSelection.lean)); the equality case of Lemma S2 is [`deriv_eq_one_iff_eqOn_id`](../../../Maths/Recursion/ConcaveMultiplier.lean). The dynamics are formalized as well: global attraction of a finite fixed point whose zero-set slopes at zero are at most one, and unbounded orbits otherwise (Theorem G); instability of every finite fixed point that is not above all pre-fixed points, and of any point vanishing on a closed walk whose holonomy rises above the identity (Theorem S3(2), Proposition 3′(1)); Lyapunov and asymptotic stability under the slope condition (Proposition 3′(2)); and selection by slopes at zero ([`tendsto_bellman_iterate`, `exists_iSup_bellman_iterate_eq_top`, `not_isLyapunovStable_bellman_of_not_le`, `not_isLyapunovStable_bellman_of_one_lt_slopeAtZero`, `isAsymptoticallyStable_bellman`, `isGreatest_of_slopeAtZero_le_one`](../../../Maths/Multitubes/ConcaveDynamics.lean)). Theorem T is formalized apart from the reachability order: activation generators are the least pre-fixed points positive at a vertex, equal to every seeded raised majorant below them, they generate every finite fixed point with the least one, and there are at most `2^{|Z(x*)|}` finite fixed points ([`eq_leastLaxMajorant_sup_iSup_activationGenerator`, `finite_and_natCard_le`, `isGreatest_leastLaxMajorant_sup_iSup_activationGenerator`](../../../Maths/Multitubes/ConcaveGenerators.lean)). Proposition S1 is formalized as Proposition 1 of the stability note, which needs no concavity, with exponential stability in the sense above ([`Maths.IsExponentiallyStable`, `Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one`, `Maths.Transport.not_isLyapunovStable_bellman_of_one_lt_walkProd`](../../../Maths/Multitubes/Linearization.lean)). Proposition 3′(3) is formalized with the Hölder condition required only on the edges from $Z(y)$ into the support and on the edges inside $Z(y)$ of infinite gain, with the gain of a closed walk taken as the product of the gains of its edges, and with the support condition assumed in place of NR ([`Maths.Transport.IsConcaveOnFinite.isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one`](../../../Maths/Multitubes/ConcaveLinearization.lean)). Its two-sided bound on the support comes from left derivatives ([`Maths.ConcaveCrossing.exists_abs_sub_le_of_hasDerivWithinAt_Iio`](../../../Maths/Multitubes/ConcaveLinearization.lean)). Proposition 3′(4) is formalized for every closed walk in $Z(y)$ whose holonomy has slope at zero at least one ([`Maths.Transport.IsConcaveOnFinite.not_isExponentiallyStable_bellman`](../../../Maths/Multitubes/ConcaveLinearization.lean)). With (2) it gives the degenerate class: a finite fixed point whose zero-set holonomies have slopes at zero at most one, one of them exactly one, is asymptotically but not exponentially stable ([`Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_and_not_isExponentiallyStable_bellman`](../../../Maths/Multitubes/ConcaveLinearization.lean)). Not formalized are Lemma 0, Corollary 4, the walk-level form of Lemma S2 and with it the derivation of the support condition from NR, the equality in (F0) of the gain of a closed walk with the slope at zero of its holonomy, the rate $1/(ct)$ of Proposition 3′(4), and the counterexample without the Hölder condition.
