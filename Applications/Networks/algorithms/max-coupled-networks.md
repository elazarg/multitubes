# Least fixed points of max-coupled Möbius networks

Consider a network of estimators in which each one may receive its prediction over several routes. If any route can be the one that delivered, an invariant worst-case variance bound must dominate every route's prediction-update of its source's bound. A metapopulation of habitat patches with immigration has the same form when each patch's level is set by its strongest growth-and-immigration source. In both cases each vertex $v$ takes

$$
x_v=\max\Bigl(\ell_v,\;\max_{e:u\to v}T_e(x_u)\Bigr),
$$

where each edge map $T_e(y)=(a_ey+b_e)/(c_ey+d_e)$ is a nonnegative Möbius map and $\ell_v\ge0$ is a floor. The smallest invariant bound is the **least lax majorant** of the floors, which is also the least fixed point of this Bellman operator $B$. This note computes it exactly by policy iteration. Values are numbers $p+q\sqrt r$ with rational $p,q,r$, or $+\infty$ where no finite bound exists. A second pass decides whether the least fixed point is the only finite fixed point. If it is not, the pass returns a second finite fixed point as a certificate.

Each policy iteration takes $O(n+m)$ exact operations on $n$ vertices and $m$ edges. The number of iterations is finite, and exponential in the worst case: the strategy-iteration lower bound of the [Howard note](../../DiscreteEventSystems/algorithms/howard-iterations.md) gives networks of affine maps with zero floors on which the solver, from its all-floor start, makes exactly $6\cdot2^d+4$ improvements on $209d$ vertices. The randomized checks below needed at most a handful.

## Model

Edges have $a,b,c\ge0$, $d>0$ and $ad-bc\ge0$. A zero determinant gives a constant map, and a positive determinant gives a strictly increasing map. Supported inputs are general coefficients and two named forms. A Kalman prediction and update with squared gain $g$, process noise $q$ and observation noise $r$ gives $\begin{pmatrix}rg&rq\\ g&q+r\end{pmatrix}$. An outage gives $\begin{pmatrix}g&q\\0&1\end{pmatrix}$, as in the [filter index](../../RiccatiFiltering/algorithms/README.md). A Beverton–Holt step with growth $R$, capacity $M$ and stocking or immigration $q$ gives $\begin{pmatrix}R+q/M&q\\1/M&1\end{pmatrix}$, as in the [window note](../../ObstacleProblems/algorithms/concave-windows.md). A missing floor is $0$.

Values range over $[0,\infty]$. Each edge map extends continuously to $\infty$ by $T(\infty)=a/c$ when $c>0$, $T(\infty)=\infty$ when $c=0<a$, and $T(\infty)=b/d$ for a constant map. On this complete lattice $B$ is monotone, so it has a least fixed point $x^*$ by Tarski's theorem. A family $x\ge\ell$ with $T_e(x_u)\le x_v$ on every edge is a lax section, and $x^*$ is the least one ([`leastLaxMajorant_eq_lfp`](../../../Maths/Multitubes/Closure.lean)). If $x^*_v=\infty$, then no finite lax section exists. The value $x^*_v$ remains meaningful in that case: it is the supremum of the values reachable at $v$ by transporting floors along walks. A saturating edge downstream of a divergent vertex has a finite value.

## Policies and their values

A **policy** $\sigma$ chooses, at every vertex, either the floor or one incoming edge. Its operator is $B_\sigma(x)_v=\ell_v$ or $T_{\sigma(v)}(x_u)$. Since the choices are independent, $B(x)=\max_\sigma B_\sigma(x)$ pointwise. Each vertex has at most one chosen predecessor, so the policy graph is functional. Each connected component consists of trees hanging from either a floor vertex or a single closed walk. On a closed walk with base $v$, write the holonomy as $h(y)=(\alpha y+\beta)/(\gamma y+\delta)$, the product of the edge matrices in chronological order. It is again a nonnegative Möbius map.

The fixed points of $h$ in $[0,\infty)$ are the nonnegative roots of $\gamma y^2+(\delta-\alpha)y-\beta=0$. In $[0,\infty]$ the point $\infty$ is also fixed when $\gamma=0<\alpha$. If $h$ is not the identity, there are at most three fixed points, all explicit: $((\alpha-\delta)\pm\sqrt{(\alpha-\delta)^2+4\beta\gamma})/(2\gamma)$ when $\gamma>0$, $\beta/(\delta-\alpha)$ when $\gamma=0$ and $\alpha\ne\delta$, and $\infty$ when appropriate.

**Policy evaluation.** Let $x$ satisfy $x\le B_\sigma(x)$. On each closed walk of $\sigma$, set the base value to the least fixed point of $h$ in $[x_v,\infty]$. Set floor vertices to $\ell_v$, and propagate along tree edges and around the closed walk by the edge maps. The result is the least fixed point of $B_\sigma$ above $x$, written $\operatorname{val}_\sigma(x)$. Every fixed point of $B_\sigma$ is determined by its base values, which must be fixed by the holonomies. Following the closed walk from $v$ shows $x_w\le W(x_v)$ at each of its vertices $w$, where $W$ is the walk map from $v$ to $w$. The same holds along tree paths. Hence the least admissible base value gives values $\ge x$ everywhere. If $h$ is the identity, the base value stays $x_v$.

## Policy iteration

Start with the all-floor policy $\sigma_0$ and $x^{(0)}=\ell$. Repeat the following two steps.

1. **Improve.** At each vertex $v$, if some incoming edge $e$ has $T_e(x_u)>x_v$, switch $\sigma(v)$ to an edge attaining $\max_e T_e(x_u)$. Leave other vertices unchanged.
2. **Evaluate.** Set $x^{(k+1)}=\operatorname{val}_{\sigma_{k+1}}(x^{(k)})$.

Stop when no vertex improves, and return $x^{(k)}$ with the final policy.

### Correctness

Each $x^{(k)}$ is a fixed point of $B_{\sigma_k}$, and $x^{(0)}=\ell$ is one for $\sigma_0$.

**Lemma 1 (monotone, strictly increasing).** At every step, $x^{(k)}\le B_{\sigma_{k+1}}(x^{(k)})$, so evaluation is defined and $x^{(k+1)}\ge x^{(k)}$. The inequality is strict at every switched vertex. Indeed $B_{\sigma_{k+1}}(x^{(k)})_v=x^{(k)}_v$ at unswitched vertices and is strictly larger at switched ones. Then $x^{(k+1)}=B_{\sigma_{k+1}}(x^{(k+1)})\ge B_{\sigma_{k+1}}(x^{(k)})$.

**Lemma 2 (bounded by the answer).** $x^{(k)}\le x^*$ for all $k$. This holds for $x^{(0)}=\ell$. If $x^{(k)}\le x^*$, then $B_{\sigma_{k+1}}$ maps the complete lattice $[x^{(k)},\infty]^V$ into itself. There its least fixed point is its least pre-fixed point, by Tarski. Now $x^*$ lies in this lattice and satisfies $B_{\sigma_{k+1}}(x^*)\le B(x^*)=x^*$, so $x^{(k+1)}\le x^*$.

**Lemma 3 (termination).** Every base value ever produced comes from a finite set. Consider a closed walk of $\sigma_{k+1}$ that already occurs in $\sigma_k$. Its base value $x^{(k)}_v$ is already fixed by its holonomy, so it is unchanged. A new closed walk contains a switched vertex $v$. Take $v$ as its base, and use the post-fixed inequalities around the walk together with the strict inequality at $v$. This gives $x^{(k)}_v<h(x^{(k)}_v)$, so $h$ is not the identity and the new base value is one of its at most three fixed points. Since $\sigma_0$ has no closed walks, identity holonomies never contribute an inherited value. The evaluated vector does not depend on the chosen base, because it is the least fixed point of $B_{\sigma_{k+1}}$ above $x^{(k)}$. Thus every iterate is determined by its policy and by one of at most three values on each of its at most $n$ closed walks. By Lemma 1 the iterates strictly increase, so none repeats. The number of iterations is at most $3^n\prod_v(1+\deg^-(v))$.

**Theorem.** The returned vector is $x^*$, the least lax majorant of the floors. At termination no edge strictly improves, so $B(x)=B_\sigma(x)=x$. Since $x$ is a fixed point, $x\ge x^*$, and Lemma 2 gives equality.

The proof uses only monotonicity of the edge maps and the finiteness of the fixed-point set of a non-identity holonomy. Concavity is not needed for this part. Evaluating each policy by its least fixed point **above the previous iterate**, instead of its least fixed point outright, is essential when holonomies satisfy $h(0)=0$. For example, the patch loop below has the fixed points $0$ and an established level. A policy's absolute least fixed point would then fall back to $0$ and break monotonicity.

## Is the finite fixed point unique?

Concavity enters here. A nonnegative Möbius map is concave and nondecreasing on $[0,\infty)$, and so is every holonomy. By the holonomy generation theorem, every Bellman fixed point is the least lax majorant of the floors joined with its values at the bases of its tight closed walks. When every holonomy $h$ has $h(0)>0$, its fixed point lies below every pre-fixed point. Then the fixed point is unique ([`leastLaxMajorant_sup_tightCycleSeed`, `eq_leastLaxMajorant_of_bellman_eq_of_holonomy`](../../../Maths/Multitubes/HolonomyGeneration.lean), [`le_of_le_apply_of_apply_le`](../../../Maths/Recursion/ConcaveCrossing.lean)). This extends the uniqueness of Yates's standard interference functions and Krause's concave maps to networks coupled by maxima. The network statement over $[0,\infty]$ is formalized: a finite fixed point is unique and equals the least lax majorant when every closed walk's real holonomy has $h(0)>0$ or no positive fixed point, and also when no holonomy is the identity near $0$ and the floors are positive ([`IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`, `IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_pos`](../../../Maths/Networks/ConcaveBellman.lean)). For Möbius edges the holonomy is the Möbius map of the ordered product of edge matrices, and both conditions become conditions on the entries of cycle products ([`IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_mobius`, `walkMap_ofMobius`](../../../Maths/Networks/ConcaveBellman.lean)). The decision below also handles closed walks with $h(0)=0$, such as unstocked Beverton–Holt loops and lossless linear loops.

Let $E_0$ be the edges with $b_e=0<a_e$. On $E_0$ every map has the form $a y/(cy+d)$ with $a,d>0$, and it sends positive values to positive values. Let $Z=\{v:x^*_v=0\}$.

**Theorem.** If some $x^*_v=\infty$, then $B$ has no finite fixed point. Otherwise $B$ has a finite fixed point other than $x^*$ exactly when one of the following holds.

- **(I) A tight lossless loop.** Some closed walk of $E_0$-edges with $c_e=0$ through vertices with $x^*>0$ is tight at $x^*$, meaning $T_e(x^*_u)=x^*_v$ on each edge.
- **(II) A dormant self-sustaining loop.** Some strongly connected component $K$ of the $E_0$-subgraph on $Z$ satisfies two conditions. First, $K$ contains a closed walk with $\prod a_e/d_e>1$, or a closed walk of $c_e=0$ edges with $\prod a_e/d_e=1$. Second, raising the floor of one vertex of $K$ to a positive value leaves the least fixed point finite.

*Proof.* Since $x^*$ is least, every finite fixed point $y$ satisfies $y\ge x^*$. Suppose $y\ne x^*$. At a vertex with $y_v>x^*_v\ge\ell_v$ some incoming edge is tight at $y$, and its source $u$ satisfies $y_u>x^*_u$. Otherwise $y_v=T(y_u)\le T(x^*_u)\le x^*_v$. Following such edges backward closes a walk $C$ with base $b$, all edges tight at $y$, and $y>x^*$ along it. This is the generation argument of the Lean theorem. Then $y_b=h_C(y_b)$, $x^*_b\ge h_C(x^*_b)$ because $x^*$ is lax, and $x^*_b<y_b$. If $h_C(0)>0$, a fixed point lies below every pre-fixed point, a contradiction. A constant $h_C$ is impossible for the same reason. So $h_C$ is strictly increasing with $h_C(0)=0$, and composing strictly increasing maps shows $b_e=0$ along $C$, so $C\subseteq E_0$. If $x^*_b=0$, laxity of $x^*$ and positivity of $E_0$-maps put all of $C$ in $Z$. A positive finite fixed point of $ay/(cy+d)$ requires $a>d$ and $c>0$, or the identity, which gives the first condition of (II). The finiteness condition follows from Lemma U below, since $y$ is positive on $K$. If $x^*_b>0$, then $\varphi=h_C-\mathrm{id}$ is concave, vanishes at $0$ and $y_b$, is nonnegative between them, and is nonpositive at $x^*_b$. A concave function with three zeros $0<x^*_b<y_b$ vanishes on $[0,y_b]$, so $h_C$ is the identity. That forces $c_e=0$ along $C$. Strict monotonicity turns the chain $x^*_b\ge\cdots\ge h_C(x^*_b)=x^*_b$ into tightness on every edge, which is (I).

For the converse, let $L(s)$ be the least fixed point after raising floors to $\ell\vee s$. In case (I), let $r>x^*_b$ be rational and $y=L(r\mathbf 1_b)$. Then $y$ is finite by Lemma U, since $r\mathbf 1_b\le(r/x^*_b)x^*$. Around the loop $B(y)_b\ge h_C(y_b)=y_b\ge r$, so the raised floor is not needed and $y=B(y)$ with $y_b>x^*_b$. In case (II), if the closed walk has $\prod a_e/d_e>1$, finiteness forces $\gamma>0$ for its holonomy. Otherwise a positive value would grow by that factor around the loop. Its fixed point $p=(\alpha-\delta)/\gamma>0$ is rational. Take $y=L(p\mathbf 1_b)$. Since $y_b\ge p$, we get $B(y)_b\ge h(y_b)\ge h(p)=p$, so $y$ is a finite fixed point with $y_b>0=x^*_b$. For an identity walk use $r=1$. $\square$

**Lemma U (finiteness depends only on support).** A concave $f$ with $f(0)\ge0$ satisfies $f(\lambda y)\le\lambda f(y)$ for $\lambda\ge1$. If $L(s)$ is finite and $s'\le\lambda L(s)$ with $\lambda\ge1$, then $\lambda L(s)$ is a lax section above $\ell\vee s'$. Hence $L(s')\le\lambda L(s)$ is finite. Positivity propagates through a strongly connected $E_0$-component, so all positive seeds on $K$ are finite or infinite together.

**Decision procedure.** If some value is infinite, report that there is no finite fixed point. Otherwise run three checks.

1. Find a closed walk in the tight, lossless $E_0$-subgraph on $\{0<x^*<\infty\}$ by depth-first search.
2. On each nontrivial component $K$ of $E_0$ restricted to $Z$, run exact multiplicative Bellman–Ford with weights $a_e/d_e$. Either it returns a predecessor cycle with product $>1$, or its potentials $\pi$ satisfy $\pi_t\ge(a_e/d_e)\pi_s$ on every edge. In the second case, a closed walk with product exactly $1$ exists if and only if the subgraph of tight edges has a cycle. Restrict that search to $c_e=0$ edges.
3. If the cycle found has product $>1$ but $\gamma=0$, it is pure growth, so every positive seed on $K$ diverges. Skip $K$.

Each certificate is a second solve with one raised floor. It is reported when finite, and by Lemma U its finiteness is exactly the finiteness condition of (II). If no certificate is found, the least fixed point is the unique finite fixed point.

## Exact arithmetic

A closed walk's base value lies in $\mathbb Q(\sqrt\Delta)$ with $\Delta=(\alpha-\delta)^2+4\beta\gamma$. Tree propagation stays in that field: a Möbius image of $p+q\sqrt\Delta$ is rationalized by the conjugate of its denominator. A value is stored as $(p,q,r)$, with $r$ reduced to a rational when it is a perfect square. Comparing values from two fields means finding the sign of $u+s\sqrt d+t\sqrt e$. The code first finds the sign of $u+s\sqrt d$. If the two parts have opposite signs, it compares their squares, $(u^2+s^2d-t^2e)+2us\sqrt d$, using one more sign of a single surd. Equality, and hence the strict-improvement test, is exact.

## Complexity

Evaluation finds closed walks of a functional graph and multiplies their matrices in $O(n)$ operations. Improvement applies every edge map once and compares, in $O(m)$ operations. Each iteration therefore costs $O(n+m)$ operations on quadratic surds, counted at unit cost, and each comparison takes a constant number of rational multiplications. The iteration bound of Lemma 3 is exponential, and so is the worst case. The strategy-iteration lower bound of the [Howard note](../../DiscreteEventSystems/algorithms/howard-iterations.md) gives networks with $209d$ vertices and $308d$ edges, every floor $0$, affine edge maps with slopes in $(0,1)$ and positive shifts, and coefficients of $O(d)$ bits, on which this solver, from its all-floor start, makes exactly $6\cdot2^d+4$ improvements, every vertex having a unique best edge at every step. Networks of the same size whose edges are strictly concave Riccati maps give the same run. The proof, by Codex, embeds Howard's lexicographic rule on a gated binary counter, through a discount of $O(d)$ bits and a gadget that makes the all-floor start install a prescribed policy; it is checked in exact arithmetic by running this solver for $2\le d\le5$, and it is not formalized. Strategy improvement was already known to need exponentially many iterations on some parity games, but those runs are not known to transfer to this solver. The uniqueness pass adds $O(n+m)$ for components and searches, $O(nm)$ exact operations for Bellman–Ford, and at most one extra solve per component of $E_0$ on $Z$, plus one for (I).

With $B$-bit coefficients, a holonomy over $k$ edges has $O(k(B+1))$-bit entries. A tree path of length $k$ adds $O(k(B+\log\Delta))$ bits to the components of $p+q\sqrt\Delta$. Exact costs scale with these lengths.

A strongly polynomial algorithm computes the same least fixed point without policy iteration. It uses a positivity reduction, a decision oracle by backward residual relaxation and Megiddo's parametric search, in $O(n^3(n+m)^2)$ exact operations on numbers $p+q\sqrt r$ whose rationals have $O(nB)$ bits. Running the extra solves of the uniqueness pass with it makes the uniqueness decision strongly polynomial as well (Corollary C7 there). Clamped edges and the greatest fixed points of min-coupled networks are covered too. [Strongly polynomial least fixed points](strongly-polynomial-networks.md).

## Examples

**Relay network.** A hub, a relay and an edge station exchange predictions with prediction-update steps. The hub has a floor of $1/2$, and a probe listens to the hub and the edge station over lossy links with no observation. The least fixed point is irrational. It is reached in three improvements, and the selected closed walk is hub $\to$ relay $\to$ edge $\to$ hub. Every closed walk has $h(0)>0$, so the fixed point is unique.

| Vertex | Least fixed point | ≈ | Selected source |
| --- | --- | ---: | --- |
| hub | $24/41+\tfrac{14}{41}\sqrt{85/7}$ | 1.77525 | edge |
| relay | $19/24+\tfrac{7}{24}\sqrt{85/7}$ | 1.80803 | hub |
| edge | $1/9+\tfrac{8}{45}\sqrt{85/7}$ | 0.73061 | relay |
| probe | $4/9+\tfrac{32}{45}\sqrt{85/7}$ | 2.92243 | edge |

**Habitat patches.** Three patches are linked by unstocked Beverton–Holt steps: north to east with $(R,M)=(3/2,20)$, east to south with $(2,12)$, south to north with $(2,16)$, and a weak return from east to north with $(1/2,30)$. With zero floors the least fixed point is extinction, $0$, and it is not unique. The loop north $\to$ east $\to$ south has holonomy fixed point $400/29$. The certificate is the established state $(400/29,\;600/49,\;400/33)$, an exact second fixed point. Adding an immigration floor of $1$ at north makes the established state the least fixed point, now unique, after three improvements.

**Outage loop.** A vertex whose only input is its own outage step $y\mapsto y+1/4$ diverges. A tracker updated from it with observation noise $3$ saturates at $T(\infty)=3$, and a logger fed by a noiseless outage step with gain $2$ sits at $6$. No finite fixed point exists, but the values downstream of the saturating update are finite.

## Run the examples and checks

```sh
python3 max_coupled_networks.py
python3 max_coupled_networks_check.py
```

The first command prints each example as one JSON line:

```text
# relay
{"values": {"hub": {"exact": "24/41 + 14/41*sqrt(85/7)", "approx": "1.77524984562"}, "relay": {"exact": "19/24 + 7/24*sqrt(85/7)", "approx": "1.80802590980"}, "edge": {"exact": "1/9 + 8/45*sqrt(85/7)", "approx": "0.730606268833"}, "probe": {"exact": "4/9 + 32/45*sqrt(85/7)", "approx": "2.92242507533"}}, "policy": {"hub": "edge->hub", "relay": "hub->relay", "edge": "relay->edge", "probe": "edge->probe"}, "iterations": 3, "uniqueness": "unique", "reason": "no closed walk can carry a second finite fixed point"}
# patches
{"values": {"north": {"exact": "0", "approx": "0"}, "east": {"exact": "0", "approx": "0"}, "south": {"exact": "0", "approx": "0"}}, "policy": {"north": "floor", "east": "floor", "south": "floor"}, "iterations": 0, "uniqueness": "not unique", "reason": "closed walk with h(0) = 0 through edges ['north->east', 'east->south', 'south->north'] has fixed point 400/29 above 0", "second_fixed_point": {"north": {"exact": "400/29", "approx": "13.7931034483"}, "east": {"exact": "600/49", "approx": "12.2448979592"}, "south": {"exact": "400/33", "approx": "12.1212121212"}}}
# patches with immigration
{"values": {"north": {"exact": "400/29", "approx": "13.7931034483"}, "east": {"exact": "600/49", "approx": "12.2448979592"}, "south": {"exact": "400/33", "approx": "12.1212121212"}}, "policy": {"north": "south->north", "east": "north->east", "south": "east->south"}, "iterations": 3, "uniqueness": "unique", "reason": "no closed walk can carry a second finite fixed point"}
# outage
{"values": {"drift": {"exact": "infinity", "approx": "inf"}, "tracker": {"exact": "3", "approx": "3"}, "logger": {"exact": "6", "approx": "6"}}, "policy": {"drift": "drift->drift", "tracker": "drift->tracker", "logger": "tracker->logger"}, "iterations": 2, "uniqueness": "no finite fixed point", "reason": "some least-fixed-point value is infinite"}
```

For your own network, run `python3 max_coupled_networks.py network.json`, or pass `-` to read standard input. The request has optional `vertices` and `floors`, the latter mapping names to values. Its `edges` each give `source`, `target`, an optional `id`, and one of `map: [a, b, c, d]`, `riccati: [g, q, r]` with `r` set to `null` for an outage, or `beverton_holt: [R, M, q]` with `M` possibly `null`. [Implementation](max_coupled_networks.py), [checker](max_coupled_networks_check.py).

The checker has its own surd arithmetic. It orders values with 80-digit decimals and decides equality by an exact squaring identity. Six checks run on each network.

- Exact substitution confirms $B(x)=x$, with $T(\infty)$ handled by the rules above.
- Values must dominate the floors.
- Value iteration from the floors must stay below the claimed values and converge to them within $10^{-30}$ relative error. Vertices downstream of divergence converge sublinearly, so they are compared with the iteration started at infinity on divergent vertices.
- Every vertex claimed infinite must still be growing after 4,000 rounds.
- Every certificate of non-uniqueness is substituted exactly and must differ from $x^*$.
- For uniqueness claims, if $B$ maps the box $[0,10^8]^V$ into itself, iteration from its top must converge to $x^*$. Runs that converge only sublinearly, such as at a holonomy $y/(y+1)$ tangent to the identity at $0$, are skipped rather than counted.

Targeted cases cover an unstocked Beverton–Holt loop and the same loop with a floor, an identity loop $2y$ followed by $y/2$, a saturating update downstream of a divergent outage loop, a dormant loop whose activation diverges downstream so that the zero fixed point remains unique, an irrational cycle value, and a two-step improvement. The random networks have up to 6 or 12 vertices and mix general, zero-preserving, lossless linear, affine, Riccati, Beverton–Holt, constant and zero edge maps with random floors. One run printed:

```text
Verified 750 random networks (unique: 493, unique, checked from above: 248, not unique: 79, no finite fixed point: 178).
Policy improvements per network (5 means 5 or more): 0: 103, 1: 277, 2: 273, 3: 81, 4: 13, 5: 3.
```

## Related work

- Policy iteration is Howard's method for Markov decision processes. Cochet-Terrasson, Gaubert and Gunawardena use it for fixed points of min-max functions, and Costan et al. use it in static analysis. Gawlitza and Seidl compute least solutions of systems with maxima by max-strategy improvement. The device used here is the same: each strategy is evaluated by the least fixed point above the current iterate. The new ingredients are closed-form Möbius holonomy fixed points and the finiteness argument of Lemma 3. [Cochet-Terrasson et al.](https://doi.org/10.1080/026811199281967), [Costan et al.](https://doi.org/10.1007/11513988_46), [Gawlitza and Seidl](https://doi.org/10.1007/978-3-540-71316-6_21), [Friedmann's exponential lower bound](https://doi.org/10.1109/LICS.2009.27).
- Yates proves uniqueness of the fixed point of a standard interference function, and Krause proves uniqueness for concave maps on cones. A single Möbius map with $f(0)>0$ is a scalar instance of both. The uniqueness theorem above concerns max-couplings of such maps and also covers holonomies with $h(0)=0$, where uniqueness can fail. It identifies exactly when that happens. [Yates](https://doi.org/10.1109/49.414651), [Krause](https://doi.org/10.1016/S0362-546X(01)00281-4).
- For unit-slope max-plus maps, holonomy generation is the description of the eigenspace by critical columns of the Kleene star. The [affine operating-point dossier](../../AffineOperatingPoints/algorithms/affine-spectrum.md) solves the corresponding max-affine problems. Literature priority for the exact Möbius algorithm and the uniqueness decision is open.

## Formalization

Strategy iteration is formalized with evaluation above the current iterate, as the solver does: the iterates increase, dominate a Kleene step, stay below the least fixed point, and stop exactly at it, with no hypothesis beyond monotone edge maps; under the concave cycle condition with a finite least fixed point they reach it within the number of strategies ([`maxStrategyIterate_succ_eq_iff`, `IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`](../../../Maths/Networks/StrategyIteration/MaxStrategyIteration.lean), [`StrategyIteration`](../../../Maths/Recursion/StrategyIteration.lean)). Evaluating a strategy by its plain least fixed point instead can decrease the value (`exists_maxStrategyValue_bot_lt`). Termination without uniqueness (Lemma 3) is not formalized.
