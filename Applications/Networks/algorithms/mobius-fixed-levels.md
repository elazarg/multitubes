# Every fixed point of a max-coupled Möbius network

The [least-fixed-point note](max-coupled-networks.md) computes the smallest invariant bound of a network coupled by maxima and decides whether it is the only *finite* one. This note describes **all** fixed points, including those that sit at the top of a vertex's range. It also covers increasing Möbius maps that are convex rather than concave, such as $x\mapsto x/(2-x)$ on $[0,1]$. The fixed points are the coordinatewise maxima of the least fixed point with at most $2n$ join-prime generators on $n$ vertices. A continuum appears only through a cycle of linear maps whose gains multiply to exactly one. The generators come from one least-fixed-point solve each. When there is no continuum, the fixed points correspond one to one with the downsets of the generators' order. Counting them is then #P-complete, and they can be listed with polynomial delay.

## Model and normal form

Each vertex $v$ ranges over a closed interval $I_v$ of the extended line with at most one infinite endpoint. Each edge $e:u\to v$ carries a real Möbius map $T_e(x)=(ax+b)/(cx+d)$ that is continuous on $I_u$, nondecreasing ($ad-bc\ge0$, with $ad=bc$ giving a constant), and sends $I_u$ into $I_v$. Each vertex has a floor $\ell_v\in I_v$, and

$$
B(x)_v=\max\Bigl(\ell_v,\;\max_{e:u\to v}T_e(x_u)\Bigr).
$$

Let $\varphi_v$ be the increasing Möbius bijection from $[0,\infty]$ onto $I_v$: $y\mapsto(hy+l)/(y+1)$ for $I_v=[l,h]$, $y\mapsto y+l$ for $[l,\infty]$, and $y\mapsto h-1/y$ for $[-\infty,h]$.

**Lemma 0 (normal form).** Put $S_e=\varphi_v^{-1}\circ T_e\circ\varphi_u$. Then $S_e$ is either the constant $\infty$ or, after scaling its matrix, a nonnegative Möbius map with $a,b,c\ge0$, $d>0$ and $ad\ge bc$. Conjugating every vertex by $\varphi_v$ carries the fixed points of $B$ bijectively and monotonically onto those of the conjugated operator.

*Proof.* $S_e$ is a nondecreasing Möbius self-map of $[0,\infty]$, continuous at both ends. If it is not constant, its pole lies outside $[0,\infty]$. For $c=0$, positivity of $S_e(0)=b/d$ and of the slope gives nonnegative coefficients after the sign is fixed. For $c\ne0$, normalize $c>0$. Then $-d/c<0$ forces $d>0$, while $S_e(0)=b/d\ge0$ and $S_e(\infty)=a/c\ge0$. A constant map has value $\kappa\in[0,\infty]$, and $\kappa=\infty$ acts as an infinite floor at the target. Each $\varphi_v$ is an order isomorphism and commutes with maxima. $\square$

In normal form every map is concave on $[0,\infty)$, since $S''=-2c(ad-bc)/(cx+d)^3\le0$. The convex maps of a bounded interval are therefore the same networks in other coordinates. For example $x/(2-x)$ on $[0,1]$ becomes $y\mapsto y/2$ on $[0,\infty]$, and its fixed point $1$ becomes $\infty$. A likelihood-ratio update $p\mapsto Lp/((L-1)p+1)$ of a probability becomes $o\mapsto Lo$ on odds. So in normal form a second fixed point lies either above the least one with a value $\infty$ somewhere, or arises at an extinct vertex. The existing note's uniqueness theorem covers only finite values. Such a top value is not a degenerate case. On $[0,1]$ it is certainty, and on $[0,M]$ it is saturation.

Everything below is in normal form on $[0,\infty]$, with $T(\infty)$ defined by continuity. The arc classes are

- $E_{\mathrm{top}}$: maps with $c=0<a$, which are the maps with $T(\infty)=\infty$;
- $E_0$: maps with $b=0<a$, the nonconstant maps with $T(0)=0$;
- $E_{\mathrm{lin}}=E_{\mathrm{top}}\cap E_0$: the linear maps $y\mapsto(a/d)y$, with gain $a/d$.

In the original coordinates these say $T(\max I_u)=\max I_v$ and $T(\min I_u)=\min I_v$. Write $x^*$ for the least fixed point, computed exactly by the existing policy iteration, and $Z=\{v:x^*_v=0\}$. For a vertex $b$ and $p\in[0,\infty]$, let $G_b(p)$ be the least lax majorant of the floors with $\ell_b$ raised to $p$. It is the least lax section with $y_b\ge p$ and is computed by one solve. The holonomy of a closed walk $C$ is $h_C(y)=(\alpha y+\beta)/(\gamma y+\delta)$, again a nonnegative Möbius map.

Three elementary facts are used throughout.

- **(F1)** If some closed walk $W$ at $b$ has $h_W(p)\ge p$, then $G_b(p)$ is a fixed point of $B$. Let $y=G_b(p)$. Then $y=B(y)\vee p\,\mathbf 1_b$, and following $W$ backwards with laxity gives $B(y)_b\ge h_W(y_b)\ge h_W(p)\ge p$, so the raised floor is not needed.
- **(F2)** $G_b(p)$ is the least fixed point with $y_b\ge p$, whenever it is a fixed point. Every fixed point is a lax section.
- **(F3)** By [`isFixedPt_bellman_sup`](../../../Maths/Multitubes/HolonomyGeneration.lean), fixed points are closed under coordinatewise maxima. Least lax majorants turn joins of floors into joins, so $G_b(p)\vee G_{b'}(p')$ is the least lax majorant of both raised floors.

## Which holonomy fixed points occur

**Theorem A.** Let $y$ be a fixed point and $C$ a simple cycle all of whose edges are tight at $y$, with a vertex $b$ where $y_b>x^*_b$. Then $y_b$ is a fixed point of $h_C$, and at least one of the following holds.

1. $h_C$ is the identity. Then $C\subseteq E_{\mathrm{lin}}$ with gain product $1$.
2. $y_b=\infty$ and $C\subseteq E_{\mathrm{top}}$. The point $\infty$ is then either the repelling fixed point of an affine holonomy with slope below one, or the attracting fixed point of $y\mapsto ky$ with $k>1$ and $x^*_b=0$.
3. $x^*_b=0<y_b<\infty$, with $C\subseteq E_0$ and $C\subseteq Z$. Here $h_C(y)=\alpha y/(\gamma y+\delta)$ with $\gamma>0$ and $h_C'(0)=\prod_{e\in C}a_e/d_e>1$, and $y_b=(\alpha-\delta)/\gamma$ is its attracting fixed point. The other fixed point, $0$, is repelling.

No other holonomy fixed point is ever the value of a fixed point above $x^*$. In particular, a finite attracting fixed point of a holonomy with $h_C(0)>0$ never appears, and neither does a finite repelling fixed point other than $0$.

*Proof.* Tightness around $C$ gives $h_C(y_b)=y_b$. Laxity of $x^*$ gives $h_C(x^*_b)\le x^*_b$, and $x^*_b<y_b$. Let $g=h_C-\mathrm{id}$ on $[0,\infty)$. It is concave with $g(0)=h_C(0)\ge0$.

*Finite $y_b$.* If $x^*_b>0$, then $0<x^*_b<y_b$ with $g(0)\ge0\ge g(x^*_b)$ and $g(y_b)=0$. Concavity at the middle point gives $g(x^*_b)\ge0$, so $g$ coincides with its chord on $[0,y_b]$ and vanishes there. A Möbius map that agrees with the identity on an interval is the identity, which is case 1. If $x^*_b=0$, then $h_C(0)=0$. Write $h_C=T_k\circ g'$. A nonnegative Möbius map takes the value $0$ only at $0$ with $b=0<a$, or everywhere if it is the zero constant. The latter would make $y_b=0$. By induction $C\subseteq E_0$. Then $h_C(y)=\alpha y/(\gamma y+\delta)$, and a positive finite fixed point needs $\gamma y_b=\alpha-\delta$. Either $\gamma=0$ and $\alpha=\delta$, which is case 1, or $\gamma>0$ and $\alpha>\delta$, which is case 3. The chain rule gives $h_C'(0)=\alpha/\delta=\prod a_e/d_e$. If some vertex $w$ of $C$ had $x^*_w>0$, laxity along $C$ from $w$ to $b$ would give $x^*_b\ge W(x^*_w)>0$, because maps of $E_0$ send positive values to positive values.

*Infinite $y_b$.* A nonnegative Möbius map takes the value $\infty$ only at $\infty$, and only when $c=0<a$. By induction $C\subseteq E_{\mathrm{top}}$ and $h_C(y)=ky+m$ with $k>0$ and $m\ge0$. If $k<1$, its finite fixed point $m/(1-k)$ attracts and $\infty$ repels. If $k\ge1$, then $h_C(x^*_b)\le x^*_b$ with $x^*_b$ finite forces $m=0$. Either $k=1$, the identity, or $k>1$ and $x^*_b=0$. $\square$

## The generators

Define the following candidates.

- **Top generators.** For each strongly connected component $K$ of $E_{\mathrm{top}}$ that contains a cycle, take $G_K^\infty=G_b(\infty)$ for any $b\in K$. Paths in $E_{\mathrm{top}}$ carry $\infty$ to $\infty$, so the choice of $b$ does not matter. By (F1) applied to a cycle through $b$, this is a fixed point.
- **Activation generators.** Take each strongly connected component $K$ of $E_0$ restricted to $Z$ that contains a cycle $C$ with $\prod a_e/d_e>1$. If $\gamma_C>0$, set $G_K^{+}=G_b((\alpha_C-\delta_C)/\gamma_C)$. If $\gamma_C=0$, set $G_K^+=G_b(\infty)$. In both cases $b$ is a vertex of $C$. Below we show that $G_K^+$ is the least fixed point that is positive somewhere on $K$, so it does not depend on $C$ or $b$.
- **Rays.** Take each strongly connected component $S$ of $E_{\mathrm{lin}}$ whose greatest cycle gain is exactly $1$. Let $\pi>0$ be a potential with $\pi_t\ge(a_e/d_e)\pi_s$, and call an arc critical when equality holds. Every strongly connected component $\kappa$ of the critical arcs that contains a cycle gives a ray. Fix $b\in\kappa$ and set $p^0_\kappa=x^*_b$ if $x^*_b>0$. If $x^*_b=0$, set $p^0_\kappa=(G_K^+)_b$ when $b$ lies in an activation component $K$, and $p^0_\kappa=0$ otherwise. The ray is $R_\kappa=\{G_b(p):p^0_\kappa\le p\le\infty\}$.

There is at most one top generator and one activation generator per vertex, so there are at most $2n$ point generators. Let $P$ be the set of distinct point generators other than $x^*$, ordered coordinatewise.

**Lemma 1.** For an activation component $K$, every fixed point $y$ with $y_w>0$ for some $w\in K$ satisfies $y\ge G_K^+$. Moreover $G_K^+$ is a fixed point.

*Proof.* Maps of $E_0$ send positive values to positive values, and $K$ is strongly connected, so $y$ is positive on all of $K$. If $\gamma_C>0$, then $h_C$ is concave with $h_C(0)=0$ and fixed point $f=(\alpha-\delta)/\gamma$, so $h_C\ge\mathrm{id}$ on $[0,f]$. Laxity of $y$ gives $y_b\ge h_C(y_b)$. Starting from $\min(y_b,f)>0$, the iterates of $h_C$ increase to $f$, so $y_b\ge f$, and (F2) gives $y\ge G_b(f)$. By (F1), $G_b(f)$ is a fixed point because $h_C(f)=f$. If $\gamma_C=0$, then $h_C(y)=ky$ with $k>1$, so $y_b=\infty$ and $y\ge G_b(\infty)$. Here $G_b(\infty)$ is a fixed point by (F1). $\square$

**Lemma 2.** On a ray, $G_b(p)$ is a fixed point with $G_b(p)_b=p$ for every $p\in[p^0_\kappa,\infty]$. No fixed point has $b$-coordinate in $(x^*_b,p^0_\kappa)$.

*Proof.* The cycle of $\kappa$ through $b$ has the identity as holonomy, so (F1) applies to every $p$. The least lax majorant with raised floor equals $x^*\vee K(p)$, where $K(p)_v$ is the supremum of $T_W(p)$ over walks $W$ from $b$ to $v$. Thus $G_b(p)_b=\max(x^*_b,\sup_W h_W(p))$ over closed walks $W$ at $b$, including the empty walk. Every $g_W=h_W-\mathrm{id}$ is concave with $g_W(0)\ge0$ and $g_W(x^*_b)\le0$.

If $x^*_b>0$, concavity at $x^*_b\in(0,p)$ gives $g_W(p)\le0$, so $G_b(p)_b=p$. If $x^*_b=0$, every closed walk at $b$ has $h_W(0)=0$, and $\{g_W\le0\}\cap(0,\infty)=[p_W,\infty)$. Here $p_W$ is the positive fixed point of $h_W$ if $h_W'(0)>1$ and $0$ otherwise. Moreover $h_W(\varepsilon)\le\max(\varepsilon,p_W)$. So for small $\varepsilon$ we get $(G_K^+)_b=\sup_W p_W$ when $K$ is active, and every $p\ge\sup_Wp_W=p^0_\kappa$ is fixed at $b$. When no closed walk at $b$ has $h_W'(0)>1$, $p^0_\kappa=0$. The final claim is Lemma 1 when $x^*_b=0$, and minimality of $x^*$ otherwise. $\square$

If $S$ has a cycle of gain above one, every positive value at a vertex of $S$ is carried to that cycle, grows to $\infty$ and returns as $\infty$. Its identity cycles then contribute only $G_b(\infty)$, which is a top generator. Different vertices of one critical class give the same ray up to the reparametrization $p\mapsto(\pi_{b'}/\pi_b)p$.

## The structure theorem

**Theorem B.** Let $\Gamma$ be the point generators together with all ray points.

1. Every element of $\Gamma$ is a fixed point and is **join-prime** among fixed points. If $g\le y\vee y'$ for fixed points $y,y'$, then $g\le y$ or $g\le y'$.
2. Every fixed point equals $x^*\vee g_1\vee\cdots\vee g_k$ for some $g_i\in\Gamma$ and $k\le n$. Joins of this form are always fixed points. The join-irreducible fixed points are exactly $\Gamma\setminus\{x^*\}$.
3. If every ray has $p^0_\kappa=\infty$, then $y\mapsto\{g\in P:g\le y\}$ is an order isomorphism from the fixed points onto the downsets of $P$. In particular there are at most $2^{|P|}\le4^n$ fixed points, and the fixed points form a finite distributive lattice whose join is the coordinatewise maximum. This holds in particular when $E_{\mathrm{lin}}$ has no cycle of gain exactly $1$. The [feedback comparison](equilibrium-count.md) sharpens the finite count to $3^k$ for any set of $k$ vertices meeting all cycles.
4. Otherwise there are infinitely many fixed points. Each ray with $p^0_\kappa<\infty$ is an arc of fixed points, strictly increasing in its parameter.

*Proof.* (1) Each $g\in\Gamma$ has the form $G_b(p)$ with $g_b\ge p$. If $g\le y\vee y'$, then $\max(y_b,y'_b)\ge p$, and (F2) puts $g$ below whichever of $y,y'$ reaches $p$. For activation generators use any $b\in K$ and Lemma 1.

(2) By holonomy generation, every fixed point is the least lax majorant of the floors joined with its own values at the bases of tight closed walks ([`leastLaxMajorant_sup_tightCycleSeed`](../../../Maths/Multitubes/HolonomyGeneration.lean)). A vertex of a tight closed walk lies on a simple cycle whose edges belong to that walk. By (F3), $y=x^*\vee\bigvee_bG_b(y_b)$ over such vertices, and the terms with $y_b\le x^*_b$ equal $x^*$. Apply Theorem A to the rest.

- In case 2, $b$ lies in a cyclic component of $E_{\mathrm{top}}$, and $G_b(\infty)$ is its top generator.
- In case 3, $b$ lies in an activation component. By Lemma 1, $G_b(y_b)=G_K^+$.
- In case 1 with a gain-above-one cycle in its $E_{\mathrm{lin}}$ component, $y_b=\infty$, which reduces to case 2.
- In the remaining part of case 1, $b$ lies in a critical class, and $y_b\ge p^0_\kappa$ by Lemma 2, so $G_b(y_b)$ lies on the ray.

The join-irreducible claim follows from (1) and the finite join.

(3) In this case, fixed points are finite joins of elements of $P$. A downset $D$ maps to $x^*\vee\bigvee D$, and by join-primality the generators below that join are exactly $D$. A finite lattice in which every element is a join of join-primes is distributive.

(4) This follows from Lemma 2. $\square$

The finite description therefore confirms the conjecture that holonomy fixed points and join-closure describe all fixed points. Their roles are not the affine ones. In the max-affine fixed-level solver, contracting cycles pin the lower bound and expansive cycles supply the choices. Here a choice is made at a holonomy fixed point lying above $x^*_b$. By Theorem A, such a point is the top, or the attracting fixed point of a dormant cycle whose repelling partner is $0=x^*_b$, or a point on an identity holonomy. In normal form, $\infty$ is a legitimate value, and a *contracting* affine loop contributes the top through its repelling fixed point. An identity holonomy is necessary for a continuum but not sufficient. A loop $y$ beside a loop $2y$ at a vertex with floor $0$ has exactly the fixed points $0$ and $\infty$, because the ray there starts at $p^0=\infty$.

**Hardness of counting.** Take a finite poset. Give each element a vertex with a self-loop $y\mapsto y/2+1$, and add the arc $j\to i$ with the same map whenever $i<j$. Then $x^*\equiv2$, and the top generator of $i$ is $\infty$ exactly on the elements below $i$. These generators are ordered like the poset, so the fixed points correspond to its downsets. Counting downsets of a poset, equivalently antichains, is #P-complete ([Provan and Ball, 1983](https://doi.org/10.1137/0212053)). Exact counting of fixed points is therefore #P-hard under Turing reductions, even with affine maps of slope $1/2$.

The correspondence is a bijection, so the reduction preserves counts, and posets of height two already suffice. Their antichains are the independent sets of the bipartite comparability graph, and downward closure maps antichains bijectively onto downsets. So counting fixed points is as hard as #BIS, counting the independent sets of a bipartite graph, the standard problem believed to have no approximation scheme ([Dyer, Goldberg, Greenhill and Jerrum, 2004](https://doi.org/10.1007/s00453-003-1073-y)). An approximation scheme for the number of fixed points would give one for #BIS.

Infinite values are not needed. Give each element a vertex with floor $0$ and a self-loop $h(y)=2y/(1+y)$, and add the arc $j\to i$ with map $h$ whenever $j$ covers $i$. A fixed point is bounded, since $h<2$. If its largest coordinate $M$ exceeded $1$, every incoming value would be at most $h(M)<M$. The self-loop excludes $0<y_i<1$, where $h(y)>y$. So every fixed point is a $0/1$ vector, and since $h(0)=0$ and $h(1)=1$, its support is a downset and every downset is the support of one. The hardness holds for one fixed map and fixed points with values in $\{0,1\}$. The one-element case also shows that substitution alone does not certify a least fixed point: $1$ is a fixed point, and the least one is $0$. The certificate of the [two-player recovery note](minmax-recovery.md) also requires the support of the candidate to be the least fixed point of the sign iteration, which is empty here, so it rejects $1$.

## Algorithm and complexity

1. Normalize every edge by Lemma 0. Constant-top edges become infinite floors.
2. Compute $x^*$ and its policy by policy iteration.
3. Find the strongly connected components of $E_{\mathrm{top}}$, $E_0|_Z$ and $E_{\mathrm{lin}}$ by Tarjan's algorithm. Run exact multiplicative Bellman–Ford with weights $a_e/d_e$ on the components of $E_0|_Z$ and $E_{\mathrm{lin}}$. It returns a cycle of product above one, or a potential whose critical arcs carry every product-one cycle.
4. For each generator and each ray endpoint, solve once with one raised floor. The solve is warm-started from $x^*$ and its policy, with the raised vertex switched to its floor. That policy's least fixed point above $x^*\vee p\mathbf 1_b$ is the start. The monotonicity and termination arguments of the existing note apply unchanged.
5. Merge equal generators, drop $x^*$, and compare the rest coordinatewise.
6. If no ray is live, list the downsets of $P$ along a linear extension. Include an element only when everything below it is included. Every partial choice extends, so the delay is polynomial. Each listed fixed point is the join of its generators.

Step 3 takes $O(n+m)$ graph work and $O(nm)$ exact operations. Step 4 runs at most $2n$ solves plus two per critical class. Step 5 takes $O(|P|^2n)$ comparisons, and each fixed point in step 6 costs $O(|P|^2+|P|n)$. Each solve is policy iteration. It terminates, but as in the existing note only an exponential bound on its iterations is known. Arithmetic is exact in quadratic surds $p+q\sqrt r$. Seeds are rational or $\infty$, except that a ray may start at a surd value of $x^*$. A Möbius image keeps a value in its field. The representation, the comparison of surds from two fields, and the bit growth are as in the existing note.

## Examples

Four demonstrations are built in.

**Beliefs.** Four analysts hold worst-case probabilities in $[0,1]$. A scout and an analyst exchange a likelihood-ratio update with $L=3$ and a forgetting step $p\mapsto 9p/10$. The analyst feeds an archive through a binary symmetric relay with error $1/10$. The archive also applies the convex step $x/(2-x)$ to itself. A desk with floor $1/10$ applies an update with $L=1/2$ to itself and one with $L=2$ to the archive. The least fixed point is $(0,0,2/11,1/10)$. The three generators are the archive's certainty, the desk's certainty (which also makes the archive certain), and the activation of the dormant scout–analyst loop at $(17/20,17/18,77/90,1/10)$. The desk's generator lies above the archive's. The six downsets give six fixed points, and the solver computed exactly these with three extra solves.

**Riccati.** A hub and a relay exchange Kalman prediction–update steps, and a probe receives the hub's prediction and applies its own stable outage step $y\mapsto y/2+1$. The least fixed point is $(1,3/2,2)$. The probe's loop has $c=0$, so it also admits the value $\infty$. With no observation the stable prediction does not shrink an infinite variance, so a diffuse start at the probe stays diffuse. There are two fixed points.

**Patches.** The unstocked Beverton–Holt loop of the [least-fixed-point note](max-coupled-networks.md) is given a capacity-free self-loop $y\mapsto y/2$ at south. The fixed points are extinction, the established state $(400/29,600/49,400/33)$, and the state with south unbounded, $(32,240/13,\infty)$. The last lies above the established state.

**Lossless.** Maps $2y$ and $y/2$ joining two vertices form an identity cycle. With floor $1$ at the left vertex, the ray $G(p)=(p,2p,\cdot)$ for $p\ge1$ is a continuum. A Kalman update hanging off the right vertex saturates at $1$ when the cycle reaches $\infty$.

## Run the examples and checks

```sh
python3 mobius_fixed_levels.py
python3 mobius_fixed_levels.py network.json --limit 100
python3 mobius_fixed_levels_check.py
python3 mobius_fixed_levels_hardness_check.py
```

The input format is the [least-fixed-point solver's](max-coupled-networks.md), with three additions. An optional `intervals` maps vertex names to `[lo, hi]`, with `null` for an infinite end. Floors are given in the original coordinates and may be `"infinity"`. Besides `map`, `riccati` and `beverton_holt`, an edge may give `bayes: [L]` for $p\mapsto Lp/((L-1)p+1)$ or `flip: [e]` for $p\mapsto e+(1-2e)p$. Under `intervals`, `map` coefficients may have any sign. The solver rejects a map that does not send its source interval continuously and monotonically into its target interval. The output lists the least fixed point, the status (`finite` or `continuum`), each generator with its kinds, seed and cover relations, each ray with its parameter vertex and starting value, and the fixed points as downsets, all in the original coordinates. On a continuum the listed points are only the joins of point generators. [Implementation](mobius_fixed_levels.py), [checker](mobius_fixed_levels_check.py).

The checker never uses the normal form or Theorem B. Five targeted networks come first, including $x/(2-x)$ on $[0,1]$, a convex and a concave loop sharing a vertex, identity loops with and without a competing growth loop, and a lossless two-cycle between intervals of different lengths. It then draws 3,000 networks with up to five vertices and eight edges on bounded intervals $[0,M_v]$ with $M_v\in\{1,2,3\}$, where every value is finite. Maps are prescribed by their values at $0$, the midpoint and $M_u$, so they include convex, concave and endpoint-fixing ones, plus constants. A third of the networks also get a planted odds-linear cycle of gain one. The checker enumerates every policy, meaning a floor or one incoming edge per vertex. For each policy it takes every fixed point of every non-identity policy cycle. For an identity cycle it computes the exact set of parameters at which the policy's vector satisfies $B(y)=y$. Each constraint is a quadratic in the parameter, so the checker tests every root and one rational point in each gap between consecutive roots, and a passing gap proves a continuum. It has its own surd arithmetic and compares the following.

- Finite or continuum status.
- In the finite case, the exact set of fixed points.
- On a continuum, the ray's starting value against the infimum of the continuum at that vertex. Ray points at the start, at an interior rational and at the top must be fixed points with the prescribed coordinate.
- Every fixed point the checker finds must equal $x^*$ joined with the generators below it and the ray points it saturates. This tests Theorem B(2) directly.

On nonnegative networks on $[0,\infty]$ it also checks that the least fixed point agrees with [`max_coupled_networks.py`](max_coupled_networks.py), and that whenever the set is finite, the number of all-finite fixed points matches that solver's uniqueness verdict. Networks with two distinct identity cycles are skipped, because the checker handles only one parameter. Deleting the activation generators, deleting the top generators, or starting every ray at $x^*_b$ each makes the checker fail on the first affected network. One run printed:

```text
Verified 2790 bounded-interval networks (210 skipped with two identity cycles) in 16.0s.
Fixed points per network: 1: 1653, 2: 589, 3: 27, 4: 27, 5: 1, 6+: 3, continuum: 490
Agreement with max_coupled_networks on [0, oo] networks: continuum: 63, no finite fixed point: 302, not unique: 21, unique: 614
```

## Related work

- For unit-slope max-plus maps, generation by critical cycles is the classical description of the eigenspace ([Butkovič, *Max-linear Systems*, Chapter 4](https://doi.org/10.1007/978-1-84996-299-5)). Akian and Gaubert show that the fixed-point set of a convex, monotone, sup-norm nonexpansive map is isomorphic to a convex inf-subsemilattice whose dimension is bounded by the number of strongly connected components of a critical graph ([Akian and Gaubert, 2003](https://arxiv.org/abs/math/0110108)). Gaubert and Gunawardena's nonlinear Perron–Frobenius theorem gives existence of eigenvectors for homogeneous monotone maps from a graph condition ([2004](https://doi.org/10.1090/S0002-9947-04-03470-1)). Möbius networks are neither additively nor multiplicatively homogeneous. Their joins are not convex combinations, and the fixed-point set here is finite apart from rays, so those results do not apply directly.
- Policy iteration for min-max functions ([Cochet-Terrasson, Gaubert and Gunawardena](https://doi.org/10.1080/026811199281967)) and the existing note's least-fixed-point solver supply the solves used here.
- Bertsekas's semicontractive dynamic programming studies Bellman equations with several solutions and singles out the least and greatest ones under regularity assumptions ([Bertsekas, *Abstract Dynamic Programming*](https://www.mit.edu/~dimitrib/Abstract_DP.pdf)). It does not enumerate the solution set.
- The [mixed-cycle fibre note](../../AffineOperatingPoints/algorithms/mixed-cycle-fibres.md) gives the analogous finite-upset-or-continuum description for max-affine maps at a fixed level. There, extremal readings come from LPs. Here they come from Möbius holonomy fixed points and one least-fixed-point solve per generator.

Searches combining Möbius or linear-fractional maps with max-coupled fixed-point sets, lattices of fixed points or Bellman equations found no description of the full fixed-point set of max-coupled increasing Möbius maps. They also found no use of the vertexwise conjugation that reduces the convex bounded case to the nonnegative one. This result is unreferenced in the sources checked, which is weaker than knowing it is new.

## Formalization

**Status** of [result 11](../../../RESULTS.md#result-11) of the results list. **[Lean](../../../RESULTS.md#status-tags)**, with the declarations below, for the change of coordinates to nonnegative Möbius maps and the fixed points of holonomies that fix $0$ (Lemma 0); which holonomy fixed points occur above the least fixed point, giving the three kinds of generator (Theorem A); generation (Theorem B); the bound of $2n$ generators; the downset correspondence, with at most $2^{2n}$ fixed points; and rays with infinitely many fixed points. **proof + check** for the explicit starting value of a ray when the least fixed point vanishes, and for listing with polynomial delay. The exhaustive checker above, over strategies and holonomy roots, compares the fixed-point sets, the starting values of rays and the generation formula on 2,790 networks, and requires three broken variants to fail. **proof + check** for the hardness of counting, by the count-preserving reduction from counting the downsets of a poset (Provan and Ball), which gives #BIS-hardness, also with one bounded map; [`mobius_fixed_levels_hardness_check.py`](mobius_fixed_levels_hardness_check.py) confirms with the exact solver that the fixed points of the bounded gadget are exactly the downsets, on 300 random posets with 3,257 downsets in all.

Lemma 0 on finite values and the fixed-point sets of zero-preserving cycle holonomies are formalized ([`isNonnegMobius_conj_intervalChart`, `mapsTo_Ico_or_eqOn_const`, `IsNonnegMobius.fixedPoints_eq_of_upperRight_eq_zero`](../../../Maths/Recursion/MobiusConjugation.lean)). Theorem A is formalized in a stronger form, for any closed walk tight at any family above any lax section, with the edge conditions of each case; so are the dormant-activation corollary, the example `2y/(y+1)`, and from Theorem B that raised majorants at holonomy post-fixed points are least fixed points above their value, join-prime among pre-fixed points, and generate every fixed point together with the least one ([`trichotomy_of_isTightAt`, `exists_dormant_of_lt`](../../../Maths/Networks/MobiusFixedLevels.lean), [`isLeast_leastLaxMajorant_sup_update`, `leastLaxMajorant_sup_update_le_or_le`, `eq_leastLaxMajorant_sup_iSup`](../../../Maths/Multitubes/RaisedMajorants.lean)). Lemma 1, Lemma 2 (the walk-supremum formula, for edge maps preserving nonempty suprema), base independence along tight walks, the three generator kinds, the characterization of join-irreducible fixed points, the bound of `2n` generators, the downset isomorphism with at most `2^(2n)` fixed points, and rays with infinitely many fixed points are formalized as well ([`MobiusFixedLattice`](../../../Maths/Networks/MobiusFixedLattice.lean) and [`RaisedMajorants`](../../../Maths/Multitubes/RaisedMajorants.lean): generation by finite joins, `Maths.Transport.exists_finset_sup_eq`; the bound, `Maths.Transport.IsConcaveOnFinite.finite_tightRaisedMajorants`; the downsets, `Maths.Transport.fixedPointsOrderIsoLowerSet` and `Maths.Transport.IsConcaveOnFinite.natCard_fixedPoints_le`; rays, `Maths.Transport.IsConcaveOnFinite.infinite_fixedPoints_of_walkLabel`). The explicit starting value of a ray when the least fixed point vanishes is not.
