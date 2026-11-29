# The stable equilibrium of a max-coupled Möbius network

The [fixed-level note](mobius-fixed-levels.md) lists every fixed point of a max-coupled network of increasing Möbius maps. These are worst-case covariance levels, or population patterns in which some patches are established and others extinct, and counting them is #P-hard. Run as a dynamical system, $x\leftarrow B(x)$, the network can settle at only one of them. This note shows that at most one finite fixed point is linearly stable: the greatest finite fixed point. It is the join of the least fixed point with the finite generators, so it costs at most $2n$ least-fixed-point solves and no enumeration. It is stable exactly when its zero set contains no closed walk of zero-preserving edges with gain at least one, a rational Bellman–Ford test, and every other finite fixed point is unstable. Separately, every finite fixed point is classified as stable, unstable or degenerate by an exact test on the slope products of its tight closed walks.

## Model

Work in the normal form of the fixed-level note (its Lemma 0). Every vertex ranges over $[0,\infty]$, every edge map is a nonnegative Möbius map $T_e(y)=(a_ey+b_e)/(c_ey+d_e)$, and

$$
B(x)_v=\max\Bigl(\ell_v,\ \max_{e:u\to v}T_e(x_u)\Bigr).
$$

A **finite fixed point** has every coordinate finite in normal form. In the original coordinates, no coordinate sits at the top of a bounded interval or at $+\infty$. Write $x^*$ for the least fixed point and $Z(y)=\{v:y_v=0\}$ for the zero set. An edge is zero-preserving when $b_e=0<a_e$, and its **gain** is $a_e/d_e$, its slope at $0$. At a finite fixed point $y$, an edge $e:u\to v$ is tight when $T_e(y_u)=y_v$, and its slope there is

$$
\lambda_e=T_e'(y_u)=\frac{a_ed_e-b_ec_e}{(c_ey_u+d_e)^2}.
$$

The **multiplier** of a closed walk of tight edges is the product of its slopes, which by the chain rule is the derivative of its holonomy at its base value. The point $y$ is **linearly stable** when every closed walk of tight edges has multiplier below one, **unstable** when one has multiplier above one, and **degenerate** otherwise.

The selection theorem assumes **no live ray**: every ray of the fixed-level note starts at $\infty$, which is that note's status `finite`. Then the fixed points form a finite distributive lattice (its Theorem B). On a ray, by contrast, every point has a tight closed walk whose holonomy is the identity, so it is degenerate.

## Linear stability

**Proposition 1 (linearization).** Let $y$ be a finite fixed point. If every closed walk of tight edges has multiplier below one, $y$ is locally asymptotically stable for $x\leftarrow B(x)$. If one has multiplier above one, $y$ is unstable: arbitrarily small perturbations leave a fixed neighborhood of $y$.

*Proof.* Near $y$, edges that are not tight stay strictly below the maximum, and tight edges are smooth, so $B(y+\delta)=y+D(\delta)+o(|\delta|)$ with

$$
D(\delta)_v=\max\bigl(\{0:\ \ell_v=y_v\}\cup\{\lambda_e\delta_u:\ e:u\to v\text{ tight}\}\bigr).
$$

At vertices with $y_v=0$, only $\delta_v\ge0$ is allowed. $D$ is monotone and max-times linear with nonnegative slopes, and a tight floor contributes an absorbing $0$. If every cycle of tight edges has slope product below one, the max-times spectral radius of the slopes is below one. So there are weights $w>0$ and $\rho<1$ with $\lambda_ew_u\le\rho w_v$ on every tight edge. Since $|D(\delta)_v|\le\max_e\lambda_e|\delta_u|$, $D$ contracts the norm $\max_v|\delta_v|/w_v$ by $\rho$, and the remainder is $o(|\delta|)$, so $B$ contracts a small neighborhood of $y$. If a tight closed walk $c_0\to\cdots\to c_L=c_0$ has multiplier $\mu>1$, start with $\delta_{c_i}=\varepsilon\lambda_0\cdots\lambda_{i-1}$ on the walk and $0$ elsewhere. Monotonicity keeps $D^t(\delta)\ge0$ and gives $D^L(\delta)_{c_0}\ge\mu\varepsilon$, so the perturbation at $c_0$ grows geometrically until it leaves the neighborhood. $\square$

**Lemma 2 (multiplier bound).** Let $y$ be a finite fixed point.

1. On an edge $e:u\to v$ with $y_u>0$, $\lambda_e\le T_e(y_u)/y_u\le y_v/y_u$. Hence every closed walk through positive values, tight or not, has slope product at most one. Equality holds only for a closed walk of tight edges whose holonomy is the identity.
2. Every edge between two vertices of $Z(y)$ is tight and zero-preserving or the zero map, with slope $a_e/d_e$.
3. An edge from a positive value to a value $0$ is the zero map, with slope $0$.

*Proof.* (1) $T_e$ is concave on $[0,y_u]$, so its derivative at $y_u$ is at most the slope $(T_e(y_u)-T_e(0))/y_u$ of the chord from $0$, and $T_e(0)\ge0$. Laxity gives $T_e(y_u)\le y_v$. Around a closed walk the factors $y_v/y_u$ multiply to one. Equality forces $T_e(0)=0$, tightness, and a derivative at $y_u$ equal to the chord slope. A concave function whose derivative at the end of an interval equals its chord slope from $0$ is linear on the interval. So every edge map is linear, $y\mapsto(a_e/d_e)y$, with gains multiplying to one, and the holonomy is the identity. (2) $T_e(0)\le y_v=0$ forces $b_e=0$, so the edge is tight, with slope $a_ed_e/d_e^2$. (3) $T_e(y_u)\le0$ with $y_u>0$ forces $a_e=b_e=0$. $\square$

A closed walk can therefore be tight at a base with value $0$ without consisting of zero-preserving edges. Take $y\mapsto y+1$ followed by the zero map: the fixed point $(0,1)$ makes both edges tight, and the multiplier is $0$. What matters is whether a closed walk stays inside the zero set.

**Corollary 3 (the class is read off the zero set).** Assume no live ray, and let $y$ be a finite fixed point. Then $y$ is unstable exactly when $Z(y)$ contains a closed walk of zero-preserving edges with gain product above one. It is degenerate exactly when the largest such product is one. Otherwise it is stable.

*Proof.* By Lemma 2, a closed walk leaving $Z(y)$ has product below one, unless it is a tight closed walk through positive values whose holonomy is the identity, and inside $Z(y)$ the products are gain products. It remains to exclude a tight identity closed walk through a positive value at base $b$. Its edges are linear with gain product one. A gain above one in their strongly connected class of linear edges would carry the positive value $y_b$ to $\infty$, so the walk lies in a critical class $\kappa$ of the fixed-level note. If $y_b>x^*_b$, that note's Lemma 2 gives $y_b\ge p^0_\kappa$, so the ray of $\kappa$ is live. If $y_b=x^*_b>0$, the ray of $\kappa$ starts at the finite value of $x^*$, which is positive along $\kappa$, and is live. $\square$

## The selection theorem

**Theorem 4.** Assume no live ray and $x^*$ finite. Let $y_{\max}=x^*\vee\bigvee\{g: g\text{ a finite generator}\}$.

1. $y_{\max}$ is the greatest finite fixed point.
2. Every other finite fixed point is unstable.
3. $y_{\max}$ is stable exactly when $Z(y_{\max})$ contains no closed walk of zero-preserving edges with gain product at least one. It is unstable when such a product exceeds one and degenerate when the largest is one.

*Proof.* Without live rays, every fixed point is $x^*$ joined with the generators below it (fixed-level Theorem B). A finite fixed point lies above only finite generators, and joins of fixed points are fixed points, so (1) holds. A top generator is infinite at its base, so the finite generators are activation generators. Each is the least fixed point positive somewhere on its component $K$ of zero-preserving edges inside $Z(x^*)$, and $K$ contains a closed walk with gain product above one (fixed-level Lemma 1). Let $y$ be a finite fixed point with $y\ne y_{\max}$. Some finite generator $G_K^+$ is not below $y$, so $y$ vanishes on all of $K$, for a value positive somewhere on $K$ would put $y$ above $G_K^+$. Then $K\subseteq Z(y)$ contains a closed walk of zero-preserving edges with gain product above one, and $y$ is unstable by Corollary 3. That is (2), and Corollary 3 applied to $y_{\max}$ is (3). $\square$

So among the operating points, which can be exponentially many, at most one can be observed as a stable state. An extinction-type equilibrium, which leaves some growth closed walk at zero, is unstable whenever that walk could invade. The greatest finite fixed point is unstable only when its own zero set holds a growth closed walk. Every positive seed on such a walk then diverges, for otherwise its activation generator would be finite and $y_{\max}$ would lie above it.

**Restriction to finite values.** The statement concerns fixed points that are finite in normal form. A value $\infty$ in normal form is the top of an interval in the original coordinates, such as certainty for a probability or saturation at a capacity, and it can be a stable state. A single belief with floor $1/10$ and a likelihood-ratio update $p\mapsto2p/(p+1)$ has the certainty $1$ as its only fixed point, with derivative $1/2$ there, so it is attracting. The normal form has no finite fixed point at all. On finite values, the interval charts are diffeomorphisms, except at the bottom $-\infty$ of an interval unbounded below. Multipliers of closed walks are invariant under the conjugation, so the classification of finite values in a bounded-below interval is the same in original coordinates. At a bottom $-\infty$ it refers to the normal-form coordinate.

## Algorithm and complexity

1. Normalize, and run the fixed-level analysis: one least-fixed-point solve for $x^*$, and at most $2n$ solves for the generators.
2. If $x^*$ is infinite somewhere, report that no finite fixed point exists. If a ray is live, report a continuum, classify only the listed joins of point generators, and make no selection claim.
3. Form $y_{\max}$ as the join of $x^*$ with the finite generators.
4. **Multiplier test.** Keep the tight edges of positive slope, find their strongly connected components, and run multiplicative Bellman–Ford on each, with exact comparisons. Either it returns a predecessor cycle with product above one, so $y$ is unstable, or potentials $\pi$ with $\pi_t\ge\lambda_e\pi_s$ on every edge. A cycle has product exactly one only if each of its edges satisfies $\pi_t=\lambda_e\pi_s$, so a depth-first search there decides the degenerate case.
5. **Zero-set test.** Run the same procedure with the rational gains $a_e/d_e$ on the zero-preserving edges inside $Z(y_{\max})$. By Corollary 3 both tests agree. The implementation reports both.
6. Optionally, list the finite fixed points as the downsets of the finite generators, with polynomial delay, and classify each by the multiplier test.

Steps 4 and 5 take $O(nm)$ exact operations each. The largest product over simple cycles is never computed, since it is a longest-simple-cycle problem in logarithmic weights. Only its comparison with one matters, and a closed walk with product above one contains a simple cycle with product above one. Karp's maximum cycle mean would need logarithms. Slopes lie in the quadratic field of their source value. The values on a strongly connected class of tight edges with positive slopes share one field, by Lemma 3 of the [sensitivity note](equilibrium-sensitivity.md). The implementation uses that note's exact multiquadratic numbers, which also absorb radicands that differ by a square factor. The solves are strategy iteration, which terminates, with only an exponential bound known on its iterations. Listing every finite fixed point is optional and can take exponential time, because counting them is #P-hard.

## Examples

**Two regions.** A north and a south pair of patches are each linked both ways by unstocked Beverton–Holt steps: north with $(R,M)=(2,20)$ and $(3/2,16)$, south with $(2,12)$ and $(2,10)$. A weak step $(1/2,30)$ leads from north to south. Floors are $0$. There are three finite fixed points, since an established north also establishes south.

| Fixed point | $n_1,n_2,s_1,s_2$ | Class | Witness |
| --- | --- | --- | --- |
| extinction | $0,0,0,0$ | unstable | south loop, multiplier $4$ |
| south only | $0,0,180/17,45/4$ | unstable | north loop, multiplier $3$ |
| both (greatest) | $80/7,160/11,180/17,45/4$ | stable | |

**Runaway.** The same regions with a fifth patch whose only map is the uncapped growth $y\mapsto2y$. The three finite fixed points carry $0$ at that patch. Its zero set holds the loop with gain $2$, so even the greatest finite fixed point is unstable, and the network has no stable finite equilibrium. A small perturbation of that patch grows without bound.

**Beliefs.** This is the four-analyst demonstration of the fixed-level note, on $[0,1]$. Its finite fixed points are the least, $(0,0,2/11,1/10)$, and the activation of the scout–analyst loop, $(17/20,17/18,77/90,1/10)$. The least is unstable: in normal form the loop is $o\mapsto3o$ followed by $o\mapsto9o/(10+o)$, with multiplier $27/10$ at $0$. The activation is the greatest finite fixed point and is stable. The other four fixed points of that network contain a certainty and lie outside the statement.

## Run the examples and checks

```sh
python3 stable_equilibrium.py
python3 stable_equilibrium.py network.json --limit 100
python3 stable_equilibrium_check.py            # about 60 s
python3 stable_equilibrium_check.py --quick    # about 12 s
```

The input format is the [fixed-level solver's](mobius-fixed-levels.md), with optional `intervals`, `bayes` and `flip` edges, and one addition. An optional `point` maps every vertex to a value in original coordinates, read like the floors. The solver checks that it is a finite fixed point and classifies it. The output gives the least fixed point and the status (`finite`, `continuum` or `no finite fixed point`). It lists up to `--limit` finite fixed points as downsets of generators, each with its class and a witness closed walk with its exact multiplier. It then gives the greatest finite fixed point with both tests, and the stable equilibrium or `null`, all in original coordinates. [Implementation](stable_equilibrium.py), [checker](stable_equilibrium_check.py).

The checker enumerates every finite fixed point through the fixed-level solver and confirms each by substitution in 60-digit decimals. It never uses Bellman–Ford, Lemma 2 or the zero set to classify. Instead it enumerates every simple cycle of edges tight at the point in decimals and takes the largest slope product. It also iterates $x\leftarrow B(x)$ in 60-digit decimals from perturbations of size $10^{-12}$: all coordinates up, all down, and four random sign patterns. A point counts as stable if every perturbation returns within $10^{-30}$, and unstable if one moves $10^{-4}$ away. It then checks the following.

- The solver's multiplier test and its zero-set test both agree with the cycle enumeration at every finite fixed point.
- Every non-degenerate point's simulation agrees with its class.
- Lemma 2(1) holds on every simple cycle through a positive value, tight or not, and the verdict over all edges equals the verdict over tight edges.
- Every finite fixed point other than the greatest is unstable, not merely non-stable.
- The solver's greatest finite fixed point equals the join of the enumerated ones.
- Points given in original coordinates are classified alike.

The networks are the three demonstrations, the zero-map closed walk above, $y/(y+1)$ at $0$, which is degenerate, and the lossless continuum of the fixed-level note. They also include 3,000 random networks in normal form, 1,500 networks of weakly linked dormant loops, some uncapped and some with gain exactly one, and 600 belief networks on $[0,1]$. Three broken variants must be caught: slopes taken at $0$ instead of at the point, a zero-set test that ignores gain exactly one, and the least fixed point offered as the candidate. One run printed:

```text
Checked in 59.1s:
  finite fixed points: 10513
  finite fixed points: degenerate: 393
  finite fixed points: stable: 3200
  finite fixed points: unstable: 6920
  greatest finite fixed point: degenerate: 393
  greatest finite fixed point: stable: 3200
  greatest finite fixed point: unstable: 563
  mutant caught: least candidate: 1680
  mutant caught: no degenerate case: 393
  mutant caught: slopes at 0: 2008
  networks: 4156
  networks with 1 finite fixed points: 2476
  networks with 2 finite fixed points: 523
  networks with 3 finite fixed points: 215
  networks with 4+ finite fixed points: 942
  networks with a continuum (selection not claimed): 147
  networks without a finite fixed point: 801
  other simple cycles through a positive value: 6428
  points classified from original coordinates: 333
  simulations agreeing: 10120
  tight simple cycles inside the zero set: 17661
  tight simple cycles through a positive value: 12932
All checks passed.
```

In every network with several finite fixed points, the stable one, when there was one, was the greatest. Every degenerate point was a greatest finite fixed point whose zero set held a gain-one closed walk.

## Related work

- The theorem sits close to the theory of monotone and concave or subhomogeneous dynamical systems. That theory gives uniqueness and attractivity of positive equilibria, and limit-set trichotomies: Smith's monotone dynamical systems (H. L. Smith, *Monotone Dynamical Systems*, AMS, 1995), Hirsch's work on cooperative systems, and [Krause](https://doi.org/10.1016/S0362-546X(01)00281-4)'s concave Perron–Frobenius theory. Those results concern maps without the zero patterns and maxima that create the many fixed points here.
- The [fixed-level note](mobius-fixed-levels.md) supplies the generators and the lattice of fixed points. The [least-fixed-point note](max-coupled-networks.md) uses the same multiplicative Bellman–Ford on zero-preserving edges to decide uniqueness.

No source checked states a selection theorem for max-coupled networks with zero patterns, or the growth-cycle criterion. These results are unreferenced in the sources checked, which is weaker than knowing they are new.

## Formalization

**Status.** This note is the Möbius case of [result 10](../../../RESULTS.md#result-10) of the results list, whose status part by part is in the [concave selection note](concave-selection.md#formalization). Here: **[Lean](../../../RESULTS.md#status-tags)** for the order-theoretic core of Theorem 4, for Proposition 1 in a stronger form that needs no concavity, and for the three zero-set verdicts of Corollary 3 as statements about the dynamics, with the declarations below. **proof + check** for the step of Corollary 3 that reads the multiplier class off the zero set, and for the algorithm and its cost. The checker above enumerates every finite fixed point, classifies it by its tight simple cycles and by simulation on 4,156 networks, and requires three broken variants to fail.

The ingredients of the selection proof are formalized. These are concavity of nonnegative Möbius maps and the characterization of a holonomy that is the identity on an interval, the equality case of Lemma 2 ([`IsNonnegMobius.concaveOn`, `IsNonnegMobius.eqOn_id_Icc_iff`](../../../Maths/Recursion/ConcaveCrossing.lean)), and closure of fixed points under joins ([`isFixedPt_bellman_sup`](../../../Maths/Multitubes/HolonomyGeneration.lean)). Also formalized are which holonomy fixed points occur above the least fixed point ([`trichotomy_of_isTightAt`](../../../Maths/Multitubes/MobiusFixedLevels.lean)), and the classification of generators with the activation threshold that makes an activation generator the least fixed point positive on its component ([`leastLaxMajorant_sup_update_trichotomy`, `ofReal_le_of_isLaxSection`](../../../Maths/Multitubes/MobiusFixedLattice.lean)). Generation of fixed points by finite joins of generators is formalized as well ([`exists_finset_sup_eq`, `fixedPointsOrderIsoLowerSet`](../../../Maths/Multitubes/MobiusFixedLattice.lean)). The slope bound of Lemma 2 is formalized for Möbius holonomies ([`IsNonnegMobius.deriv_mobius_le`, `IsNonnegMobius.deriv_mobius_eq_one_iff`](../../../Maths/Recursion/ConcaveMultiplier.lean), [`deriv_holonomy_ofMobius_le`](../../../Maths/Multitubes/MobiusSelection.lean)), and so is the order-theoretic core of Theorem 4: a finite fixed point whose zero set contains no activating closed walk is the greatest finite fixed point, and two such points coincide ([`IsConcaveOnFinite.isGreatest_of_zeroSet`, `IsConcaveOnFinite.eq_of_zeroSet`](../../../Maths/Multitubes/MobiusSelection.lean)). Proposition 1 is formalized in a stronger form, for every monotone transport that agrees on finite values with a real transport, with no concavity. Suppose the tight edge maps are differentiable at the point, with a right derivative at a value $0$, and the other edge maps are continuous there. If every tight closed walk has multiplier below one, the finite fixed point is exponentially stable, not only asymptotically: the Bellman operator contracts the deviation from $y$ weighted by a gauge of the slopes. A tight closed walk with multiplier above one makes any family unstable that is finite at its base ([`Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one`, `Maths.Transport.exists_gauge_bellman_iterate_mem_Icc_of_walkProd_lt_one`, `Maths.Transport.not_isLyapunovStable_bellman_of_one_lt_walkProd`](../../../Maths/Multitubes/Linearization.lean)). Of Corollary 3, the three zero-set verdicts are formalized for concave networks as statements about the dynamics. A closed walk in $Z(y)$ with gain product above one makes $y$ unstable ([`Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_one_lt_slopeAtZero`](../../../Maths/Multitubes/ConcaveDynamics.lean)). Gain products below one in $Z(y)$ give exponential stability, provided the tight closed walks through positive values have multiplier below one and the Hölder bounds at $0$ hold, which Möbius maps satisfy with exponent one ([`Maths.Transport.IsConcaveOnFinite.isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one`](../../../Maths/Multitubes/ConcaveLinearization.lean)). When no tight closed walk above the least fixed point has an identity holonomy, a largest gain product of exactly one gives asymptotic but not exponential stability ([`Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_and_not_isExponentiallyStable_bellman`](../../../Maths/Multitubes/ConcaveLinearization.lean)). In these statements the gain of a closed walk is the slope at zero of its holonomy, and for exponential stability the product of the slopes at zero of its edges. The step of the proof of Corollary 3 that reads the multiplier class off the zero set, namely that without live rays every tight closed walk leaving $Z(y)$ has multiplier below one, is not formalized.

Theorem 4 is the Möbius case of a selection theorem for max-coupled networks of arbitrary continuous, concave, nondecreasing edge maps, smooth or not, proved in the [concave selection note](concave-selection.md). There the absence of live rays is replaced by a weaker hypothesis, that no tight closed walk has a holonomy equal to the identity below its base value. That note also shows that the degenerate class here, a greatest finite fixed point whose zero set holds a closed walk of gain exactly one and none of gain above one, is asymptotically stable but not exponentially stable.
