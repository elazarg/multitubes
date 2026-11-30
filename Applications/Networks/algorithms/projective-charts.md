# Affine charts for Möbius networks

Some networks of Möbius maps are affine networks in other coordinates. A Beverton–Holt map $Rt/(1+t/K)$ becomes affine in $-1/t$, and a Riccati step becomes affine once one of its fixed points is moved to infinity. This note decides, for a max-coupled network of nonnegative Möbius maps without clamps, whether one projective change of coordinates per vertex makes every edge an increasing affine map at once, and it solves the network in those coordinates. When a second set of coordinates of this kind exists, the solve is two blocks of Bellman–Ford sweeps, $O(n(n+m))$ operations once the charts are found, against the $O(n^3(n+m)^2)$ of the [strongly polynomial solver](strongly-polynomial-networks.md). The recognition, the solver and their proofs are by Codex.

For a single recursion this is the classical reduction of a Riccati equation by particular solutions: one known solution makes it linear, two make it multiplicative. What the network version adds is one section shared by all edges, found by transport along a spanning tree; the condition that the pole avoid $(0,\infty)$, so that the chart is increasing on all of $[0,\infty]$; and a signed solver in which the second section may cross the operating interval. The chart $x\mapsto x/(1-\lambda x)$ of the [strategy-iteration lower bound](../../DiscreteEventSystems/algorithms/howard-iterations.md) is different: its pole lies above an invariant box, and it serves only on that box.

## Model

The network has vertices $V$, $n=|V|$, and $m$ edges $u\to v$ with maps $T_e(t)=(at+b)/(ct+d)$, where $a,b,c,d\ge0$, $d>0$ and $ad\ge bc$, extended continuously to $[0,\infty]$. The floors $\ell_v\ge0$ are rational. The least fixed point $x^*$ of $x_v=\max(\ell_v,\max_eT_e(x_u))$ is the object. A constant map ($ad=bc$) is folded into the floor of its target. The other maps are invertible on the projective line $\mathbb{RP}^1=\mathbb R\cup\{\infty\}$.

A **pole section** assigns to each vertex a point $p_v\in\mathbb{RP}^1$ outside $(0,\infty)$, that is $p_v\le0$ or $p_v=\infty$, with $T_e(p_u)=p_v$ on every nonconstant edge, $T_e$ acting projectively. The **pole chart** at $v$ is $C_v(x)=-1/(x-p_v)$ for finite $p_v$, and the identity for $p_v=\infty$. It is increasing on $[0,\infty]$, with $C_v(\infty)=0$ and $C_v(0)=1/p_v$, read as $-\infty$ when $p_v=0$. A **second section** is a section $s\ne p$ of the same projective transport. It is real, but it may meet $(0,\infty)$.

## Recognition

**Theorem 1.** On each weakly connected component, there are charts that are increasing projective maps on $[0,\infty]$, one per vertex, in which every nonconstant edge map is affine, exactly when there is a pole section. Deciding this, and finding a pole section and a second section when they exist, takes $O(m+n\log(2+n))$ exact operations. The coordinates of the sections found are rational or lie in one real quadratic field per component.

*Proof.* An affine map with positive slope fixes $\infty$, so pulling $\infty$ back through the charts gives a section, and since each chart is increasing on $(0,\infty)$ its pole lies outside. Conversely, $C_vT_eC_u^{-1}$ fixes $\infty$, so it is affine. Its determinant is positive, because $C_u$ and $C_v$ have determinant $1$ and $T_e$ has $ad-bc>0$, so its slope is positive.

To find the sections, root a spanning tree of the component and transport an unknown point $r$ from the root: $P_v$ is the product of the edge matrices along the tree path, with adjugates for edges crossed backwards. Every section has $p_v=P_vr$. A non-tree edge $e:u\to v$ requires $r$ to be fixed by the discrepancy $D_e=P_v^{-1}T_eP_u$. A scalar discrepancy imposes nothing. A nonscalar $D_e=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$ has as fixed points the roots of $Cr^2+(D-A)r-B=0$, and $\infty$ when $C=0$: at most two points. Take the first nonscalar discrepancy, and test its at most two fixed points against every other discrepancy and against admissibility at every vertex. Loops, parallel edges and edges between strongly connected components all count.

If every discrepancy is scalar, every $r$ gives a section, and $r$ is admissible exactly when it avoids each open arc $P_v^{-1}((0,\infty))$. Sorting the $2n$ endpoints on the projective circle and sweeping the number of arcs that cover each point finds an admissible rational $r$, an endpoint or a midpoint, or shows that there is none. Any other $r$ gives a second section.

Otherwise, if the candidates are conjugate quadratic irrationals, then both pass every test or both fail, since the discrepancies are rational. So a pole section with irrational coordinates comes with its conjugate as a second section, and when there is no second section the pole section is rational. After integer scaling, products of $n$ matrices with $L$-bit entries have $O(nL)$-bit entries. $\square$

## Solving with two sections

**Theorem 2.** Given a pole section and a second section, the least fixed point takes $O(n(n+m))$ further exact operations, whether or not the second section meets $(0,\infty)$.

*Proof.* In the pole charts the network reads $y_v=\max(C_v(\ell_v),\max_e(g_ey_u+h_e))$ with $g_e>0$. The second section is finite in these charts: $q_v=C_v(s_v)$, since two sections that agree at one vertex agree on the component. It satisfies $q_v=g_eq_u+h_e$. Translating by it, $z=y-q$, leaves
$$
z_v=\max\bigl(d_v,\max_{e:u\to v}g_ez_u\bigr),\qquad d_v=C_v(\ell_v)-q_v .
$$
The edge maps are continuous on $[0,\infty]$, so $x^*$ is the supremum of the iterates from the floors. In the $z$ coordinates the $k$-th iterate at $v$ is the largest value $d_w\prod_{e\in W}g_e$ over walks $W:w\to v$ of fewer than $k$ edges. Positive gains preserve signs: walks from positive seeds stay positive, and walks from negative seeds stay negative. In logarithms these are two Bellman–Ford problems. A cycle with gain product above $1$ that a positive value reaches gives $+\infty$, and a cycle with product below $1$ that a negative value reaches gives values increasing to $0$.

The algorithm makes $n-1$ synchronous sweeps from $d$, then one more sweep. That sweep marks each vertex that strictly improves with $+\infty$ if its new value is positive and with $0$ if it is negative, and keeps the old labels elsewhere. Then it makes $n-1$ further sweeps.

*Soundness.* A strict improvement in the extra sweep comes from a walk of exactly $n$ edges that beats every shorter walk. It repeats a vertex, so it has the form $ACB$ with $C$ a cycle entered at the value $w$, and $wG_CG_B>wG_B$, where $G$ denotes gain products. If $w>0$ then $G_C>1$, and pumping $C$ gives $+\infty$. If $w<0$ then $G_C<1$, and pumping gives values increasing to $0$. The new value has the sign of $w$. A zero is never a strict improvement, because a zero seed reaches $v$ along a simple path already.

*Completeness.* A walk whose cycles neither amplify a positive value nor contract a negative one is dominated by a simple path, by repeated loop erasure, and the first $n-1$ sweeps cover simple paths. Take a cycle that amplifies a positive value reached from a seed. Before marking no label is $+\infty$, and if no vertex of the cycle improved, multiplying the inequalities around it would give a product at most $1$. So some vertex of the cycle is marked $+\infty$. Take instead a cycle that contracts a negative value. Either one of its labels is already nonnegative, and that value propagates, or all are negative, and the same product argument gives a strict improvement and a mark $0$. A mark reaches every vertex reachable from it along a simple path, within the last $n-1$ sweeps. $\square$

The labels are read back by $y=z+q$ and $x=p_v-1/y$, with $y=0$ meaning $x=\infty$, $z=-\infty$ meaning $x=0$, and the identity chart where $p_v=\infty$.

*Example.* $T(x)=2x/(1+x)$ with floor $1/2$ fixes $0$ and $1$. The pole section is $0$, with chart $y=-1/x$ and edge map $y\mapsto y/2-1/2$, and the second section is $1$, with $q=-1$. In $z=y+1=1-1/x$ the edge multiplies by $1/2$ from the seed $-1$. The extra sweep marks $0$, so $y=-1$ and $x^*=1$, the limit of an iteration that never reaches it.

## Solving with one section

Without a second section the pole chart turns the network into monotone two-variable inequalities $y_v\ge g_ey_u+h_e$ and $y_v\ge C_v(\ell_v)$, with the chart bound $y_v\le0$ where $p_v$ is finite. By Theorem 1 their data are rational. Vertices that no finite floor reaches along nonconstant edges have $y_v=-\infty$, that is $x^*_v=0$. For any other vertex, the least $y_v$ over its ancestors is $x^*_v$ read through the chart, and infeasibility of the finite system means $y_v=+\infty$, which happens only where $p_v=\infty$. Monotone two-variable systems have strongly polynomial algorithms (Megiddo; Cohen–Megiddo; Hochbaum–Naor; the label-correcting algorithm of Dadush, Koh, Natura and Végh, ESA 2021). The implementation minimizes each coordinate by exact Fourier–Motzkin elimination instead, a reference backend that can take exponential time. In this case the general strongly polynomial solver applies too.

## Algorithm

1. **Recognize.** Fold constant edges into floors. On each weakly connected component, transport along a spanning tree, solve the first nonscalar discrepancy, and test its fixed points, or sweep the arcs when every discrepancy is scalar.
2. **Solve.** With a second section, run the signed sweeps of Theorem 2. With one section, solve the monotone two-variable system.
3. **Read back** through the inverse charts.

## Where it stops

- **Most networks have no pole section.** Two maps at one vertex whose fixed points are disjoint, such as $(t+1)/(t+2)$ and $2t/(t+1)$, already exclude one. About two in five networks of the check's random pool have none.
- **Clamps.** A clamped map is not projective, so recognition takes unclamped maps only.
- **Decreasing maps.** When some maps decrease, reciprocals at the vertices of one sign class make every edge increasing exactly when the signed graph is balanced, which a spanning forest and one pass over the edges decide. A reciprocated vertex then takes a minimum, so a balanced system is a two-player network, and its least solution is the least solution in the order reversed at the reciprocated vertices. An unbalanced system needs a [doubled network](../../ProgramSemantics/algorithms/exact-intervals.md), where leastness does not force the two sheets to be reciprocal. For $x=\max(x,2/(1+x))$, whose least solution is $1$, the doubled equations $p=\max(p,2q/(1+q))$ and $q=\min(q,(1+p)/2)$ have the least solution $(0,0)$, and $0\ne1/0$. The exact-interval analysis uses the doubled network for interval hulls, not for fixed points.

## Run the example and the check

```sh
echo '{"floors": {"x": "1/2"}, "edges": [{"source": "x", "target": "y", "map": [2, 0, 1, 1]},
      {"source": "y", "target": "x", "map": [3, 0, 2, 1]}]}' | python3 projective_charts.py
python3 projective_charts_check.py --quick   # about 12 s
python3 projective_charts_check.py           # about 40 s
```

The example couples two Beverton–Holt maps that fix $0$ and $1$. The pole section is $0$, the second section is $1$, and both coordinates converge to $1$. [`projective_charts_check.py`](projective_charts_check.py) compares both solvers, the signed sweeps and the elimination backend, exactly with the strongly polynomial solver. It covers networks drawn from a pool of maps that share the fixed points $0$ or $\infty$, networks built with a rational pole at every vertex, affine networks built around a section that is positive somewhere, so that the pole is $\infty$ and amplifying cycles give infinite marks, and networks whose pole section is irrational, in $\mathbb Q(\sqrt5)$, with its conjugate as a second section inside $(0,\infty)$. It requires two broken variants of the signed solver to fail: one with no marking sweep, and one that marks every improvement $+\infty$. One run printed:

```text
693 recognized networks agree with the strongly polynomial solver (491 with a second section, 150 with an irrational pole section; 43 need an infinite mark and 146 a zero mark); 107 random networks have no pole section.
M1, no marking sweep: wrong on 187/694 networks. M2, every mark infinite: wrong on 147/694.
All checks passed in 39.7 s.
```

## Formalization

**Status** of the charts item of [result 15](../../../RESULTS.md#result-15) of the results list. **[proof + check](../../../RESULTS.md#status-tags)** for Theorems 1 and 2 and the one-section reduction. Nothing here is in Lean. The tree transport is the rooted section of an exact transport, formalized in [`Exact`](../../../Maths/Multitubes/Exact.lean) (`Maths.Transport.rootedSection`, `Maths.Transport.hasRootPathIndependence_iff_unique_section`), but the projective transport and its charts are not.
