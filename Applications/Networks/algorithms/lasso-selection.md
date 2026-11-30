# Least fixed points from closed-walk thresholds

The [strongly polynomial solver](strongly-polynomial-networks.md) finds the least fixed point of a max-coupled network of clamped Möbius maps with an oracle that relaxes backwards from a guessed level. This note works forwards. From each vertex $b$ it finds the largest threshold $\theta_b$ of a closed walk at $b$ with at most $n$ edges, by running Bellman–Ford forwards from trial levels and jumping to the threshold of the best closed walk that comes back. Seeding each vertex with $\max(\ell_b,\theta_b)$ and relaxing $n-1$ times gives $x^*$. Every positive coordinate comes with a certificate: a floor or a simple cycle whose threshold, carried along a simple path, attains the value.

Two rules choose the jumps. **Batched comparison** of path maps takes $O(n^3(n+m)\log(2+n+m))$ exact operations, clamps included, against $O(n^3(n+m)^2)$ for T5A. The gain comes from resolving comparisons in batches, in the manner of Megiddo (1983) and Cole (1987), rather than from going forwards. The comparisons in each round of T5A's symbolic run have the same layered form, and the same batching should give T5A the same count; that is not written out here. What forward selection adds is the certificate, and a primitive that only evaluates maps forwards. The **greedy rule** jumps on the closed walk that is best at the current level. It needs no symbolic comparison and takes $O(nL)$ jumps per vertex for unclamped maps with $L$-bit data. Whether it has a bound in $n$ and $m$ alone is open. The algorithms and their proofs are by Codex.

## Model

The network is that of the strongly polynomial note: vertices $V$, $n=|V|$, $m$ edges $u\to v$ with maps $E_e=\operatorname{clamp}_{[l_e,k_e]}T_e$, where $T_e$ is a nonnegative Möbius map and $0\le l_e\le k_e\le\infty$, and rational floors $\ell_v\ge0$. The maps are nondecreasing, continuous and subhomogeneous. The **threshold** of such a map is $\pi(h)=\inf\{t>0:h(t)\le t\}$, with $\inf\varnothing=\infty$. By T1 there, for finite $t>0$, $h(t)>t$ exactly when $t<\pi(h)$, and $h(\pi(h))=\pi(h)$ when $0<\pi(h)<\infty$. Write $h_W$ for the map of a walk $W$. The positivity reduction L2 restricts the network to the support of $x^*$, in linear time, so below $x^*>0$ everywhere and $n$ counts the remaining vertices.

## Seeds from closed walks

**Lemma 1.** For a vertex $b$, let
$$
H_b(t)=\max\{h_W(t):W\text{ a closed walk at }b,\ |W|\le n\},\qquad\theta_b=\max_W\pi(h_W),
$$
where the empty walk contributes the identity. For finite $t>0$, $H_b(t)>t$ exactly when $t<\theta_b$. Relaxing forwards $n-1$ times from the seeds $s_b=\max(\ell_b,\theta_b)$ gives $x^*$.

*Proof.* There are finitely many such walks, so the first claim is T1 applied to each. Every closed-walk threshold at $b$ is at most $x^*_b$: a finite $x^*_b$ satisfies $h_W(x^*_b)\le x^*_b$ by laxity around $W$, and an infinite one bounds nothing. Simple cycles are among the walks, so the seeds dominate those of the lasso formula T3 and lie below $x^*$. T3 needs only simple paths from its seeds, which $n-1$ relaxations cover, and relaxation never exceeds $x^*$. $\square$

**The primitive.** Set the label of $b$ to $t$, leave the others absent, and relax every edge from a present label synchronously for $n$ rounds, keeping the previous labels and a predecessor whenever a label rises. Because the maps are nondecreasing, the label of $b$ at the end is $H_b(t)$ and the predecessors give a closed walk attaining it, in $O(n(n+m))$ operations. The primitive uses no residual and no enumeration of cycles.

**Path maps.** If $h=\operatorname{clamp}_{[l,k]}M$ and $E=\operatorname{clamp}_{[j,k']}N$, then $E\circ h=\operatorname{clamp}_{[E(l),E(k)]}(NM)$, by checking the three ranges of $M$, since $N$ and $E$ are nondecreasing. The bounds may also be taken as the images of $0$ and $\infty$. So every walk map is $\operatorname{clamp}_{[h_W(0),h_W(\infty)]}R_W$ with $R_W$ the product of the raw matrices. Its threshold is $\operatorname{clamp}_{[h_W(0),h_W(\infty)]}\pi(R_W)$, and for raw $R=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ the sign of $R(t)-t$ is that of $-ct^2+(a-d)t+b$. On $t>0$ a walk map has at most three pieces, each constant or fractional linear. Two walk maps therefore change order only at the real roots of the pairwise differences of their pieces, boundedly many, and coinciding pieces need no breakpoint.

## Batched selection

**Theorem 2.** On a rational clamped Möbius network, all coordinates of $x^*$, and a certificate for each positive one, take $O(n^3(n+m)\log(2+n+m))$ exact operations: comparisons, quadratic roots and field operations of bounded degree. Operands have $O(nL)$ bits, as rationals or as numbers $p+q\sqrt r$.

*Proof.* Fix $b$ and keep an interval $(l,h)$, initially $(0,\infty)$, with $l<\theta_b\le h$ when $\theta_b>0$, and $l=0$ throughout when $\theta_b=0$. Build the walks of length $1,\dots,n$ from $b$ in synchronous layers. In each layer every reachable vertex keeps one path map that is largest throughout the current interval. The candidates at a vertex for the next layer are its current winner and one extension of the winner at each source of an incoming edge. When the interval shrinks, earlier winners stay winners on it.

Within each group of candidates, form disjoint pairs. A pair with no breakpoint in $(l,h)$ has one winner on the whole interval, read off by a sign just left of $h$, or by leading terms when $h=\infty$. For the other pairs, collect their breakpoints in the interval and take the median $r$. Call the primitive at $r$. If $H_b(r)\le r$, set $h=r$. Otherwise take the maximizing walk $W$ and jump to $s=\pi(h_W)>r$. If $s=\infty$ or $H_b(s)\le s$, then $s=\theta_b$, and $W$ is returned. Otherwise set $l=s$. Either way at least half of the remaining breakpoints leave the interval. Keep the pairing until at least half its pairs are resolved, then keep both members of each unresolved pair and pair again.

*Counting.* With $p$ pairs there are at most $Dp$ breakpoints for a constant $D$, so after $O(1+\log D)$ medians fewer than half the pairs still have one inside. A layer with excess $e=\sum_j(k_j-1)_+$ over its required winners has at least $e/2$ disjoint pairs, so each pairing phase removes at least $e/4$ candidates, and a layer takes $O(\log(2+n+m))$ phases. The sorting work is $O((n+m)\log(2+n+m))$ per layer. With $n$ layers per vertex and $n$ vertices, the $O(n^2\log(2+n+m))$ calls of the primitive dominate.

*Correctness.* In the last layer the winner $W$ at $b$ realizes $H_b$ on the final interval. If $\theta_b>0$, points just below it, or arbitrarily large points when $\theta_b=\infty$, have $h_W(t)>t$, so $\pi(h_W)=\theta_b$. If $\theta_b=0$, every eligible walk has threshold $0$, which also covers a vertex with no nonempty closed walk.

*Sizes.* After integer scaling, products of at most $n$ rational matrices have $O(nL)$-bit entries. A bound produced by consecutive clamps is the image of a clamp constant or of $0$ or $\infty$ under a suffix of the walk, so it has the same size. Breakpoints are roots of bounded degree with $O(nL)$-bit coefficients. Each call of the primitive evaluates walk maps of length at most $n$ at one breakpoint or one threshold, so it stays in that number's quadratic field, and comparing numbers from different quadratic fields takes a bounded number of rational operations. $\square$

## Certificates

Keep a maximizing seed and predecessor through the final $n-1$ relaxations. A winning closed walk $W$ with threshold $s>0$ satisfies $h_W(t)>t$ just left of $s$, or for large $t$ when $s=\infty$. Scan $W$ from the end to its first repeated vertex, $W=ADB$ with $D$ a simple cycle and $B$ a simple suffix. If $AB$ still satisfies $h_{AB}(t)>t$ there, erase $D$ and repeat. Otherwise
$$
h_B(h_D(h_A(t)))>t\ge h_B(h_A(t)),
$$
so $h_D(y)>y$ for $y=h_A(t)$, and then $h_D(y)\le\pi(h_D)$, by monotonicity and the threshold property, also when $y=0$. Hence $h_B(\pi(h_D))\ge s$: the simple cycle $D$, followed by $B$ and then by the final path, attains at least the value. A repeated vertex on that path is handled the same way at the now fixed seed. Either erasing the cycle keeps the value, or its threshold followed by its simple suffix attains at least the value. Every candidate lies below $x^*$, so all of these attain it exactly. The simple paths and cycles are those of T3, which may share vertices. With the substitution $B(x^*)=x^*$ as the upper certificate, the certificates prove leastness. The extraction costs $O(n^2)$ per vertex.

## The greedy rule

**Theorem 3.** For an unclamped network, repeatedly choosing a closed walk $W$ at $b$ that maximizes $h_W(t)$ at the current level $t>0$ and jumping to $\pi(h_W)$ reaches $\theta_b$ within $O(nL)$ jumps from a suitable rational starting level. It needs no symbolic comparison and no bisection.

*Proof.* Scale each matrix to integers of absolute value at most $K\ge2$. Entries of products along walks of length at most $n$ are at most $D=(2K)^n$. Start at $t_0=1/(4D+2)$. If the intercept $b$ of a walk matrix is a positive integer, its polynomial $-ct^2+(a-d)t+b$ is positive at $t_0$. If $b=0$, a finite positive threshold is $(a-d)/c\ge1/D$. So $t_0$ lies below every positive threshold. If no walk improves at $t_0$, then $\theta_b=0$. A later test that does not improve certifies the current threshold, and an infinite jump ends the run.

For $t>0$ consider the normalized excess
$$
G(t)=\frac{H_b(t)}t-1=\max_W\Bigl(\frac{h_W(t)}t-1\Bigr),\qquad\frac{h_W(t)}t=\frac b{dt}+\frac{ad-bc}{d(ct+d)} .
$$
Each term is convex and nonincreasing, so $G$ is too. At an improving test at $t_i$, put $G_i=G(t_i)$ and let $s_i$ be minus the derivative of the selected term there. A selected term with zero slope has infinite threshold, so otherwise $s_i>0$. The tangent at $t_i$ lies below the selected term, which vanishes at $t_{i+1}$, so $t_{i+1}-t_i\ge G_i/s_i$. At the next improving test, the tangent of the newly selected term at $t_{i+1}$, read back at $t_i$, gives
$$
G_{i+1}\le G_i-s_{i+1}(t_{i+1}-t_i)\le G_i\Bigl(1-\frac{s_{i+1}}{s_i}\Bigr).
$$
So at each jump either the excess or the slope halves, and both sequences decrease, whatever the ties. Each positive $G_i$ and $s_i$ is a bounded-degree expression in a walk matrix of length at most $n$ and in a rational starting level or a quadratic threshold, all with $O(nL)$-bit data. Its nonzero rational norm puts it between $2^{-O(nL)}$ and $2^{O(nL)}$, so only $O(nL)$ halvings are possible. $\square$

The label-correcting algorithm of Dadush, Koh, Natura and Végh (ESA 2021), strongly polynomial for linear two-variable systems, suggests that a greedy rule might have a bound in $n$ and $m$ alone. Its subpath monotonicity theorem is not transferred here.

## Where it stops

- **Each vertex is solved apart.** Both rules find $\theta_b$ for one $b$ at a time, which is where the factor $n$ in front comes from.
- **The greedy bound depends on $L$.** A bound in the graph size alone needs the batched comparisons.
- **Subhomogeneity.** The threshold property, and with it the jumps, fails for maps with negative shifts, as for the oracle of the strongly polynomial note (counterexample N1 there).

## Run the example and the check

```sh
echo '{"floors": {"x": "1/2"}, "edges": [{"source": "x", "target": "y", "map": [2, 0, 1, 1]},
      {"source": "y", "target": "x", "map": [3, 0, 2, 1]}]}' | python3 lasso_selection.py
python3 lasso_selection.py --greedy < network.json   # unclamped networks only
python3 lasso_selection_check.py --quick   # about 7 s
python3 lasso_selection_check.py           # about 22 s
```

`solve(network, witnesses=True)` in [`lasso_selection.py`](lasso_selection.py) also returns the certificates. [`lasso_selection_check.py`](lasso_selection_check.py) compares the least fixed points of pinned and random networks, up to seven vertices and with clamps on many, exactly with the strongly polynomial solver, and checks that every certificate is a floor or a simple cycle followed by a simple path that attains the value. On networks with at most three vertices it compares the selected threshold at every vertex with enumeration of all closed walks of length at most $n$. It runs the greedy rule on every unclamped network, counts calls of the primitive, and replays an example in which the best closed walk at the current level changes at each threshold reached. It requires two broken variants to fail: a primitive with $n-1$ rounds, which misses Hamiltonian cycles, and certificates by plain loop erasure. One run printed:

```text
562 networks (209 clamped) agree with the strongly polynomial solver; 1927 certificates attain their values; 570 selected thresholds agree with enumeration; at most 1.50 n^2 log2(2 + n + m) primitive calls.
M1, primitive with n - 1 rounds: wrong on 6/150 networks. M2, plain loop erasure: a certificate fails on 1/150.
All checks passed in 21.6 s.
```

## Formalization

**Status** of the forward-selection sentence of [result 2](../../../RESULTS.md#result-2) of the results list. **[proof + check](../../../RESULTS.md#status-tags)** for Lemma 1, Theorems 2 and 3 and the certificates. Lemma 1 rests on two formalized results of the strongly polynomial note: the threshold property T1, in [`Subhomogeneous`](../../../Maths/Recursion/Subhomogeneous.lean) (`Maths.Subhomogeneous.IsSubhomogeneous.lt_apply_iff_lt_threshold`), and the lasso formula with threshold seeds T3, in [`SubhomogeneousNetwork`](../../../Maths/Networks/SubhomogeneousNetwork.lean) (`Maths.Transport.isGreatest_thresholdSeed`). Lemma 1 itself, the selection rules and the counts are not in Lean.
