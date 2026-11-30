# Least fixed points from closed-walk thresholds

The [strongly polynomial solver](strongly-polynomial-networks.md) finds the least fixed point of a max-coupled network of clamped Möbius maps with an oracle that relaxes backwards from a guessed level. This note works forwards. From each vertex $b$ it finds the largest threshold $\theta_b$ of a closed walk at $b$ with at most $n$ edges, by running Bellman–Ford forwards from trial levels and jumping to the threshold of the best closed walk that comes back. Seeding each vertex with $\max(\ell_b,\theta_b)$ and relaxing $n-1$ times gives $x^*$. Every positive coordinate comes with a certificate: a floor or a simple cycle whose threshold, carried along a simple path, attains the value.

Two rules choose the jumps. **Batched comparison** of path maps takes $O(n^3(n+m)\log(2+n+m))$ exact operations, clamps included, against $O(n^3(n+m)^2)$ for T5A. The gain comes from resolving comparisons in batches, in the manner of Megiddo (1983) and Cole (1987), rather than from going forwards. The comparisons in each round of T5A's symbolic run have the same layered form, and the same batching should give T5A the same count; that is not written out here. What forward selection adds is the certificate, and a primitive that only evaluates maps forwards. The **greedy rule** jumps on the closed walk that is best at the current level. It needs no symbolic comparison and takes $O(nL)$ jumps per vertex for unclamped maps with $L$-bit data. Theorems 4 and 5 bound its jumps by a polynomial in $n$ and $m$ alone, whatever walk it picks among maximizers, without clamps and with them, so the greedy rule is strongly polynomial too, with a larger polynomial. The algorithms and their proofs are by Codex.

## Model

The network is that of the strongly polynomial note: vertices $V$, $n=|V|$, $m$ edges $u\to v$ with maps $E_e=\operatorname{clamp}_{[l_e,k_e]}T_e$, where $T_e$ is a nonnegative Möbius map and $0\le l_e\le k_e\le\infty$, and rational floors $\ell_v\ge0$. The maps are nondecreasing, continuous and subhomogeneous. The **threshold** of such a map is $\pi(h)=\inf\{t>0:h(t)\le t\}$, with $\inf\varnothing=\infty$. By T1 there, for finite $t>0$, $h(t)>t$ exactly when $t<\pi(h)$, and $h(\pi(h))=\pi(h)$ when $0<\pi(h)<\infty$. Write $h_W$ for the map of a walk $W$. The positivity reduction L2 restricts the network to the support of $x^*$, in linear time, so below $x^*>0$ everywhere and $n$ counts the remaining vertices.

## Seeds from closed walks

**Lemma 1.** For a vertex $b$, let
$$
H_b(t)=\max\{h_W(t):W\text{ a closed walk at }b,\ |W|\le n\},\qquad\theta_b=\max_W\pi(h_W),
$$
where the empty walk contributes the identity. For finite $t>0$, $H_b(t)>t$ exactly when $t<\theta_b$. Relaxing forwards $n-1$ times from the seeds $s_b=\max(\ell_b,\theta_b)$ gives $x^*$.

*Proof.* There are finitely many such walks, so the first claim is T1 applied to each. Every closed-walk threshold at $b$ is at most $x^*_b$: a finite $x^*_b$, positive after the reduction, satisfies $h_W(x^*_b)\le x^*_b$ by laxity around $W$, and an infinite one bounds nothing. Simple cycles are among the walks, so the seeds dominate those of the lasso formula T3 and lie below $x^*$. T3 needs only simple paths from its seeds, which $n-1$ relaxations cover, and relaxation never exceeds $x^*$. $\square$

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

## A graph-size bound for the greedy rule

**Theorem 4.** Put $M=n(n+m)$. On an unclamped network, from any positive starting level and whatever maximizing walk is chosen at each test, the greedy rule takes $O(M^5\log^4(2M))$ jumps per vertex. From the start of Theorem 3 both this bound and $O(nL)$ hold.

*Setting.* Unroll the closed walks at $b$ into a layered graph: $n$ layers, each with a copy of every edge and a wait of gain $1$ at every vertex, and paths from the copy of $b$ before the first layer to the copy after the last. There are at most $M$ layered edges, every path has exactly $n$ of them, and none occurs twice on a path. The first jump may be discarded: if it is finite, $H(0)\le h_{W_0}(t_1)=t_1$. A path through a constant edge is constant, with value at most $H(0)\le t_1\le t_i$, so it is never an improving maximizer. Delete constant edges and trim. The waits keep $H$ unchanged for $t\ge t_1$. Write $B_0$ for $H(0)$ before the deletion. Every remaining map has $ad>bc$, so $a,d>0$.

In the reciprocal coordinate $z=-1/t$ a path map with matrix $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ becomes
$$
g(z)=\frac{dz-c}{a-bz},\qquad g'(z)=\frac{ad-bc}{(a-bz)^2},\qquad z<0,
$$
strictly increasing and convex. The excess $F(z)=\max_Wg_W(z)-z$ is convex and nonnegative, with $F(0)=0$. At improving tests put $z_i=-1/t_i$, $F_i=F(z_i)$, $s_i=1-g_{W_i}'(z_i)$ and $\Delta_i=z_{i+1}-z_i$. The supporting line of $g_{W_i}$ at $z_i$ gives $0<s_i\le1$. Since $-s_i$ is a subgradient of $F$ at $z_i$, the $s_i$ do not increase, and as in Theorem 3,
$$
F_i/s_i\le\Delta_i\le(F_i-F_{i+1})/s_{i+1}.\tag{1}
$$
Let $Y_v(t)$ be the best value at the layered vertex $v$ from the level $t$, and $y_v=-1/Y_v$. Each $Y_v$ is positive, strictly increasing and subhomogeneous, and every prefix of a selected path attains it, because suffixes are strictly increasing.

**Lemma 5 (blocks).** Let $i_0,\dots,j$ be consecutive improving tests whose $s_i$ lie in one dyadic interval $[\sigma,2\sigma)$, and either (i) whose $t_i$ lie in one dyadic interval, or (ii) with every $t_i\ge256\,n\,t_1$ and every $s_i\ge1/(16n)$. Then $j-i_0=O(M\log(2n))$.

*Proof.* By (1), $F_{i+1}\le F_i(1-s_{i+1}/s_i)<F_i/2$ within the block. Fix the reference point $\tau=z_j$ and the loss $D_i=\max_Wg_W(\tau)-g_{W_i}(\tau)$. For $i\le j-2$,
$$
\tfrac12F_{i+1}\le D_i\le5F_{i+1}.\tag{2}
$$
For the upper bound, $D_i=F_j+\tau-g_{W_i}(\tau)\le F_j+s_i(\tau-z_{i+1})$, by convexity of $g_{W_i}$ at its fixed point $z_{i+1}$, where its slope is at least $1-s_i$. Summing $\Delta_k\le F_k/s_{k+1}$ over $i<k<j$, with $s_i\le2s_{k+1}$ and the excess halving at each step, gives $s_i(\tau-z_{i+1})\le4F_{i+1}$.

For the lower bound under (i), the quotient $k(z)=(g_{W_i}(z)-z)/(z_{i+1}-z)$ is a positive constant if $b=0$, and otherwise equals $b(r'-z)/(a-bz)$, where $r'\ge0$ is the other root of $bz^2+(d-a)z-c$. Since $|\tau|\ge|z_i|/2$, $k(\tau)\ge k(z_i)/2=F_i/(2\Delta_i)\ge s_{i+1}/2$. Also $\tau-z_{i+1}\ge\Delta_{i+1}\ge F_{i+1}/s_{i+1}$, so $D_i\ge\tau-g_{W_i}(\tau)=k(\tau)(\tau-z_{i+1})\ge F_{i+1}/2$. Under (ii), $b/d=h_{W_i}(0)\le B_0\le t_1$ and $t_i<h_{W_i}(t_i)\le(a/d)t_i+b/d$ give $b/(at_i)\le B_0/(t_i-B_0)$, so
$$
g_{W_i}'(0)-g_{W_i}'(z_i)\le\bigl(1+B_0/(t_i-B_0)\bigr)^2-1\le1/(32n)\le s_i/2 .
$$
Hence $1-g_{W_i}'\ge s_i/2$ between $z_{i+1}$ and $\tau$, and integrating gives the same lower bound.

For a layered edge $e:u\to v$ the slack $\delta_e=y_v(\tau)-g_e(y_u(\tau))\ge0$ is fixed for the block. For an occurrence of $e$ in $W_i$ with suffix $S$ from $v$, put $w_{e,i}=g_S'(y_v(z_i))$, which is $1$ for the empty suffix. Telescoping along $W_i$,
$$
D_i=\sum_{e\in W_i}\bigl[g_S(y_v(\tau))-g_S(g_e(y_u(\tau)))\bigr],
$$
and both arguments of each term lie in $[y_v(z_i),y_v(\tau)]$. There the derivative of $g_S$ lies between $w_{e,i}$ and $4w_{e,i}$. Under (i) this is because $Y_v(t_j)\le2Y_v(t_i)$, by subhomogeneity. Under (ii), write $S=(Ax+B)/(Cx+D)$: then $B/D\le B_0$ and $S(Y_v(t_i))>t_i$ give $B/(AY_v(t_i))\le B_0/(t_i-B_0)$, and the derivative $(AD-BC)/(A+B/Y)^2$ varies by a factor at most $(1+B_0/(t_i-B_0))^2\le4$. So
$$
\sum_{e\in W_i}w_{e,i}\delta_e\le D_i\le4\sum_{e\in W_i}w_{e,i}\delta_e .\tag{3}
$$
If $e$ recurs in a later $W_k$ of the block, then $w_{e,k}\ge w_{e,i}$: each chosen suffix maximizes the return from $v$, so its derivative is a subgradient of the convex maximum of the suffix maps, taken at $y_v(z_k)\ge y_v(z_i)$. Some $e\in W_i$ has $w_{e,i}\delta_e\ge D_i/(4n)>0$, while $D_k\le10\cdot2^{-(k-i)}D_i$ by (2). By (3) at $k$, $e$ cannot recur once $2^{k-i}>40n$. So every $\lceil\log_2(40n)\rceil+1$ tests exclude a new layered edge from the rest of the block, and the block has $O(M\log(2n))$ tests. $\square$

**Lemma 6 (scales).** For $M$ fixed real weights, the positive absolute values of their sums with coefficients in $\{-1,0,1\}$ lie in $O(M\log(2M))$ dyadic intervals.

*Proof.* Take a representative from every other occupied interval. In decreasing order each is more than twice the next, so their $2^k$ subset sums are distinct. Each subset sum combines the weights with integer coefficients in $[-k,k]$, so $2^k\le(2k+1)^M$ and $k=O(M\log(2M))$. $\square$

This is a geometric-sums bound of the kind used to analyze the Newton–Dinkelbach method (Dadush, Koh, Natura and Végh, ESA 2021, Lemma 3.5 of the full version).

*Near-unit slopes.* For an edge put $\gamma_e=a/d$, $\alpha_e=b/a$ and $\beta_e=c/d$, so that $T_e(x)=\gamma_ex(1+\alpha_e/x)/(1+\beta_ex)$ and $xT_e'(x)/T_e(x)=(1-\alpha_e\beta_e)/\bigl((1+\alpha_e/x)(1+\beta_ex)\bigr)$. Along $W_i$, with prefix inputs $x_e$ at $t_i$, put $A=\sum\log\gamma_e$, $D=-\sum\log(1-\alpha_e\beta_e)$, $P=\sum\log(1+\alpha_e/x_e)$, $Q=\sum\log(1+\beta_ex_e)$ and $R=h_{W_i}(t_i)/t_i>1$. Since $g_{W_i}'(z_i)$ is the product of these elasticities divided by $R$,
$$
\log R=A+P-Q,\qquad S_i=-\log(1-s_i)=A+2P+D,\tag{4}
$$
so $P+Q+D\le S_i$ and $|A|\le S_i$. When $s_i<1/(16n)$, every edge of $W_i$ has $\alpha_e/x_e\le1/n$ and $\beta_ex_e\le1/n$.

Cut the positive axis at the solutions of $Y_u(t)=n\alpha_e$ and $\beta_eY_u(t)=1/n$ over all layered edges $e:u\to v$, at most $2M$ points. On each open interval $I$ between them, the edges passing both tests form a fixed subgraph. Let $p_u$ be the largest product of the $\gamma_e$ along its paths to $u$; by induction $Y_u(t)\ge e^{-1}p_ut$ on $I$. A selected $W_i$ with $t_i\in I$ and small $s_i$ lies in the subgraph, and a prefix of it with gain product $p$ has the value $Y_u(t_i)\le e\,p\,t_i$, so $e^{-2}p_u\le p\le p_u$. If $r=t_{i+1}$ is finite and in $I$, the inputs along $W_i$ at $r$ lie between those at $t_i$ and the best ones at $r$, so both tests still hold and every prefix value lies between $e^{-3}p_ur$ and $e\,p_ur$, as at $t_i$. With $B_W=\sum\alpha_e/p_u$ and $C_W=\sum\beta_ep_u$ over the edges of $W_i$, this gives $P\asymp B_W/q$ and $Q\asymp C_Wq$ at $q=t_i$ and $q=r$. At the threshold, $A+P(r)=Q(r)$. So $r$ is within a constant factor of $B_W/|A|$ when $P(r)\ge2Q(r)$, of $|A|/C_W$ when $Q(r)\ge2P(r)$, and of $\sqrt{B_W/C_W}$ otherwise. If $P$ and $Q$ both vanished, $W_i$ would be a scaling, with no finite positive threshold. By Lemma 6, $|A|$, $B_W$, $C_W$ and $D$ each occupy $K=O(M\log(2M))$ dyadic intervals on $I$, so the thresholds that stay in $I$ occupy $O(K^2)$ intervals. Within one of them, $T\le t_i<2T$, (4) gives $s_i\asymp|A|+B_W/T+C_WT+D$, which occupies $O(K)$ intervals.

*Proof of Theorem 4.* The $t_i$ increase and the $s_i$ do not, so the tests in any product of a level interval and a slope interval are consecutive. Tests with $s_i\ge1/(16n)$ fall into $O(\log(2n))$ slope intervals, and into $O(\log(2n))$ level intervals up to $256\,n\,t_1$, beyond which (ii) needs none. By Lemma 5 they number $O(M\log^3(2n))$. Tests with smaller $s_i$ fall into $O(M)$ intervals $I$, $O(K^2)$ level intervals and $O(K)$ slope intervals, apart from $O(M)$ tests at the cut points and the first test in each $I$. By Lemma 5(i) they number $O(M\cdot K^2\cdot K\cdot M\log(2n))=O(M^5\log^4(2M))$. The first jump and a final infinite jump add two. $\square$

Each jump costs one call of the primitive, $O(n(n+m))$ operations on numbers of $O(nL)$ bits, so forward selection with the greedy rule is strongly polynomial, with a larger polynomial than the batched rule. Theorem 4 and its proof are by Codex.

## The greedy rule with clamps

**Theorem 5.** Put $M=n(n+m)$. With a clamp on every edge, from any positive starting level and whatever maximizing walk is chosen at each test, the greedy rule takes $O(M^6\log^4(2M))$ jumps per vertex.

*Proof.* Clamps break the strict increase and convexity that Theorem 4 uses, but only on boundedly many pieces of the level axis. Let $Y_u(t)$ now be the best clamped value at the layered vertex $u$ from the level $t$; it is continuous and nondecreasing. For each layered edge $e:u\to v$ with $u$ reachable, the levels where $T_e(Y_u(t))=l_e$ form an interval, possibly a point or empty, and so do those where $T_e(Y_u(t))=k_e$. Cut the positive axis at their finite endpoints, at most $4M$ points. On an open piece $I$ between cuts, call an edge *active* if its map is not constant and its raw output at the best prefix lies strictly between its clamps. Every other edge has one output $c_e$ at the best prefix throughout $I$. Waits are active.

Let $R_v(t)$ be the best raw value at $v$ over paths of active edges, with $R=t$ at the source. In layer order let $C_v$ be the largest of the outputs $c_e$ of the inactive edges into $v$ and of $l_e$ and $T_e(C_u)$ over the active edges $e:u\to v$, omitting absent terms; the source has no constant. Then on $I$
$$
Y_v(t)=\max\{R_v(t),C_v\},
$$
by induction over the layers: an inactive edge contributes $c_e$, and an active one applies $T_e$ to $\max\{R_u,C_u\}$, with output above $l_e$. The same recurrence bounds by $C_v$ the value of any path that uses an inactive edge or meets a lower clamp. On an active edge the upper clamp never binds for a prefix at most the best one.

Write $C$ for the constant at the terminal. After a jump from a level in $I$ to a level in $I$, the level is at least the previous return $H\ge C$. So every later improving winner in $I$ returns more than $C$: it uses active edges only, meets no lower clamp, and attains $R$. Raising the input keeps its lower clamps inactive, so if its jump ends in $I$, its walk map agrees with its raw map from the current level up to the fixed point, and the two have the same threshold. These jumps are therefore a run of the unclamped greedy rule on the layered graph of the active edges, ties included. That graph has at most $M$ edges, all with nonconstant raw maps, and keeps the path of waits, which is all the proof of Theorem 4 uses, so the jumps inside $I$ number $O(M^5\log^4(2M))$. Add a first jump into $I$, a jump out of it and a test at each cut. The levels increase, so each piece is visited once, and the $O(M)$ pieces give the bound. $\square$

**Lower bound.** One vertex with $m$ affine loops $h_k(t)=t+3^{-k}(k+1-t)$, $k=1,\dots,m$, started at $t=1$, takes exactly $m$ jumps. At $t=j$ loop $j$ gains $3^{-j}$, earlier loops gain at most $0$, and loop $j+h$ gains $(h+1)3^{-j-h}<3^{-j}$, so the rule jumps to the fixed point $j+1$ of loop $j$. Here $M=m+1$, so the greedy rule can need $\Omega(M)$ jumps.

*Starting level.* Scale each matrix to integers and write each finite clamp endpoint as a fraction, all with numerators and denominators at most $J\ge2$. Put $D_0=(2J)^{n+1}$ and start at $t_0=1/(4D_0+2)$. A walk map is its raw product clamped to its images of $0$ and $\infty$ (*Path maps* above), and each of these is the image of a clamp endpoint, of $0$ or of $\infty$ under a raw suffix, so a positive finite one is at least $1/D_0$. A positive raw threshold lies above $t_0$ as in Theorem 3. So $t_0$ lies below every positive threshold, clamps included, and the run from $t_0$ ends at $\theta_b$. Theorem 5 and its proof are by Codex.

## Where it stops

- **Each vertex is solved apart.** Both rules find $\theta_b$ for one $b$ at a time, which is where the factor $n$ in front comes from.
- **Clamps cost a factor $M$.** Theorem 5 pays for one run of Theorem 4 on every piece of the level axis between clamp switches. Whether that factor is needed is open.
- **The greedy bound is loose.** In the checks, random networks needed at most three jumps per vertex, the prescribed ladders one jump per parallel edge, and clamped runs at most 16 jumps. Between the lower bound $\Omega(M)$ and $O(M^5\log^4(2M))$, or $O(M^6\log^4(2M))$ with clamps, nothing is known.
- **Subhomogeneity.** The threshold property, and with it the jumps, fails for maps with negative shifts, as for the oracle of the strongly polynomial note (counterexample N1 there).

## Run the example and the checks

```sh
echo '{"floors": {"x": "1/2"}, "edges": [{"source": "x", "target": "y", "map": [2, 0, 1, 1]},
      {"source": "y", "target": "x", "map": [3, 0, 2, 1]}]}' | python3 lasso_selection.py
python3 lasso_selection.py --greedy < network.json
python3 lasso_selection_check.py --quick   # about 7 s
python3 lasso_selection_check.py           # about 22 s
python3 lasso_selection_check_greedy.py --quick   # about 18 s
python3 lasso_selection_check_greedy.py           # about 75 s
```

`solve(network, witnesses=True)` in [`lasso_selection.py`](lasso_selection.py) also returns the certificates. [`lasso_selection_check.py`](lasso_selection_check.py) compares the least fixed points of pinned and random networks, up to seven vertices and with clamps on many, exactly with the strongly polynomial solver, and checks that every certificate is a floor or a simple cycle followed by a simple path that attains the value. On networks with at most three vertices it compares the selected threshold at every vertex with enumeration of all closed walks of length at most $n$. It runs the greedy rule on every network, clamps included, counts calls of the primitive, and replays an example in which the best closed walk at the current level changes at each threshold reached. It requires two broken variants to fail: a primitive with $n-1$ rounds, which misses Hamiltonian cycles, and certificates by plain loop erasure. One run printed:

```text
562 networks (209 clamped) agree with the strongly polynomial solver; 1927 certificates attain their values; 570 selected thresholds agree with enumeration; at most 1.50 n^2 log2(2 + n + m) primitive calls.
M1, primitive with n - 1 rounds: wrong on 6/150 networks. M2, plain loop erasure: a certificate fails on 1/150.
All checks passed in 22.1 s.
```

[`lasso_selection_check_greedy.py`](lasso_selection_check_greedy.py) checks the inequalities of Theorem 4 along actual runs of the greedy rule. Four rational families on two vertices force the rule through 14 prescribed thresholds; along them it checks the block inequalities and, for near-unit slopes, that each threshold lies within a constant factor of $B_W/|A|$, $|A|/C_W$ or $\sqrt{B_W/C_W}$. On random variants of these families, with chains of up to four vertices and random detours, it recomputes the layered quantities of the proof independently in 110-digit decimals and checks (1), (2) and (3) on every block that meets condition (i) or (ii) of Lemma 5, and that a recurring layered edge never loses suffix derivative. It replays the lower bound for $m\le12$. For Theorem 5 it runs the greedy rule in exact arithmetic, choosing a random maximizing walk at each test, on random networks with clamps on many edges, on the loop family with random clamps and on random ladders clamped at levels their runs pass. At every test it checks $Y_v=\max\{R_v,C_v\}$ at every layered vertex and that a piece, identified by the signs of the clamp comparisons, is never revisited. After every jump inside a piece it checks that the level is at least $C$ and that every maximizing layered path is an active raw path returning $R$, and that a jump that stays in the piece lands on the raw threshold. It requires a broken variant to fail: pieces and activity decided without the upper clamps (M3). A count polynomial in $n$ and $m$ cannot be tested at fixed size. One run printed:

```text
octave: 14 prescribed jumps, 66 block inequalities, 0 root-scale checks
large: 14 prescribed jumps, 45 block inequalities, 0 root-scale checks
small: 14 prescribed jumps, 0 block inequalities, 1 root-scale checks
small-octave: 14 prescribed jumps, 66 block inequalities, 13 root-scale checks
600 random ladders (runs of up to 18 jumps): 1411 step inequalities; 415 blocks under (i) and 258 under (ii) alone obey the loss and edge-charge bounds; 3180 recurring edges keep their suffix derivative.
lower bound: m loops take exactly m jumps for m = 1..12
3208 clamped greedy runs (up to 16 jumps through up to 5 pieces): 41533 prefix values equal max(R, C); 644 tests after a jump inside a piece, where all 660 maximizing paths are active raw paths; 517 jumps inside a piece land on raw thresholds.
M3, pieces cut without the upper clamps: rejected on 76/200 networks.
All checks passed in 73.3 s.
```

## Formalization

**Status** of the forward-selection sentence of [result 2](../../../RESULTS.md#result-2) of the results list. **[Lean](../../../RESULTS.md#status-tags)** for Lemma 1, for the correctness of the greedy rule, for the existence of the certificates and for Lemma 6. **[proof + check](../../../RESULTS.md#status-tags)** for Theorem 2, the batched comparisons and their count, for the extraction of the certificates, and for Theorems 3, 4 and 5 and the lower bound, whose check can test the inequalities and the piecewise structure but not the polynomial bounds (see [the check](#run-the-example-and-the-checks)).

Lemma 1 is formalized for any transport on $[0,\infty]$ with nondecreasing, continuous, subhomogeneous edge maps, in [`ClosedWalkThreshold`](../../../Maths/Networks/ClosedWalkThreshold.lean). The closed-walk threshold, the return map and the seeds are `Maths.Transport.closedWalkThreshold`, `Maths.Transport.returnMap` and `Maths.Transport.forwardSeed`. For $t>0$ the return map exceeds $t$ exactly below $\theta_b$ (`Maths.Transport.lt_returnMap_iff`). When $x^*$ is positive at every vertex, which the positivity reduction L2 supplies, $n-1$ Bellman rounds from the seeds give $x^*$ (`Maths.Transport.iterate_bellman_forwardSeed`, and `Maths.Transport.iterate_bellman_forwardSeed_clampedMobius` for clamped Möbius networks). The hypothesis is needed: on the loop $y\mapsto2y$ with floor $0$, $x^*=0$ while $\theta=\infty$. The proof rests on the threshold property T1 (`Maths.Subhomogeneous.IsSubhomogeneous.lt_apply_iff_lt_threshold`) and on the lasso formula with threshold seeds T3 (`Maths.Transport.isGreatest_thresholdSeed`), whose walks with pairwise distinct vertices from a floor or a simple-cycle threshold are the certificates. For the greedy rule, a jump from a positive level to the threshold of a closed walk that raises it moves strictly up (`Maths.Transport.lt_threshold_of_lt_holonomy`), to at most $\theta_b$ (`Maths.Transport.threshold_le_closedWalkThreshold`), among finitely many values (`Maths.Transport.finite_thresholds`), and the rule stops only at a level at least $\theta_b$ (`Maths.Transport.closedWalkThreshold_le_of_returnMap_le`). So whatever maximizing walk it picks, it stops, and from a level below $\theta_b$ it stops at $\theta_b$.

Lemma 6 is formalized with the explicit bound $8M(\lceil\log_2M\rceil+2)$ on the dyadic intervals ([`SignedSumBins`](../../../Maths/LinearProgramming/SignedSumBins.lean): `Maths.LinearProgramming.card_signedSumBins_le`, through `Maths.LinearProgramming.two_pow_le_of_two_mul_le_card_signedSumBins`). So are the properties of the model: clamped Möbius maps are nondecreasing, continuous on $[0,\infty]$ and subhomogeneous ([`ClampedMobius`](../../../Maths/Networks/ClampedMobius.lean): `Maths.Transport.isMonotone_clampedMobius`, `Maths.Transport.continuous_clampedMobius_edgeMap`, `Maths.Transport.isSubhomogeneous_clampedMobius_edgeMap`), and with rational data every finite value of $x^*$ is $p+q\sqrt r$ (`Maths.Transport.leastLaxMajorant_clampedMobius_eq_top_or`). Not in Lean: the primitive's $n$ rounds as an algorithm, the path-map formula, the batched comparisons, Lemma 5 and the counts.
