# Strong polynomiality for two-player Möbius networks

The [min-max note](min-max-networks.md) computes least fixed points of two-player networks of nonnegative Möbius maps by nested strategy iteration, with no polynomial bound. The [recovery note](minmax-recovery.md) computes them in polynomial time in the bit model, conditionally on Theorem 8 of the 2026 preprint *Strongly polynomial linear programming*, by approximating a fixed point and recovering it exactly; any such residual-based method needs precision $\Theta(L)$, so it is not strongly polynomial. Strong polynomiality was open, for Möbius maps, for affine maps with gains of any size, and for deciding finiteness alone (problems P1, P2 and P2a below). This note records a proof, written by Codex under the title *Strong polynomiality for two-player Möbius networks: a reduction to small integer mean-payoff games*, that answers all three conditionally on a polynomial-time algorithm for integer mean-payoff games.

**The result (Theorem 1).** Assume a deterministic polynomial bit-time algorithm for deterministic turn-based mean-payoff games with integer rewards. Then the least fixed point $x^*$ of every two-player network of nonnegative Möbius maps, affine maps with any gains included, is computable exactly, zero and infinite coordinates included, with a number of operations polynomial in the numbers of vertices and edges alone and with intermediate numbers of polynomial bit length on rational data. No cycle condition such as (K) is needed. Deciding finiteness for affine networks uses only multiplications, divisions and comparisons of the nonzero gains. Conversely, a strongly polynomial algorithm for affine finiteness, even with every offset equal to $1$, yields a polynomial bit-time algorithm for integer mean-payoff games. So strongly polynomial two-player Möbius networks and polynomial-time mean-payoff games stand or fall together.

**How.** The proof uses no residuals. It brackets the value of a regularized game between the guarantees of one strategy of each player and halves the logarithmic width of the bracket in each round, as Section 9.3 of the preprint does for its games. Four ingredients carry this to multiplicative and nonlinear data:

- an ellipsoid search over hidden logarithmic rewards that decides multiplicative cycle-sign games with mean-payoff calls on small integer proxy rewards, plus products and comparisons of the real data (Lemma 2);
- an exact solver for clipped translation games whose outputs are products of linearly many input factors (Lemma 3);
- an infinitesimal regularization $t\to0^+$, computed exactly over germs, that makes every operator a contraction in logarithmic coordinates and selects the least fixed point in the limit (Sections 3 and 6);
- a scale-counting argument showing that the widths take only polynomially many scales, so the halving rounds are polynomially many (Section 5).

**Status** of [result 6](../../../RESULTS.md#result-6) of the results list. **[proof + check](../../../RESULTS.md#status-tags)**: a written proof by Codex, verified as below, and no literature search beyond its sources. The three implementation steps of Section 7 are **[proof](../../../RESULTS.md#status-tags)** only, since computation at fixed size cannot test them. Its lemmas are **Lean** and their assembly is not; see [Formalization](#formalization). The algorithm and the consequence are **conditional** on a polynomial-time algorithm for integer mean-payoff games, which Theorem 11 of the 2026 preprint *Strongly polynomial linear programming* (OpenAI, a **lead** in [PRIOR_ART.md](../../../PRIOR_ART.md), proofs not verified here) would supply; the converse holds unconditionally. An independent verification checked the proof on paper and every new ingredient numerically, and found no counterexample. The finiteness criterion and the converse are correct as written. The outline of the main reduction holds, and its new ingredients check out on paper and in exact or 200-digit computations against brute force on networks with up to six vertices: the cycle-sign oracle, the decision test of clipped translation games, the regularization limit, the large-error estimates and the halving inequality. The checker reruns all of them except the halving experiments, together with the converse, and requires seven broken variants to fail (see [Run the checks](#run-the-checks)). Section 7 proves the three implementation steps in full: running the one-player solver over towers of square-root extensions of $\mathbb Q(t)$ with terminals in different quadratic fields, running the parametric search through the ellipsoid method and the external mean-payoff oracle, and the size accounting through nested corrections. The polynomial bound on the number of rounds rests on the scale-cover argument of Section 5, which computation at fixed size cannot test (see [Verification](#verification)). Affine finiteness uses only products, quotients and comparisons of the gains. The precision barrier of the recovery note concerns residual-based methods only.

## Model and the question

As in the recovery note: a Max vertex $v$ takes $\max(\ell_v,\max_eT_e(x_u))$ and a Min vertex takes $\min(\mu_v,\min_eT_e(x_u))$ over the edges $e:u\to v$, with $T_e(y)=(ay+b)/(cy+d)$ nonnegative Möbius ($a,b,c,d\ge0$, $ad-bc\ge0$, extended continuously to $\infty$), floors $\ell_v\ge0$ and ceilings $\mu_v\in[0,\infty]$. The object is $x^*=\operatorname{lfp}B$ on $[0,\infty]^V$, whose entries can be $0$ or $\infty$. Affine maps are the case $c=0$, with gains $g_e=a/d$ of any size. Write $n$ and $m$ for the numbers of vertices and edges, and $L$ for the bit length of the data. In the game reading, the owner of $v$ picks an incoming edge, which is a move backwards along it, or stops at the floor or ceiling.

*Strongly polynomial* means exact arithmetic ($+$, $-$, $\times$, $\div$, comparisons and square roots, equivalently exact arithmetic in quadratic fields) with a number of operations bounded by a polynomial in $n$ and $m$ alone, independent of $L$, and every intermediate number of polynomial bit length on rational input. Each finite $x^*_v$ is $p+q\sqrt r$ with rationals of $O(nL)$ bits (Lemma B of the [strongly polynomial note](strongly-polynomial-networks.md)), so the size of the output is no obstacle. The open problems the proof answers:

- **P1.** A strongly polynomial algorithm for least fixed points of two-player Möbius networks, with or without condition (K): every closed walk's holonomy $h$ has $h(0)>0$, or $h(y)<y$ for all $y>0$.
- **P2.** The same for two-player affine networks with gains of any size.
- **P2a.** Finiteness alone: decide whether $x^*_v=\infty$ with a number of operations independent of $L$. It is a mean-payoff game whose weights $\ln g_e$ are given only multiplicatively, so the question is whether mean-payoff games can be solved with the operations of the multiplicative group (products, quotients, comparisons with $1$). Rounding $K\ln g_e$ to integers (Result A2 of the min-max note) gives polynomial time, not strong polynomiality.

## Theorem 1

**Theorem 1 (conditional on a polynomial mean-payoff algorithm).** Assume a deterministic polynomial bit-time algorithm for ordinary deterministic, turn-based, integer-reward mean-payoff games. Then the least fixed point of a two-player network of nonnegative Möbius maps, including its zero and infinite coordinates, is computable in strongly polynomial time. No cycle uniqueness condition is necessary. For affine finiteness the only numerical operations on nonzero gains needed by the game solver are multiplication, division and comparison. Conversely, if affine finiteness, even with all offsets one, is solvable in strongly polynomial time, then integer mean-payoff games have a polynomial bit-time algorithm.

This is an equivalence, and with the games theorem of the preprint a conditional affirmative answer to P1, P2 and P2a. The assumption concerns only games whose binary input length is polynomial in $n$ and $m$. The proof uses the one-player strongly polynomial solver, including its clamped version (T5B and T8 of the strongly polynomial note), and Section 6 explains its use with terminal constants in different fields. All logarithms in the proof are for analysis; the algorithm operates on their exponentials. The maps are the continuous nondecreasing maps above, with constant maps simplified first. A nonconstant Möbius map has $a,d>0$.

## The algorithm

1. Remove zero coordinates by Boolean iteration (Sections 1 and 3).
2. Introduce an infinitesimal positive lower clamp $t$, the reciprocal upper clamp $1/t$, and a downward regularization that selects the least fixed point in the limit (Section 3).
3. In the regularized game, evaluate one strategy of each player to bracket the value (Section 3).
4. Discard actions whose score intervals miss the bracket, and solve separate strongly connected components in dependency order (Section 4).
5. In each remaining component, use six clipped translation games to replace the two strategies by a pair with at most half their previous logarithmic width (Section 4). Each translation game reduces to tests on cycle products through the proxy-reward algorithm (Lemmas 2 and 3).
6. The bounds on width scales prove exact termination (Section 5).
7. Freeze a limiting Min strategy and make one unperturbed Max-only solve (Section 6).

## 1. A cycle-sign oracle from small proxy rewards

Let an arena have $p$ moves, and specify a sign, *bad* or *good*, for each simple cycle. Suppose the signs are realized by the signs of the sums of some real rewards on the moves, strictly for both classes: a bad cycle has positive sum and a good one negative sum. The realizing rewards need not be available.

**Lemma 2 (cycle-sign oracle).** Suppose that, after either player's positional strategy is fixed, one can find a reachable incorrectly signed simple cycle, or certify that there is none, in polynomially many operations. Then, under the assumption of Theorem 1, one can compute both zero-threshold winning sets and certifying strategies with polynomially many such operations and polynomial bit work.

*Proof.* For every simple cycle $C$ let $a_C\in\{0,1\}^p$ be its incidence vector, and $s_C=1$ for a bad cycle and $-1$ otherwise. The hidden system

$$
s_C\,a_C^{\mathsf T}w\ \ge\ 1\qquad(\text{all }C)
$$

contains a ball of radius $1/(2\sqrt p)$ in a box of radius $2^{O(p\log(p+1))}$. Indeed, the system with right side $2$ is feasible, by scaling a strict realization. Minimize $h$ subject also to $-h\le w_i\le h$. An optimal vertex exists (the optimal face is bounded), and the determinant bound on its basic equations gives the asserted box, enlarged by one.

Run the rational, rounded ellipsoid method for feasibility with this outer and inner radius. At a query $w$, solve the ordinary additive game with those rational rewards, clearing denominators; the rounded queries and the resulting integers have polynomially many bits in $p$. Obtain positional strategies for the sets of value $>0$ and $\le0$. In the positive set every cycle reachable under the Max strategy has positive proxy sum, and in the other set every cycle reachable under the Min strategy has nonpositive proxy sum. Test both strategies with the actual cycle verifier. A failed test supplies a cycle with $s_Ca_C^{\mathsf T}w\le0$, and its constraint gives an ellipsoid cut. If both pass, the strategies certify the desired partition for the true realization, by positional determinacy (or by deleting cycles on plays).

A polynomial number of cuts would exhaust the permitted volume, which always contains the ball, so some query passes; the separation routine may accept early. This is the usual bound for the rational ellipsoid method with central cuts and normals of polynomial bit size. If only a threshold decision solver is furnished, positional witnesses can also be found by successively restricting moves while preserving each player's guarantees on its winning set. $\square$

**Multiplicative labels.** Give each move a positive multiplier $k_e$, and call $C$ bad when $\prod_Ck_e>1$. A strict realization exists: the rewards $\log k_e-\epsilon$ for small enough $\epsilon>0$. The verifier can use elementary dynamic programming. In the reachable graph of the fixed strategy, for every base and every length from $1$ to the number of vertices, find the largest or the smallest product of a return walk of that length, and store predecessor pointers. A forbidden return walk contains a forbidden simple cycle, found by cycle deletion and testing the pieces. All gain products have polynomially bounded length. Lexicographic tie weights work the same way, by carrying an additive integer along with each product: a small enough perturbation realizes the secondary sign, and a still smaller negative perturbation on every move breaks the remaining ties. No perturbation is ever evaluated.

### Affine finiteness

First take the least Boolean support by iterating from zero. A Max vertex uses OR, a Min vertex uses AND, and $gx+b$ is positive when $b>0$ or its input is positive. Positivity commutes with the increasing Kleene limit. Substitute zero off this support. On the positive support the bad affine cycles are exactly those with gain product $>1$, or with product $1$ and a positive shift somewhere on the cycle. Finite stops are good sinks and infinite stops are bad sinks. So the oracle of Lemma 2 uses the pair $(g_e,\mathbf 1_{b_e>0})$ on affine edges: first coordinates multiply, second coordinates add, and the final comparison is lexicographic against $(1,0)$.

To see the criterion, freeze a Min strategy; the resulting operator is Max-only. From a finite positive pre-fixed bound, multiplying the inequalities around any reachable cycle gives product at most one, and strictly less if some shift is positive. Conversely, suppose all reachable cycles are good and all reachable stops finite. Multiply the gains of the positive-shift edges by $1+\epsilon$ for small enough $\epsilon>0$; still no product exceeds one. Longest products over walks with distinct vertices, starting with a seed one at every reachable vertex, give positive potentials with $p_v\ge g_ep_u$, strictly on positive-shift edges. Scaling them by a common large constant absorbs all shifts and finite stops, and gives a finite pre-fixed bound on the reachable set ($\infty$ elsewhere).

Finally $\operatorname{lfp}B=\min_\tau\operatorname{lfp}B_\tau$, attained by a Min strategy tight at $\operatorname{lfp}B$, and each frozen least fixed point on the reduced support is at least the original positive value there. This proves the criterion, dormant loops and neutral cycles included. In particular $x=\max(1,x)$ has least value one. Positivity of all shifts, or an appropriate cycle hypothesis, matters only for the simpler criterion "Min can force every cycle reached to have gain product below $1$".

### The converse

Take a mean-payoff game with integer weights $w$. Put $w'_e=(n+1)w_e+1$, $D=\max(1,\max_e|w'_e|)$, $s=1/(4nD^2)$ and $g_e=1+sw'_e$. On a simple cycle the sum of $w'$ is positive exactly when the original sum is nonnegative, and its magnitude is at least one. Since $|\log(1+u)-u|\le u^2$ for $|u|\le1/2$, the sum of $\log g_e$ around the cycle differs from $s\sum_Cw'_e$ by at most $ns^2D^2<s/2$. Use shifts one, Max floors zero and Min ceilings infinity. All cycle signs are preserved, so by the criterion above $x^*_v=\infty$ exactly when Max wins at $v$, and the reduction has polynomial bit size. This is the encoding of Result A1 of the min-max note with a smaller scale.

## 2. An exact clipped translation game

The halving step of Section 4 needs a subroutine with positive multiplicative data in a common ordered field. In additive notation its equations are

$$
u_i=\operatorname{clip}_{[-H,H]}\ \operatorname{ext}_{e:i\to j}\,(r_e+u_j),\qquad(1)
$$

where $\operatorname{ext}$ is the maximum at Max vertices and the minimum at Min vertices. Game arrows here and below follow the player's move, from a target to its input. We are given $k_e=\exp(r_e)$ and $h=\exp H$, and return $q_i=\exp(u_i)$. Terminal options equal to either endpoint, in multiplicative coordinates, may be included.

**Lemma 3 (clipped translation game).** Under the mean-payoff assumption, a fixed point of (1) can be computed with strongly polynomially many operations. Each returned coordinate is a product of at most linearly many of the given factors and endpoints, with no extraction of roots of arbitrary order.

*Proof.* *Decision.* Compute the least fixed point. Its $i$th coordinate is at most $\xi$ exactly when there is a positive finite pre-fixed vector with $q_i\le\xi$, because the clipped least fixed point is positive and finite. Expand the two clamps into a Min vertex and a Max vertex with endpoint options. The intervening unclipped scores at any fixed point are positive and finite, and conversely a pre-fixed vector of the expanded system yields one of the clipped system by substitution. Homogenize constants with a common vertex $o$: a constant $k$ uses the edge to $o$ of weight $k$. Give $o$ the Max constraints $q_o\ge q_o$ and $q_o\ge q_i/\xi$, and normalize $q_o$ to one after solving. A Min pre-fixed inequality chooses one outgoing edge; a Max inequality imposes every edge. For fixed choices, the positive finite inequalities $q_v\ge k_eq_j$ are feasible exactly when no cycle anywhere has product above one, by the longest-walk construction. So the decision procedure is exactly the all-states Min test of Lemma 2. Its only comparisons on actual scalars compare products of polynomial length, also during witness extraction; all other computations are on small proxy data.

*Parametric search.* To be complete, run this decision procedure parametrically to find the least admissible $\xi$ in $[h^{-1},h]$. If the lower endpoint passes, use it. Otherwise maintain a failed lower endpoint and a successful upper endpoint, and simulate the procedure on their open interval. A numerical branch compares $A\xi^d$ with one, where $A$ is a word of polynomial length in the inputs and $|d|$ is polynomial (the dynamic program uses walks of length at most the arena size). If its positive breakpoint lies inside the interval, run the numerical decision procedure there and move the appropriate endpoint; the branch then has constant sign on the open interval. A breakpoint $A^{1/k}$, $k>0$, is stored as the pair $(A,k)$, and numerical tests and the order of breakpoints use cross powers, so every tested word still has polynomial length. All proxy calculations on a chosen branch are independent of $\xi$. At the end the decision is constant on the open interval, so the successful upper endpoint is the threshold, because the decision set is closed. There are polynomially many numerical decisions.

*Recovery.* Run the successful test at the threshold to recover a Min strategy with no bad cycle. Remove the edge imposing the trial upper bound at $o$. Give $o$ value one and propagate maximum walk products from $o$ in the direction of inequality propagation, opposite to the game arrows. Every original coordinate receives a positive bound from its lower clamp or from a chosen cap; equivalently, in the expansion $\min(h,\max(h^{-1},\operatorname{ext}(\cdot)))$, each original vertex chooses the cap or has a walk to the lower endpoint. Reachable longest products are attained on walks with distinct vertices. Vertices with no walk to $o$ in the game direction can be given zero in this least nonnegative propagation, and all original coordinates stay positive. This vector is the least nonnegative solution of the frozen lower bounds with $q_o=1$: the self-loop at $o$ is harmless, and the trial edge was its only other constraint. It is bounded above by the positive feasible witness at the threshold. Its original coordinates are pre-fixed for the unfrozen clipped game, so they dominate that game's least fixed point. At the queried coordinate both bounds coincide, and the recovered value is a walk product in the original data. Doing this at each coordinate returns a single fixed point. $\square$

## 3. A finite positive problem and strategy evaluations

Compute the Boolean support for Möbius maps in the same way: on a nonconstant edge, positivity is $b>0$ or positivity of the input, and constant maps are stops. After substituting zero off the support, the restricted least fixed point is the restriction of the original one, either by the Kleene iterates or by extending a smaller pre-fixed point with zeros. Write $X$ for the positive restricted answer, allowing $\infty$.

For $0<t<1$ replace each finite nonconstant edge map by

$$
S_e(x)=\operatorname{clip}_{[t,1/t]}\bigl((1-t)T_e(x)+t^2\bigr).
$$

Use the same formula for finite stops, and replace an infinite stop by $1/t$. Every map is monotone. In logarithmic coordinates the unclamped map has derivative in $[0,1)$ at each finite argument, since its numerator has a positive constant coefficient. On the compact box the game and every frozen strategy operator are strict sup-norm contractions. They have unique fixed points, and tight positional strategies give lower and upper guarantees: a post-fixed point of a frozen Max strategy is a lower bound, and a pre-fixed point of a frozen Min strategy is an upper bound. These comparisons also hold for finite points outside the box, by monotone iteration after the first application.

Let $V(t)$ be the regularized value vector in the original (positive) units. For small enough $t$ it is at most $X$. Indeed, at a finite $X_i>0$ a tight Min option, or every Max option, has original score at most $X_i$, and its perturbed clamped score is still at most $X_i$ when $t<X_i$; infinite coordinates impose no upper restriction. Every accumulation point as $t\downarrow0$ is an original fixed point: each edge, evaluated on convergent inputs in $[0,\infty]$, converges to its original extended value, and finite extrema commute with limits. Compactness and leastness give $V(t)\to X$. Section 6 implements the calculation at $t=0^+$ exactly. A Min strategy tight throughout a small enough interval of $t$ is tight at $X$, so one final original Max-only solve with that strategy returns $X$ (Lemma T of the recovery note). This avoids choosing a numerical precision, and also recovers infinite values.

In the rest of the proof fix $t$. In a subgame, exact boundary inputs from already solved vertices are terminal options. Write $v_i=\log V_i$ for its true log values, $F_e(s)=\log S_e(e^s)$ for an action on input $j$, and a constant $F_e$ for a stop; all are monotone and 1-Lipschitz. Given strategies for Max and for Min, freeze each in turn and evaluate the opponent's best response. Write $L$ and $U$ for these bounds in *positive units*, and $W=\max_i\log(U_i/L_i)$. Tight responses exist because these operators are contractions. Each of $L$, $U$ and $V$ is the value of a strategy pair. If $W=0$, the component is solved.

Frozen Min is a Max-only clamped Möbius problem. Frozen Max is treated by taking reciprocals, which exchanges the extrema and turns $T(x)$ into $1/T(1/x)$, again a nonnegative Möbius map, with swapped clamps; its unique positive fixed point gives the desired bound. Reciprocation is applied to the clamped maps on the positive box.

## 4. Halving a strategy width

**A clipped correction.** Suppose $\|y-v\|_\infty\le2H$ in log units. In (1) use the offsets $r_e=F_e(y_j)-y_i$, with $j=i$ for a stop. For any fixed point $u$ of that clipped game,

$$
y+u-H\mathbf 1\ \le\ v\ \le\ y+u+H\mathbf 1.\qquad(2)
$$

Indeed, for $z=y+u-H\mathbf 1$, monotonicity and the unit Lipschitz bound give

$$
F_e(z_j)-z_i\ \ge\ r_e+u_j-u_i,
$$

since $u_j-H\le0$. Where $u_i>-H$, taking extrema gives the post-fixed inequality at $i$. Where $u_i=-H$, already $z_i\le v_i$. A positive maximum of $z_i-v_i$ would therefore occur in the first case, and strict contraction on the finite interval containing $z$ and $v$ contradicts such a maximum. The upper bound follows with the signs reversed.

If $y_i<v_i$ throughout, (2) implies $u_i>-H$ throughout. Choosing at Max vertices extremizers of the original offsets plus $u_j$ then gives a Max strategy guaranteeing $z\ge v-2H\mathbf 1$. The upper construction gives a Min strategy when $y_i>v_i$ throughout. These inequalities use only scalar monotonicity and the displacement bound, so they apply to the nonlinear maps.

**Six translation games per round.** Starting with $\|y-v\|_\infty\le W$, correct four times with radii $W/2$, $W/4$, $W/8$ and $W/16$, each time replacing $y$ by $y+u$. From the last center $y_*$, which is within $W/16$ of $v$, use the two starts $y_*\mp H\mathbf 1$, both with $H=W/8$, for the two strategy extractions; they lie strictly below and strictly above $v$, within $3W/16\le2H$ of it. Best-response evaluation then gives a new width of at most $4H=W/2$. This is the clipped policy-guarantee argument of Section 9.3 of the preprint, with translations in log coordinates.

**A center with bounded field degree.** A vector of unrelated quadratic values cannot simply be used as the center in products around a cycle, so each round begins with the following steps. Delete any action whose score interval $[S_e(L_j),S_e(U_j)]$ is disjoint from $[L_i,U_i]$; a terminal score interval is a single point. Such an action is strictly nonoptimal at the actual value. At least one tight action survives at each vertex, and the restricted game has the same unique value. If deleting actions or decomposing the graph changes the subproblem, strategies may be initialized afresh. Solve the strongly connected components in dependency order, substituting exact solved inputs as terminals, and recheck for deletions or splitting at every round. When nothing changes and the component is strongly connected, all its internal edge intervals overlap the target intervals.

Put $R=\max_iU_i/L_i>1$. Start at one vertex $b$ with $Y_b=L_b$ and traverse a spanning tree in the input-to-target direction. From a parent $j$ set $Z=S_e(Y_j)$ at the child $i$, and multiply $Z$ by an integer power of $R$ to place $Y_i$ in $[L_i,RL_i]$. The exponent needed is bounded by an absolute constant: $\log Y_j$ lies within $W$ of every point of $[\log L_j,\log U_j]$, the edge is 1-Lipschitz, and the two log intervals at the target overlap, so $\log Z$ is within $2W$ of $\log L_i$. The resulting $y_i=\log Y_i$ start all coordinates within $W$ of $v$. All $Y_i$ lie in the field generated by $L_b$ and $R$ over the field of the edge coefficients. The bounds used for comparisons at individual steps need not be adjoined to this common field.

During the six corrections all endpoint factors are powers of $R^{1/16}$. For a terminal score $K$ outside the common field, its translation is a self-loop with multiplier $K/Y_i$. To find the clipped fixed point, replace a self-loop with multiplier $>1$ by the upper endpoint and one with multiplier $<1$ by the lower endpoint, and keep it when the multiplier is one. This preserves the fixed-point equations for either extremum: at an interior point a multiplier above one forces a Max coordinate up and cannot be tight for a Min coordinate, and the endpoint cases follow by clipping. Equivalently, compare the signs of the score minus the trial coordinate, endpoints included. When extracting strategies, select extremizers of the *original* corrected scores. Each comparison adjoins at most two individual terminal fields, temporarily. Internal offsets in multiplicative units are $S_e(Y_j)/Y_i$ and lie in the common field, and Lemma 3 keeps the corrected centers there once $R^{1/16}$ is adjoined. A component of one vertex with no internal edges uses the same initialization, or can be evaluated directly.

## 5. Only polynomially many width scales

A set of positive numbers has a *polynomial scale cover* if their base-two logarithms lie in polynomially many intervals of polynomial length. Bounds in this section are in $N=n+m+2$, uniformly in the coefficients, the terminal values and $t$.

**Lemma 4 (scale cover).** For $d$ fixed real numbers $z_1,\dots,z_d$, arbitrary as input data, the nonzero magnitudes of linear forms in them whose rational coefficients have bit length at most $B$ admit a cover by at most $d$ log intervals of length $\operatorname{poly}(d,B)$.

*Proof.* A dependence among coefficient rows contains a dependence among at most $d+1$ rows with nonzero integer coefficients of total magnitude below $2^P$, for some $P=\operatorname{poly}(d,B)$, by clearing denominators and bounding minors. A collection of magnitudes mutually separated by factors greater than $2^P$ has independent rows: in any such dependence the largest participating term dominates all the others. Take a maximal separated collection and thicken its logarithms by $P$ on both sides. $\square$

**Small log errors.** For the value $p$ of a strategy pair, in log units, set $\Delta_i=p_i-v_i$ and $G=\|\Delta\|_\infty$. At the pair value pick the actual branch of each chosen map: either its smooth unclamped log Möbius branch $f$ or a constant, with $j=i$ for a constant. Form a single list of the possible gaps $\delta=f(v_j)-v_i$ over *all* these branches, used or unused, and a list of their losses $\lambda=1-f'(v_j)>0$. The selected branches satisfy

$$
\Delta_i=\delta_i+B_i\Delta_j,\qquad0\le B_i<1,
$$

where $B_i$ is the secant slope (the derivative if the endpoints coincide). For this identity the branch need only agree with the selected map at $p_j$. When $G\le1$,

$$
e^{-1}\lambda_i\ \le\ 1-B_i\ \le\ e\,\lambda_i.
$$

Indeed, for $f(s)=\log\bigl((ae^s+b)/(ce^s+d)\bigr)$,

$$
1-f'(s)=\frac b{ae^s+b}+\frac{ce^s}{ce^s+d},
$$

and each nonzero summand varies by a factor at most $e$ over a displacement of at most one. Constants have loss one.

Write $g=\max_i|\delta_i|$ over the used branches. If $G>0$ then $0<g\le2G$, by the recursion and strict contraction. If $G\le2^{n+4}g$, the list of individual gaps supplies a scale. Otherwise negate the two signed vectors if necessary, so that $\Delta_i=G$ at a starting vertex. For $D_i=G-\Delta_i$ the recursion gives

$$
(1-B_i)G+B_iD_j=D_i+\delta_i\le D_i+g,\qquad D_j\le2(D_i+g),
$$

using $D_j\le2G$. All vertices on the walk that follows the selected branches from the starting vertex, up to and around the simple cycle it closes, satisfy $D_j<G/2$. Summing on the cycle gives

$$
\frac G2\sum_C(1-B_i)\ \le\ \Bigl|\sum_C\delta_i\Bigr|\ \le\ G\sum_C(1-B_i).
$$

The signs may have been reversed together, which does not change the absolute numerator. The denominator is within a factor $en$ above and a factor $e$ below the largest branch loss on that cycle. By Lemma 4 the nonzero sums of cycle gaps have a polynomial scale cover, and dividing by a member of the polynomial list of losses preserves this. So all $0<G\le1$ have such a cover.

**Large log errors.** We prove an additive approximation for every log coordinate of a strategy-pair value: there is a common list of polynomially many real numbers such that every coordinate is within $K=\operatorname{poly}(N)$, in *absolute log units*, of a short rational linear form in this list, with coefficients of polynomial bit length. This concerns scales only; the list is never computed.

Follow the selected actions and their branches at the pair value. A coordinate is the Möbius map of a walk applied to a terminal or to the positive root of a simple cycle; a clipped branch at an endpoint is a terminal. For a matrix product of length at most $n$, each positive entry is a sum of at most $2^n$ monomials in the local coefficients, so its log differs by at most $n\log2$ from a sum of at most $n$ individual coefficient logs (zero monomials omitted). Include the logs of every positive local coefficient and terminal value in the common list. Applying the map of a walk to a given positive scalar $z$ therefore writes the output log as a short linear form in this list and $\log z$, up to $O(n+1)$ plus a constant multiple of the error in the approximation of $\log z$: use the larger term of each two-term sum in the numerator and the denominator.

Consider a cycle product $\bigl(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\bigr)$, with $A,D,B>0$ after regularization. Its positive finite root solves

$$
Cz^2+(D-A)z-B=0.
$$

For $C>0$ and $|A-D|\le8\sqrt{BC}$, $z$ is within an absolute factor of $\sqrt{B/C}$, by rescaling the quadratic. Otherwise it is within an absolute factor of $(A-D)/C$ if $A>D$, or of $B/(D-A)$ if $D>A$. For $C=0$ a positive finite root requires $D>A$ and equals $B/(D-A)$. It remains to approximate $\log|A-D|$ where that expression is used.

Let $A_0=\prod_Ca_e$ and $D_0=\prod_Cd_e$, the products of the local diagonal coefficients. Then $A\ge A_0$, $D\ge D_0$ and

$$
AD-BC=\prod_e(a_ed_e-b_ec_e)\le A_0D_0,
$$

so $(A-A_0)D\le BC$ and $(D-D_0)A\le BC$. If the larger diagonal entry is at least twice the smaller, its log approximates $\log|A-D|$ to within $\log2$. Otherwise $\min(A,D)\ge\sqrt{AD/2}\ge\sqrt{BC/2}$, and the two errors made in replacing $A$ and $D$ by $A_0$ and $D_0$ total at most $2\sqrt{2BC}$. In the range $|A-D|>8\sqrt{BC}$ this replacement changes the log magnitude by an absolute constant only. For $C=0$ both replacements are exact.

Put $s=\sum_C\log(a_e/d_e)$. For $A_0\ne D_0$,

$$
\log|A_0-D_0|=\max(\log A_0,\log D_0)+\log\bigl(1-e^{-|s|}\bigr).
$$

The last term is bounded for $|s|\ge1$, and for $0<|s|<1$ it differs from $\log|s|$ by an absolute constant. Lemma 4, applied to the edge log ratios, gives at most $m$ representatives whose logarithms approximate each $\log|s|$ to additive error $\operatorname{poly}(N)$; adjoin those representative logarithms to the common list. This completes the additive approximation. Stops and constant maps never need to occur inside a smooth cycle product.

The true value is also a strategy-pair value, so each $\Delta_i$ is within $2K$ of a short linear form in the same list. For $G>4K$ choose a maximizing coordinate: its approximating nonzero magnitude is within a factor two of $G$, and Lemma 4 gives a polynomial scale cover for these $G$. The remaining range $1\le G\le\max(1,4K)$ lies in a single log interval of polynomial length.

**Termination.** For any strategy bracket, the larger of the two sup-norm errors in log units lies between $W/2$ and $W$. So positive strategy widths have a polynomial scale cover in each fixed subproblem. A sequence that halves at every round visits each covering interval only polynomially many times, so it must end with equality or a graph change. Across the whole algorithm, every permanent action deletion consumes an original action, every component split increases the number of parts, and every exact substitution solves a vertex or a component. In a recursion tree, for example, the number of proper splitting nodes is at most $n-1$, and edges made into terminals do not become internal again. Restarting after these events costs only polynomially many epochs. This proves the strongly polynomial operation bound for the fixed positive problem, uniformly in $t$.

## 6. Exact arithmetic and the limit

These implementation details separate the operation bound from a real-RAM argument that stores algebraic numbers of very high degree.

1. **The base field.** Use the ordered rational-function field $\mathbb Q(t)$, ordered by sign at $0^+$; its base sign test inspects the first nonzero coefficient of a numerator and of a denominator. Radicals always use their nonnegative real germ. Arithmetic in a tower of square roots of fixed depth can be done with base-field operations. For a sign, write a polynomial in the last radical as $a+b\sqrt d$; if the terms have opposite signs, compare $a^2$ and $b^2d$ in the lower tower. Keep numerators and denominators separate, so that division needs no nonzero conjugate in a possibly redundant extension. For a positive fractional radicand $a/b$ use $\sqrt{a/b}=\sqrt{ab}/|b|$, which keeps the new defining square in the lower numerator ring. No squarefreeness or independence test is required. All comparisons used here have bounded radical depth *and a bounded number of generators*.
2. **One-player solves with terminals.** In a one-player evaluation with terminal inputs, only the internal edge matrices and the global clamp endpoints enter a symbolic residual walk. In the one-player decision algorithm a residual is a tagged infinity, a failure, or an adjugate Möbius walk map applied to the trial level. Testing a terminal lower bound compares one such function with an individual constant; equivalently, model a terminal option as a constant edge and test its guard. A breakpoint is therefore quadratic over the base for a comparison of two walk maps, or a linear-fractional image of one terminal for a comparison of a walk map with a constant. Numerical decisions at a breakpoint transport that one value through rational-function matrices and compare it with individual terminals. Ordering two breakpoints introduces at most two terminal or breakpoint fields at a time. These facts are also immediate from the symbolic relaxation in T4–T5B of the strongly polynomial note. The reciprocal version has the same property. For a frozen player's forced edge one can use a redundant Max floor zero in the Max-only problem. Lemma 6 of Section 7 proves this.
3. **Reconstruction from tight actions.** Each coordinate follows at most $n$ smooth edges to a terminal, a clamp, or the positive quadratic root of a smooth cycle. For a previously substituted terminal, keep its walk-and-cycle witness from the previously solved components; the concatenation is still a walk through distinct components followed by at most one cycle. So every strategy bound, solved value or outgoing substituted constant is expressible by $O(n)$ original local matrices and *one* quadratic extension of $\mathbb Q(t)$. A finite original stop is a base-field terminal, as are the two movable clamp endpoints. A substituted constant is the perturbed clamped score of the original edge on its solved input, and no further perturbation is applied to it. The witnesses can be recovered by greedily choosing tight actions at the values the one-player solver returns; uniqueness makes every such pair evaluable. For a solved component, choose a tight pair in that component. This reconstruction prevents expression growth under repeated substitution or strategy improvement.
4. **The field of a round.** In a halving round, $L_b$ and the two coordinates defining $R$ require at most three quadratic generators, and four square-root steps give $R^{1/16}$. All nonterminal centers, offsets and clipped coordinates used together stay in this fixed tower. Terminal tests and comparisons with a strategy bound temporarily add a bounded number of quadratic generators. The walk products of Lemma 3 and its symbolic breakpoints adjoin no fields: powers in a breakpoint comparison are bounded by a polynomial. The number of proxy and control operations, ellipsoid rounding included, is polynomial in the size of the graph. Lemmas 7 and 8 of Section 7 prove this.
5. **Representation sizes.** Clear denominators in the original $2\times2$ matrices. Their entries have bounded degree in $t$ after regularization, and coefficient bit size polynomial in the input length. A product of $k$ such matrices has degree $O(k)$ and polynomial coefficient bit size: products add degrees and logarithmic coefficient norms, and a two-term sum adds at most one bit to a norm bound. The same estimates, with polynomial initial degrees, apply to residual walks and quadratic-root formulas. For the spanning tree, form each walk map as a product of $O(n)$ matrices over the fixed field of the round: multiplying by a bounded power of $R$ is diagonal, and a saturated step resets to a clamp. Do not iterate expanded scalar fractions through repeated fractional-linear substitutions. For a fixed list of radical generators one can use the basis of monomials with each radical exponent zero or one, reducing by the defining quadratic relations, with a common denominator for the coefficients. Multiplication by a fixed factor is then a linear transformation of constant size over $\mathbb Q(t)$ after clearing a scalar denominator (or keep separate ring numerators and denominators). Hence products of polynomially many matrices, and words over a fixed set of polynomial-size factors, have polynomial degree and coefficient bit size, also when the list of factors is given at the start of the product; this follows directly by multiplying their constant-dimensional base matrices with cleared denominators. The sign comparisons use only a constant number of additional squarings. Each clipped solve uses walk words of polynomial length over the preceding center data, and even its numerical calls on symbolic breakpoints use only words of polynomial length. There are only six consecutive corrections before centers are discarded, and later rounds restart from the short original strategy witnesses. All polynomial operations on coefficient arrays can therefore be charged as polynomially many ordinary exact operations in $n$ and $m$ (array lengths depend on polynomial degrees in $n$ and $m$, not on coefficient bits). On rational data all coefficients and intermediate ordinary numbers have polynomial bit length in the input. For arbitrary scalar edge data the same computation uses coefficient arrays over their ordered field. Lemma 10 of Section 7 gives the count.
6. **The limit.** The algorithm over germs takes the control path of the fixed-$t$ algorithm that is valid for all small enough positive $t$. More explicitly, every finite prefix uses only eventually stable signs of the algebraic germs involved. A prefix longer than the uniform polynomial bound would occur for some small enough real $t$, contradicting the fixed-$t$ bound. The same argument applies to each proxy verifier and to the walk-length tests in a parametric call. So the run terminates and returns strategies valid on a whole punctured interval. A Min action tight there stays tight in the limit, even if its score tends to infinity. At a zero Min coordinate, choose a zero option from the support test. Freezing the resulting strategy $\tau$ gives $B\le B_\tau$ and $B_\tau(X)=X$ (with zeros restored), hence $\operatorname{lfp}B_\tau=X$. Apply the unperturbed one-player solver once; its output uses only the quadratic fields of the original network.

**Dependence on the games result.** The only two-player complexity assumption is the bit-polynomial integer mean-payoff solver in Lemma 2. Theorem 11 of the November 24, 2026 preprint *Strongly polynomial linear programming* implies it. The clipped-width argument and the linear-form scale lemma adapt the policy-width and scale arguments of its games section. The ordered-product oracle, the nonlinear loss and large-scale estimates, and the common-field initialization are the steps specific to this reduction. The proof is a mathematical argument: it asserts neither a Lean formalization nor an independent verification of the preprint's games theorem.

## 7. The implementation in full

This section proves the three implementation claims of Section 6 that computation at fixed size cannot test: the one-player solver runs over towers of square roots of the base field, with terminals in different quadratic fields (items 2 and 4); the parametric search of Lemma 3 runs through the ellipsoid method and the mean-payoff oracle of Lemma 2; and every representation stays polynomial through the nested corrections of a round (item 5). Throughout, $N=n+m+2$, and correctness over germs is item 6 of Section 6: the computation follows the control path that is valid for all small enough real $t$, so it suffices that each step can be carried out exactly.

### Radical towers

Let $K$ be the base field, $\mathbb Q(t)$ ordered at $0^+$, or the ordered field of the scalar data with $t$ adjoined, and let $\bar K$ be its real closure. A *tower* is a list of radicands $\delta_1,\dots,\delta_g$ with $\delta_i\in R_{i-1}$, where

$$
R_i=K[X_1,\dots,X_i]/(X_1^2-\delta_1,\dots,X_i^2-\delta_i).
$$

Since $\delta_i$ involves only $X_1,\dots,X_{i-1}$, every element of $R_i$ has a unique representative of degree at most one in each variable, computed by the reductions $X_i^2\mapsto\delta_i$ from the highest index down. Evaluation at $X_i\mapsto\rho_i$, where $\rho_i\ge0$ is the square root in $\bar K$ of the value of $\delta_i$, which must be nonnegative, is a ring homomorphism $R_g\to\bar K$. It need not be injective, since a radicand may be a square, and nothing below needs injectivity, squarefreeness or independence of the radicands. A *number* of the computation is a pair $P/Q$ of elements of $R_g$ with $Q$ of nonzero value. Sums, products and quotients act on numerators and denominators separately, so no conjugate is ever inverted, and $x<y$ is decided by the sign of $(P_xQ_y-P_yQ_x)\,Q_xQ_y$. A positive number $x=P/Q$ gets a square root by one new radicand: $\sqrt x=\sqrt{PQ}/|Q|$, with $PQ$ in the ring and $|Q|=\pm Q$ by a sign test.

**Lemma 5 (signs in a tower).** The sign of the value of $P\in R_g$ is determined by the signs of at most $4^g$ elements of $K$, each computed from the coefficients of $P$ and of the radicands with ring operations of $R_g$.

*Proof.* Induction on $g$; for $g=0$ the sign is that of an element of $K$. Write $P=A+BX_g$ with $A,B\in R_{g-1}$. If $A=0$, the sign of $P$ is that of $B$ times that of $\delta_g$, since $\rho_g>0$ exactly when $\delta_g>0$. If $A\ne0$ and $B$ is zero or of the sign of $A$, the sign of $P$ is that of $A$. If $A>0>B$, then $A+B\rho_g>0$ exactly when $A>|B|\rho_g$, that is $A^2>B^2\delta_g$, both sides being nonnegative; symmetrically if $A<0<B$. So the sign of $P$ is that of $A$ times that of $A^2-B^2\delta_g\in R_{g-1}$. The signs of $A$, $B$, $\delta_g$ and $A^2-B^2\delta_g$ in $R_{g-1}$ suffice. $\square$

In $\mathbb Q(t)$ the sign of a quotient of polynomials is the product of the signs of the lowest nonzero coefficients of numerator and denominator. Multiplication in $R_g$ costs $O(5^g)$ operations of $K$ by the recursion $(A+BX_g)(A'+B'X_g)=(AA'+BB'\delta_g)+(AB'+A'B)X_g$, so for bounded $g$ every operation and sign test on numbers costs $O(1)$ operations of $K$.

### One-player solves with terminals

A strategy evaluation in a subproblem is a one-player clamped network: a frozen Min strategy gives a Max-only network, and a frozen Max strategy is reciprocated, which turns each map into the map of the reversed matrix and exchanges the clamps. Its edge matrices and clamp endpoints $t,1/t$ lie in $K$. Its other constants are original floors or ceilings, in $K$, and *terminals*: the scores of edges from solved vertices, each of the form $c=(\alpha+\beta\sqrt\gamma)/\eta$ with $\alpha,\beta,\gamma,\eta\in K$, by item 3 of Section 6. A terminal option at a vertex is a constant edge map $E\equiv c$, whose residual is $\infty$ at levels $z\ge c$ and *none* at levels $z<c$.

**Lemma 6 (one-player solves).** Run the clamped one-player solver (T5A with the clamps of Lemma R) for one vertex of such a network over $\bar K$.

1. Every symbolic bound is $\infty$, *none*, or $\xi\mapsto M(\xi)$ for a matrix $M$ over $K$ that is, up to a scalar, a product of at most $n$ adjugates of edge matrices.
2. Every critical value lies in $K$ or in $K(\omega)$ for a single generator $\omega$: a comparison of a bound with a constant of $K$ is linear, with its root in $K$; a comparison of two bounds is quadratic over $K$, with its roots in $K(\sqrt\Delta)$ for its discriminant $\Delta\in K$; and a comparison of a bound with a terminal $c$ has the root $M^{-1}(c)$, a Möbius image of $c$ over $K$, in $K(\sqrt\gamma)$.
3. A numeric run at a level $\xi\in K(\omega)$ computes only values in $K(\omega)$. Its comparisons are with constants of $K$ or with terminals, so each is a sign test in a tower with at most two generators.
4. Placing a critical value against $lo$ and $hi$ is a sign test with at most two generators, and the returned value is $\infty$ or lies in $K(\omega)$ for one generator.

So every operation of the solver is $O(1)$ operations of $K$, and its operation count is that of T5B times an absolute constant.

*Proof.* Lemma R(1) shows (1) with $\mathbb Q$ replaced by $K$: its argument uses only that the edge maps and clamp constants have coefficients in the field. A terminal enters the symbolic run only through comparisons: the guard of its residual compares a bound $f$ with $c$, and the final test may compare a bound with a terminal floor. The values of the run are never terminals, since the residual of a constant edge is $\infty$ or *none*. For $f(\xi)=(\alpha'\xi+\beta')/(\gamma'\xi+\delta')$ with positive denominator on $(lo,hi)$, the comparison with $c$ is the sign of $(\alpha'-c\gamma')\xi+(\beta'-c\delta')$, linear in $\xi$ with coefficients in $K(\sqrt\gamma)$; its root is $(c\delta'-\beta')/(\alpha'-c\gamma')$, the image of $c$ under a Möbius map over $K$. Comparisons of two bounds, or of a bound with a constant of $K$, are those of Lemma R(1). Before a root is formed, sign tests in $K$ or $K(\sqrt\gamma)$ settle the degenerate cases: a vanishing leading coefficient, which leaves a lower degree, a negative discriminant or a vanishing linear coefficient, where the sign is constant and there is no critical value, and only then is $\sqrt\Delta$ adjoined. This proves (2). In a numeric run at $\xi\in K(\omega)$ the values start at $\xi$ and $\infty$ and are transformed by adjugates over $K$, kept as pairs numerator and denominator in $K(\omega)$, and minima choose one of two such values, so (3) follows as in Lemma R(2), with the terminal comparisons adding one generator. Placing a critical value compares two numbers with one generator each. The returned value is the final $hi$, a critical value or $\infty$. Every number therefore lives in a tower with at most two generators, where Lemma 5 gives each sign with at most $16$ signs in $K$. $\square$

### The field of a round

**Lemma 7 (the field of a round).** In a halving round of a component, the centers, the internal offsets, the clipped coordinates and the endpoint factors all lie in one tower $F$ with seven generators: three generators $\sqrt{\gamma_1},\sqrt{\gamma_2},\sqrt{\gamma_3}$ of strategy values, and four successive square roots giving $R^{1/2},R^{1/4},R^{1/8},R^{1/16}$. Every comparison of the round is a sign test in $F$ with at most two more generators, or in a tower with at most four generators of strategy values.

*Proof.* By Lemma 6 and item 3 of Section 6, every coordinate of $L$ and $U$ lies in $K(\sqrt\gamma)$ for its own $\gamma$. Deleting actions compares $S_e(L_j)$ and $S_e(U_j)$ with $L_i$ and $U_i$, and finding $R=\max_iU_i/L_i$ compares ratios: at most four generators. Once $R=U_c/L_c$ is chosen, it lies in $K(\sqrt{\gamma_2},\sqrt{\gamma_3})$, and $L_b\in K(\sqrt{\gamma_1})$. The root $R^{1/2}$ is one new generator, and each further root takes the square root of the previous one, one generator each. The spanning-tree centers $Y_i=S_e(Y_j)R^k$, with $|k|$ bounded by an absolute constant, stay in $K(\sqrt{\gamma_1},\sqrt{\gamma_2},\sqrt{\gamma_3})$. The offsets $S_e(Y_j)/Y_i$ lie in $F$, the endpoints are powers of $R^{1/16}$ with bounded exponents, and Lemma 3 returns products of offsets and endpoints, so the corrected centers stay in $F$. A terminal score $c'$ enters a correction only as a self-loop multiplier $c'/Y_i$ compared with $1$, and a strategy extraction compares original corrected scores; each such test adjoins at most two terminal generators to $F$. $\square$

With at most nine generators, Lemma 5 decides each sign with at most $4^9$ signs in $K$, an absolute constant.

### The parametric search through the ellipsoid method

The decision procedure $D(\xi)$ of Lemma 3 asks whether the queried coordinate of the least fixed point is at most $\xi$, by the all-states Min test of Lemma 2 on the expanded arena, in which the trial edge $q_o\ge q_i/\xi$ carries the multiplier $1/\xi$.

**Lemma 8 (parametric search).**

1. $D$ is deterministic, and $\xi$ enters it only through tests of the sign of $A\xi^k-1$, where $A$ is a product of at most $\lambda$ given positive factors and their inverses, and $k$ is an integer with $|k|\le\kappa$, for $\lambda$ and $\kappa$ polynomial in the size $p$ of the arena. The number $\theta$ of tests in one run is polynomial in $p$, uniformly in $\xi$.
2. The accept set of $D$ in $[h^{-1},h]$ is an interval $[\xi^*,h]$.
3. Megiddo's simulation, with every breakpoint stored as a pair $(B,k)$ with $k>0$ and value $B^{1/k}$, returns $\xi^*$ after at most $\theta+1$ numerical runs of $D$, and each test of a numerical run compares two products of at most $2\kappa\lambda$ factors.

*Proof.* (1) In Lemma 2 the ellipsoid method computes its queries, cuts and roundings from integer incidence vectors and the rational centers and matrices it maintains, and each call of the mean-payoff solver receives an integer game built from the current query. None of these depends on $\xi$ except through the sequence of cuts. The cuts come from the cycle verifier, which runs dynamic programs on actual walk products in the expanded arena. A walk product is $A\xi^{-j}$, where $A$ is a product of the other multipliers along the walk and $j$ counts the traversals of the trial edge, so $j$ is at most the walk length, at most $p$. The verifier compares two walk products, or one with $1$; each is a test of the stated form. With ties broken by a fixed order of the vertices and moves, the maximizing walks, the forbidden cycle extracted from a return walk by cycle deletion, and hence the cut, are functions of the outcomes of these tests. The mean-payoff solver of Theorem 1 is deterministic, and the extraction of positional witnesses in Lemma 2, by successively restricting moves, runs in a fixed order. So the run of $D$ is a function of the outcomes of its tests. For every $\xi$ the hidden system of Lemma 2, with the signs at $\xi$, is strictly realizable by real rewards. The multipliers and $\xi$ are germs, which have no logarithm, but there are finitely many simple cycles, and the signs of their products are those at every small enough real $t$, where the rewards $\log k_e(t)-\epsilon$ realize them. The inner ball and the outer box of the system have radii depending on $p$ alone, so the number of cuts, and $\theta$, are bounded uniformly in $\xi$.

(2) By the decision part of Lemma 3, $D(\xi)$ accepts exactly when the queried coordinate of the least fixed point is at most $\xi$; the clipped coordinate is at most $h$.

(3) One numerical run decides $h^{-1}$; if it accepts, $\xi^*=h^{-1}$. Otherwise keep $lo$ with $D(lo)$ rejecting and $hi$ with $D(hi)$ accepting, starting from $h^{-1}$ and $h$, where $D(h)$ accepts by (2), and run $D$ symbolically on $(lo,hi)$. A test with $k=0$ has the constant sign of $A-1$. For $k\ne0$, the function $A\xi^k-1$ changes sign once on $(0,\infty)$, at the breakpoint $B^{1/|k|}$ with $B=A^{-\operatorname{sign}k}$. Two breakpoints compare by $B^{1/k}<B'^{1/k'}$ exactly when $B^{k'}<B'^k$, so the breakpoint is placed against $lo$ and $hi$ by comparing products. If it lies in $(lo,hi)$, run $D$ numerically there and replace $lo$ or $hi$ by it. Afterwards the breakpoint is outside $(lo,hi)$, and the sign of the test on $(lo,hi)$ is determined by the side of the breakpoint and the sign of $k$. A numerical run at $\xi_0=B^{1/k}$ decides a test $A\xi_0^{k'}>1$ by comparing $A^kB^{k'}$ with $1$, both raised to the positive power $k$, a comparison of two products of at most $2\kappa\lambda$ factors. At the end every test on the path of the symbolic run has constant sign on $(lo,hi)$, so by (1) $D$ follows that path, with the same outcome, at every point of $(lo,hi)$. If the outcome were acceptance, (2) would give $\xi^*\le lo$, against $D(lo)$ rejecting. So $D$ rejects on $(lo,hi)$, and $\xi^*=hi$. Each test on the path causes at most one numerical run. $\square$

### Sizes

Take rational data. Clear denominators so that every number is a pair $P/Q$ of multilinear polynomials in the generators with coefficients in $\mathbb Z[t]$, and the radicands are of the same kind. For such a $P$ write $\deg P$ for its degree in $t$ and $h(P)=\log_2(1+\|P\|_1)$ for its *height*, $\|P\|_1$ being the sum of the absolute values of all its integer coefficients, and let the size of a pair be the larger of the sizes of its parts. Degrees and heights are bounded separately by the same recurrences. Let $s_0$ bound the sizes of the regularized edge matrices and constants: degree at most $2$, since $S_e$ has the matrix with rows $((1-t)a+t^2c,\,(1-t)b+t^2d)$ and $(c,d)$, and height $O(L)$ after clearing the denominators of each matrix.

**Lemma 9 (size arithmetic).** In a tower with $g$ generators and radicands of size at most $\sigma$:

1. $|P+P'|\le\max(|P|,|P'|)+1$ for heights, and $\le\max$ for degrees;
2. $|PP'|\le|P|+|P'|+4^g(\sigma+1)$;
3. a Möbius image $(aP+bQ)/(cP+dQ)$ of $P/Q$, with $a,b,c,d$ in $\mathbb Z[t]$ of size at most $s$, has size at most $|P/Q|+s+1$;
4. the elements whose signs Lemma 5 takes to decide the sign of $P$ have size at most $2^g(|P|+4^g(\sigma+1))$.

*Proof.* (1) is the triangle inequality, and $\|pq\|_1\le\|p\|_1\|q\|_1$ gives $h(pq)\le h(p)+h(q)$ and $\deg(pq)=\deg p+\deg q$, which is (2) for $g=0$. For $g>0$ write $P=A+BX_g$ and $P'=A'+B'X_g$; then $PP'=(AA'+BB'\delta_g)+(AB'+A'B)X_g$, and the parts of $P$ are no larger than $P$. If (2) holds in $R_{g-1}$ with a constant $c_{g-1}$ in place of $4^{g-1}$, then $|BB'\delta_g|\le|P|+|P'|+\sigma+2c_{g-1}(\sigma+1)$; the two sums, and the norm of $PP'$ as the sum of the norms of its two parts, add two bits, which gives the constant $c_g=2c_{g-1}+2\le4^g$. (3) follows from (1) and (2) with $g=0$ applied to the coefficients. (4) follows from (2) by the recursion of Lemma 5, which squares at most $g$ times. $\square$

**Lemma 10 (polynomial sizes).** On rational data every number of the algorithm has degree $O(N^8)$ in $t$ and height $O(N^8L)$.

*Proof.* Products of $k$ edge matrices have entries of size at most $k(s_0+1)$, by Lemma 9(1) and (2) with $g=0$.

*Strategy values.* By item 3 of Section 6, a strategy value or a substituted terminal is the image, under a product of at most $n$ edge matrices, of a constant of $K$ or of the positive root of the fixed-point quadratic of a cycle product of at most $n$ matrices. The witnesses of substituted terminals are concatenated, not composed, so this holds however many components have been solved. The root is $(u+\sqrt{\Delta})/w$ with $u,w$ of size $O(ns_0)$ and $\Delta$ of size $O(ns_0)$, or $B/(D-A)$ for a cycle product with $C=0$, so every strategy value and every critical value of a one-player solve has size $O(ns_0)$. The critical values of Lemma 6(2) are roots of quadratics in two bounds of at most $n$ adjugates, or Möbius images of a terminal by such a bound, of the same size.

*The round.* The generators of Lemma 7 have radicands of size $O(ns_0)$: those of three strategy values, then $PQ$ for $R=P/Q$, then $\rho|Q|$ for each further root. So $\sigma=O(ns_0)$ in the round. A center is the image of $L_b$ under a product of at most $n$ matrices, each an edge matrix times a power $R^k$ with $|k|$ bounded, so its size is $O(n\cdot ns_0)=O(N^2s_0)$. If the centers have size $S$, the offsets $S_e(Y_j)/Y_i$ have size $2S+O(s_0+\sigma)$. Lemma 3 returns each clipped coordinate as a product of at most $N$ offsets and endpoints, of size $O(NS)$, and the corrected center $Yq$ has size $O(NS)$. After the four corrections the centers have size $O(N^4\cdot N^2s_0)=O(N^6s_0)$.

*Inside Lemma 3.* Its walk products have length at most the size of the expanded arena, $O(N)$, so they and the breakpoint words have size $O(N\cdot N^6s_0)$, and the cross powers of Lemma 8(3) raise them to exponents $O(N)$: size $O(N^8s_0)$. The sign tests of Lemma 5 multiply sizes by a constant factor, since $g\le9$. The ellipsoid method and the proxy games use rationals whose bit length is polynomial in the arena size and independent of the data.

*No accumulation.* A round ends with strategies, which are combinatorial. The next round evaluates them by fresh one-player solves from the original data, whose values have size $O(ns_0)$ again by the reconstruction of item 3. Without this reconstruction a terminal would carry the representation of the solve that produced it, and sizes would grow by $O(ns_0)$ along each chain of dependent components, to $O(n^2s_0)$: still polynomial.

*The other numbers.* The values of numerical runs inside a one-player solve, $M(\xi)$ at a critical value, have size $O(ns_0)$, as do the reconstructed witnesses and the numbers of the deletion test and of the choice of $R$. The outputs and original corrected scores of the two extraction games have size $O(N^7s_0)$, and the recovery products of Lemma 3 are walk products of the same kind as its decision products. So the bound $O(N^8s_0)$ holds for every number of the algorithm. With $s_0$ at most $2$ for degrees and $O(L)$ for heights, this is the claim. $\square$

So every operation of $K$ acts on polynomials in $t$ of degree polynomial in $n$ and $m$, independent of $L$, and costs polynomially many integer operations on integers of polynomial bit length. With the operation counts of Lemmas 6 to 8, the whole computation is strongly polynomial. For data in an arbitrary ordered field, degrees are bounded in the same way, and the operation count is polynomial in $n$ and $m$.

## Verification

An independent verification checked the proof on paper and numerically, against brute-force ground truth in exact rational arithmetic or 200-digit decimals. It found no counterexample.

- **Affine finiteness given a polynomial mean-payoff algorithm (Section 1): correct.** Lemma 2 was run end to end, ellipsoid, integer proxies and verifier, on 1,050 cycle-sign games (including labels $1\pm2^{-j}$ with many exact ties, lexicographic tie labels, and up to five vertices) and on 600 affine networks against the brute-force least fixed point, with no mismatch and at most four cuts.
- **The converse (Section 1): correct.** On 300 games and their 920 simple cycles every sign is preserved, and the infinite set is the set where Max wins.
- **The main reduction (Sections 2–6): the outline holds, and the new ingredients check out on paper and numerically.**
  - *Large log errors.* On 4,000 random cycle products and 30 hill-climbed ones, the $\sqrt{B/C}$ case stays within the theoretical factor $(8+\sqrt{68})/2\approx8.12$, the other root estimates within $1.6\%$, and the identities for $A_0$ and $D_0$ never fail.
  - *Lemma 3.* 13,468 exact decision tests, recovery of every coordinate as a walk product, and the parametric search with roots stored as $(A,k)$, with no failure.
  - *Regularization and the limit $t\to0^+$ (Section 3).* On named examples and 200 random networks, 70 with infinite values, $V(t)\le X$, and every Min strategy tight for all small $t$ is tight at $X$. The family F4, with gains $1-2^{-L}$, shows that a fixed numerical $t$ must depend on $L$: with $t=2^{-k}$ fixed, the strategy tight at $V(t)$ is wrong once $L$ is large compared with $k$ (from $L=16$ on for $k=24$). So the germ formulation of Section 6 is essential.
  - *Halving (Section 4).* The inequality (2) and $W'\le W/2$, on seven families at $L=4,\dots,64$ and on random networks with up to six vertices and coefficients up to $2^{\pm48}$.
  - *Scale cover (Section 5).* The small-log-error inequalities on 3,071 strategy pairs.
- **The implementation (Section 7): proved, not tested by the checker.** A separate reading of Lemmas 5 to 10 found no false claim. It ran the sign procedure of Lemma 5 on 3,000 random towers with up to four generators, nested, zero and square radicands and 567 elements of value zero, against 120-digit evaluation, with no mismatch and at most $4^g$ base signs, and checked the size bounds of Lemma 9 on random elements. Its remarks are incorporated: the realization of cycle signs over germs, the determinism of the mean-payoff solver, the degenerate comparisons, and the list of all numbers in Lemma 10.
- **Caveat.** Round counts cannot refute strong polynomiality at fixed $n$ and $m$: the number of rounds is trivially at most $2(|\Sigma|+|T|)+2$, with $\Sigma$ and $T$ the sets of positional strategies of the two players. The polynomial bound rests on the scale-cover argument of Section 5.

Three implementation steps are beyond computation at fixed size, and Section 7 proves them: running the one-player solver over towers of square roots of $\mathbb Q(t)$ with terminals in different quadratic fields (Lemmas 5 to 7), the parametric search of Lemma 3 through the ellipsoid method of Lemma 2 and an external bit-model mean-payoff oracle (Lemma 8), and the size accounting through the nested corrections of a round, where the centers grow to size $O(N^6)$ times the data size and every number stays within $O(N^8)$ (Lemmas 9 and 10).

Not exercised: networks with more than six vertices; the algorithm of Lemma 3 itself (brute force over Min choices stood in for Lemma 2 with a mean-payoff solver); action deletion and component decomposition; the germ field ($t=2^{-k}$ for a sweep of $k$ stood in).

## Run the checks

The checks of Sections 1–3 and of the large log errors of Section 5 are ported from the verification. Each compares with brute force over strategies, so instances stay small, and each runs broken variants that must fail.

```bash
python3 minmax_strong_polynomiality_check.py   # about two and a half minutes of CPU time
```

| Script | What it checks |
| --- | --- |
| `minmax_strong_polynomiality_cycle_roots.py` | The large-log-error estimates of Section 5 on 4,000 random and 30 hill-climbed cycle products of up to eight matrices, at 200 digits, each against the constant the argument gives: $(8+\sqrt{68})/2$ in the $\sqrt{B/C}$ case, $(1+\sqrt{17/16})/2$ otherwise, $1\pm\sqrt2/4$ for $\lvert A_0-D_0\rvert/\lvert A-D\rvert$, the identities for $A_0$ and $D_0$, and a total error of at most $2(k-1)\ln2+\ln8.12$ for $k$ matrices |
| `minmax_strong_polynomiality_translation.py` | Lemma 3 in exact rational arithmetic: the decision equivalence, recovery as a walk product of at most $n$ factors, and the parametric search with breakpoints $(A,k)$; 1,350 games, 13,458 decision tests |
| `minmax_strong_polynomiality_limit.py` | Section 3: $V(t)\le X$, convergence, and tightness at $X$ of every Min strategy tight for all small $t$, on twelve named networks (an identity cycle, $h(0)=0$, a cap, infinite values, F4 at $L=8,16,32$) and 200 random ones, 70 with infinite values |
| `minmax_strong_polynomiality_proxy.py` | Lemma 2 end to end on 600 cycle-sign games, and affine finiteness with tie labels on 600 networks against the brute-force least fixed point |
| `minmax_strong_polynomiality_proxy_hard.py` | Lemma 2 on 450 games with labels $1\pm2^{-j}$, exact ties and up to five vertices |
| `minmax_strong_polynomiality_converse.py` | The converse on 300 games: cycle signs and the infinite set |
| `minmax_strong_polynomiality_halving.py` | The regularized game used by the limit check; it also holds the halving scheme of Section 4, which the runner does not run |

Broken variants that must fail, and do:

- the $\sqrt{B/C}$ estimate used for every cycle with $C>0$;
- $\log|A_0-D_0|$ replaced by $\max(\log A_0,\log D_0)$, without the correction $\log|s|$;
- a cycle verifier that also rejects products exactly $1$, which makes the decision of Lemma 3 reject the threshold itself;
- one fixed $t=2^{-24}$ on F4, whose tight strategy is wrong for $L\ge16$;
- accepting in Lemma 2 after the Max-side test alone;
- the affine arena without the tie label $\mathbf 1_{b_e>0}$;
- the converse gains $1+sw$ without the tie $w'=(n+1)w+1$.

The halving and scale-cover experiments, and the algorithm of Lemma 3 on top of Lemma 2, are not part of the checker.

## Related work

- **The games theorem.** OpenAI, [*Strongly polynomial linear programming*](https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026) (preprint, November 24, 2026), Section 9: Theorem 11, which would supply the mean-payoff algorithm, and the clipped update of Section 9.3, which Section 4 carries to logarithmic coordinates. Its Theorem 8 underlies the recovery note. Proofs not verified here.
- **The ellipsoid method.** Grötschel, Lovász and Schrijver, [*Geometric Algorithms and Combinatorial Optimization*](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/ellipsoid-lovasz.pdf), Chapter 3, on the rounded central-cut ellipsoid method used in Lemma 2.
- **Parametric search.** Megiddo's method, as in the one-player solver; Lemma 3 runs it over a decision procedure that itself calls the ellipsoid method.
- **This repository.** The [strongly polynomial note](strongly-polynomial-networks.md) gives T4, T5B, T8 and Lemma R, the one-player solver used throughout. The [min-max note](min-max-networks.md) gives the positive-shift encoding of mean-payoff games in Result A1, of which the converse is a variant, and the rounding of Result A2. The [recovery note](minmax-recovery.md) gives Lemma T and the precision barrier (its example E2) that this proof avoids.

No literature search beyond these sources was made for this note.

## Open questions

- An implementation of Lemma 3 on top of Lemma 2 and a mean-payoff solver, and of the germ arithmetic of Section 6, to test networks larger than six vertices.

## Formalization

The lemmas the argument rests on are formalized; how the argument assembles them is not. In Lean:

- **Lemma 4 (scale cover)**, in [`ScaleCover`](../../../Maths/LinearProgramming/ScaleCover.lean). Values that are $M$-separated have linearly independent coefficient rows (`Maths.LinearProgramming.linearIndependent_of_isScaleSeparated`), so at most $\dim$ windows of logarithmic radius $\log M$ cover all nonzero magnitudes (`Maths.LinearProgramming.exists_log_scale_cover`). For integer coefficient vectors with bounded entries, Siegel's lemma supplies the dependence bound (`Maths.LinearProgramming.exists_log_scale_cover_of_abs_le`).
- **The clipped correction (half)**, for both players together with policy extraction, in [`MinMaxClippedCorrection`](../../../Maths/Networks/MinMaxClippedCorrection.lean): `Maths.Transport.abs_sub_le_of_clippedTranslation_eq`, `Maths.Transport.sub_le_of_realMinMax_restrictEdges_le` and `Maths.Transport.le_add_of_le_realMinMax_restrictEdges`. Strict contraction is replaced by per-edge strict nonexpansiveness, which the clamped log-Möbius maps satisfy.
- **The loss bounds of log-Möbius maps**, in [`LogMobius`](../../../Maths/Recursion/LogMobius.lean). The derivative is $1-\lambda$ (`Maths.LogMobius.hasDerivAt_logMobius`), and the secant deficit lies within a factor $e$ of the loss for displacements of at most one (`Maths.LogMobius.exp_neg_one_mul_loss_le_one_sub_slope`, `Maths.LogMobius.one_sub_slope_le_exp_one_mul_loss`).
- **The small-error cycle argument**, in [`AffineCycleSum`](../../../Maths/Recursion/AffineCycleSum.lean), with $B\le1$ instead of $B<1$ and $2^{n+1}g\le G$ instead of $G>2^{n+4}g$ (`Maths.AffineCycleSum.exists_half_mul_le_abs_cycleSum`).
- **The cycle-product inequalities and the three root regimes**, in [`MobiusCycleProduct`](../../../Maths/Recursion/MobiusCycleProduct.lean): `Maths.MobiusCycleProduct.det_prod_le`, `Maths.MobiusCycleProduct.sub_mul_le_mul`, `Maths.MobiusCycleProduct.root_mem_Icc_of_abs_sub_le`, `Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub` and `Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub'`.

Two further steps it borrows are: freezing a Min strategy tight at the least fixed point returns it, infinite values included (Lemma T of the recovery note, `Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`), used at the end of Sections 3 and 6; and the support of $x^*$ is the least fixed point of the sign operator (`Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`), the Boolean support of Sections 1 and 3. The tied encoding of mean-payoff games with positive shifts, of which the converse is a variant with a smaller scale, is formalized with the positional value in place of the game value (`Maths.Transport.affineMinMaxValue_encodingSlope_lt_top_iff` in [`MeanPayoffEncoding`](../../../Maths/Networks/MeanPayoffEncoding.lean)), as is the failure of the encoding without the tie (`Maths.Transport.affineMinMaxValue_untied_lt_top_and_positionalValue_eq_zero`).

Not formalized: Lemmas 2 and 3, the finiteness criterion with zero shifts, the regularization and its limit, the assembly of the halving rounds and of the scale cover of all errors, the monomial approximation of walk maps, the exact-arithmetic bookkeeping of Section 7, and the operation counts. The library has no cost model.
