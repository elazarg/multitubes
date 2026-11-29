# One-sided germs of the least radius in a parameter

When a gain, an offset or a floor of the comparison depends on a tuning parameter $\theta$, the least invariant radius $r^*(\theta)$ moves too. It has kinks where two worst-case executions tie. This note computes its exact right and left Taylor coefficients at $\theta_0$ to any order, together with the worst-case execution that attains them on each side.

Two existing tools almost apply. The [one-pass parametric germs](parametric-germs.md) need finitely many walks to attain the closure, and a radius set by a contracting periodic switching cycle is reached only as a limit (its counterexample 6). The [equilibrium sensitivity](../../RiccatiFiltering/algorithms/equilibrium-sensitivity.md) recursion replaces walks by lassos, but its Yates test rejects every closed walk whose offsets all vanish. Error comparisons have such walks as a matter of course: a standby filter that only attenuates, $r\mapsto r/2$, or a disturbance that enters at second order, $r\mapsto r/2+\theta^2$. This note proves the lasso lemma and the germ recursion for affine laws under the weaker condition that every closed walk contracts. It then reuses the recursion unchanged.

## Model

A transition $e:u\to v$ demands $r_v\ge a_e(\theta)r_u+b_e(\theta)$, and a mode has a floor $\ell_v(\theta)$ acting through $\max(0,\ell_v)$. The coefficients are polynomials with rational coefficients. Write $A_C$ and $B_C$ for the gain product and the offset of a simple cycle $C$ read from a base $c$, so that its composite is $h_C(y)=A_Cy+B_C$. Two hypotheses are used at $\theta_0$.

- **(V) Validity.** $a_e,b_e\ge0$ on both sides of $\theta_0$, read from Taylor coefficients as in the equilibrium-sensitivity note.
- **(C) Contraction.** Every simple cycle has $A_C(\theta_0)<1$. Equivalently every closed walk has gain product below one, and equivalently the comparison has a contractive gauge, the hypothesis of [`LeastRadius`](../SwitchedHybridControl/LeastRadius.lean) ([Theorem 3](least-radius.md)).

## The contracting lasso lemma

Fix $\theta$. Condition (K) of the [min-max note](../../RiccatiFiltering/algorithms/min-max-networks.md) asks that every simple cycle composite, read from any base, satisfy $h_C(0)>0$ or $h_C(y)<y$ for all $y>0$.

**Lemma A.** Let the laws be affine with $a_e,b_e,\ell_v\ge0$.

1. For affine laws, (K) holds iff every simple cycle with $A_C\ge1$ carries a positive offset, and it does not depend on the base.
2. Under (K), $r^*$ is finite iff (C) holds.
3. Under (C), with no positivity reduction,
   $$
   r^*_v=\max\Bigl(\max_{P:s\to v}T_P(\ell_s),\ \max_{C,\,P:c\to v}T_P\Bigl(\frac{B_C}{1-A_C}\Bigr)\Bigr),
   $$
   over paths $P$ with distinct modes and simple cycles $C$ read from their base $c$. Following any choice of tight transitions backwards from $v$ ends at a floor or closes a tight cycle whose base value is its seed.
4. The Yates condition together with finiteness implies (C), and the converse fails.

*Proof.* (1) If $A_C<1$, then $h_C(0)=B_C>0$ or $h_C(y)=A_Cy<y$. If $A_C\ge1$, every gain on $C$ is positive, so $B_C=\sum_ib_{e_i}\prod_{j>i}a_{e_j}$ is positive at one base iff some offset on $C$ is positive, iff it is positive at every base. In that case $h_C(y)\ge y$ rules out the second alternative.

(2) If some simple cycle has $A_C\ge1$, then by (1) $B_C>0$ at every base. A finite $r^*_c$ would satisfy $r^*_c\ge A_Cr^*_c+B_C>r^*_c$. Conversely, under (C) every threshold $B_C/(1-A_C)$ is finite, and the lasso formula with thresholds (T3 of the [strongly polynomial note](../../RiccatiFiltering/algorithms/strongly-polynomial-networks.md)) gives a finite $r^*$.

(3) Each candidate is a lower bound. $\ell_s\le r^*_s$, and laxity around $C$ gives $r^*_c\ge A_Cr^*_c+B_C$, hence $r^*_c\ge B_C/(1-A_C)$ since $A_C<1$. Laxity along $P$ transports both. Conversely, $r^*$ is finite by (2), and at every mode some option attains the Bellman operator: the floor, $0$ when the floor is $0$, or a tight transition. Following chosen tight transitions backwards from $v$ either reaches a floor along distinct modes or closes a simple cycle $C$ of tight transitions with $h_C(r^*_c)=r^*_c$. Since $A_C<1$, the only fixed point is $B_C/(1-A_C)$. At a mode with $r^*_c=0$ every cycle seed is $0$, because $B_C=h_C(0)\le h_C(r^*_c)\le0$. That is why no positivity reduction is needed.

(4) The Yates condition implies (K), so (2) applies. The converse fails for any zero-offset contracting loop, such as $r\mapsto r/2$. $\square$

**Which hypothesis does what.** For the value at a fixed $\theta$ nothing is needed: the threshold form T3 holds for every comparison after the positivity reduction. Under (K) the reduction is unnecessary, because a zero-offset simple cycle then contracts and has threshold $0$. Under (C) all thresholds are the rational seeds $B_C/(1-A_C)$, and every tight closed walk contracts, so tracing works from any choice of tight transitions. For the germs, (V) and (C) at $\theta_0$ are used, and Proposition S below shows that (C) cannot be weakened cycle by cycle.

## Germs

**Theorem B.** Assume (V) and (C). Then the conclusions of Theorem 2 of the equilibrium-sensitivity note hold. Every $r^*_v$ has right and left germs of every order at $\theta_0$, with $X^0=r^*(\theta_0)$. For $m\ge1$, $X^m$ is the unique solution of the max-affine system over the options tight through order $m-1$, with min in place of max on the left at odd orders. The slopes are $\lambda_e=a_e(\theta_0)$.

*Proof.* Only Steps 1 and 3 of that proof used the Yates class.

*Step 1′.* The finitely many simple cycles have $A_C(\theta)$ continuous, so (C) persists near $\theta_0$. Lemma A(3) then writes $r^*(\theta)$ as a maximum of finitely many lasso values. Each is an affine walk map with polynomial coefficients applied either to a floor seed, $T_P(\max(0,\ell_s))=\max(T_P(0),T_P(\ell_s))$, or to $B_C(\theta)/(1-A_C(\theta))$, a rational function whose denominator is positive near $\theta_0$. A maximum of finitely many analytic functions has one-sided germs of every order, given by the lexicographic maximum on the right and the alternating one on the left ([`OneSidedGerm`](../../../Maths/Recursion/OneSidedGerm.lean)).

*Step 3′.* A closed walk of transitions tight at $\theta_0$ has slope product $\prod_e\lambda_e=\prod_ea_e(\theta_0)<1$ by (C). Affine maps have the same slope at every state, so no concavity argument is needed.

Steps 2 and 4, the jet Bellman equation and the order-by-order uniqueness, use only these two facts and apply verbatim. $\square$

**Tight closed walks at radius $0$ occur and are harmless.** A closed walk of transitions tight at $\theta_0$ inside the zero set $\{v:r^*_v(\theta_0)=0\}$ needs $b_e(\theta_0)=0$ on all of it. The Yates condition forbids this, but (C) does not. In the system of order $m$, such a walk contributes rows $z_v=s^m_e+a_e(\theta_0)z_u$, whose slope product is below one, so the system is still uniquely solvable. Its solution is the order-$m$ coefficient of a seed $B_C(\theta)/(1-A_C(\theta))$ that vanishes at $\theta_0$ but not identically. The standby loop $r\mapsto r/2+\theta^2$ gives $r^*=2\theta^2$, with germ $(0,0,2)$ on both sides. The checker found such a walk in 153 of 467 instances, and every one agreed with exact lassos and exact solves.

**Proposition S (sharpness, cycle by cycle).** Let (V) hold, let $r^*(\theta_0)$ be finite, and let $C$ be a simple cycle with $A_C(\theta_0)\ge1$. Adding $\beta(\theta-\theta_0)^{2q}$ to the offset of one transition $e$ of $C$, for a suitable $q\ge1$ and $\beta>0$, keeps (V) and $r^*(\theta_0)$. Afterwards, at the target $c$ of $e$, $r^*_c$ is infinite on a one-sided punctured neighbourhood of $\theta_0$, or at least $r^*_c(\theta_0)+1$ on a punctured neighbourhood. In either case the germ recursion, which starts from $X^0=r^*(\theta_0)$, is wrong.

*Proof.* All gains on $C$ are positive near $\theta_0$, so for $\theta\ne\theta_0$ the added term makes $B_C(\theta)\ge\beta(\theta-\theta_0)^{2q}>0$ at the base $c$. If $A_C(\theta_0)>1$, or $A_C\equiv1$, or the first nonzero Taylor coefficient $\kappa$ of $A_C-1$ has odd order $j$, or even order with $\kappa>0$, then $A_C(\theta)\ge1$ on some punctured side, and there $r^*_c\ge A_Cr^*_c+B_C$ forces $r^*_c=\infty$. Take $q=1$ and $\beta=1$. Otherwise $j=2q$ is even and $\kappa<0$, so $1-A_C(\theta)=|\kappa|(\theta-\theta_0)^{2q}(1+O(\theta-\theta_0))$. Then $r^*_c\ge B_C/(1-A_C)\to\beta/|\kappa|$ as $\theta\to\theta_0$, which exceeds $r^*_c(\theta_0)+1$ for $\beta=|\kappa|(r^*_c(\theta_0)+2)$. $\square$

So no condition that admits a cycle with $A_C(\theta_0)\ge1$ can guarantee the recursion for all compatible offsets. For a *particular* network, (C) is not necessary. The loop $r\mapsto(1-\theta^2)r+\theta^4$ violates (C), yet $r^*=\theta^2$ off $\theta_0=0$ and $0$ at $\theta_0$, a continuous function with germ $(0,0,1)$. Identity transitions between two modes fed by a floor also violate (C) and have germs. The implementation rejects both. The three single-loop cases $r\mapsto r+\theta^2$ (infinite off $\theta_0$), $r\mapsto(1-\theta^2)r+\theta^2$ (jumping from $0$ to $1$) and $r\mapsto(1-\theta^2)r+\theta^4$ (continuous) are among the checks, and so is the construction of Proposition S on 20 random violating networks.

## Overlap with the feedback margins

The [feedback-margin](README.md) forward pass computes, in gauge-normalized coordinates, the least vector $Y(t)$ with $x_h\ge t$, together with its left slopes $p=Y'_-(t)$. Raising the floor at a head $h$ to $\theta$ is the same question in physical coordinates. For $\theta\ge r^*_h$, the least radius is $r^*+g\,Y((\theta-r^*_h)/g_h)$, where $g$ is the gauge. So at $\theta_0=r^*_h+g_hT$ with $T>0$, the left germ of order one must be

$$
c_0(u)=r^*_u+g_uY_u(T),\qquad c^-_1(u)=\frac{g_u\,p_u}{g_h}.
$$

The checker builds the baseline of `feedback_margins.py` from the least radius and gauge of the [least-radius note](least-radius.md), takes $T=U_h$ from its backward pass, and compares both numbers exactly at every mode. That comparison covered 229 modes with no mismatch. The feedback pass computes only this one left slope at one head. The recursion gives both sides and every order at every mode.

## Counterexample 6 is handled

The loop $r\mapsto(r+1)/2$ from floor $0$ has $r^*\equiv1$, which no walk attains. The one-pass label correction does not terminate; the checker confirms that it raises `NonTerminationError`. Here the cycle seed is $(1/2)/(1-1/2)=1$, and the recursion returns $(1,0,0)$. With the offset $(1+\theta)/2$ it returns $(1,1,0)$ on both sides, the germ of $r^*=1+\theta$.

## Implementation

[radius_germs.py](radius_germs.py) subclasses `ParametricNetwork` of [equilibrium_sensitivity.py](../../RiccatiFiltering/algorithms/equilibrium_sensitivity.py) and overrides only its admissibility test `yates_violation`, which now decides (C) by the contraction verdict of [least_radius.py](least_radius.py). The analysis is reused unchanged: validity check, exact base solve, tight options, the systems of every order solved by strategy iteration, and Theorem B's uniqueness, which the reused `evaluate_affine` asserts on every selected cycle. The output adds the domain reading:

- the right and left coefficients of every mode, differentiability, and the order through which the sides agree;
- an *attaining switching lasso* on each side, traced backwards through options attaining the top order. Its value function agrees with $r^*_v$ to that order, because an attaining cycle's jet is the unique fixed point of its jet holonomy, which is the jet of $B_C/(1-A_C)$;
- the contractive gauge and rate;
- given `budgets`, a *first-order* estimate of the parameter distance to the first budget breach on each side. It is only an estimate, as the example shows.

The base solve inside the reused `analyze` is policy iteration, which is exact but has no polynomial bound. The order-$m$ systems are solved by strategy iteration, also without a polynomial bound, though each is a linear program. A cleaner interface in the reused module would take the admissibility test and the base solver as parameters, for instance `analyze(network, order, admissible=..., solver=...)`, instead of the subclass overriding a method named after the Yates class.

## Example

`python3 radius_germs.py` runs the following comparison at $\theta_0=0$ to order $3$. Modes $A$ and $B$ form the weighted two-mode loop ($A\to B: 2r+1$, $B\to A: r/8+1$). A sensor restart $C$ with floor $3/2+\theta$ enters $A$ with gain one. A standby mode $S$ has the zero-offset loop $r\mapsto r/2+\theta^2$, which the Yates test rejects, and restarts $B$ through $r\mapsto4r+4+2\theta$.

| Mode | Radius | Right $c_1,c_2,c_3$ | Left $c_1,c_2,c_3$ | Attaining lasso (right / left) |
| --- | --- | --- | --- | --- |
| $A$ | $3/2$ | $1,0,0$ | $0,0,0$ | floor of $C$ via $C\to A$ / cycle $A\to B\to A$ |
| $B$ | $4$ | $2,8,0$ | $0,0,0$ | cycle $S\to S$, then $S\to B$ / cycle $B\to A\to B$ |
| $C$ | $3/2$ | $1,0,0$ | $1,0,0$ | floor |
| $S$ | $0$ | $0,2,0$ | $0,2,0$ | cycle $S\to S$ |

At $A$ the restart and the loop tie at $\theta_0$, so $A$ has a kink with slopes $1$ and $0$. At $B$, on the right, the routes through $A$ and through $S$ agree to first order, $4+2\theta$, and the standby term $8\theta^2$ decides at order two. With budgets $2$ at $A$ and $5$ at $B$, the first-order estimate on the right is $1/2$ at both. That is exact at $A$, but $B$ actually reaches $5$ at $\theta=1/4$, the root of $4+2\theta+8\theta^2=5$. The estimate ignores curvature, and the germ shows it.

## Run and check

```sh
python3 radius_germs.py
python3 radius_germs.py instance.json --order 3
python3 radius_germs_check.py            # about 45 s
python3 radius_germs_check.py --quick    # about 11 s
```

An instance lists `theta0`, `order`, `modes`, `floors` and `transitions` with `gain` and `offset`, and optionally `budgets`. Each coefficient is a rational or a list $[p_0,p_1,\ldots]$ for $p_0+p_1\theta+\cdots$. [Implementation](radius_germs.py), [checker](radius_germs_check.py).

The checker never forms jets of the network, tight subgraphs or order-$m$ systems.

- **Exact lassos.** On networks with up to 7 transitions, every lasso is composed as an exact rational function of $\theta$: floor seeds $0$ and $\ell_s$, and cycle seeds $B_C/(1-A_C)$ from every base. Each is expanded by exact power-series division, and the right and left germs are taken as the lexicographic and alternating maxima. The comparison is exact equality. Every reported attaining lasso is also replayed.
- **Exact solves.** The radius is solved at $\theta_0\pm jh$, $j=1,\ldots,6$, $h=10^{-8}$, by the strongly polynomial solver. The coefficients come from the $6\times6$ Vandermonde system in exact arithmetic, with relative tolerance $10^{-9}$ for the truncation error.
- **Other comparisons.** Feedback-margin left slopes are compared as above. Instances satisfying the Yates condition must give exactly the output of the unmodified `equilibrium_sensitivity.analyze`. (C) is compared with brute force over simple cycles. The fixed examples and Proposition S are checked.
- **Instances.** Three families: prescribed polynomial trajectories with transitions matching them exactly or up to a deviation of order $1$, $2$ or $3$, giving ties broken at every order; contracting rings whose offsets vanish at $\theta_0$ to order $2$ or $4$; and generic data, some of it violating (C).
- **Broken variants.** Three must be caught: max on the left at odd orders, no refinement of the tight options, and no (C) test.

One run printed:

```text
Checked in 42.1s:
  (C) fails, rejected: 54
  (C) holds, (Y) fails: 241
  Yates instances, identical to equilibrium_sensitivity: 226
  attaining lassos replayed: 2468
  counterexample 6: germs from the cycle seed b/(1-a): 2
  counterexample 6: one-pass pass does not terminate: 1
  family: designed: 260
  family: generic: 130
  family: zero offsets: 130
  instances: 467
  instances with a tight closed walk at radius 0: 153
  kinks (one-sided slopes differ): 193
  left slopes compared with feedback_margins.py: 229
  modes compared with exact lassos: 1202
  modes compared with sampled solves: 1234
  sharpness examples: 3
  ties broken at order 2 or 3: 38
  violating cycles perturbed: radius breaks: 20
  mutant caught: max on the left: 129
  mutant caught: no refinement: 97
  mutant caught: no (C) test: 25
All checks passed.
```

## Related work and formalization

The recursion and its first-order relation to nonsmooth sensitivity analysis are discussed in the [equilibrium-sensitivity note](../../RiccatiFiltering/algorithms/equilibrium-sensitivity.md). What is added here is Lemma A, the replacement of the Yates class by (C) in Steps 1 and 3, the analysis of tight closed walks at radius $0$, and Proposition S. Karp and Orlin compute the whole profile of parametric shortest paths with weights linear in the parameter, a global computation that the local germ does not attempt. The sources checked did not state the germs of least solutions of contracting max-affine systems with zero-offset closed walks.

The germ of a finite maximum on both sides and the chain rule are formalized ([`OneSidedGerm`](../../../Maths/Recursion/OneSidedGerm.lean), [`GermComposition`](../../../Maths/Recursion/GermComposition.lean)). So is the lasso formula for concave transports whose simple-cycle holonomies are positive at $0$ ([`LassoFormula`](../../../Maths/Multitubes/LassoFormula.lean)). The contracting variant behind Lemma A(3), with simple-cycle holonomies positive at $0$ or contracting, is formalized as well ([`IsConcaveOnFinite.isGreatest_lassoValues_of_forall_lt`](../../../Maths/Multitubes/LassoFormula.lean)). The rest of Lemma A, Theorem B and Proposition S are not formalized.

**Status.** The germs of the radius are part of [result 14](../../../RESULTS.md#result-14) of the results list, whose main part is in the [least-radius note](least-radius.md#formalization). **[proof + check](../../../RESULTS.md#status-tags)** for the one-sided germs of the radius in a parameter, under contraction (Lemma A, Theorem B and Proposition S): the checker above compares 467 instances with exact lassos and exact solves, and requires three broken variants to fail. **Lean** for the contracting lasso formula they rest on, the declaration above.
