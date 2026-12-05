# Exact interval bounds without widening

An interval analysis assigns each variable a range at each program point. Its least fixed point is the most precise answer the interval equations allow, but Kleene iteration can climb forever towards it, and widening stops the climb by giving precision away. For the loop

```text
x := 0;  while (*) { assume x <= 100;  x := x/2 + 3 }
```

Kleene iteration produces $0, 3, 4.5, 5.25,\dots$ and never stabilizes, while widening at the loop head followed by narrowing returns $[0,53]$. The least fixed point is $[0,6]$.

This note computes the least fixed point exactly over the reals, without widening, for programs whose updates are unary with nonnegative rational coefficients: $x:=a\,y+b$, or a Möbius update $x:=(a\,y+b)/(c\,y+d)$ that is increasing ($ad\ge bc$) or decreasing ($bc>ad$, as in $x:=1/y$). Guards compare one variable with a constant, merge points take hulls, and every variable starts in a given interval. Encoding an interval $[l,u]$ by the pair $(u,1/l)$ turns hulls into coordinatewise maxima, so the interval equations become one max-coupled network of clamped Möbius maps on two sheets, with one vertex per program point and variable on each. Increasing updates stay on their sheet, and decreasing updates cross from each sheet to the other. Without decreasing updates the sheets are disjoint: the upper sheet is the max-coupled network of upper bounds, and the reciprocal sheet is the reciprocal transport of the min-coupled network of lower bounds. Guards whose meet is empty are found by at most one round more than there are guards. The network is solved by the strongly polynomial parametric search of the [strongly polynomial note](../../Networks/algorithms/strongly-polynomial-networks.md) (T8 there, with T9 entering through Theorem M), imported unchanged. The number of exact operations depends on the program's size alone, and every bound is a rational, a number $p+q\sqrt r$ with rational $p,q,r$, or $\infty$.

Four results are added here. Theorem L shows that the rounds compute the least fixed point of the classical interval equations. The clamps alone do not: they give a sound but larger answer, as the dead guard example below shows. Theorem M extends T9 to clamped edges. A guard $x\le K$ enters the lower-bound network as upper data at its target, and a guard $x\ge L$ as the floor of a min-coupled edge, which the reciprocal $y\mapsto1/y$ turns into a cap of T8. Theorem D puts both ends on one doubled network, where a decreasing update becomes a pair of crossed edges, and extends Theorem L to it. The guard argument of Theorem D is by Codex. Proposition N says when lower bounds would need negative slopes, and why the lower-bound network must be read through order reversal rather than negation. The proofs below have been checked by their author only. The checker reproduces every computational claim.

```sh
python3 exact_intervals.py                 # the examples below
python3 exact_intervals.py program.cfg     # a program of your own; JSON, one line per point
python3 exact_intervals_check.py           # about 135 s
python3 exact_intervals_check.py --quick   # about 50 s
```

## Programs

A program is a text file of declarations and edges. `#` starts a comment.

```text
# while (*) { assume x <= 100; x := x/2 + 3 }
var x in [0, 0]
entry -> head: skip
head -> body: assume x <= 100
body -> head: x := x/2 + 3
head -> exit: skip
```

- `var x in [lo, hi]` declares a variable and its interval at the entry. Here $0\le lo\le hi$, and `hi` may be `inf`.
- `entry p` names the entry point. By default it is the source of the first edge.
- `p -> q: statement` is an edge with one statement:
  - `skip`;
  - `x := e`, where `e` is a sum of terms `r`, `y`, `r*y`, `y/r` and `r*y/r` in one variable `y`, or `(e1)/(e2)` with two such sums. The parentheses may be dropped around a single term above the bar and a lone variable below it, as in `x := 1/y` or `x := 2/(1 + y)`. Every coefficient is a nonnegative rational, written as an integer, a decimal, or `n/d`. A Möbius update $(a\,y+b)/(c\,y+d)$ is increasing when $ad\ge bc$, and then needs $d>0$. It is decreasing when $bc>ad$, which forces $b,c>0$ and allows $d=0$.
  - `assume x <= K`, `assume x >= L` or `assume L <= x <= K` with nonnegative rationals. The strict forms `<` and `>` are read as their closures, since closed intervals cannot express open bounds.

The parser rejects negative coefficients, updates reading two variables and guards between two variables. Those are the limits of the method, discussed under [where the method stops](#where-the-method-stops). It also rejects increasing updates whose denominator vanishes at $0$, such as `x := (2*y)/(y)`, which are undefined there. Every accepted update extends continuously to a map of $[0,\infty]$ into itself, with $T(\infty)=a/c$ when $c>0$ and $T(0)=\infty$ when $d=0$. Values are read in $[0,\infty]$ throughout, so `x := 1/y` sends $y=0$ to $x=\infty$, and every value a program computes lies in $[0,\infty]$. If a division by zero is taken to stop the run instead, the intervals below stay sound, though they may then contain $\infty$ where no run arrives.

## Interval equations

An abstract value at a point is $\bot$ or a box $\prod_x[l_x,u_x]$ of closed intervals of $[0,\infty]$. Each edge $e$ has a transfer function $f_e$ with $f_e(\bot)=\bot$:

- `skip` is the identity;
- $x:=T(y)$ replaces the interval of $x$ by $[T(l_y),T(u_y)]$ when $T$ is increasing and by $[T(u_y),T(l_y)]$ when it is decreasing, with $T$ extended continuously to $[0,\infty]$;
- `assume` $L\le x\le K$ gives $\bot$ when $[l_x,u_x]\cap[L,K]=\varnothing$, and otherwise replaces the interval of $x$ by $[\max(l_x,L),\min(u_x,K)]$.

The equations are $X_q=I_q\sqcup\bigsqcup_{e:p\to q}f_e(X_p)$, where $\sqcup$ is the hull, $I$ is the initial box at the entry and $\bot$ elsewhere. The abstract values form a complete lattice and every $f_e$ is monotone, so Tarski's theorem gives a least fixed point $X^*$. This is the classical interval analysis of Cousot and Cousot on this program class. An environment with an empty interval is identified with $\bot$. $X^*$ is sound: by induction along a run, every state reaching $p$ lies in $X^*_p$.

Two remarks fix what "exact" means.

- *Least, not the limit of Kleene iteration.* Over the reals a guard's transfer function is not continuous, so the least fixed point can lie beyond the limit of the Kleene iterates. Append `head -> exit: assume x >= 6` to the loop above. Every Kleene iterate has an upper bound below $6$ at the head, so the exit stays $\bot$. The limit $[0,6]$ meets the guard, and $X^*_{\mathrm{exit}}=[6,6]$. The analysis returns $X^*$, the least solution of the equations, which is also the sense of Su and Wagner below.
- *Exact for the equations, not for the program.* $X^*$ can contain values no run reaches. In the example just given, no run reaches the exit at all, because closed intervals cannot exclude the supremum $6$. Boxes also forget correlations: after `x := y; assume y <= 1` the box keeps the old range of $x$. Computing $X^*$ exactly removes the error of widening, not the error of the interval domain.

## Encoding: one vertex per point and variable

This section and the next two treat programs without decreasing updates, where the two ends of an interval obey separate systems. Theorem D below adds decreasing updates by putting both systems on one network.

Fix a set $S$ of guard edges, the *enabled* ones. Let $R(S)$ be the points reached from the entry through unguarded edges and edges of $S$, and $E(S)$ the unguarded edges and the edges of $S$ with source in $R(S)$. Both networks have the vertices $R(S)\times V$, where $V$ is the set of variables. Each edge of $E(S)$ gives one network edge per variable:

| Statement on $p\to q$ | Network edge for the written variable | Other variables $z$ |
|---|---|---|
| `skip` | | $(p,z)\to(q,z)$, identity |
| $x:=T(y)$ | $(p,y)\to(q,x)$ with $T$ | $(p,z)\to(q,z)$, identity |
| `assume` $L\le x\le K$ | $(p,x)\to(q,x)$ with $y\mapsto\min(K,\max(L,y))$ | $(p,z)\to(q,z)$, identity |

The *upper network* $N^\uparrow(S)$ is max-coupled, with floor $hi_x$ at $(\mathrm{entry},x)$. Its least fixed point $U_S$ is the least lax section above the floors. The *lower network* $N^\downarrow(S)$ is min-coupled, with upper data $lo_x$ at $(\mathrm{entry},x)$ and $\infty$ elsewhere (the ceilings of T9). Its greatest fixed point $D_S$ is the greatest oplax section below the upper data. Write $\Phi(S)$ for the abstract value that is $\bot$ off $R(S)$ and $\prod_x[D_S(p,x),U_S(p,x)]$ at $p\in R(S)$.

**Lemma 1 (two endpoint systems).** Let $T$ be nondecreasing and continuous on $[0,\infty]$, and let $L\le K$.

1. $T([l,u])=[T(l),T(u)]$, and the hull of two intervals takes the minimum of the lower ends and the maximum of the upper ends.
2. If $[l,u]$ meets $[L,K]$, then $[l,u]\cap[L,K]=[c(l),c(u)]$ with $c(y)=\min(K,\max(L,y))$.
3. On every $p\in R(S)$, $D_S\le U_S$, so $\Phi(S)$ is an abstract value. If $S\subseteq S'$, then $\Phi(S)\sqsubseteq\Phi(S')$.

*Proof.* (1) is monotonicity. (2) Meeting gives $l\le K$ and $u\ge L$. Then $\max(L,l)\le K$, so $c(l)=\max(l,L)$, and $\max(L,u)=u$, so $c(u)=\min(u,K)$. (3) A point $p\in R(S)$ is reached by a walk in the graph of $E(S)$. Following it backwards from $(p,x)$ gives a network walk $W$ from some $(\mathrm{entry},y)$ to $(p,x)$. Laxity along $W$ gives $U_S(p,x)\ge T_W(hi_y)$, and oplaxity gives $D_S(p,x)\le T_W(lo_y)\le T_W(hi_y)$. If $S\subseteq S'$, then $N^\uparrow(S)$ is a subnetwork of $N^\uparrow(S')$ with the same floors on common vertices. So $U_{S'}$ restricted to $R(S)$ is a lax section of $N^\uparrow(S)$, and $U_S\le U_{S'}$. Dually $D_S\ge D_{S'}$, by Tarski's theorem for post-fixed points. $\square$

So on a fixed set of live edges, upper ends obey a max-coupled system and lower ends a min-coupled one, and neither reads the other. The two systems are coupled only through which guards are live.

## Theorem L: rounds compute the least fixed point

A guard edge $e:p\to q$ with interval $[L,K]$ is *live* at an abstract value $X$ if $X_p\ne\bot$ and the interval of its variable in $X_p$ meets $[L,K]$. Put $S_0=\varnothing$ and let $S_{k+1}$ be the set of guard edges live at $\Phi(S_k)$.

**Theorem L.** $S_0\subseteq S_1\subseteq\cdots$, so the sequence stops at some $S^*=S_{k+1}=S_k$ after at most $g+1$ rounds, where $g$ is the number of guard edges. Then $\Phi(S^*)=X^*$.

*Proof.* *Growth.* $S_0\subseteq S_1$ trivially. If $S_{k-1}\subseteq S_k$, Lemma 1(3) gives $\Phi(S_{k-1})\sqsubseteq\Phi(S_k)$. A guard edge live at the smaller value is live at the larger one, since its source stays reached and its interval only widens. So $S_k\subseteq S_{k+1}$. A strictly growing chain of subsets of the $g$ guard edges has at most $g+1$ terms.

*$X^*\sqsubseteq\Phi(S^*)$.* We show $F(\Phi)\sqsubseteq\Phi$ for $\Phi=\Phi(S^*)$, where $F$ is the right-hand side of the equations, and apply Tarski's theorem. At the entry, the floors and upper data contain $I$. Take an edge $e:p\to q$. The cases below show that $f_e(\Phi_p)\ne\bot$ only when $e\in E(S^*)$, and then $q\in R(S^*)$. If $p\notin R(S^*)$, then $f_e(\bot)=\bot$. If $e$ is unguarded, it lies in $E(S^*)$, and its network edges give $U(q,x)\ge T(U(p,y))$ and $D(q,x)\le T(D(p,y))$, which contain $f_e(\Phi_p)$ by Lemma 1(1). If $e$ is a guard edge that is not live at $\Phi$, then $f_e(\Phi_p)=\bot$. If it is live, it lies in $S_{k+1}=S^*$. Its clamped network edge gives $U(q,x)\ge c(U(p,x))\ge\min(U(p,x),K)$ and $D(q,x)\le c(D(p,x))\le\max(D(p,x),L)$, which contain the meet.

*$\Phi(S_k)\sqsubseteq X^*$ for every $k$.* Let $R^*$ be the set of points where $X^*\ne\bot$, and let $u$ and $d$ be the upper and lower ends of $X^*$ there. We prove by induction that every edge of $E(S_k)$ is live at $X^*$ and that $\Phi(S_k)\sqsubseteq X^*$. Unguarded edges from $R^*$ are live, and a live edge has a target in $R^*$. So if $S_k$ consists of edges live at $X^*$, then $R(S_k)\subseteq R^*$ and every edge of $E(S_k)$ is live at $X^*$. For such an edge $X^*_q\sqsupseteq f_e(X^*_p)\ne\bot$. By Lemma 1(1) and (2), and since the edge is live, the ends of $f_e(X^*_p)$ are exactly the network edge maps applied to $u$ and $d$. So $u$ is a lax section of $N^\uparrow(S_k)$ above its floors, and $d$ an oplax section of $N^\downarrow(S_k)$ below its upper data. Leastness and greatestness give $U_{S_k}\le u$ and $D_{S_k}\ge d$, that is, $\Phi(S_k)\sqsubseteq X^*$. Finally, take a guard edge live at $\Phi(S_k)$. Its source lies in $R(S_k)\subseteq R^*$, and its variable's interval in $\Phi(S_k)$ meets $[L,K]$ and lies inside the interval in $X^*$, which therefore meets $[L,K]$ too. So the edge is live at $X^*$, and $S_{k+1}$ again consists of edges live at $X^*$. $\square$

The proof uses nothing about Möbius maps beyond monotonicity and continuity. Step two needs only that the clamp lies above the meet's upper end and below its lower end. Step three needs that the two agree on live edges.

**Remark (clamps without rounds).** Enabling every guard at once replaces each meet by the projection onto $[L,K]$, so a guard whose meet is empty still passes the nearer end of $[L,K]$. The second step of the proof applies verbatim, so the result is sound. It is not least. In the dead guard example below, $x$ starts at $1$ and a loop is guarded by $x\ge2$. The projection lets $2$ through, the loop then adds $1$ forever, and the head gets $[1,\infty]$ instead of $[1,1]$.

## Theorem M: the lower network with clamps

T9 of the strongly polynomial note solves min-coupled networks without clamps, and its implementation refuses them. The lower network has both kinds of clamp.

**Theorem M.** Consider a min-coupled network $x_w=\min(u_w,\min_{e:v\to w}E_e(x_v))$ with upper data $u_w\in[0,\infty]$ and edges $E_e=\min(K_e,\max(L_e,T_e))$, where $T_e(y)=(ay+b)/(cy+d)$ is a nonnegative Möbius map and $0\le L_e\le K_e\le\infty$. Let $\bar x$ be its greatest fixed point.

1. *Caps are upper data.* Replacing $u_w$ by $\min(u_w,K_e)$ and $E_e$ by $\max(L_e,T_e)$ leaves the operator unchanged. An edge with constant $T_e\equiv\kappa$, the case $a=0$, is the upper data $\min(K_e,\max(L_e,\kappa))$ at its target.
2. *Floors become caps of T8 under the reciprocal.* Let $\iota(y)=1/y$ on $[0,\infty]$, with $\iota(0)=\infty$ and $\iota(\infty)=0$. After step 1, conjugating by $\iota$ gives the max-coupled network with floors $\iota(u_w)$ and edges $\hat E_e=\min(1/L_e,\hat T_e)$, where $\hat T_e(z)=(dz+c)/(bz+a)$ and $1/0=\infty$ means no cap. Each $\hat T_e$ is a nonnegative Möbius map, so this is a clamped network of T8, and $\bar x=\iota(\hat x^*)$ for its least fixed point $\hat x^*$. Hence $\bar x$ is computed by T5A within the bounds of T5B, with values in a single field $\mathbb Q(\sqrt r)$ per vertex, or $\infty$.
3. *T9 holds verbatim with clamps.* The left residual is $E^\flat(z)=0$ for $z\le E(0)$, *all* for $z>E(\infty)$, and $T^\flat(z)$ in between, where $E(0)=\min(K,\max(L,T(0)))$ and $E(\infty)=\min(K,\max(L,T(\infty)))$. The vertices with $\bar x_w=\infty$ form the largest set $J$ of vertices with $u_w=\infty$ such that every edge into $J$ has $K_e=\infty$, and, unless also $L_e=\infty$, starts in $J$ and has $T_e(\infty)=\infty$. An edge with $L_e=K_e=\infty$ is the constant $\infty$ and constrains nothing. The lasso formula reads $\bar x_w=\min T_W(s_v)$ over walks $W:v\to w$ visiting pairwise distinct vertices, with $s_v=u_v\wedge\min_C\pi'(h_C)$ over the simple cycles $C$ through $v$ when $\bar x_v<\infty$, and $s_v=u_v$ otherwise. Here $\pi'(h)=\sup\{t\in[0,\infty):h(t)\ge t\}$, over finite $t$ only: a loop $y\mapsto y/2$ has $h(\infty)=\infty$, while $\pi'(h)=0$ is the value it forces.

*Proof.* (1) Since $L\le K$, $\min(K,\max(L,T))$ is a term of an outer minimum, and $\min(\cdots,\min(K,A),\cdots)=\min(K,\cdots,A,\cdots)$. A constant edge contributes its constant to the minimum at its target whatever its source.

(2) $\iota$ is an order-reversing involution of the complete lattice $[0,\infty]$ with $\iota\min(s,t)=\max(\iota s,\iota t)$. So $x=M(x)$ for the min-operator $M$ exactly when $\iota x=\iota M\iota(\iota x)$, and the greatest fixed point of $M$ corresponds to the least fixed point of $\iota M\iota$. The conjugate of $\max(L,T)$ is $\min(\iota L,\iota T\iota)$. For $z\in(0,\infty)$ and $a>0$,
$$\iota T\iota(z)=\frac{1}{T(1/z)}=\frac{c+dz}{a+bz},$$
the map of the matrix with rows $(d,c)$ and $(b,a)$. Its entries are nonnegative, its denominator constant $a$ is positive, and its determinant $da-cb$ equals that of $T$. The endpoints agree with the continuous extension. At $z=0$ both sides are $c/a$, which is $\iota T(\infty)$ in both cases $c>0$ and $c=0<a$. At $z=\infty$ both sides are $d/b$, or $\infty$ when $b=0$, which is $\iota T(0)$. T8 therefore applies to the conjugate network.

(3) Transport T3, T4 and the residual of T8 through $\iota$. Walk maps conjugate, $\hat T_W=\iota T_W\iota$, and so do holonomies. For a holonomy $h$, $\hat h(t)\le t$ iff $h(\iota t)\ge\iota t$, so $\pi(\hat h)=\iota\sup\{s\in(0,\infty):h(s)\ge s\}=\iota\,\pi'(h)$. The value $s=0$ changes nothing, since $\sup\varnothing=0=\iota(\infty)$. The positivity of $\hat x^*_v$ is the finiteness of $\bar x_v$. T3 for the conjugate network, read through $\iota$, is the stated lasso formula, and L2 read through $\iota$ is the stated description of $J$. The residual is $E^\flat=\iota\circ\hat E^\sharp\circ\iota$, with *none* read as *all*. T8's residual of $\hat E$ is $\infty$ at or above $\hat E(\infty)$, *none* below $\hat E(0)$, and $\hat T^\sharp$ in between. Since $\hat E(\infty)=\iota E(0)$ and $\hat E(0)=\iota E(\infty)$, this reads as the stated formula. In the middle range $E(0)<z\le E(\infty)$, the floor and the cap are both inactive, so $E(y)\ge z$ exactly when $T(y)\ge z$. $\square$

So each guard enters each network in one of two ways:

| Guard | Upper network (max-coupled) | Lower network (min-coupled) |
|---|---|---|
| $x\le K$ | cap $K$ on the edge: T8's clamp | upper data $K$ at the target, by M1 |
| $x\ge L$ | floor $L$ at the target: a max-coupled edge's floor can move to its target, as in M1 | floor $L$ on the edge: a cap $1/L$ of T8 under $\iota$, by M2 |

A same-side clamp is a vertex constant. Each network has one genuine edge clamp, and the two are exchanged by $\iota$. In the backward oracle of T9, a floor $L$ zeroes the left residual below $L$: the requirement $x_w\ge z$ for $z\le L$ is met through the guard whatever the source's value. Clamped edges are subhomogeneous, so the direct proof of T9 also goes through. The reciprocal gives it for free, together with T8's implementation.

The conjugate network of M2 is the reciprocal sheet of Theorem D below, and the implementation solves the lower network that way, as $\iota$ of T8's solver on the conjugate. Upper data $0$ becomes the floor $\infty$, and an initial upper bound $\infty$ is the floor $\infty$ of the upper network. Both are supplied by one extra vertex with floor $1$ and the loop $y\mapsto y+1$, whose least fixed point is $\infty$, feeding the vertices concerned by identity edges.

## Theorem D: decreasing updates on two sheets

A decreasing update reads the other end of its source interval. For $x:=T(y)$ with $T$ decreasing, the interval of $x$ becomes $[T(u_y),T(l_y)]$, so the upper end of $x$ depends on the lower end of $y$ and the lower end of $x$ on the upper end of $y$. The separation after Lemma 1 fails, and the lower network can no longer be solved on its own. The reciprocal $\iota$ of Theorem M joins the two systems into one. Encode a nonempty interval $[l,u]\subseteq[0,\infty]$ by the pair $(u,\iota(l))\in[0,\infty]^2$. Then $[l,u]\subseteq[l',u']$ exactly when $u\le u'$ and $\iota(l)\le\iota(l')$. So inclusion is the coordinatewise order and the hull is the coordinatewise maximum, which makes the interval equations the equations of one max-coupled network. A pair $(u,r)$ encodes a nonempty interval exactly when $\iota(r)\le u$.

The *doubled network* $N^2(S)$ has two *sheets*, each a copy of $R(S)\times V$: the *upper sheet* with vertices $U(p,x)$ and the *reciprocal sheet* with vertices $R(p,x)$. Its floors are $hi_x$ at $U(\mathrm{entry},x)$ and $\iota(lo_x)$ at $R(\mathrm{entry},x)$. Each edge of $E(S)$ gives two network edges per variable. Write $T=(a,b,c,d)$ for the map $y\mapsto(ay+b)/(cy+d)$.

| Statement on $p\to q$ | Upper sheet | Reciprocal sheet |
|---|---|---|
| `skip`, or a variable $z$ the statement leaves alone | $U(p,z)\to U(q,z)$, identity | $R(p,z)\to R(q,z)$, identity |
| $x:=T(y)$, $T$ increasing | $U(p,y)\to U(q,x)$ with $T$ | $R(p,y)\to R(q,x)$ with $\iota T\iota$, the reversed matrix $(d,c,b,a)$ |
| $x:=T(y)$, $T$ decreasing | $R(p,y)\to U(q,x)$ with $T\iota$, the matrix $(b,a,d,c)$ | $U(p,y)\to R(q,x)$ with $\iota T$, the matrix $(c,d,a,b)$ |
| `assume` $L\le x\le K$ | $U(p,x)\to U(q,x)$ with $\min(K,\max(L,\cdot))$ | $R(p,x)\to R(q,x)$ with $\min(\iota L,\max(\iota K,\cdot))$ |

The two edges of a decreasing update are *crossed*: each leaves one sheet and enters the other. An increasing $T$ with $a=0$ is a constant $\kappa$, and its reciprocal edge is the constant $\iota(\kappa)$, which is a floor at its target. Since every edge of $E(S)$ starts at a reached point, the floor $\iota K$ of a reciprocal guard edge may also sit at its target, as in M1. Let $(U_S,R_S)$ be the least fixed point of $N^2(S)$ above its floors, and $\Phi^2(S)$ the abstract value that is $\bot$ off $R(S)$ and $\prod_x[\iota R_S(p,x),U_S(p,x)]$ at $p\in R(S)$.

**Theorem D.** Let every update of the program be increasing or decreasing, with nonnegative coefficients, and let guards and live edges be as in Theorem L.

1. *The network is a network of T8.* Every edge map of $N^2(S)$ is a nonnegative Möbius map with a clamp. For decreasing $T$, the continuous extensions of $T\iota$ and $\iota T$ to $[0,\infty]$ are the maps of $(b,a,d,c)$ and $(c,d,a,b)$. Both matrices have determinant $bc-ad>0$, and their constant denominator terms are $c>0$ and $b>0$.
2. *Lemma 1(3) holds for $\Phi^2$.* On every $p\in R(S)$, $\iota R_S\le U_S$, so $\Phi^2(S)$ is an abstract value. If $S\subseteq S'$, then $U_S\le U_{S'}$ and $R_S\le R_{S'}$ on $R(S)$, so $\Phi^2(S)\sqsubseteq\Phi^2(S')$.
3. *Theorem L holds for $\Phi^2$.* Let $S_0=\varnothing$ and let $S_{k+1}$ be the set of guard edges live at $\Phi^2(S_k)$. Then $S_0\subseteq S_1\subseteq\cdots$ stops at some $S^*$ after at most $g+1$ rounds, and $\Phi^2(S^*)=X^*$.
4. *Without decreasing updates nothing changes.* If no update is decreasing, no edge is crossed. Then $N^2(S)$ is the disjoint union of $N^\uparrow(S)$ on the upper sheet and the conjugate of $N^\downarrow(S)$ from M2 on the reciprocal sheet, and $\Phi^2(S)=\Phi(S)$.

*Proof.* (1) For $z\in(0,\infty)$, $T(\iota z)=(a/z+b)/(c/z+d)=(bz+a)/(dz+c)$. At $z=0$ both sides are $a/c$, which is $T(\infty)$ since $c>0$. At $z=\infty$ both sides are $b/d$, read as $\infty$ when $d=0$, which is $T(0)$ since $b>0$. For $y\in(0,\infty)$, $T(y)$ is positive and finite because $b>0$ and $c>0$, and $\iota T(y)=(cy+d)/(ay+b)$. At $y=0$ both sides are $d/b$, which is $\iota(b/d)$, or $\iota(\infty)=0$ when $d=0$. At $y=\infty$ both sides are $c/a$, read as $\infty$ when $a=0$, which is $\iota(a/c)$. The entries are nonnegative and the determinants are $bc-ad$ for both. The increasing edges of the reciprocal sheet are those of M2. For a guard, $\iota$ is an order-reversing involution, so $\iota\circ\min(K,\max(L,\cdot))\circ\iota=\max(\iota K,\min(\iota L,\cdot))$, which is $\min(\iota L,\max(\iota K,\cdot))$ because $\iota K\le\iota L$.

The rest of the proof uses one consequence of (1). Fix an edge $e:p\to q$ and a variable $x$, and let $y$ be the variable its network edges into $U(q,x)$ and $R(q,x)$ read. For an interval $[l,u]$, these two edges applied to the pair $(u,\iota l)$ at the sheets of $(p,y)$ give the pair $(\bar u,\iota\bar l)$ with
$$[\bar l,\bar u]=[T(l),T(u)],\qquad[T(u),T(l)],\qquad[c(l),c(u)]$$
for an increasing update, a decreasing update, and a guard with clamp $c=\min(K,\max(L,\cdot))$, and the identity otherwise. For a decreasing update, for instance, $T\iota(\iota l)=T(l)$ and $\iota T(u)=\iota(T(u))$. So the network edges compute the image of the interval under $T$ or $c$, end by end. Call this $(\ast)$.

(2) Take $p\in R(S)$, a variable $x$ and a walk of $E(S)$ from the entry to $p$. Following it backwards from $(p,x)$ through the variables read gives pairs $(p_0,x_0),\dots,(p_k,x_k)=(p,x)$ with $p_0$ the entry, and between consecutive pairs a map that is an update $T$, a clamp $c$ or the identity. Let $t_0=lo_{x_0}$, and let $t_{i+1}$ be the image of $t_i$ under the $i$-th map. At the entry, $U_S\ge hi_{x_0}\ge t_0$ and $R_S\ge\iota(lo_{x_0})$, so $\iota R_S\le t_0\le U_S$. Suppose $\iota R_S\le t_i\le U_S$ at $(p_i,x_i)$, so the pair there encodes an interval $I_i\ni t_i$. By laxity and $(\ast)$, the pair at $(p_{i+1},x_{i+1})$ lies above the pair of the image of $I_i$, which contains $t_{i+1}$. So $\iota R_S\le t_{i+1}\le U_S$ there, and at $(p,x)$ the decoded interval is nonempty. If $S\subseteq S'$, then $N^2(S)$ is a subnetwork of $N^2(S')$ with the same floors on common vertices, so $(U_{S'},R_{S'})$ restricted to $R(S)$ is a lax section of $N^2(S)$ and lies above $(U_S,R_S)$. Both coordinates only grow, so the decoded intervals only widen.

(3) *Growth* is the first step of Theorem L, with (2) in place of Lemma 1(3). *$X^*\sqsubseteq\Phi^2(S^*)$.* Let $\Phi=\Phi^2(S^*)$. At the entry, the floors contain $I$. Take an edge $e:p\to q$ with $f_e(\Phi_p)\ne\bot$. Then $p\in R(S^*)$, and $e$ is unguarded or a live guard edge, so $e\in E(S^*)$ and $q\in R(S^*)$. By laxity and $(\ast)$, $\Phi_q$ contains the image of $\Phi_p$ under the network edges. For an update this image is $f_e(\Phi_p)$. For a live guard, the clamp's image $[c(l),c(u)]$ contains the meet $[\max(l,L),\min(u,K)]$, since $c(l)\le\max(l,L)$ and $c(u)\ge\min(u,K)$. So $F(\Phi)\sqsubseteq\Phi$, and Tarski's theorem gives $X^*\sqsubseteq\Phi$. *$\Phi^2(S_k)\sqsubseteq X^*$.* Let $u$ and $l$ be the ends of $X^*$ on the set $R^*$ of points where $X^*\ne\bot$. If every edge of $E(S_k)$ is live at $X^*$, then $(u,\iota l)$ is a lax section of $N^2(S_k)$ above its floors. At the entry $u\ge hi$ and $\iota l\ge\iota(lo)$, since $X^*_{\mathrm{entry}}\sqsupseteq I$. On an edge, $X^*_q\sqsupseteq f_e(X^*_p)\ne\bot$, and by $(\ast)$ and Lemma 1(2) the ends of $f_e(X^*_p)$ are the network edge maps applied to $(u,\iota l)$. Leastness gives $U_{S_k}\le u$ and $R_{S_k}\le\iota l$, that is, $\Phi^2(S_k)\sqsubseteq X^*$. The induction on live edges is word for word that of Theorem L.

(4) Without crossed edges, no edge joins the two sheets, so the least fixed point is computed on each sheet alone. The upper sheet is $N^\uparrow(S)$. On the reciprocal sheet, increasing edges carry $\iota T\iota$, floors $L$ become caps $\iota L$, caps $K$ become floors $\iota K$ at the target as in M1, constants become floors, and the entry has the floors $\iota(lo_x)$. That is the conjugate network of M2 for $N^\downarrow(S)$, so $R_S=\iota D_S$ and $\Phi^2(S)=\Phi(S)$. $\square$

Negation would also reverse the order, and Su and Wagner double their variables with it (related work below). But it moves the values to $(-\infty,0]$, where an increasing update with $a>1$ acquires a negative shift (Proposition N(1)). The reciprocal keeps every edge a nonnegative Möbius map, increasing or decreasing alike.

The implementation builds $N^2(S)$ in every round. When no edge is crossed it solves the two sheets one at a time, which is the computation of $N^\uparrow(S)$ and of $N^\downarrow(S)$ through M2, with unchanged results and operation counts. Otherwise it solves the whole doubled network at once. The checker confirms on programs without decreasing updates that the whole network gives the same values as its sheets.

## Complexity

**Theorem C.** Let a program have $P$ points, $V$ variables, $E$ edges, $g$ of them guards, and $L$-bit rational coefficients. The analysis takes at most $g+1$ rounds. Each round solves the doubled network, with $n\le2PV+1$ vertices and $m\le2EV+2PV+1$ edges, by T5B, in $O(n^3(n+m)^2)$ operations on numbers $p+q\sqrt r$ whose rationals have $O(nL)$ bits. Without decreasing updates it solves the two sheets apart, each with $n\le PV+1$ vertices and $m\le EV+PV+1$ edges. Reachability and the liveness tests are linear. The total is $O\big((g+1)(PV)^3(PV+EV)^2\big)$ exact operations, a count that depends on the program's size alone.

*Proof.* Theorems L and D bound the rounds. Theorems M and D and T8 make each solve a T5B instance. The reversed and crossed matrices have the same entries as the originals, and reciprocals of rationals have the same bit length, so $L$ does not change. Each live edge gives two network edges per variable, and the extra vertex adds one vertex and at most $2PV$ edges. The final reciprocal rationalizes one number. $\square$

The bound is far from tight in practice. The examples below take between 6 and 132 oracle calls in all. Su and Wagner's algorithm for integers is cubic, so the point here is exactness for fractional slopes and Möbius updates, not speed.

## Where the method stops

**Proposition N (negative slopes and shifts).**

1. *Programs with nonnegative coefficients never need negative slopes for lower bounds.* Theorems M and D compute them from nonnegative Möbius maps, with decreasing updates as well as increasing ones. Encoding them by negation instead, as in Su and Wagner's Lemma 4 ($X^-=-X$), turns $y\mapsto ay+b$ into $y\mapsto ay-b$. Moving the negated values into $[0,\infty)$ by adding a constant $s$ gives $y\mapsto ay+s(1-a)-b$, and $s$ must be positive unless every lower end is $0$. The new shift $s(1-a)-b$ is then negative whenever $a>1$, or $a=1$ and $b>0$. So negation keeps nonnegative coefficients only when every update has slope below $1$ or is the identity. Expansive and translating updates are exactly those it breaks, and N1 shows the oracle failing on them. Order reversal by $\iota$ has no such restriction.
2. *Decreasing updates are handled; negative slopes are not.* An antitone update makes the two ends read each other. When it maps $[0,\infty]$ into itself with nonnegative coefficients, as a decreasing Möbius update does, Theorem D turns it into two crossed nonnegative Möbius edges. A negative slope does not map $[0,\infty]$ into itself. For $x:=b-ay$ with $a>0$, the lower end of $x$ is $b-a\,u_y$ and the upper end is $b-a\,l_y$. On the two sheets these are $U_x\ge b-a/R_y$, which is negative for $R_y<a/b$, and $R_x\ge1/(b-aU_y)$, which has a pole at $U_y=b/a$. Neither is a self-map of $[0,\infty]$, let alone a nonnegative Möbius map. Negation does no better. With $N=-l$ the two ends form one max-coupled affine system with edges $U\ge aN+b$ and $N\ge aU-b$, whose shifts are negative. For `x := 1 - 2x` from $[1/3,1/3]$, the least fixed point is $[1/3,1/3]$. The closed walk $U\to N\to U$ has holonomy $U\mapsto4U-1$, whose pre-fixed points $\{U\le1/3\}$ form a down-set. The oracle "is $U\le1$?" relaxes $1,1,\tfrac12,\tfrac12,\tfrac38,\tfrac38,\tfrac{11}{32},\dots$ and never stabilizes, so it answers no although $U^*=1/3$. Shifting $N$ into $[0,\infty)$ gives $N'\ge2U-\tfrac23$, a negative shift on a closed walk of slope $4$. This is N1 in program form.
3. *Negative shifts are excluded for every slope.* An update $x:=ay-b$ with $b>0$ leaves $[0,\infty)$. Clamped at $0$ by a guard, $\max(0,ay-b)$ violates subhomogeneity at every $y>b/a$ when $a>0$, since $\lambda ay-b>\lambda(ay-b)$ for $\lambda>1$. N1 is the program `x := 2x - 1; assume x >= 0` from $x=1/2$, on a closed walk of slope $2$. When every closed walk has slope at most $1$, T1's conclusion still holds, but the positivity reduction L2 fails, because positivity is no longer all-or-nothing. That case is not covered.

The other limits are those of the strongly polynomial note.

- *Unary updates only.* `x := y + z` is the conjunctive hyperedge $u_x\ge u_y+u_z$. By P11 its lax sections below a common bound are not join-closed (N3), so there is no residual oracle, and its values solve cubic equations. Su and Wagner handle sums over the integers.
- *Guards between two variables are two-input.* After `assume x <= y` the upper end of $x$ is $\min(u_x,u_y)$, which is not a maximum of unary maps (P11). The lower end of $y$ is $\max(l_x,l_y)$ in the min-coupled network. With hulls at merge points, the system becomes a min-max network, where N4 rules out a residual oracle. Gawlitza and Seidl show that precise interval analysis of their integer equation systems is at least as hard as solving parity games.
- *The interval domain itself.* Exact computation of $X^*$ does not remove the non-relational error, nor the closure effect of the guard at the limit.

## Examples

```text
# halving loop
  entry: x in [0, 0]
  head: x in [0, 6]
  body: x in [0, 6]
  exit: x in [0, 6]
  rounds 2, oracle calls 39
  Kleene iteration: not stable after 200 sweeps
    head: x in [0, 6 - 3.7e-60]
  widening and narrowing:
    head: x in [0, 53]
# lower guard
  entry: x in [10, 10]
  head: x in [3, 10]
  body: x in [4, 10]
  exit: x in [3, 10]
  rounds 2, oracle calls 21
  Kleene iteration: stable after 4 sweeps
    head: x in [3, 10]
  widening and narrowing:
    head: x in [3, 10]
# Mobius pair
  entry: x in [0, 0], y in [5, 5]
  head: x in [0, 1/2 + 1/2*sqrt(5)], y in [1/2 + 1/2*sqrt(5), 5]
  mid: x in [1, 1/2 + 1/2*sqrt(5)], y in [1/2 + 1/2*sqrt(5), 5]
  exit: x in [0, 1/2 + 1/2*sqrt(5)], y in [1/2 + 1/2*sqrt(5), 5]
  rounds 1, oracle calls 87
  Kleene iteration: not stable after 200 sweeps
    head: x in [0, 1/2 + 1/2*sqrt(5) - 3.8e-167], y in [1/2 + 1/2*sqrt(5) + 8.7e-168, 5]
  widening and narrowing:
    head: x in [0, 2], y in [1, 5]
# nested loops
  entry: x in [1, 2], y in [0, 0]
  outer: x in [1, 15], y in [0, 20]
  body: x in [1, 10], y in [0, 20]
  inner: x in [1, 10], y in [1/2 + 1/2*sqrt(5), 20]
  step: x in [1, 10], y in [1/2 + 1/2*sqrt(5), 41/21]
  exit: x in [1, 15], y in [0, 20]
  rounds 2, oracle calls 132
  Kleene iteration: not stable after 200 sweeps
    outer: x in [1, 15], y in [0, 20]
    inner: x in [1, 10], y in [1/2 + 1/2*sqrt(5) + 2.1e-168, 20]
  widening and narrowing:
    outer: x in [1, inf], y in [0, 20]
    inner: x in [1, inf], y in [1, 20]
# guard at the limit
  entry: x in [0, 0]
  head: x in [0, 6]
  body: x in [0, 6]
  exit: x in [6, 6]
  rounds 3, oracle calls 49
  Kleene iteration: not stable after 200 sweeps
    head: x in [0, 6 - 3.7e-60]
    exit: unreachable
  widening and narrowing:
    head: x in [0, 53]
# dead guard
  entry: x in [1, 1]
  head: x in [1, 1]
  body: unreachable
  exit: x in [1, 1]
  rounds 1, oracle calls 6
  Kleene iteration: stable after 2 sweeps
    head: x in [1, 1]
  widening and narrowing:
    head: x in [1, 1]
  clamps without liveness rounds: head: x in [1, inf]
# dormant loop
  entry: x in [0, 0], y in [1, 1]
  head: x in [0, 0], y in [1, 1]
  exit: x in [0, 0], y in [1, 1]
  rounds 1, oracle calls 35
  Kleene iteration: stable after 2 sweeps
    head: x in [0, 0], y in [1, 1]
  widening and narrowing:
    head: x in [0, 0], y in [1, 1]
# continued fraction
  entry: x in [1, 1]
  head: x in [1, 1/2 + 1/2*sqrt(5)]
  mid: x in [1/2 + 1/2*sqrt(5), 2]
  rounds 1, oracle calls 18
  Kleene iteration: not stable after 200 sweeps
    head: x in [1, 1/2 + 1/2*sqrt(5) - 5.5e-168]
  widening and narrowing:
    head: x in [1, 2]
# alternating limit
  entry: x in [0, 0]
  head: x in [0, 1]
  mid: x in [1, 2]
  exit: x in [1, 1]
  rounds 2, oracle calls 76
  Kleene iteration: not stable after 200 sweeps
    head: x in [0, 1 - 5.8e-121]
    exit: unreachable
  widening and narrowing:
    head: x in [0, 2]
```

The baselines are round-robin Kleene iteration from $\bot$ in exact rationals, and widening at the loop heads (targets of back edges of a depth-first search) followed by narrowing until stable. On $[0,\infty]$ the widening sends an unstable bound to $0$ or $\infty$, and the narrowing refines only bounds at $0$ or $\infty$. Each bound a baseline misses is printed as the exact bound plus or minus its gap.

- **Halving loop.** At the head the upper network is $u\ge\max(0,\min(100,u)/2+3)$. Its closed walk has threshold $6$, so $u^*=6$, the limit of the runs $6-6\cdot2^{-k}$. The first round has the guard disabled and gives the head $[0,0]$, which meets $x\le100$, so the second round enables the guard. Widening jumps to $\infty$, and narrowing recovers only $\min(100,\infty)/2+3=53$.
- **Lower guard.** `while (*) { assume x >= 4; x := x/2 + 1 }` from $x=10$. In the lower network the guard is the floor $\max(4,\cdot)$ on a min-coupled edge, the clamp of Theorem M. The greatest fixed point of $l=\min(10,\max(4,l)/2+1)$ is $3$, attained by the run $10,6,4,3$. Without the floor the lower network gives $2$, which is sound but loose. The checker's variant M3 catches this. In the reciprocal the floor is the cap $1/4$, and the least fixed point of $z=\max(1/10,\ \min(1/4,z)/(\min(1/4,z)+1/2))$ is $1/3$.
- **Möbius pair.** One loop applies $x:=(2x+1)/(x+1)$ and $y:=(2y+1)/(y+1)$, whose fixed point is $(1+\sqrt5)/2$. From $x=0$ and $y=5$ the runs approach it from below and from above. The upper bound of $x$ comes from the upper sheet and the lower bound of $y$ from the reciprocal sheet, both exact surds. Kleene iteration converges geometrically and never stops, and widening loses both bounds.
- **Nested loops.** The outer loop multiplies $x$ by $3/2$ under $x\le10$. The inner loop pulls $y:=2x$ towards $(1+\sqrt5)/2$. The outer threshold is $15$, attained from $x=160/81$ after five turns. The inner upper bound $20=2\cdot10$ needs the guard, and the inner lower bound is the Möbius fixed point. Widening loses $x$ altogether, because the inner head widens it and the inner closed walk never constrains it.
- **Guard at the limit.** The halving loop with exit guard $x\ge6$. After the second round the head's $[0,6]$ meets $[6,\infty]$, so the third round enables the exit guard, and the exit gets $[6,6]$. Kleene iteration keeps the exit at $\bot$ forever. No run reaches the exit, which shows that $X^*$ is the least solution of the equations, not the set of reachable states.
- **Dead guard.** `while (*) { assume x >= 2; x := x + 1 }` from $x=1$. Round 1 finds the guard dead, so the body is unreachable. Clamps without rounds give $[1,\infty]$ (the remark after Theorem L), and the checker's variant M4 catches this.
- **Dormant loop.** The loop $x:=2x/(x+1)$ fixes $0$ and has the positive fixed point $1$. The least fixed point keeps $x=0$, and the positivity reduction of L2 removes the dormant loop before the oracle runs. Without it, the oracle at the head answers no at every level below $1$ and yes at $1$, as if $x^*=1$ (N2), and the parametric search breaks down. The checker's variant M1 is caught on this example.
- **Continued fraction.** `while (*) { x := 1 + 1/x; x := 1 + 1/x }` from $x=1$, written `x := (x + 1)/x`: a decreasing update with $d=0$. Each update crosses sheets, so the closed walk $U(\mathrm{head})\to R(\mathrm{mid})\to U(\mathrm{head})$ has holonomy $T\iota\circ\iota T=T^2$, $T^2(x)=(2x+1)/(x+1)$, the map of the Möbius pair. Its threshold $(1+\sqrt5)/2$ is the upper end at the head, approached by the runs $1,\tfrac32,\tfrac85,\dots$ of convergents. The lower end at the middle point is $T$ of it, the same surd, approached from above. Widening loses the upper end at the head, and narrowing recovers only $T(T(\infty))=T(1)=2$.
- **Alternating limit.** `while (*) { x := 2/(1 + x); x := 2/(1 + x) }` from $x=0$, then `assume x >= 1` at the exit. At the head the runs are $0,\tfrac23,\tfrac{10}{11},\dots$ under $T^2(x)=2(x+1)/(x+3)$, all below $1$, and at the middle point they are $2,\tfrac65,\dots$, all above $1$. The closed walk through both sheets has threshold $1$, so the head gets $[0,1]$ and the middle point $[1,2]$. In round 2 the head's $[0,1]$ meets $[1,\infty]$, so the exit gets $[1,1]$, as at the guard at the limit, but with the limit reached from opposite sides on the two sheets. Kleene iteration keeps the exit at $\bot$, and widening with narrowing gives the head $[0,2]$.

## Checks

The checker exits with status 1 on any failure.

- **Examples.** Every stated interval is compared exactly, and every check below also runs on each example. Thirteen witness runs in exact rationals attain or approach the bounds, for example $x=160/81$ reaching $15$ in the nested loops. The printed baseline claims are rechecked.
- **Exact substitution.** On every program, the reported boxes must equal the right-hand sides of the interval equations, including $\bot$ for unreached points. The arithmetic on $p+q\sqrt r$ is the checker's own, with signs found by repeated squaring.
- **Leastness, three ways.**
  - An independent pipeline has its own encoding, its own rounds, and both lasso formulas, T3 for upper bounds and T9 with clamps for lower bounds. On a program with a decreasing update it builds its own two-sheet network in floating point instead and evaluates T3 on it. The formulas are evaluated by brute force over simple walks and simple cycles, with thresholds found by bisection on a logarithmic scale. The pipeline must reproduce the reached points, the live edges and every bound.
  - Floating Kleene iteration of the equations runs for 4,000 sweeps, with guards tested to a tolerance, so that a bound approaching a guard constant enables it. Slow divergence and slow convergence are counted rather than failed.
  - On programs with integer data and slopes in $\{1,2,3\}$, an integer saturation solver in the style of Su and Wagner must agree exactly. It runs chaotic iteration from $\bot$. When an upper bound has risen more than $PV+1$ times, it follows the last-rise pointers to a closed walk $h(y)=\min(K',Ay+B)$ and, if $h$ rises at the current value, jumps to $K'$ or $\infty$. With integer slopes at least $1$ the walk climbs by at least $1$ per turn, so the jump only skips Kleene steps. That is Su and Wagner's Lemma 5 applied to the composite.
- **Concrete executions.** Random runs in exact rationals, from the corners and from random initial states, stay inside the reported boxes and never reach a point reported unreachable. Values live in $[0,\infty]$, with $1/0=\infty$. On programs without guards, every bound is approached. Runs are built from the maximizing lasso of T3, or the minimizing lasso of T9: the run reaches the lasso's base, with a positive value for an upper bound, turns its simple cycle $1$, $30$, $300$ and $3000$ times, and follows its walk. A lasso of the two-sheet network may start on either sheet, so its runs start from both corners. A holonomy with multiplier $1$ at its fixed point converges like $1/k$, and is accepted when the gap shrinks fivefold from $300$ to $3000$ turns. With guards a lasso run may be blocked, and such bounds are only counted.
- **Lemma R and Lemma B** of the strongly polynomial note are asserted on every solve. Every number is $p+q\sqrt r$ in its level's field, no denominator vanishes in a search interval, and every number has at most $30\,nL$ bits.
- **Decreasing updates.** Four targeted programs are compared with stated intervals: the loop `x := 1/(1 + x)` from $0$, with head $[0,1]$; the same update twice per turn, with head $[0,(\sqrt5-1)/2]$; `x := 1/y` from $y\in[0,2]$, giving $[1/2,\infty]$, followed by `y := (2*x + 1)/x`, a guard and another reciprocal; and `x := 1/y` from $y=0$, giving $[\infty,\infty]$. Random programs with at least one decreasing update, and loop programs with decreasing updates, then go through every check above. On programs without decreasing updates, the doubled network solved whole must give the bounds of its two sheets solved apart.
- **Broken variants** must be caught by the substitution, Kleene and integer checks: M1 without the positivity reduction, M2 with an oracle lacking the stabilization test, M3 with a reciprocal sheet that ignores lower-guard floors, M4 with clamps but no rounds, and M5 with decreasing updates but no crossed edges. M5 runs on the programs with a decreasing update, the others on all. The correct analysis is never flagged by the same detector.
- **Limits.** The parser accepts decreasing updates such as `x := 1/x` and `x := 2/(1 + x)`, and rejects negative shifts, negative slopes, sums, two-variable guards and increasing updates undefined at $0$. The oracle relaxations of N1 and of the negative-slope loop are replayed and never stabilize.

One full run printed:

```text
Examples give their stated intervals, witnesses attain or approach them, and every check passes on them: {'witness runs': 13, 'largest bits / nL': 1.0, 'programs': 9, 'rounds > 1': 5, 'max rounds': 3, 'infinite bounds': 0, 'irrational bounds': 10, 'near ties': 7, 'lasso formulas agree': 6, 'bounds approached': 69, 'states checked': 2956, 'bounds not approached': 3, 'two-sheet lasso formula agrees': 2}.
Random programs pass every check (39.6 s): {'largest bits / nL': 2.5, 'programs': 310, 'rounds > 1': 165, 'max rounds': 3, 'infinite bounds': 231, 'irrational bounds': 144, 'lasso formulas agree': 243, 'bounds approached': 1882, 'states checked': 118816, 'bounds not approached': 74, 'near ties': 65, 'slow divergence': 28, 'slow convergence': 15, 'bounds approached slowly': 2}.
Integer programs agree exactly with the integer saturation solver (31.3 s): {'largest bits / nL': 0.7, 'programs': 150, 'rounds > 1': 101, 'max rounds': 4, 'infinite bounds': 367, 'irrational bounds': 0, 'integer saturation agrees': 150, 'states checked': 39929, 'lasso formulas agree': 89, 'bounds approached': 865, 'slow divergence': 129, 'bounds not approached': 31, 'near ties': 12}; saturations {'to a cap': 38, 'to infinity': 79}.
Decreasing updates pass every check, and without them the doubled network solved whole agrees with its two sheets (31.6 s): {'largest bits / nL': 2.3, 'programs': 106, 'rounds > 1': 45, 'max rounds': 3, 'infinite bounds': 131, 'irrational bounds': 13, 'two-sheet lasso formula agrees': 59, 'bounds approached': 335, 'states checked': 41224, 'near ties': 11, 'bounds not approached': 17, 'slow divergence': 12, 'slow convergence': 1, 'whole network agrees': 22}.
M1, no positivity reduction: caught on 33/193 programs. M2, oracle without the stabilization test: caught on 154/193 programs. M3, reciprocal sheet ignoring lower-guard clamps: caught on 18/193 programs. M4, clamps without liveness rounds: caught on 40/193 programs. M5, decreasing updates without crossed edges: caught on 21/24 programs.
Limits: the parser accepts decreasing updates with nonnegative coefficients and rejects negative shifts, negative slopes, sums, two-variable guards and increasing updates undefined at 0; the N1 and negative-slope oracles fail to stabilize (upper bounds 1, 1/2, 3/8, 11/32, ...); N3 has no greatest lax section.
All checks passed (134.8 s).
```

A *near tie* is a guard constant within $10^{-6}$ of the bound it is tested against, as at the guard at the limit. The floating checks decide those to a tolerance. The exact substitution decides them exactly. A bound *not approached* belongs to a program with guards, where a lasso run was blocked.

## Related work

- **Su and Wagner** (TCS 345(1), 2005; TACAS 2004) solve integer range constraints $E\sqcap r\sqsubseteq X$, with $E$ built from range constants, variables, multiplication by integers $n\in\mathbb Z$ and sums. They give the least solution in cubic time for unary affine constraints with intersections (Theorem 12), and in $O(n^4)$ for multivariate affine ones (Theorems 13 and 14). Negative coefficients are removed by doubling each variable into $X^+$ and $X^-$ (Lemma 4). The engine is saturation. A rising closed walk keeps rising until it reaches an intersection bound or $\infty$, so each round saturates one of finitely many bounds (Lemmas 5, 6, 9 and 11). This needs integer data, so that a rising walk with positive integer slopes rises by at least $1$ per turn. Over the reals, $x\mapsto x/2+3$ rises forever towards $6$ without saturating anything. The two results are incomparable. Su and Wagner handle sums and negative integer coefficients. This note handles fractional and contracting slopes, increasing and decreasing Möbius updates and real arithmetic. Their doubling into $X^+$ and $X^-$ is the counterpart of the two sheets of Theorem D, with negation where Theorem D uses the reciprocal. Their bottom is per variable, as in their constraint language, and the bottom here is per point. The proof of Theorem L adapts to the per-variable variant, with reachability and liveness tracked per network vertex, but that variant is not implemented. [Su and Wagner](https://doi.org/10.1016/j.tcs.2005.07.035).
- **Integer acceleration.** Leroux and Sutre (SAS 2007) solve integer constraint systems with *bounded-increasing* functions, strictly increasing on $\overline{\mathbb Z}$ away from their extreme values, in $O((|X|+|C|)^3)$ comparisons and images (their Theorem 3.5). Interval constraints with full multiplication reduce to these (Theorem 4.1). Gawlitza, Leroux, Reineke, Seidl, Sutre and Wilhelm (LNCS 5760, 2009) give a polynomial algorithm for arithmetic equations over the extended integers and a cubic one for interval equations with hulls, addition, intersection with constant intervals and multiplication (abstract and a later citation read). Seidl (Nordic J. Computing 3(1), 1996) treats least and greatest solutions over the extended naturals. All of these work over the integers. [Leroux and Sutre, arXiv:0812.2011](https://arxiv.org/abs/0812.2011), [Gawlitza et al.](https://doi.org/10.1007/978-3-642-03456-5_28).
- **Strategy iteration.** Gawlitza and Seidl (ESOP 2007) compute least solutions over the integers with addition, multiplication by positive constants, maximum and minimum by strategy iteration. In TOPLAS 33(3), 2011, the journal version of CSL 2007, they compute exact least solutions over $\overline{\mathbb R}$ for the same operations in at most $|X|\cdot|\Sigma|$ strategy-improvement steps, $\Sigma$ the set of strategies (Theorem 6.25), with intervals and template polyhedra of affine programs with affine guards as applications (full text read). Costan, Gaubert, Goubault, Martel and Putot (CAV 2005) introduce policy iteration for the fixed points of static analysis. These cover affine updates and guards over the reals, but not Möbius updates. None of these sources states a polynomial bound. Strategy iteration is bounded by the number of strategies, which is exponential in general. Gawlitza and Seidl (FM 2008) note that no non-trivial upper complexity bound was known for precise interval analysis by strategy iteration, and show that it is at least as hard as solving parity games. Gawlitza and Seidl (FMSD 44(2), 2013), cited in the strongly polynomial note, treat maxima of order-concave operators, which include Möbius maps, with an exponential bound. [Gawlitza and Seidl 2007](https://doi.org/10.1007/978-3-540-71316-6_21), [2011](https://doi.org/10.1145/1961204.1961207), [2008](https://doi.org/10.1007/978-3-540-68237-0_24), [Costan et al.](https://www.lix.polytechnique.fr/~goubault/papers/policy.pdf).
- **Two variables per inequality.** With affine updates and no guards, the upper network is a monotone system $x_v\ge a\,x_u+b$ with two variables per inequality, and the lower network is the system $x_v\le a\,x_u+b$. Extreme solutions of such systems were already computable in strongly polynomial time (Megiddo 1983; Hochbaum and Naor; Cohen and Megiddo), as C6 of the strongly polynomial note records. The same holds with the same-side clamps of the table above, which are one-variable inequalities. So for affine programs whose guards are all $x\ge L$ in the upper network and $x\le K$ in the lower one, each round is known to be strongly polynomial, and Theorem L adds only the rounds. The method goes beyond those systems at the genuine edge clamps, where $x_v\ge\min(K,a\,x_u+b)$ and $x_v\le\max(L,a\,x_u+b)$ are disjunctions rather than linear inequalities, and at Möbius updates.

No source checked computes the least interval fixed point exactly over the reals in strongly polynomial time once a guard clamps an edge, that is, an upper guard acts on upper bounds or a lower guard on lower bounds, or once an update is Möbius. The integer algorithms rely on integrality. The real-valued strategy iterations give no polynomial bound. The result is therefore unreferenced in the sources checked, which is weaker than knowing it is new. An expert may find Theorem C routine once Theorems L and M and the strongly polynomial note are in hand.

## Formalization

**Status** of [result 8](../../../RESULTS.md#result-8) of the results list. **[Lean](../../../RESULTS.md#status-tags)** for the exactness of the method: the rounds on the doubled network end at the least solution of the interval equations (Theorem D(3)), for updates that are nondecreasing or nonincreasing on $[0,\infty]$, which includes every program without decreasing updates. Also **Lean**: the Möbius form of the doubled network, D(1), and with it the form $p+q\sqrt r$ of every finite bound of a program with rational data; the reciprocal conjugation behind the lower bounds, parts 1 and 2 of Theorem M, and the guard rounds, which stabilize within the number of guards at the least fixed point, while enabling every guard at once need not; D(4), the separation into two networks without decreasing updates, with Theorem L in its two-network form; and part 3 of Theorem M, for min-coupled networks of continuous subhomogeneous maps. **[proof + check](../../../RESULTS.md#status-tags)** for the first half of D(2), and for the operation count (Theorem C). On the 9 examples, 310 random programs, 150 programs with integer data and 106 programs with decreasing updates of the run above, the checker substitutes every reported box exactly into the interval equations. It reproduces every bound by an independent pipeline with brute-force lasso formulas for upper and lower bounds, or for its own two-sheet network when an update is decreasing, compares with Kleene iteration and, on the integer programs, with an integer saturation solver in the style of Su and Wagner, and replays concrete executions. Five broken variants must fail.

The program-semantics instance is in [`ExactIntervals`](../ProgramSemantics/ExactIntervals.lean). A program has a statement on every edge: `skip`, an update $x:=T(y)$ with $T$ nondecreasing or nonincreasing on $[0,\infty]$, or a guard $L\le x\le K$ (`ProgramSemantics.ExactIntervals.Statement`). An abstract value records whether its point is reached, the upper ends $u$ and the reciprocals $\iota(l)$ of the lower ends, the encoding of Theorem D (`ProgramSemantics.ExactIntervals.Box`), with the transfer functions and the interval equations of this note (`ProgramSemantics.ExactIntervals.transfer`, `ProgramSemantics.ExactIntervals.Program.equations`). The doubled network has a vertex for every point, variable and sheet, with the edges of the table of Theorem D (`ProgramSemantics.ExactIntervals.readFrom`, `ProgramSemantics.ExactIntervals.netMap`, `ProgramSemantics.ExactIntervals.Program.network`); a network edge of an edge that is not in $E(S)$ carries the constant $0$. Its least lax majorant above the floors, read off the reached points, is $\Phi^2(S)$ (`ProgramSemantics.ExactIntervals.Program.solve`). The consequence $(\ast)$ of D(1) holds on live edges with equality (`ProgramSemantics.ExactIntervals.sheet_transfer`). The second half of D(2) is `ProgramSemantics.ExactIntervals.Program.monotone_solve`. The two steps of D(3) are `ProgramSemantics.ExactIntervals.Program.equations_solve_le` and `ProgramSemantics.ExactIntervals.Program.solve_le_lfp`, and the rounds, through the abstract rounds below, end at the least solution after as many rounds as there are guards (`ProgramSemantics.ExactIntervals.Program.solve_rounds_eq_lfp`). The first half of D(2), that $\Phi^2(S)$ decodes to nonempty intervals, is not needed in this encoding, where a pair $(u,r)$ with $\iota(r)>u$ is allowed, and is not formalized. For Möbius programs, with the updates and bounds of this note and rational data (`ProgramSemantics.ExactIntervals.Program.IsRationalMobius`), every network edge map is a clamped Möbius map with rational data (`ProgramSemantics.ExactIntervals.Program.exists_clampedMobius_edgeMap`). This is D(1); a decreasing update $T$ enters as $T'\circ\iota$ with $T'$ the map of $(b,a,d,c)$, and the reciprocal conjugate of a Möbius map with $a>0$ is the map of the reversed matrix on all of $[0,\infty]$ (`Maths.Transport.inv_mobiusExt_inv`), while one with $a=0$ is a constant (`Maths.Transport.mobiusExt_eq_of_zero`). With the exactness theorem and the field statement for clamped Möbius networks, every end of every interval of $X^*$ is $\infty$ or $p+q\sqrt r$ with rational $p,q,r$ (`ProgramSemantics.ExactIntervals.Program.lfp_eq_top_or`). Without decreasing updates the two networks of Lemma 1 are formalized on the vertices $(p,x)$: the upper network, max-coupled, with the updates and the clamps of the guards and the floors $hi_x$, and the lower network with the same maps, min-coupled, with the upper data $lo_x$ at the entry and $\infty$ elsewhere, whose disabled edges carry $\infty$ instead of $0$ (`ProgramSemantics.ExactIntervals.Program.upperNetwork`, `ProgramSemantics.ExactIntervals.Program.lowerNetwork`). $U_S$ is the least lax majorant of the first, and $D_S$ the greatest oplax section of the second below its upper data, taken as the least lax majorant of its order dual (`ProgramSemantics.ExactIntervals.Program.upperEnds`, `ProgramSemantics.ExactIntervals.Program.lowerEnds`, `ProgramSemantics.ExactIntervals.Program.le_lowerEnds`), and $\Phi(S)$ reads them off the reached points (`ProgramSemantics.ExactIntervals.Program.solveTwo`). D(4) holds for guards with $L\le K$: the upper sheet carries $U_S$ and the reciprocal sheet $\iota D_S$, since the reciprocal guard map is $\iota\circ c\circ\iota$ (`ProgramSemantics.ExactIntervals.inv_clamp_inv`, `ProgramSemantics.ExactIntervals.Program.ends_eq_of_isAnti_eq_false`), so $\Phi^2(S)=\Phi(S)$ (`ProgramSemantics.ExactIntervals.Program.solve_eq_solveTwo`), and the rounds on the two networks end at $X^*$ (`ProgramSemantics.ExactIntervals.Program.solveTwo_rounds_eq_lfp`). Part 3 of Theorem M is formalized for min-coupled networks of nondecreasing, continuous, subhomogeneous maps, which clamped Möbius maps are. The reciprocal conjugate of a subhomogeneous map is subhomogeneous ([`Maths.Subhomogeneous.IsSubhomogeneous.reciprocal`](../../../Maths/Recursion/Subhomogeneous.lean)), so L2 and T3 apply to the conjugate network of M2. The finite set of $\bar x$ is the least set containing the vertices with finite upper data and the targets of edges with $E_e(\infty)<\infty$, closed along edges finite at finite inputs; $J$ is its complement, and for clamped Möbius maps the two conditions read as stated ([`Maths.Transport.IsFinitenessClosed`, `Maths.Transport.isLeast_setOf_gfp_lt_top_clampedMobius`, `Maths.Transport.forall_clampedMobius_edgeMap_lt_top_iff`, `Maths.Transport.clampedMobius_edgeMap_top_lt_top_iff`](../../../Maths/Networks/MinSubhomogeneousNetwork.lean)). The lasso formula holds with $\pi'(h_C)$ the upper threshold, the reciprocal of the threshold of the conjugate holonomy ([`Maths.Subhomogeneous.upperThreshold`, `Maths.Subhomogeneous.inv_threshold_reciprocal`](../../../Maths/Recursion/Subhomogeneous.lean), [`Maths.Transport.isLeast_upperThresholdSeed_clampedMobius`](../../../Maths/Networks/MinSubhomogeneousNetwork.lean)). In the middle range $E(0)<z\le E(\infty)$ the requirement $E(y)\ge z$ is $T(y)\ge z$ (`Maths.Transport.le_inf_sup_iff_of_lt_of_le`), and outside it monotonicity decides. Not formalized: the bit and operation counts.

Parts 1 and 2 of Theorem M, and the rounds of Theorem L for an abstract solver, are formalized. The reciprocal conjugation exchanges the incoming meets and joins of a transport, turns the min-max operator into the one with the players exchanged, and turns the greatest fixed point of a min-coupled network into the reciprocal of the least lax majorant of the conjugate max network, with caps becoming upper data and floors becoming caps; for nonnegative Möbius edges the conjugate is again nonnegative Möbius with the reversed matrix ([`reciprocal_minMaxBellman`, `gfp_minMaxBellmanOrderHom`, `gfp_minMaxBellmanOrderHom_min_of_edgeMap_eq_inf`, `isConcaveOnFinite_reciprocal_of_isNonnegMobius`](../../../Maths/Networks/ReciprocalConjugation.lean)). The liveness rounds stabilize within the number of guards and, under soundness and pre-fixedness of the solver, end at the least fixed point, while enabling every guard at once need not ([`solve_rounds_card_eq_lfp`, `lfp_le_solve_univ`](../../../Maths/Recursion/LivenessRounds.lean)). The lasso formula is formalized in the cases cited by the strongly polynomial note ([`LassoFormula`](../../../Maths/Networks/LassoFormula.lean)). The lower network is the order dual of a transport, `Maths.Transport.orderDual` in [`MinMaxDuality`](../../../Maths/Networks/MinMaxDuality.lean), followed by the order isomorphism $\iota$ between $[0,\infty]$ and its order dual. Soundness of an abstract least closure is `ProgramSemantics.AbstractDomain.leastLaxMajorant_sound` in [`AbstractAnalysis`](../ProgramSemantics/AbstractAnalysis.lean).
