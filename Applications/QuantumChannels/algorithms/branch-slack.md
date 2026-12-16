# Exact separability after finitely many repetitions

**The finite boundary.** Share two opposite-colour qubits $f,g$
between several otherwise disjoint graphs. The [limiting region](hub-limit.md)
can leave an exponentially thin undecided strip. Here a strict inequality
on **one** graph removes the whole strip after finitely many copies.
We can keep one exceptional graph on which we know how to prepare
each end separately but have no two-end theorem. The direct edge $fg$
is optional.

In particular, add sufficiently many parallel three-edge paths to
such an exceptional graph. **Any fixed positive internal coherences
strictly passing on the internal edge suffice**, even arbitrarily close
to zero. Or take just one path sufficiently near its internal threshold.
No test on a weighted version of the exceptional graph is needed.

## The tables

A branch consists of a bipartite background $H$ and contacts $A,B$
of $f,g$ respectively, in opposite parts. The edge bit $e$ of $fg$
is set separately. Work with unnormalized stabilizer coefficients
in sectors $00,10,01,11$ according to which ends are selected.
For a table on $H$ write
$$
 V_T=\prod_{i\in T}t_i,\qquad
 \ell_D(v)=\sum_{T\subseteq H}(-1)^{|T|+|E(H[T])|+|D\cap T|}v_T,
 \qquad \ell=\ell_\varnothing.
$$
Assume positive internal coherences with every $\ell_D(V)>0$. Put
$$
 r=\ell_A(V)/\ell(V),\quad s=\ell_B(V)/\ell(V),\quad
 p=\ell_{A\triangle B}(V)/(rs\ell(V)),\quad
 (X,Y,Z)=(V/r,V/s,V/(rs)).
$$
Write $W_f=(V,X)$ and $W_g=(V,Y)$ on the corresponding one-end graphs.
A positive table below means a **fully separable** operator. The order
$\preceq$ is given by this cone. Omitting an end extends a positive
table by zeros in the missing sectors. Indeed, condition that end in
the computational basis and apply the indicated local $Z$ signs.
Conversely the zero outcome restricts to the smaller table.

For several branches, tensor like sectors, denoted by $\odot$, and
add edge bits modulo two. This preserves positivity. Apply
$|0\rangle\langle00|+|1\rangle\langle11|$ at each duplicated end
on both sides of the operator. Only coincident flips survive, and
the $Z$ exponents at a common site add. In particular $r,s,p$
multiply and each of $V,X,Y,Z$ tensors separately.

At $x=rt_f,y=st_g$, colour PPT requires
$$
 x,y\le1,\qquad 1-x-y+(-1)^e pxy\ge0.                       \tag{1}
$$
These are the all-minus colour eigenvalue and its one-end restrictions,
divided by $\ell(V)$. Write $\zeta=(-1)^e$. If both singletons and
$$
             Q_e=((2-\zeta p)V,X,Y,Z)                        \tag{2}
$$
are positive, (1) suffices. Use $V,W_f,W_g,Q_e$ with coefficients
$1-x-y+\zeta pxy,x(1-y),(1-x)y,xy$. This also prepares the equality
cases. All assertions apply to the combined branch.

## A strict test on one branch

Take finitely many positive tables $L_j=(d_j,u_j,v_j,w_j)$ with
individual edge bits $b_j$. Include their nonnegative weights in
the tables themselves. Require
$$
 \sum_j w_j=Z,\qquad
 U_f=\sum_j(d_j,u_j)\preceq\gamma W_f,\qquad
 U_g=\sum_j(d_j,v_j)\preceq\gamma W_g,
 \qquad 0<\gamma<1.                                          \tag{3}
$$
Put $D=\sum d_j$, $C=\sum(-1)^{b_j}d_j$. Automatically $p\le\gamma$
and $\ell(C-pV)=0$. Indeed each restriction has nonnegative all-minus
evaluation, and their totals are bounded above by zero. So
$\ell(d_j)=\ell_A(u_j)=\ell_B(v_j)$. Evaluating the full table with
both end signs minus and then with one reversed gives opposite lower
and upper bounds, hence
$(-1)^{b_j}\ell(d_j)=\ell_{A\triangle B}(w_j)$.
Sum and use $\ell(C)\le\ell(D)\le\gamma\ell(V)$.

Require also a finite $M\ge0$ with
$$
                 M W_f\ \pm\ (C-pV,0)\succeq0.                \tag{4}
$$
This is automatic if $W_f$ is interior within the hyperplane
$\ell(d)=\ell_A(u)$, or if $C=pV$. Conditions (3) and (4) together
are a linear program given finite lists of allowed columns, for
example the [Pauli columns](edge-replacement.md).

**Theorem.** Take $k\ge1$ copies of such a branch. Allow one fixed
extra branch, with subscript zero, for which $W_f^0,W_g^0$ are
positive and, for both bits $a$ at some common $\delta>0$,
$$
 S_a=((2-(-1)^a\delta p_0)V_0,X_0,Y_0,\delta Z_0)\succeq0.   \tag{5}
$$
Then (1) decides full separability for every pair of end coherences
and either edge bit whenever
$$
              \gamma^k/\delta+p_0 k M\gamma^{k-1}\le1.        \tag{6}
$$
With no extra branch use scalars one and $\delta=1$. The two
tables in (5) are then the product $(I+X_f)(I+X_g)$ at bit zero
and the sum of $I+K_f,I+K_g,I+K_fK_g$ at bit one.

**Proof.** For each length-$k$ word in the columns, match its product
to $S_a$ with $a=e\oplus b_{j_1}\oplus\cdots\oplus b_{j_k}$.
Sum and divide by $\delta$. The joint sector is exactly the required
$Z_0\otimes Z^{\otimes k}$. The first sector is
$$
 V_0\otimes(2D^{\otimes k}/\delta-\zeta p_0 C^{\otimes k}).
$$
For each end $i$ add
$$
 W_i^0\odot(W_i^{\odot k}-U_i^{\odot k}/\delta).
$$
This completes both one-end sectors. By multilinearity and (3)
each addition contains at least $1-\gamma^k/\delta$ times the
corresponding combined singleton in separable order. To reach (2)
we need only add in the first sector
$$
       \zeta p_0 V_0\otimes(C^{\otimes k}-p^k V^{\otimes k}).  \tag{7}
$$

Telescope the difference, placing $C-pV$ at one position, $C$ to
its left and $pV$ to its right. Lift the three factors to
$(C-pV,0)$, $\sum_j(-1)^{b_j}(d_j,u_j)$ and $pW_f$. Their signed
order bounds are $M W_f,\gamma W_f,\gamma W_f$ respectively.
These bounds multiply under matching. Indeed average the products
of the sum and difference bounds with equal or opposite signs.
The zero signal kills the second sector in every term. After
matching to $W_f^0$, (7) thus costs at most $p_0 kM\gamma^{k-1}$
combined $f$ singletons. The reserve suffices by (6). $\square$

## Why an exceptional branch can be arbitrary at the joint level

Suppose $H_0$ is connected and both contacts are nonempty. Require
each of $W_f^0,W_g^0$ to be interior in its own zero hyperplane as
in (4). This holds, for example, under the
[local theorem](local-separability.md) on the **two individual**
one-end graphs. Then (5) holds for sufficiently small $\delta$.

Indeed, by the [two-site projection](weak-extension.md#two-or-more-sites-touching-the-core),
the positive tables on the all-minus zero hyperplane project onto
the entire joint sector. Choose such a lift of $Z_0$ for each bit.
Subtract $\delta$ times the lift from (5). The remainder has zero
joint sector and still has zero evaluation. At zero it is the sum
of the two singletons. Every small change $(d,u,v,0)$ with
$\ell(d)=\ell_A(u)+\ell_B(v)$ splits into small changes preserving
the two singleton equalities. Give the first singleton diagonal
$\ell_A(u)V_0/\ell(V_0)$ and the second the remainder. Interiority
finishes the proof. This use of arbitrary product axes gives no
numerical value of $\delta$.

## Three-edge paths, with unequal noise allowed

Take the path $f,i,j,g$ with internal coherences $u,v>0$ and
$A_*=1-u-v-uv>0$. Use $T=rs$, $c=pT$ as in the
[path tradeoff](physical-paths.md#the-exact-tradeoff-on-one-path).
Then (3) holds with $M=0$ in (4) and
$$
 \gamma=\max\left\{\frac{1+v+uv}{s(1-v)},
                     \frac{1+u+uv}{r(1-u)}\right\}<1 .
$$
Here is a direct prescription. Write $P_D=I+K_D$ and work in
units $1/T$ (divide all weights below by $T$). Take
$P_fP_g,uP_{fi}P_g,vP_fP_{gj}$ with bit zero and
$uv(I-K_{fj})(I-K_{gi})$ with bit one. They supply $Z$, with
signed first sector $cA_* I/T$. Also take
$$
 \gamma TuP_i,\qquad \gamma TvP_j,\qquad \gamma TuvP_{ij}.
$$
In the first term replace weight $\gamma ru+uv$ by the same
weight on $P_iP_g$. In the second replace weight $\gamma sv+uv$
by the same weight on $P_jP_f$. Split each resulting term between
the two bits with mean sign $p/\gamma$. The signed first sector
is now $pV$, since $V=A_*I+uP_i+vP_j+uvP_{ij}$. The $f$ remainder
in (3) is a combination of $P_f,P_{fi},P_{fij}$ with weights
$$
 \gamma s(1-v)-1-v-uv,\quad (\gamma s-1)u,\quad \gamma suv .
$$
Reflect for $g$. All weights are nonnegative by the path tradeoff
at $h_0=h_1=1/\gamma$. The displayed products commute locally for
their assigned bits. Singletons are positive by the same remainders.

With $C=pV$ the proof needs only $\prod_i\gamma_i\le\delta$
for any collection of such paths. Since $\gamma(w,w)$ tends to zero
as $w\uparrow\sqrt2-1$, one sufficiently coherent path suffices.
The original direct edge may stay or go. This assertion concerns
fixed background noise and all end coherences. It does not settle
the unrestricted conjecture at the original graph without the paths.

## Formalization

Written proof, not formalized in Lean. Run
`python3 -B branch_slack_check.py` with NumPy and SciPy. It checks
(3) and (4) with $M=10$ and **nonzero** $C-pV$ in all five examples.
It also verifies the explicit path construction on all 218 strict
positive pairs on the grid of denominator 25. The optimizer only
proposes supports. Rational elimination verifies
all coefficients and signs, and local commutation and the character
identity are checked directly. The last column gives a sufficient
number of copies without an exceptional branch, valid also for
every larger number. These bounds are not optimized.

| Background adjacency masks | $A,B$ | Common coherence | $\gamma$ | Copies |
|---|---|---|---|---|
| 2,1 | 1,2 | 1/6 | 11/12 | 78 |
| 2,5,10,4 | 1,8 | 1/6 | 39/40 | 320 |
| 12,12,3,3 | 1,12 | 1/16 | 39/40 | 320 |
| 56,56,56,7,7,7 | 1,56 | 1/16 | 24/25 | 186 |
| 112,104,88,6,5,3,7 | 3,56 | 1/16 | 19/20 | 143 |
