# Full separability on complete bipartite graphs

Prepare the controlled-Z graph state on $K_{m,n}$ with nonempty
colors $L,R$. At each site $j$ independently retain a fraction
$t_j\in[0,1]$ of the coherence under Z dephasing. A test using
only four scalar products decides full separability. When it passes
one can sample an exact mixture of one-qubit Pauli eigenstates
without listing the $mn$ edges or constructing a density matrix.

For each color $C$ and signs $z_j=\pm1$ put
$$
 E_C(z)=\frac{\prod_{j\in C}(1+t_j z_j)+\prod_{j\in C}(1-t_j z_j)}2,
 \qquad
 O_C(z)=\frac{\prod_{j\in C}(1+t_j z_j)-\prod_{j\in C}(1-t_j z_j)}2.
$$
These sum the even and odd subset products respectively. Write
$E_C,O_C$ without arguments for their all-positive values.

**Theorem.** The following are equivalent.

1. The state is fully separable.
2. The partial transpose on one color is positive semidefinite (PPT).
3. The following scalar is nonnegative.
$$
            M=E_L E_R-O_L E_R-E_L O_R-O_L O_R .                \tag{1}
$$

The decision takes $O(m+n)$ arithmetic operations. For a passing
input one product state in the decomposition can be drawn using
$O(m+n)$ arithmetic operations and independent biased coin tosses.
The count treats an exact toss at a specified rational probability
as one draw and excludes rational bit costs.

This includes [parallel paths of two edges](theta-dephasing.md)
when one color has size two. When some $t_i=1$, its color has
equal even and odd sums, so (1) requires complete dephasing of
the opposite color. The construction works also at these endpoints.

## Proof

Full separability implies PPT. The
[all-minus eigenvalue](ring-dephasing.md#the-signed-partition-sum)
of the partial transpose times $2^{m+n}$ is $M$. Indeed the
sign of selecting $s$ left and $t$ right sites is $(-1)^{s+t+st}$,
positive exactly when both counts are even. This proves necessity.

For sufficiency let $X,Y,Z$ denote Pauli matrices. On each color
write $P_C=\prod_{j\in C}Z_j$, and substitute the commuting
operators $X_j$ for the signs to get
$A_C=E_C(X)$ and $B_C=O_C(X)$. Put $N=m+n$. The four parity
classes of stabilizer products give
$$
 \begin{aligned}
 2^N\rho={}&A_L\otimes A_R
      + B_L\otimes A_R P_R
      + A_L P_L\otimes B_R
      + (i B_L P_L)\otimes(i B_R P_R).
 \end{aligned}                                                 \tag{2}
$$
Indeed for selected sets $S\subseteq L,T\subseteq R$ the stabilizer
product is
$(-1)^{|S||T|} X_S P_L^{|T|}\otimes X_T P_R^{|S|}$.
Moving the right-side $Z$ factors through $X_T$ gives the sign.

The operators $A_C P_C$ and $i B_C P_C$ are sums over even and
odd subsets $S$, respectively. Each summand is $t_S=\prod_{j\in S}t_j$
times the Pauli string with $Y$ on $S$, $Z$ elsewhere in $C$ and
overall sign $\epsilon_S=(-1)^{\lfloor |S|/2\rfloor}$, since
$XZ=-iY$.

For any Hermitian $B$ diagonal in a product basis and any signed
Pauli string $D$, the operator
$|B|\otimes I+B\otimes D$ is positive and diagonal in a product
basis. Each eigenvalue has the form $|b|\pm b$. Thus the last
three terms of (2) become sums of separable positive operators
upon adding respectively
$$
     E_R |B_L|\otimes I,\qquad
     E_L I\otimes |B_R|,\qquad
     O_L O_R I\otimes I .
$$
For the last term expand both signed strings and use positivity
of $I+D$ on the whole system.

Subtract these additions from the first term of (2). In the
product $X$ basis the residual eigenvalues at signs $z,w$ are
$$
 E_L(z)E_R(w)-|O_L(z)|E_R-E_L|O_R(w)|-O_L O_R.                 \tag{3}
$$
Each is at least $M$. To see this put
$d_C=E_C-E_C(z)$ and $c_C=O_C-|O_C(z)|$ using the appropriate
signs on each color. Then $d_C\ge0$ by the subset expansion, and
$$
 E_C(z)-|O_C(z)|=\min_{s=\pm1}\prod_{j\in C}(1+s t_j z_j)
                  \ge \prod_{j\in C}(1-t_j)=E_C-O_C .
$$
Thus $c_C\ge d_C$, and (3) minus $M$ equals
$(c_L-d_L)E_R+(c_R-d_R)E_L+d_Ld_R\ge0$.
The residual is separable, proving sufficiency. $\square$

## A second proof by splitting supports

The [parallel path argument](theta-dephasing.md) has a short analogue
here. Let $K_S$ be the product of the graph-state stabilizer generators
indexed by $S$. For a subset of one color use
$P_S=\prod_{i\in S}(I+K_i)$. For a set meeting both colors ordinarily
use $P_S=I+K_S$. Only when both intersection sizes are even replace
this by $(I-K_{S\cap L})(I-K_{S\cap R})$. All these operators are
positive and diagonal in product bases. In the exceptional case
each factor uses $X$ on its selected sites and has no $Z$ factors
because an even number of equal neighborhoods cancel.

In the expansion of $2^N\rho$ the coefficient at each mixed support
is $t_S$. For nonempty $S\subseteq L$ it is
$$
 t_S\left[F_{L\setminus S}
      +(-1)^{|S|}(E_R-1)
       \begin{cases}
         E_{L\setminus S},&|S|\text{ even},\\
         O_{L\setminus S},&|S|\text{ odd},
       \end{cases}\right],\qquad F_C=E_C-O_C .
$$
Indeed, expand $K_T=\prod_{i\in T}((I+K_i)-I)$ on a single color.
The ordinary contribution gives the first term. Each exceptional
mixed support adds back its two single-color stabilizers with
positive sign. Summing the contributions of even supersets on the
left and nonempty even sets on the right gives the second term.
Exchange sides for subsets of $R$. The constant coefficient is
$M$, since in the inverse expansion the constant for each nonempty
mixed support is $-1$ unless both counts are even, when it is $+1$.

By (1), $2O_LO_R\le F_LF_R$. Since $E_R-1\le O_R$,
$O_{L\setminus S}\le O_L$ and $F_LF_R\le F_{L\setminus S}$, even
the negative correction consumes at most half the first term.
Thus this expansion also proves full separability at every passing
input, including singular ones.

## Drawing a product state

First draw $z,w$ independently with probabilities $E_L(z)/2^m$
and $E_R(w)/2^n$. On each color draw a fair sign $s$, then draw
the site's sign $z_j$ independently with probability
$(1+s t_j z_j)/2$ conditional on $s$. This gives the required
average of two product distributions.

Split $E_L(z)E_R(w)$ into four nonnegative weights. Choose one
proportionally to its weight. Only positive weights can be chosen.

* With weight (3), keep $z,w$ in the $X$ basis.
* With weight $|O_L(z)|E_R$, keep the left $X$ signs $z$ and
  replace the right side. Choose an even right subset $T$ with
  probability $t_T/E_R$. Use $Y$ on $T$ and $Z$ on the other
  right sites. Sample the right signs uniformly subject to their
  product being $\epsilon_T\operatorname{sgn} O_L(z)$.
* With weight $E_L|O_R(w)|$, interchange left and right in the
  previous rule.
* With weight $O_L O_R$, choose odd subsets $S,T$ independently
  with probabilities $t_S/O_L$ and $t_T/O_R$. Use $Y$ on their
  union and $Z$ elsewhere. Sample all signs uniformly subject to
  their product being $\epsilon_S\epsilon_T$.

In the second rule summing over the discarded right signs leaves
weight $|O_L(z)| t_T/2^m$ for $z,T$. Uniform signs with the given
product represent $(I+\operatorname{sgn}(O_L(z))D_T)/2^n$, where
$D_T$ includes the sign $\epsilon_T$. This gives precisely the
second term of (2) with its addition, divided by $2^N$. The other
rules follow in the same way. The average product state is $\rho$.

To choose a subset of prescribed parity, store even and odd sums
for each suffix. Prepending a site of coherence $t$ updates them
from $(E,O)$ to $(E+tO,O+tE)$. For even target parity include
that site with probability $tO/(E+tO)$, and for odd target use
$tE/(O+tE)$. Toggle the target on inclusion. Each visited suffix
has positive mass for its target. For a prescribed sign product
choose all but the last sign freely and determine the last one.
These rules give the stated linear costs.

## Formalization

The proofs and sampler are by Codex without Lean verification.
The partial-transpose spectrum uses
[Kay's stabilizer calculation](https://arxiv.org/abs/1008.2316).

## Checks

[Exact test and sampler](complete_bipartite.py) ·
[Tests](complete_bipartite_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/complete_bipartite_check.py
```
