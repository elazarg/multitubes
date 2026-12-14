# A sixth terminal with no restriction on repetitions

**Theorem.** Take any subgraph of $K_{5,n}$. On the $n$-site
side choose $a,b$ with neighbourhoods $A,D$ such that
$|A\setminus D|\le1$. Add any number of new terminals adjacent
just to $a,b$. More generally attach any [marked expression](physical-substitution.md)
by joining all its marks to both $a,b$. The colour test decides
full separability for independent dephasing on every induced
subgraph. On connected induced subgraphs with an edge it still
decides full separability near each positive singular pass under
arbitrary perturbations.

Thus in a six-terminal counterexample the neighbours of any
degree-two terminal must each have at least two private contacts
among the other five terminals. For instance with five old terminals,
$A=\{1,2,3\}$ and $D=\{2,3,4,5\}$ now allow any number of
copies of $\{1,4,5\}$ at any noise levels.

In the [averaging proof](physical-transfer.md) the logical site
created by merging $a,b$ had to stay formal. Here we first remove
every other site with its neighbourhood and put them back at the
actual threshold. The key is to count just the part of the
preparation carrying a flip of the logical bit. We will bound it
by a multiple of the corresponding part before restoring the copies.

The [opposite orientation](opposite-twins.md) gives the same
necessary condition when the degree-two site is on the other
side of the six-terminal graph.

The [oriented edge reduction](edge-copy.md) gives a finite
sufficient test for the remaining private counts of two and
two or two and three.

## A physical comparison

Write $N=A\triangle D$ for masks in one colour of a bipartite
graph. Let $H$ be the background without
the repeated sites and let $B$ restore a set $U$ of sites, each
with neighbourhood $N$ in $H$. Assume $B$ passes strictly at
positive coherences. Write $V_H,V_B$ for the unnormalized
tables. Let $\alpha,\beta,r$ be the sign ratios for $A,D,N$
on $H$, and use primes for the same ratios on $B$.
Write $\tau_S$ for conjugation by the Pauli $Z$ string on $S$.
Use the fully separable order throughout.

On $H+f$ with neighbourhood $N$ at the new site $f$ and
coherence $1/r$ there, suppose the threshold table has a
preparation
$$
 I_f E+\sum_{j=X,Y,Z}j_f B_j,\qquad E=P_X+P_Y+P_Z,
 \qquad P_j\pm B_j\ge0.
$$
Assume $C=P_X+P_Y$ is invariant under $\tau_N$ and
$$
 P_X\ge E/r^2,\qquad \tau_A C\le 2\alpha\beta V_H/r .          \tag{1}
$$
Also assume
$$
 \tau_A V_B\le\alpha' V_B,\qquad \tau_D V_B\le\beta' V_B,        \tag{2}
$$
and the independent-noise implication on induced subgraphs of $B$.

**Lemma.** On $B+f$ with coherence $1/r'$ at $f$, the
[parity lift](independent-split.md#constructing-the-state)
of the threshold table can copy a diagonal to each opposite
word at cost at most
$$
             L\frac{\alpha'\beta'}{r'} V_B,\qquad
 L=2(1+\sqrt{1-\kappa'}),\qquad \kappa'=r'/(\alpha'\beta'),    \tag{3}
$$
relative to that word's signs. The lemma has no degree bound.

**Proof.** Write $b_0$ for the sum of even products of the
coherences on $U$, including one, and $b_0t$ for the odd sum.
Then $0\le t<1$. Summing over the two parities gives
$$
 \frac{Z_B}{Z_H}=b_0(1-tr),\qquad
 (\alpha',\beta',r')=
 \frac{(\alpha-t\beta,\ \beta-t\alpha,\ r-t)}{1-tr}.           \tag{4}
$$
In particular $tr<1$. With $p=1/r'$ the combined coherence
$(p+t)/(1+pt)$ is $1/r$. The empty $U$ case follows at once
from (1), so take $U$ nonempty.

### Counting products that use a transverse axis

Use $u=tr$, $v=pr$, so $u+v=1+pt$ and $u,v\le1$.
We construct a preparation using Pauli axes at $f$. Its
computational diagonal from products transverse at $f$,
meaning those with axis $X$ or $Y$, will satisfy
$$
        C'\le b_0\theta I_U\otimes C,\qquad
        \theta=1+\max\{0,u(2v-1)\}.                           \tag{5}
$$
Only these products require copying.

Use the [union construction](rank-one.md#union) on the independent
sites of $U$, dividing its operators by $b_0$ so the bound is
identity. Write $A_U,D_U$ for the normalized even and odd parts,
$T_U$ for the product of the Pauli $Z$ matrices there and
$X_U=T_U A_U$, $Y_U=i D_U T_U$. Then $I\pm X_U$ and
$tI\pm Y_U$ are separable. Also $(I,A_U,D_U)$ is a sum of
scalar triples
$$
                 (1,1,\pm t),\qquad (1,1-t^2,0)
$$
with separable operator weights. Indeed on a joint $X$ word,
the last two coordinates are $\cosh x/\cosh h,\sinh x/\cosh h$,
where $h$ sums the hyperbolic angles and $x$ sums them with
the word's signs. The first coordinate after identity is at
most one and exceeds or equals $1-t^2+t|\sinh x|/\cosh h$
by $\cosh(h-|x|)\ge1$. This describes exactly the triangle.

Replace the old logical site by the union of $f$ with $U$.
By the [parity rule](physical-substitution.md#what-a-preparation-must-supply),
after division by $b_0$ the old $I,X,Y,Z$ become respectively
$$
 A_U+pX_fD_U,\quad r(D_U+pX_f A_U),\quad
 r(pY_f X_U+Z_f Y_U),\quad Z_f X_U-pY_f Y_U .
$$
In particular $I\pm X_U$ and $tI\pm Y_U$ come from products
on the $Y,Z$ axes by expanding the even and odd selections.
For the old $Y,Z$ groups handle the two summands of each
signal separately, using correlated signs with $P_j\pm B_j$.
The identity costs are $(v+u)P_Y$ and $(1+pt)P_Z$ with
identity on the copies. Their transverse costs are
$vP_Y+ptP_Z$.

For a triple $(1,a,d)$ the remainder, in the $X_f$ word
$\epsilon$, is therefore
$$
 (1+pt)P_X-(1+pt-a-\epsilon p d)E
                 +r(d+\epsilon p a)B_X .                     \tag{6}
$$
For $(a,d)=(1-t^2,0)$ this is
$$
 v(1-t^2)(P_X+\epsilon B_X)+(pt+t^2)(r^2P_X-E) .
$$
For $(a,d)=(1,\sigma t)$, at $\epsilon=\sigma$ it is
$(u+v)(P_X+\sigma B_X)$. At $\epsilon=-\sigma$ it is
$$
 u(1-v)(P_X+\sigma B_X)+v(1-u)(P_X-\sigma B_X)
                         +2pt(r^2P_X-E).
$$
These are separable by (1). The first summand on this last
line occurs on both words. Give that common term the identity
on $f$ and use the computational basis for it. Thus the
transverse diagonal saved is $u(1-v)(P_X+\sigma B_X)$.

Before saving, the transverse diagonal for $(1,\sigma t)$,
including the old $Y,Z$ groups, is
$P_X+(1-u)P_Y+\sigma u B_X$. Subtracting the common term and
using $\sigma B_X\le P_X$ bounds the result by
$(1+u(2v-1))P_X+(1-u)P_Y$. For the last triple the cost is
$P_X+(1-u)P_Y-t^2 E\le C$. Sum with the triple weights
and restore $b_0$ to get (5). We can average by the stabilizer
at $f$ to impose $\tau_N C'=C'$, since the upper bound has
the same symmetry.

### Paying for the diagonal

Write $\widehat V_H$ for the table with the sites in $U$
erased, retaining their computational controls. Then
$$
                  V_B\ge b_0(1-tr)\widehat V_H.
$$
Indeed subtract $(Z_B/Z_H)\widehat V_H$ from $V_B$. Interpolate
at one site of $U$ between zero and its first threshold, as in
the [sign comparison](independent-split.md#paying-for-a-change-of-signs).
At threshold the subtracted term vanishes. At zero continue by
induction, with zero difference at the end. This uses the
smaller-graph hypotheses. Because $\tau_A C$ is invariant under
$\tau_N$, (1) holds also on each computational word of $U$,
where the background is $V_H$ or $\tau_N V_H$. Consequently
$$
 \tau_A C'\le
 \frac{2\theta\alpha\beta}{r(1-tr)} V_B
     =2\theta\eta\frac{\alpha'\beta'}{r'} V_B,\qquad
 \eta=\frac{1-t/r}{(1-t\alpha/\beta)(1-t\beta/\alpha)}.        \tag{7}
$$

Alternatively, copy the full diagonal at either end. By (2)
the resulting factors in units of $\alpha'\beta'/r'$ are
$r'/\alpha',r'/\beta'$. It remains to show that if both
exceed $L$ then $\theta\eta\le L/2$.

Put $q=\sqrt{1-\kappa'}$, $x=tr'$ and
$e=x\kappa'/L^2$. The signed logarithm gives $r\le\alpha\beta$
and likewise on $B$. Both $t\alpha'/\beta'$ and
$t\beta'/\alpha'$ are at most $e$, since for example
$t\alpha'/\beta'=x\kappa'/(r'/\alpha')^2$. Thus $t\le e$.
Inverting (4) gives
$$
 \kappa'(1+x)(1+t/r')\le
 (1+t\alpha'/\beta')(1+t\beta'/\alpha')\le 1+3e,
$$
where the first inequality uses $r\le\alpha\beta$.
It follows that
$$
 e\le\frac{q^2}{L^2-3}=\frac{q^2}{1+8q+4q^2}\le q/12,
 \qquad
 \eta=\frac{(1+t\alpha'/\beta')(1+t\beta'/\alpha')}
              {(1-t^2)(1+t/r')}\le\frac{1+e}{1-e}.
$$
The last bound on $e$ uses $(1-2q)^2\ge0$.

We claim $\theta\le1+2q/3$. Since $r'\ge L^2/\kappa'\ge4$
and $t\le1/12$, we have $r=(r'+t)/(1+x)\ge3$. Hence
$1-v=u(1-1/r^2)/(1-u/r^2)\ge u/2$, so
$\theta-1\le u(1-u)\le1/4$. This suffices for $q\ge3/8$.
For smaller $q$ the bound on $e$ gives
$$
 u=\frac{x+t^2}{1+x}\le
      \frac{4q^2(1+q)}{1+7q}+\frac{q^2}{144}\le 2q/3.
$$
Indeed $4q(1+q)/(1+7q)$ is increasing and below $3/5$ at
$3/8$. Finally $(1+2q/3)(1+q/12)\le(1+q)(1-q/12)$
on $[0,1]$. This proves (3). $\square$

## Applying the lemma

It suffices by [physical substitution](physical-substitution.md)
to treat the two-connected core with one new site $v$ and
prove a strict saving in the physical split. In any induced
core the one-private-contact condition persists. After deleting
$v$ the graph has at most five terminals, as does the graph
after merging $a,b$ with contacts $N$. Thus all smaller
physical hypotheses hold by the [five-terminal theorem](squarefree-flow.md).
The case $N=\varnothing$ follows from the equal-neighbourhood
rule. Otherwise take $U$ to consist of every other site with
neighbourhood $N$ and use $B=G-\{v,a,b\}$.

On $H+f$ start with one representative per type and
[split all others](squarefree-split.md) to their physical
coherences. Leave the terminals and $f$ formal. On $B$ itself
fix all opposite sites in the same way. The coefficients
of both quotients have Pauli product preparations. On $B$
reversing the formal signs of a mask $S$ gives
$\tau_S F_B=R_S F_B(-_S z)\le R_S F_B$. The
[averaging lemma](physical-transfer.md#averaging-over-the-formal-sites)
therefore gives (2).

For (1) use the same averaging map on $H$. Write $A_0$ for
the part of $F_H$ even on the selected contacts $N$ in its
numerator, $R=R_N^H$ for the formal ratio, and $M_X$ for the
identity part of the $X_f$ group of the linear coefficient at
$f$. We can require $RM_X\ge A_0$ by the even-part bound in
the splitting proof. At the physical threshold the averaging
identity gives $P_X=\mathcal E(M_X)/r$, assigning the
diagonal remainder to $Z_f$. Thus
$$
       E=\mathcal E(A_0)\le\mathcal E(RM_X)
                         \le r\mathcal E(M_X)=r^2 P_X.
$$
The transverse diagonal is dominated by the whole zero-bit
diagonal of the averaged linear coefficient divided by $r$.
The [one-private-contact comparison](physical-transfer.md#the-cost-of-returning-a-logical-qubit)
therefore gives the second bound in (1). Average the products
with their conjugates by $K_f$ for invariance. Both inequalities
still hold, since this exchanges the two computational words
and the averaged linear coefficient is stabilizer invariant.

Finally put $z=r't_a t_b$. The [physical split](independent-split.md#the-test-at-one-threshold)
allows a cost of $(1+1/z)V_B$. This strictly exceeds (3),
since $2\sqrt{z/\kappa'}<1+z$ and $z<1$ give
$(1+1/z)\kappa'>L$. A small fraction of the full lift can
therefore be retained for the diagonal span as in the
[component proof](physical-transfer.md#combining-different-choices-on-different-components).
This proves the theorem. $\square$

## Formalization

Written proof without Lean verification. The [rational check](physical_twins_check.py)
compares 3,584 ratios against direct signed sums, tests 3,066
joint words on up to nine copies and checks the row identities
and the cost estimate. Of 16,416 scalar examples, 3,983 require
the transverse bound in this test. In 408 of these the estimate
before removing the common term would exceed the allowance.
These scalar examples test the inequalities independently of
whether a particular graph realizes them.

```sh
python3 -B Applications/QuantumChannels/algorithms/physical_twins_check.py
```
