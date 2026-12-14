# When merging two terminals creates repeated neighbourhoods

There are two ways to use a degree-two site on six terminals.
The [sixth-terminal theorem](physical-twins.md) treats a terminal
of degree two. Here the site of degree two is in the other colour,
so both endpoints can have arbitrarily large degree.

**Theorem.** Take a bipartite graph with at most six terminals in
one colour. Suppose the colour test decides full separability under
independent dephasing on all induced subgraphs. Pick two terminals
$a,b$ with neighbourhoods $A,D$ satisfying $|A\setminus D|\le1$.
Attach any number of sites adjacent just to $a,b$, or attach a
[marked expression](physical-substitution.md) by joining its marks
to both terminals. The same conclusion holds on every induced
subgraph. If the starting result includes the local assertion at
positive singular passes on connected induced subgraphs with an
edge, so does the conclusion.

Thus in a smallest six-terminal failure, at **any** degree-two
site on either side, each neighbour has at least two contacts
missing from the other. For instance no such site can lie on
a four-cycle through a degree-three neighbour.

For an example with no low degrees before the attachment, take
terminals $a,b,1,2,3,4$ and six sites with neighbourhoods
$$
  a12,\quad b12,\quad b34,\quad ab13,\quad ab24,\quad ab34,
$$
where each string denotes a set. The [twelve-site theorem](squarefree.md)
covers every induced subgraph. We can add any number of sites
seeing just $a,b$. Merging $a,b$ makes the first two sites
indistinguishable. The [earlier proof](physical-transfer.md#adding-common-neighbours-on-the-opposite-side)
needed to keep the first site formal. We will fix the whole group together
and track which terms actually have to be copied.

## The graph and the ratios

By [physical substitution](physical-substitution.md) it suffices to
show a strict saving in the [physical split](independent-split.md#the-test-at-one-threshold)
on each two-connected induced core containing the new degree-two
site. Deletion is covered by hypothesis. Merging $a,b$ into $f$
with neighbourhood $A\triangle D$ leaves at most five terminals,
so the [five-terminal theorem](squarefree-flow.md) applies.
The nested case follows from the earlier proof. Otherwise write
$$
 A=J\cup\{i\},\qquad D=J\cup Y\cup U,
$$
with disjoint parts, taking $U$ to consist of all sites in
$D-A$ matching $i$ on the other terminals. Let $B$ be the strict
background remaining after removing the new site and both endpoints,
and $H=B-(\{i\}\cup U)$. On the merged graph the copies
$\{i\}\cup U$ all see $L\cup\{f\}$, where $L$ is their common
neighbourhood in $H$. The neighbours of $f$ in $H$ are $Y$.

Write $t$ for the combined coherence of all copies, $u$ for that of
$U$ alone, and $b_0$ for the sum of all even products of copy
coherences. Combined coherence means the hyperbolic tangent of
the sum of the inverse hyperbolic tangents. Use the sign ratios
$$
 (\alpha,\beta,S,R,C)=(R_J,R_{J\cup Y},R_Y,R_L,R_{L\cup Y})^H,
 \qquad (\alpha',\beta',S')=(R_A,R_D,R_{A\triangle D})^B.
$$
Use the same letters for the formal ratios with all remaining
terminals squarefree and all opposite sites fixed, and for the
physical ratios after returning to actual coherences. Summation over
the two parities of the copies gives
$$
 Z_B=b_0(1-tR)Z_H,\quad S'=\frac{S+tC}{1-tR},\quad
 S'-S=tG(RS+C),\quad G=(1-tR)^{-1}.                           \tag{1}
$$

## Which part of the linear coefficient is free?

Write $F_B,F_H$ for the respective stabilizer quotients, dressing
$F_H$ with the computational controls of the copies. We claim that
in the linear coefficient at $f$ one may copy a zero-bit diagonal
bounded in the separable order by
$$
             S F_B+tG(RS+C)(W_H+\delta F_H),
             \qquad \delta=2u/(1+u).                         \tag{2}
$$
The other bit has the corresponding conjugate by $\tau_{A\triangle D}$.
Every inequality in this step is coefficientwise. Here $W_H$ is an
average of local rotations of $F_H$ on the copies. Write
$F_H=M+Z_*D_*$ with $Z_*$ the product of the copy $Z$ matrices
and $M,D_*$ on $H$. For each even subset $Q$ of copies replace
$Z_*$ by $X_Q Z_*$, with weight $t_Q/b_0$ where $t_Q$ is the
product of its coherences. These weights sum to one. Every
replacement is a signed product of $Y$ and $Z$ matrices and so
can be made by local rotations.

Start on the merged graph with one representative per type.
Use [successive splitting](squarefree-split.md#one-step) on every
type except the copies, which still have one formal representative.
Use the same construction on this last group, now keeping track of
$z_f$. Its ratio on the graph without the copies is
$$
          \mathcal R=(R+z_f C)/(1-z_f S)=R+z_f(RS+C),
          \qquad \mathcal G=(1-t\mathcal R)^{-1}.
$$
Thus $[z_f]\mathcal G=tG^2(RS+C)$. Any contribution coming from
this scalar coefficient alone can stay on its computational word
at $f$. Indeed the remaining factors have degree zero in $z_f$,
so we can dephase their preparations at $f$ in the computational
basis. The substitutions on the copies leave that bit untouched.

Here are the details of that accounting. If one expands the
construction before using its reserve identity, the quotient is
the rotated constant group plus terms with an explicit
factor $t\mathcal G$. More precisely, hold the preparations on the
representative fixed and replace the explicit multiplier
$\mathcal G$ by a dummy variable. The result is affine in that
variable. At zero only the constant group, distributed over even
selections, remains. Its identity part is unchanged. For an even
selection $Q$ its odd operator acquires the factor $X_Q Z_*$,
exactly the rotation defining $W_H$. At $z_f=0$ the difference
between the two values at $G$ and zero is therefore $F_B-W_H$.
Multiplying this by $([z_f]\mathcal G)/G$ gives the part of the
zero-bit diagonal from the multiplier alone,
$$
            tG(RS+C)(F_B-W_H).
$$
The reserve identity changes how much of this sum comes in
separate positive terms. In the notation of the splitting proof
let $P$ be the identity cost of the representative's $X$ group,
$A_0$ the even operator there and $F_0$ the quotient omitting
all its neighbours. On a joint $X$ word of the copies, with
$h$ the sum of their angles and $x$ the signed sum, the affected
term is $E\mathcal G(P-t A_0)$ with
$E=(\cosh h-\cosh x)/\sinh h$. The actual preparation uses
$$
 E\big(\mathcal G(P-F_0)+F_0+t\mathcal G(\mathcal R F_0-A_0)\big).
$$
In the terms from $[z_f]\mathcal G$ this reduces the free sum by
$E tG(RS+C)F_0$, since $G(1-tR)=1$. All other uses of the
multiplier are on separately prepared terms. Concretely the
$Y,Z$ groups distribute their weights independently of $z_f$,
and the remaining $X$ terms use $P\pm T A_0$ with nonnegative
word weights, where $T$ is the $Z$ string on the contacts.

Write $h=l+k$, where $l$ is the angle at $i$ and $k$ sums the
others. Then $|x|\ge l-k$ and
$$
    E\le\frac{\cosh h-\cosh(\max(0,l-k))}{\sinh h}
       \le 1-e^{-2k}=\delta .
$$
For $l\ge k$ the numerator is $2\sinh l\sinh k$ and
$\sinh(l+k)\ge e^k\sinh l$. For $l<k$ use
$E\le\tanh(h/2)\le\tanh k\le\delta$.
The zero-bit restriction of $F_0$ is $F_H$ with $L$ erased.
It has identity on the copies, so the word bound applies directly.
It is dominated by $F_H$ since erasure just drops positive
coefficients. Subtract the free sum from the whole diagonal
$S' F_B$ and use (1) to get (2). The other word follows by
stabilizer symmetry, averaging the preparations if necessary.

## Paying for the remaining terms

Return to physical coherences by the [averaging lemma](physical-transfer.md#averaging-over-the-formal-sites).
Write $V_B,V_H$ for the numerators, with the same dressing as above.
Apply the shift $\tau_A$ needed at the destination. Put
$S_B=R_Y^B$. Since $S\le S_B$ coefficientwise by deletion, the
first term of (2) averages to at most $S_B\alpha' V_B$ after
the shift. Here $\tau_A V_B\le\alpha' V_B$ follows from the
[four-terminal certificates](squarefree-four.md) by sign comparison.

For the second term the $G$ cancels against $1-tR$ in $Z_B$.
Indeed averaging extracts the squarefree part after multiplication
by the denominator, so the average of $G$ times any table is
$b_0$ times its average on $H$. Use the lemma on $H$ for $RS$
and $C$. On the dressed $V_H$ the shift only acts on $J$, costing
$\alpha$ by the same sign comparison. For a rotated term first
apply this comparison on $H$, then rotate the copies. The shift
at $i$ can now reverse the sign of the rotated string.

Every nonempty rotation including that sign costs at most $R$
relative to $V_H$. Indeed write $V_H=M'+Z_*D'$ as above.
The comparison $R V_H\ge\tau_L V_H$ on computational words gives
$(R-1)M'\ge\pm(R+1)D'$. For any rotated signed string $Z'$,
$$
 R V_H-(M'+Z'D')=(R-1)M'+R Z_*D'-Z'D'
$$
is separable by allocating the first term in the proportions
$R:1$ and conditioning separately on the two strings. The empty
rotation costs just one. The weight of all nonempty rotations is
$$
  1-1/b_0\le 1-\sqrt{1-u^2}/(1+pu)\le ut,\qquad p=t_i.
$$
Indeed the even sum on $U$ is $\cosh k$ divided by the product
of the individual hyperbolic cosines, and $t=(p+u)/(1+pu)$.
Finally
$V_B\ge b_0(1-tR)V_H$ by the [erasure estimate](physical-twins.md#paying-for-the-diagonal).
Thus (1) bounds the total shifted cost by
$$
       \big(S_B\alpha'+(1+\delta+ut(R-1))\alpha(S'-S)\big)V_B .      \tag{3}
$$
The diagonal remainder from passing to the physical threshold
needs no copying, as in the averaging lemma.

Put $\kappa=S'/(\alpha'\beta')$. In units of $\alpha'\beta'$
the second summand costs at most $1+\delta+ut(R-1)$. Indeed
$$
             \frac{\alpha'\beta'}{\alpha\beta}\ge\frac{S'}S,
             \qquad S\le\beta .
$$
The first inequality follows by retaining the terms meeting the
copies in the signed logarithm. Every term odd on $A\triangle D$
is odd on one of $A,D$. The second is mask monotonicity.

We can always copy the entire diagonal instead, at cost
$S'/\beta'$ in these units. Suppose $S'/\beta'>2$. We show
$$
                 S_B/\beta'+ut(R-1)\le 1-\delta+2(1-\kappa).        \tag{4}
$$
Write $y=C/S$ and
$$
 m=1+pu,\qquad a_0=1-pu+(p-u)R,\qquad d_0=1-pu-(p-u)y.
$$
The logarithmic triangle inequalities give $1/R\le y\le R$.
With $n=m-(p+u)R>0$, summing copy parities gives
$$
 R_{\{i\}}^B=a_0/n,\quad R_{Y\cup U}^B=S d_0/n,\quad
 S_B=S(m-(p+u)y)/n,\quad S'=S(m+(p+u)y)/n.
$$
Use the first two as lower bounds on $\alpha',\beta'$ by
mask monotonicity. Thus
$$
 \frac{S_B}{\beta'}-(1-\delta)
 \le \frac{2u(1+p)(1-y)}{(1+u)d_0},\qquad
 1-\kappa\ge\frac{2p(1+u^2)(R-y)+4pu(Ry-1)}{a_0 d_0}.
$$
Now $S'/\beta'>2$ implies $3p(u+y)>1+uy$, hence $u<3p$
and $t\le4p$. Each of $a_0,d_0$ is at most two since $tR<1$
and $t\ge\max(p,u)$. At least one is at most one.
Thus $ut a_0d_0\le 8up$.

If $y\ge1$, the first bound is nonpositive. In the second
numerator use $1+u^2\ge2u$ to get at least
$4pu(R-1)(1+y)$, proving (4). If $y<1$, we have $p>1/3$.
Split $R-y=(R-1)+(1-y)$. The first part pays for $ut(R-1)$
since $8up\le4p(1+u^2)$. For the second we need only
$$
                  2u(1+p)a_0/(1+u)\le4p .
$$
For $u\le p$ use $u(1+p)/(1+u)\le p$ and $a_0\le2$.
For $u>p$ use $a_0\le1$ and $1+p\le4p$. This proves (4).

Combining the two choices, the cost in these units is at most
$2+2(1-\kappa)\le2(1+\sqrt{1-\kappa})$. The physical allowance
is strictly larger by the [threshold comparison](physical-twins.md#applying-the-lemma).
This supplies the strict saving for both the global and local
claims. $\square$

## Formalization

Written proof without Lean verification. The [exact check](opposite_twins_check.py)
compares 508 copy coefficients and direct signed sums on 576 graph and mask choices,
checks the word bound and the reserve correction on 9,330 words,
and tests the scalar estimates on 14,520 rational choices.
In 3,423 cases the full-diagonal upper bound exceeds two and
the correction in (4) is positive.

```sh
python3 -B Applications/QuantumChannels/algorithms/opposite_twins_check.py
```
