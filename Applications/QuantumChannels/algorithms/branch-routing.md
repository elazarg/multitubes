# The exact number of product orbits outside the Pauli axes

**Theorem.** For every $k\ge2$ the marked operator $C_k$ on
[parallel paths](branch-parity.md) is fully separable. The minimum
number of stabilizer orbits of products outside the Pauli axes in
a preparation, allowing any number of Pauli products, is
$2^{k-1}-1$. For each nonempty even set of branches one may choose
the two special branches independently and arbitrarily.

The same separability conclusion holds for the odd operator after
adding a leaf at the mark by the [two conditional blocks](odd-parity.md).
The theorem concerns the stronger sufficient test used in the
proposed induction for unrestricted bipartite graphs.

## Three steps

Use the four products for $C_k$ and the [lower bound](branch-parity.md).
The construction has three steps. First subtract one tilted orbit
per forced coefficient. Next pair terms containing $A$ so as to
eliminate them all. Finally treat each remaining group containing
$P$ by reading off its values in a commuting product basis.
The last step needs two inequalities, one for each group and
one for the total diagonal.

Write $U_B=\prod_{i\in B}U_i$ and similarly for $W_D$. Set
$X_{B,D}=AP U_B W_D$. The initial coefficient of this string
is $3^{k-|B\cup D|}$. Its colour sign is
$h(X_{B,D})=-(-1)^{|B\cap D|}$.

For each nonempty even $D$ of size $d$, choose a pair $I=\{i,j\}$
in $D$, and set $L=D-I$. Subtract the padded tilted product with
identity coefficient $12\cdot3^{k-d}$. After factoring out
$3^{k-d}$, its full expansion is
$$
\begin{aligned}
 &12+4W_I-3X_{L,D}+X_{D,D}\\
 &+\sum_{p\in I}\left(
  3X_{D-p,D}-4A U_{D-p}W_p
  -6P W_{D-p}+2P U_q W_{D-p}\right),\qquad \{q\}=I-p .
\end{aligned}
$$
Indeed in the six-site table each additional $+X$ branch selects
the $b$ bit exactly when $A$ is present and the $x$ bit exactly
when $P$ is present. The even number of added branches preserves
the endpoint axes and the sign. A $+Z$ branch selects neither bit.
In particular the coefficient at $X_{D,D}$ is now zero.

## Eliminating the terms containing A

First take $D$ empty. All $X_{B,\varnothing}$ have negative colour
sign and positive coefficient. Use single columns $1+X_{B,\varnothing}$,
costing $4^k$ in total on the diagonal.

For nonempty $D$ of size $d$ write $T=B\cap D$, $E=B-D$. Choose an odd set
$Q$ with $T\subseteq Q\subseteq D\cup E$. Pair $X=X_{B,D}$ with
$$
 Y=A U_Q W_{D\triangle Q},\qquad
 Z=XY=P U_{B\triangle Q} W_Q .
$$
They commute site by site. At the endpoints this uses odd $|Q|$.
On a branch the two tests in binary membership bits are
$b(d+q)=q(1+d)$ and $d(1+q)=(d+q)(1+b)$. Both follow from the
inclusions. Thus $h(Y)=h(X)h(Z)$ by taking the colour transpose.

Let $c$ be the part of the coefficient of $X$ assigned to this
$Q$. Take the Pauli product column
$$
 |c|(1+\operatorname{sgn}(c)X)(1-h(Z)Z).
$$
It contributes $c$ at $X$, $-c h(Z)$ at $Y$ and $-|c|h(Z)$ at
$Z$. In particular the signed contributions at $X,Y$ cancel.
We assign the coefficients as follows.

* For odd $d$ take $Q=D$.
* For even $d$ and nonempty $E$ take $Q=D\cup\{j\}$, splitting
  equally over $j\in E$.
* For even $d$ and empty $E$ put $M=D-T$. The case $M=\varnothing$
  has already disappeared. Take $Q=D-p$ with $p$ uniform in $M$,
  with one correction. If $M$ is a pair meeting $I$ in just one
  site, move probability $1/(2d)$ from that site to the other.

To check the $Y$ coefficients, fix $D,E$ and sum over $T\subseteq D$.
In the first two cases the assignments are independent of $T$
and the signed sum vanishes by alternating signs. In the last
case work in units $3^{k-d}$. Before the tilt the signed sum is
zero. Omitting $T=D$ leaves $+1$, hence $1/d$ per omitted site
$p$ by symmetry with the uniform rule. The two terms $T=D-p$
for $p\in I$ each lose 3 in signed weight. The term $T=L$ loses
another 3, shared equally between the two sites. Each mixed pair
$M$ in the correction has signed weight $-1$. Thus an ordinary
site ends with $1/d-2/(2d)=0$, and either special site ends with
$$
 1/d-3-3/2+(d-2)/(2d)=-4 .
$$
The columns therefore supply signed weight $+4$ at $Y$ for
$Q=D-p$ with $p\in I$. Its colour sign is positive, so this is
exactly what the subtraction requires. This removes every term
containing $A$.

## Preparing the remaining groups

The remainder has the form
$$
 J(W)+\sum_{H\subseteq R\subseteq[k]}P U_R W_H
                         g_{R,H}(W_{[k]-R}).
$$
Here the argument denotes a list of variables outside $R$.
Every $W_i$ outside $R$ commutes locally with the displayed
string. Therefore it suffices for every sign word $w$ to show
$$
 g_{R,H}(w)\ge0,\qquad J(w)\ge\sum_{R,H}g_{R,H}(w).
$$
Indeed take $(1+P U_R W_H)g_{R,H}$ in its product basis and
prepare the unused diagonal in the common basis of the $W_i$.

Fix $R,H$ and put $m=k-|R|$. Initially the polynomial is
$$
 3^{|R-H|}\prod_{i\notin R}(9+w_i)\ge8^m .
$$
Bound the change at the monomial $W_F$ for $F$ outside $R$,
$t=|F|$. Every change has $|H|+t$ odd. For a paired column,
$Q=H\cup F$, $B=(R-H)\cup F$. The total absolute change is at most
$$
 \left(1+t+\tfrac83(m-t)\right)3^{m-t}.
$$
Here are the contributions.

* For $Q=D$ there is one possible $D$. For $Q=D\cup\{j\}$
  there are at most $t$ choices since $j\in F$. Each costs
  at most $3^{m-t}$.
* For $Q=D-p$ we have $p\notin R\cup F$, $B=F$, and the unit
  is $3^{m-t-1}$. Each of the $m-t$ choices costs at most two
  units. Indeed a singleton $M$ gives magnitude at most two,
  the special pair $M=I$ has magnitude four split equally,
  and all other terms have magnitude one.
* The direct tilted subtraction at $P$ uses the same missing
  site $p$ and costs at most six units per choice, or at most
  two when $H$ is nonempty.

Summing over $F$ without the parity restriction gives
$(1+9m/4)4^m\le8^m$ for $m\ge3$ and for $m=0$. At $m=2$ the
even and odd totals are at most 60 and 28. At $m=1$ the odd total is
two, and for $t=0$ the nonempty $H$ refinement gives $3+2+2=7$.
This proves the first inequality.

## The diagonal inequality

Let $p$ now count plus signs in $w$. Before the paired columns
and the tilted products, but after the $4^k$ single columns,
the available difference is
$$
 \prod_i(14+2w_i)-\prod_i(13+w_i)+\prod_i(6+2w_i)-4^k
 \ \ge\ p(2\cdot12^{k-1}+4\cdot4^{k-1}).
$$
The second product sums the initial group costs. Expand in
the indicators of plus signs to get the bound.

Each paired column reduces the difference by
$|c|(1-(-1)^{|F|}w_F)$, where $w_F$ denotes the product of signs.
Indeed $h(Z)=-(-1)^{|F|}$. This loss is at most $2|c|$ per plus
site in $F\subseteq B$. Using the original magnitudes, summing
over $B$ containing a given site and all $D$ costs at most
$4\cdot6^{k-1}$ per plus site. The given site has two choices
for its membership in $D$, each of weight one.

For each even $D$ containing that site, work again in units
$3^{k-d}$. The changes in magnitudes add at most ten to this
bound. Each of the two $D-p$ terms grows by one in magnitude
and the $L$ term grows by three. For $d=2$ the $L$ term has
empty $B$ and only one of the other two terms contains the site,
so the extra cost is at most two.

The direct loss from the tilted product in these units is
$$
 12+4w_i w_j+\big(6(w_i+w_j)-4\big)w_L .
$$
It vanishes at all minus on $D$ and is at most 32 otherwise.
For $d=2$ it costs at most twelve per plus sign, since the
values for one and two plus signs are 4 and 24. The total units
on even sets containing a fixed site are
$$
 M_k=(4^{k-1}-2^{k-1})/2.
$$
Thus for $k=2,3$ the total loss per plus site is at most
$4\cdot6^{k-1}+14M_k$, respectively 38 and 228, within the
allowances 40 and 352. For $k\ge4$ it is at most
$$
 4\cdot6^{k-1}+42M_k\le 2\cdot12^{k-1},
$$
since $4/2^{k-1}+21/3^{k-1}\le2$. This finishes the construction
with one tilted orbit per nonempty even set.

The [shared-vertex example](shared-branches.md) shows why the
internal disjointness matters. Replacing each $b_i$ by two
copies can make the marked operator entangled.

## Formalization

Written proof without Lean formalization. Run
`python3 -B branch_routing_check.py` with assertions enabled.
The [checker](branch_routing_check.py) starts from direct squarefree
division and evaluates the actual Bloch products by signs and
squared magnitudes. On one through six branches it checks 21,840
coefficients, 7,282 paired columns and 55,986 group evaluations
using integer and rational arithmetic. It checks all diagonal
differences on sign words without a linear program.
