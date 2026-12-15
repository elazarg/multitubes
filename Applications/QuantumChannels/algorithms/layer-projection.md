# How much of the first layer can we remove?

Fix a right vertex $j$. Divide the [first sets](first-layer.md)
according to whether they contain $j$. The part omitting $j$
can always be expressed using the smaller squarefree operators.
How much can we subtract and still pass all partial transposes?
Exactly half is safe on every graph. The three-site path already
forbids any larger universal fraction.

We first characterize all fixed weights which work by taking
nonnegative combinations of the squarefree operators. We then
show why the remaining half calls for a different argument.

## A projection that removes a vertex

Use the unnormalized squarefree operators, including $Q_\varnothing=I$,
and dress the generators on each support in the full graph.
Call their nonnegative span the simplex cone. In a table
$\sum_S p_S K_S$ the coordinate at $Q_M$ is
$$
                 a_M=\sum_{S\subseteq V-M} h_S p_{M\cup S},
       \qquad h_S=(-1)^{|S|+e(S)}.
$$
This inverts the reciprocal coefficients by multiplication by $Z_G$.

Use plus labels $x,y$ on the two colours after the colour transpose.
Every real diagonal function has a unique expansion
$$
           \sum_{A\subseteq x} g_A(y+\partial A),\qquad
    g_A(u)=\sum_{B\subseteq u} c(A,B).
$$
Indeed expand first in the membership bits of $x$, translate the
argument in each coefficient and expand again. Here $+$ on sets
is symmetric difference and $\partial$ is odd neighbourhood.
Weighting the first right set multiplies $c(A,B)$ by $w_B$.
On $Q_G$ these coefficients are the first-layer counts multiplied
by $2^{|V|}$. On any induced support only subsets of that support occur.

Let $P_j$ keep just the terms with $j\notin B$. Equivalently set
bit $j$ to zero in the argument of every $g_A$. These commuting
projections have a simple action on stabilizers. For $S$ omitting
$j$ they fix $K_S$ and send
$$
 K_{S\cup\{j\}}\longmapsto
 -\sum_{A\subseteq S\cap N}2^{|A|}
          (-1)^{|S\cap\partial A|}K_{S-A},\qquad N=N_G(j).
$$
Indeed write the spectrum as $u+(-1)^{y_j}v$, with both functions
independent of $y_j$. The projection replaces the second summand
by $v$ evaluated with the ordinary polynomial substitution
$x_i\mapsto-x_i$ on $N$. In the monomial indexed by $A$ this
inserts the required sign $(-1)^{|A\cap N|}$.
Each character $1-2x_i$ there becomes $2-(1-2x_i)$.
Using the colour-transposed sign $h_{S\cup\{j\}}$ and converting
back with $h_{S-A}$ gives the displayed rule.

Put $H=G-j$, $R_T=Z_H(-_T z)/Z_H$, $r=R_N$ and use
$F=\prod_{i\in H}(I+z_iK_i)/Z_H$. Write $\tau_T$ for conjugation
by the Pauli $Z$ string on $T$. Let $F_{o(T)}$ and $F_{e(T)}$
retain monomials whose **variable supports** meet $T$ oddly and
evenly, respectively. These are restrictions on the $z$ indices.
Write $U_A=\partial_H A$. Deleting $j$ gives $[z_j]F_G=(r+K_j)F$.
The rule above yields
$$
\begin{aligned}
 D_j:=P_j[z_j]F_G
 &=rF-\sum_{A\subseteq N}2^{|A|}z_A\tau_{U_A}F\\
 &=2\sum_{A\subseteq N}2^{|A|}z_A R_{U_A} F_{o(U_A)} .
\end{aligned}
$$
Indeed $r=\sum_{A\subseteq N}2^{|A|}z_A R_{U_A}$ by the
alternating expansion on the independent set $N$, and
$\tau_T F=R_T F(-_T z)$. The scalar ratios have nonnegative
coefficients. Hence $P_j$ preserves the simplex cone and its
image uses only supports missing $j$. In particular
$\Pi_M=\prod_{j\in R-M}P_j$ retains $B\subseteq M$ and uses
only supports in $L\cup M$.

## All universal weights in the simplex cone

**Theorem.** Fix a nonempty right index set $R$ and weights $w_B$ with $w_\varnothing\ge0$.
For every nonempty $M\subseteq R$ put
$$
         \alpha_M=\sum_{E\subseteq R-M}(-1)^{|E|} w_{M\cup E}.
$$
The following three conditions are equivalent.

1. Every such $\alpha_M$ is nonnegative.
2. The weighted $Q_G$ belongs to the simplex cone for every bipartite graph with right side $R$.
3. The weighted thermal table belongs to that cone at every positive singular colour threshold on every connected such graph with an edge.

These conditions also characterize preservation of the whole
simplex cone.

By inversion the weighting map is $\sum_M\alpha_M\Pi_M$, including
the empty mask. On any $Q_T$ meeting $R$ the empty first right set
vanishes, so $\Pi_\varnothing Q_T=0$. On the other generators of
the cone the map acts as $w_\varnothing I$. This proves sufficiency
even when $\alpha_\varnothing$ is negative. Thermal inputs passing
the colour test belong to this cone by the simplex expansion.

For necessity fix $j\in M$ and write $C=M-\{j\}$, $D=R-M$.
Leave $C$ isolated. Give each $k\in D$ a distinct left site
$i_k$ and form the paths $j,i_k,k$. On this subdivided star
$$
                 P_k Q_G=4 Q_{V-\{i_k,k\}}.
$$
In the projection formula only $A=\{i_k\}$ contributes.
The remaining support must contain $j$ and so the ratio
$R_{\{j\}}$ can supply only its constant term.
Consequently the coordinate at $Q_M$ of the weighted table is
$4^{|D|}\alpha_M$. A projection missing any site in $M$ cannot
contribute, and retaining any arm in full leaves a different
simplex generator.

For the thermal calculation write $a_k=t_{i_k}$, $b_k=t_k$ and
$$
 Z_k=1-a_k-b_k-a_kb_k,\qquad Z_k^*=1+a_k-b_k+a_kb_k .
$$
Choose $0<b_k<1$, $0<a_k<(1-b_k)/(1+b_k)$ and coherences in
$(0,1)$ on $C$. Put $t_j=\prod_k Z_k/Z_k^*$. This is the
threshold by deletion of $j$. To realize this calculation on
connected graphs add a left site adjacent to every right site
with coherence tending to zero. Off $j$ the pass is strict, so
the deletion ratio for $t_j$ continues to give positive singular
passes. In the limit the unused site occurs in no selected word.
This also handles $D=\varnothing$, where $t_j$ tends to one.

Write $t_M=\prod_{s\in M}t_s$. For $\Pi_{M\cup U}$, $U\subseteq D$,
the coordinate at $Q_M$ is
$$
        t_M\prod_{k\in U}Z_k\prod_{k\in D-U}(Z_k+4a_k b_k).
$$
Indeed retaining $k$ uses the ordinary edge sum. On words
selecting $j$ the projection at $k$ changes the edge factor to
$(1-b_k)(1+a_k K_{i_k})+2a_k b_k$ by the stabilizer rule.
The coordinate formula evaluates $K_{i_k}$ at $-1$.
Summing with the inversion weights gives
$$
 a_M=t_M\sum_{E\subseteq D}w_{M\cup E}
        \prod_{k\in E}(-4a_k b_k)
        \prod_{k\in D-E}(Z_k+4a_k b_k).
$$
Divide by $t_M$ before letting each $Z_k$ tend to zero with
$b_k$ fixed. The limit is $\alpha_M\prod_k4a_k b_k$ with the
limiting positive $a_k$. This proves necessity.

In particular a sum of universally admissible weights equal to
one on every nonempty first set can only split that part in
constant proportions. The all-ones weighting has exactly one
nonzero inversion coefficient on nonempty masks, at $R$.

## What all partial transposes still force

**Proposition.** For either family of inputs in the theorem, if every
weighted table passes every partial transpose, then
$$
                       |\alpha_M|\le w_M \qquad(M\ne\varnothing).
$$

Use the same graph. For the thermal case take the limit $t_c\to1$
on $C$ after removing the extra left site. Only first sets
containing $C$ survive. Denote the weighted colour spectrum by
$p(x,y)$ and consider at $x=\varnothing$ the labels $C$ and $M$.
Transposing $j$ once more preserves the sum of this pair. Its
difference, in the order $M$ minus $C$, becomes
$$
      p(N_G(j),M)-p(N_G(j),C)=2^{1+|C|} a_M .
$$
Indeed the difference picks words selecting $j$. The extra
transpose changes their signs by the parity on its neighbours,
cancelling the incident edges in $h$. Each isolate supplies
$I+K_c$ and contributes two at its plus label. What remains
is exactly the coordinate formula.

For the squarefree input the sum is $2^{1+|C|}4^{|D|}w_M$.
At the first label all isolates are forced but $j$ is absent
from the first set. This leaves a nonempty support with no
sign reversal.
At the second label the only contributing first set is $M$.
All inner sites must then be selected at the next step, since
omitting one strands its outer leaf. The leaves follow, giving
one ordered partition. Comparing sum and absolute difference
proves the bound.

For the thermal input the sum is $2^{1+|C|}t_j w_M\prod_k Z_k^*$.
The $C$ contribution vanishes by singularity and the $M$
contribution follows by sign reversal on the inner sites.
Divide the comparison by $2^{1+|C|}t_j\prod_k Z_k^*$ and use
the formula for $a_M$. First let $Z_k$ decrease to zero, then
$b_k$ increase to one. The ratios $4a_k b_k/Z_k^*$ tend to one,
giving the same bound.

On the five-site path give singletons weight one, the two
pairs containing the middle site weight two, the end pair
weight one and the triple weight zero. Every star inequality
holds, yet $\alpha_{\{j\}}=-3$ at the middle site. This also
gives a violation at strictly positive physical thresholds by
continuity.

## The sharp half

**Theorem.** The map $I-P_j/2$ sends the simplex cone into the
cone of operators positive under every partial transpose.
The fraction $1/2$ is optimal even at positive thermal thresholds.

It suffices to work on a support containing $j$. We must test
the coefficients of
$$
    (r+K_j)F-D_j/2
     =\sum_{A\subseteq N}2^{|A|}z_A R_{U_A} F_{e(U_A)}+K_j F.
$$
Fix any cut, let $D$ be its crossing graph on $H$ and let
$T\subseteq N$ be the crossing neighbours of $j$. At any label
put $q=Z_D(\sigma z)/Z_H$, using the signs of that label.
The last summand has eigenvalue up to sign
$$
 \frac{Z_D((-_T\sigma)z)}{Z_H}
 =\sum_{A\subseteq T}2^{|A|}z_A\sigma_A
             \frac{Z_D((-_{\partial_D A}\sigma)z)}{Z_H},
 \qquad \sigma_A=\prod_{i\in A}\sigma_i.
$$
This is the independent-set sign expansion in the numerator.
The crucial inclusion is $\partial_D A\subseteq U_A$.
All vertices of $A$ are across the cut from $j$, so any site
in $H$ retains either all or none of its edges to $A$.

The [signed comparison](odd-parity.md) on the independent set
$U_A$ bounds the last ratio coefficientwise by
$R_{U_A} q|_{z_{U_A}=0}$. The sign changes disappear in the
restriction. This is at most $R_{U_A} q_{e(U_A)}$ since all
coefficients of $q$ are nonnegative. For empty $U_A$ the
comparison is equality. Thus every summand is paid for by the
corresponding diagonal summand, and the remaining diagonal
summands are nonnegative. This proves the assertion.

On a star with two right leaves one being $j$, subtracting
$\lambda P_j$ gives weight one to the pair and $1-\lambda$
to the other singleton. The star test requires
$1\le2(1-\lambda)$, proving sharpness. The half remainder
itself fails the universal simplex test since its inversion
coefficient at the other singleton is $-1/2$.

## Deleting several vertices

For $k$ distinct right vertices let $P^{(i)}$ be the product of
the first $i$ projections in any order, starting at $I$. Then
$$
 I-2^{-k}P^{(k)}=
    \sum_{i=1}^k 2^{1-i}(I-P_{j_i}/2)P^{(i-1)} .
$$
Each summand sends the simplex cone to operators positive on
all cuts. The factor $2^{-k}$ is best possible uniformly over
graphs, even at positive thresholds of connected graphs.

In fact take a nonempty set $M$ of surviving right sites and
partition the deleted sites into $l\le |M|$ nonempty parts
$D_1,\ldots,D_l$. Every weighting passing all cuts universally
must satisfy
$$
         \sum_{J\subseteq \{1,\ldots,l\}}(-1/2)^{|J|}
             w_{M\cup\bigcup_{i\in J}D_i}\ge0 .
$$
Use $l$ disjoint stars, each with a left centre, a different
distinguished leaf in $M$ and the extra leaves $D_i$. Leave
the rest of $M$ isolated. The first-set expansion factors
over components before weighting. At each star transpose the
distinguished leaf once more and use the label with just that
leaf plus. Its row on first sets, up to a positive factor,
is one at the distinguished singleton and $-1/2$ at the full
set, zero elsewhere. Isolated plus labels force the other
sites of $M$. Taking the product gives the inequality.

For thermal inputs use the star threshold calculation on
each component. After positive rescaling the same two entries
are obtained in the limit of distinguished coherence zero
and other leaf coherences one. Take isolate coherences to one.
To justify using simultaneous thresholds, first keep all
coherences interior and approach the thresholds on all but
one star from the strict side. At each such choice a new left
vertex touching all right sites connects the graph. Give it
coherence tending to zero, adjusting the first centre by
deletion as before. The graph off that centre passes strictly
at zero added coherence. Taking these limits in order proves
the inequality on the product of thresholds.

Finally take $l=k$ and singleton parts, with $|M|=k$.
For $I-\lambda P^{(k)}$ only the empty choice of $J$ changes
its weight from one. The inequality reads $2^{-k}-\lambda\ge0$.

## A related test at a marked site

Mark $f$ and reset $H=G-f$, $N=N_G(f)$, $r=R_N$ with $F$ on $H$.
Keep only the part of the diagonal even in the neighbour variables.
The resulting operator is
$$
    E_f=[z_H]\left(r F_{e(N)}+K_f F\right),\qquad
        r F_{e(N)}=\tfrac12(rF+\tau_N F).
$$
It passes every partial transpose. Indeed the [marked comparison](odd-parity.md)
already proves this with $F_{e(N)}$ replaced by $F|_{z_N=0}$.
The difference uses nonnegative multiples of smaller squarefree
operators. The same holds for $Q_G-E_f$. Thus preparing $E_f$
at one site per graph would suffice for the induction.

For the connection to the first layer attach a leaf $j$ at $f$,
writing $K_f$ now for the enlarged generator. The half remainder
on the enlarged graph is
$$
 [z_H]\left((r F_{e(N)}+K_f F)
        +(r F_{e(N)}+K_f K_j F)+r(1+K_j)F\right).
$$
Indeed extracting the edge gives $(3r+K_f+K_fK_j+rK_j)F$
and the subtracted half is $rF-\tau_N F$. The first term is
the dressed $E_f$. The second is obtained by local rotations
sending $X_f$ to $Y_f$ while fixing $Z_f$, and $Z_j$ to $Y_j$,
since $K_fK_j=Y_f Y_j Z_N$ with $Z_N$ here a Pauli string.
The last term uses the preparations on $H$ with $f$ in the
computational basis, which fixes the sign of $X_j$ in $K_j$.

## The cost of keeping even supports

**Proposition.** Suppose all induced squarefree operators on $H$
have product preparations. For masks $A,D$ on the neighbour
colour with $A+D=N$, put $p=|A-D|$ where subtraction denotes
ordinary set difference. Then coefficientwise
$$
     \tau_A(r F_{e(N)})\ \le_{\rm sep}\
           2^{\max(0,p-1)} R_A R_D F .
$$
This holds also in the Pauli product order given Pauli preparations.
The factor is sharp for every $p$.

Indeed the left hand side equals $(r\tau_A F+\tau_D F)/2$.
Using $\tau_T F=R_T F(-_T z)$ and discarding signs gives the
upper bound $(r R_A+R_D)F/2$. For $p=0$ use $R_N\le R_D$
and $R_A\ge1$. For $p>0$ we claim
$$
                     r R_A+R_D\le 2^p R_A R_D .
$$
Slice $R_A$ by exact intersection $J$ with $P=A-D$.
The [slice inequality](diagonal-weights.md) gives
$r R_A[J]\le R_A R_D$ for each of the $2^p$ slices.
For $J=P$ the slack covers the additional $R_D$.

To see this delete $i\in P$, denoting smaller ratios by primes.
Put $s=R'_{N_H(i)}$ and $s_T=s(-_T z)$. The slice has zero
constant in $z_i$. Its contribution linear in $z_i$ is at most
$R'_A R'_D(s+s_A)$ by the smaller slice inequality. Indeed
$i$ must come from $R_A[P]$, whose multiplier is $s+s_A$.
The target $R_A R_D$ has constant $R'_A R'_D$ and multiplier
$2s+s_A-s_D$. Thus the difference dominates
$R'_D(1+z_i(s-s_D))=R_D$ as required.

On edgeless $H=N$ with $A,D$ disjoint, evaluate the full
coefficient in the all-minus $X$ word. The target before its
factor gives $2^{|N|}$. In the shifted diagonal every even
subset of $A$ contributes that amount, and no other subset
contributes. This proves sharpness.

This calculation singles out degrees four and five. If $E_f$
has a Pauli preparation, average it with its conjugate by
$K_f$ and add the omitted diagonal using computational products
at $f$. The part of the $f=0$ block coming from products with
$X$ or $Y$ at $f$ is then invariant under $\tau_N$ and bounded
by the full coefficient of $r F_{e(N)}$. The same preparation
therefore works for every split with the cheaper of the two
prices. Through degree five one private side has size at most
two, giving a factor of at most two.

In particular the [three-site induction](three-extra.md) would
extend to at most four right sites of degree above two if $E_f$
has a Pauli preparation at each left site of degree four whose
neighbours all have degree at least three in that class. Indeed
a right leaf or a right site of degree two allows the same
induction step, using the factor of two on smaller graphs.
With no such right site, drop isolates and apply the
[four-terminal theorem](squarefree-four.md). Every left site
still needing the simultaneous bound now either meets the new
hypothesis or has degree at most three and can use the old
comparison.

For five exceptional right sites the same argument would require
the tests at degrees four and five and one more base case.
After dropping isolates and handling low right degrees, any tested left site
already gives a preparation of $Q_G$. Thus it suffices to certify the squarefree operators
with five right sites and all left degrees at most three.
The independent-noise theorem on five terminals alone does
not supply this squarefree statement for repeated neighbourhoods.

When a single right site survives, the [singleton theorem](singleton-budget.md)
gives a uniform half for partial transposes. On a family of
trees the exact separable fraction tends to zero.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B layer_projection_check.py` and, with SciPy installed,
`python3 -B half_products_check.py` with assertions enabled.
The [spectral checker](layer_projection_check.py) uses the direct
first-layer expansion on all 1,290 labelled bipartite graphs
through six vertices with both colours nonempty. It checks
10,242 nontrivial choices of deleted set and 222,824 cut spectra
for the two remainders together. It also checks the two-label
calculation per first set on subdivided stars through four arms
with zero or one isolate, using integer and rational data.

The [product checker](half_products_check.py) tests both operators
at every mark of every two-connected bipartite block on four
through eight sites. It suffices to keep one vertex per distinct
neighbourhood in each representative, since exchanging twins
preserves the graph. For each of the 320 retained marks a linear
program proposes columns. Rational elimination reconstructs
nonnegative weights and the checker verifies common local axes,
the group characters and exact equality in every coefficient.
The same program checks 4,194,304 scalar price comparisons on
all labelled backgrounds with four contact sites and two
opposite sites, including overlapping masks.
