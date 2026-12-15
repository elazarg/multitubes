# Changing one connected component at a time

Choose a vertex $v$. Each time a stabilizer selection contains
$v$, look at the connected component of the selection containing
it. How much can we change the coefficient as a function of
that component? For independent changes in symmetric intervals,
one spectral test gives the exact answer if the background has
product preparations. The construction uses a separate Pauli
product for each component.

On graphs of maximum degree three this gives a simultaneous
freedom in the zero [replica](replica.md). Forbid isolated
selections at any designated sites. Every cycle visiting such
a site can then be kept, dropped or given either sign independently.
A seven-site example shows that degree four already behaves
differently.

## The exact test at one site

Work in squarefree variables on a bipartite graph $G$.
Use either all selections, or the allowed selections of a
fixed replica pattern $a$. In the second case the sites of
odd degree inside the selection $S$ must be precisely $S\cap a$.
Write
$$
 H=\sum_{S\ {\rm allowed}} h_S z_S,\qquad
 F=\frac{\sum_{S\ {\rm allowed}}K_S z_S}{H},\qquad
 h_S=(-1)^{|S|+e(S)} .
$$
Here $e(S)$ counts induced edges. Write subscripts on series
for restrictions to induced graphs, keeping the ambient generators.
Thus the coefficients of $F$ are the dressed squarefree operators
or the dressed replicas. The coefficients $g(U)=[z_U](-\log H)$
are nonnegative by the signed logarithm and the replica formula.

Let $L=G-v$. For each connected allowed $C$ containing $v$,
multiply every numerator term having $C$ as the component at
$v$ by a common real $t_C$. Leave all terms omitting $v$,
and the whole denominator, unchanged. Write $F(t)$ for the result.
Use $B_C=G-N[C]$, deleting the component and its neighbours.
On each support $U$ containing $v$ put
$$
 d_C(U)=[z_{U-C}]\frac{H_{B_C}}{H_L}
 \qquad (C\subseteq U).
$$
This is nonnegative since the logarithm of the quotient keeps
just the terms of $-\log H_L$ reaching outside $B_C$.

**Theorem.** Suppose every coefficient of $F_L$ has a Pauli
product preparation. Fix radii $w_C\ge0$. Then every coefficient
of $F(t)$ has such a preparation for every $|t_C|\le w_C$
if and only if, for every $U$ containing $v$,
$$
                \sum_{C\subseteq U} w_C d_C(U)\le g(U).       \tag{1}
$$
The sums use only the connected allowed components at $v$.
Necessity holds even for positivity under the colour transpose
alone. In fact, testing every support at the single choice
$t_C=-h_C w_C$ and the all-minus label suffices.

**Proof.** Separate the component at $v$ in the denominator.
With $m=[z_v](-\log H)$ we obtain
$$
 m=-\sum_C h_C z_{C-v}\frac{H_{B_C}}{H_L},\qquad
 [z_v]F(t)=mF_L+
     \sum_C t_C K_C z_{C-v}\frac{H_{B_C}}{H_L}F_{B_C}.        \tag{2}
$$
Indeed the remaining selection can use exactly the sites of
$B_C$ and the signs multiply across components. After the colour
transpose the all-minus evaluation takes $K_S$ to $h_S$.
It therefore takes the first product to $m$ and evaluates
$F_{B_C}$ to one in each summand since there are no edges from
$C$ to $B_C$. This proves necessity.

For sufficiency reserve $w_C z_{C-v}H_{B_C}/H_L$ from $m$
for each component, possible coefficientwise by (1). Multiply
the unspent part by $F_L$. In each reserved term use the
same scalar without $w_C$ times
$$
             w_C(F_L-F_{B_C})+(w_C I+t_C K_C)F_{B_C}.
$$
The first difference simply drops coefficients supported on
$B_C$. In the second product $K_C$ acts only outside $B_C$.
The dressed operators from $B_C$ use only computational letters
there, and only at sites outside $C$. These agree with the
possible nonidentity letters of $K_C$ off $C$. Thus one can
condition on the outside computational bits off $C$ and use
the local axes of $K_C$ on $C$. This proves the claim.

For example, if every allowed component at the site has
$h_C=-1$, unit radii work by (2). Conversely, a component
of positive sign already defeats unit radii on its own support,
where $d_C(C)=1$. The unmodified target has a specific sign
at every component, so failure for the whole box does not
settle that target.

The [simultaneous test](component-box.md) removes the common
vertex requirement and applies directly to numerical coherences.

## Removing singleton selections

**Theorem.** Take the zero replica on a bipartite graph of
maximum degree three. Designate any set $D$ of sites. In the
numerator discard selections with a singleton component in
$D$. Assign each induced cycle meeting $D$ any multiplier in
$[-1,1]$. Multiply a selection by the product of the multipliers
of its cycle components meeting $D$. All resulting coefficients
have Pauli product preparations.

**Proof.** Each connected even selection is an isolate or an
induced cycle. Fix $v\in D$. With $d=d_{\{v\}}(U)$, (2) gives
$$
             g(U)=d-\sum_{C\ {\rm cycle}}d_C(U)
$$
where the cycles are in $U$ and contain $v$. Thus (1) with
singleton radius zero and all cycle radii one asks for
$d\le 2g(U)$.

Work on $U$ alone, calling its deletion of $v$ again $L$.
Write $N=N(v)$, $B=L-N$, $y=z/2$, and use the signed
partition polynomial $Z$ for all selections. The two series
whose full coefficients on $L$ are $d$ and $g(U)$ are
$$
        b^2=\left(\frac{Z_B(y)}{Z_L(y)}\right)^2,
        \qquad r=\frac{Z_L((-1)^N y)}{Z_L(y)} .
$$
The first follows from $H=Z(y)^2$, the second by deletion.
For $T\subseteq N$ let $v_T$ be the ratio on $B$ reversing
the signs at sites seeing $T$ oddly. Since $N$ is independent,
$b^{-1}=\sum_{T\subseteq N}(-1)^{|T|}y_T v_T$. The numerator
of $r$ after division by $Z_B(y)$ has the same expansion with
positive signs. Direct multiplication gives
$$
\begin{array}{c|l}
 |N| &[y_N](2r-b^2)\\ \hline
 0&1\\
 1&2v_1\\
 2&2(v_1v_2+v_{12})\\
 3&2(v_1v_{23}+v_2v_{13}+v_3v_{12}-v_{123}).
\end{array}
$$
Every entry is coefficientwise nonnegative since
$v_{123}\le v_1v_{23}$ by the signed logarithm. This
calculation allows an arbitrary background.

Now induct on the number of designated sites. With none use
the [cycle preparation](reconnecting-paths.md). Otherwise
apply the construction in (2) at $v$ with the remaining
modifications already made in $F_L$ and $F_{B_C}$. The
denominator and the costs are unchanged. The second series
is still the restriction of the first, and both have
preparations by induction. This proves the result.

In particular one may require every selected component to
meet a given mask evenly. Take the mask as $D$ and set the
cycle multipliers to zero for odd intersections and one
otherwise. Several such parity requirements can be imposed
at once by using their union for $D$ and testing each cycle
against all masks.

## A sharp trade-off on seven sites

At just one site let $s,t\in[-1,1]$. Let $s$ multiply the singleton and $t$
multiply every cycle through it. The exact region guaranteeing
Pauli preparations on all the graphs of the preceding theorem is
$$
                         |s|+|t-s|\le 1 .                     \tag{3}
$$
Indeed mix the ordinary preparation, with the sign at $v$
reversed by local $Z_v$ if $s<0$, in proportion $|s|$ with
the singleton-deleted preparation in proportion $1-|s|$.
The latter supplies the remaining cycle coefficient $t-s$
after scaling. At $|s|=1$ no remainder is needed.

Conversely a single site forces $|s|\le1$. Add $v$ to
a six-cycle, joining it to the three alternate sites.
Then $g(V)=12$ and $d=24$. Indeed the three sites of $B$
are private to the three pairs of neighbours. Each product
$v_i v_{jk}$ misses the site of the pair $jk$, as does
$v_{123}$. The coefficient of $z_B$ in $v_1v_2v_3$ is
eight. In $[y_N]r$ this product has multiplier twelve,
and converting to $z_N$ divides by eight. The all-minus
evaluation and its flip at $v$ give $12\pm(24s-12t)$.
Thus $|2s-t|\le1$. Since
$|s|+|t-s|=\max(|t|,|2s-t|)$, this is exactly (3)
within the prescribed square.

At degree four take $K_{4,3}$ with $v$ in the three-site side.
Every nontrivial connected even selection is a complete
bipartite graph with both side sizes even. Here $g(V)=40$
and $d=90$ by direct inversion. Dropping the singleton
and reversing all nontrivial components through $v$ yields
all-minus value $2g(V)-d=-10$. Thus the independent freedom
fails even for positivity. This modification concerns the
numerator alone and is not an independently dephased input.

## Formalization

Written proof without Lean formalization. Run
`python3 -B component_price_check.py` with assertions enabled.
The [checker](component_price_check.py) compares the worst
sign evaluation with the cost formula in 9,407 rooted cases
using all patterns and the full squarefree operator on
two-connected bipartite representatives through seven vertices.
It reconstructs 229,608 tables in the signed cycle recurrence
for 3,120 choices of graph and designated set through order
eight, using the ordinary zero replica as the base case.
It also checks both seven-site examples directly.
