# Deleting one vertex to reach an outerplanar graph

**Theorem.** Suppose $G$ is bipartite and $G-f$ is outerplanar.
Then every induced subgraph has a squarefree Pauli certificate.
Moreover the [simultaneous bounds](incidence-split.md) (4) hold at
$f$, with factor one.

Thus the colour partial transpose decides full separability under independent
phase flips if each block becomes outerplanar on deleting one vertex.
The local equivalence at connected positive singular thresholds follows too.
This includes every bipartite subdivision of a wheel. Removing the centre
leaves a cycle with pendant paths, regardless of the colours of the junctions.
More generally the remaining graph can be any cactus, or a polygon
dissected by noncrossing chords, subject only to bipartiteness.

A new difficulty arises even on a polygon. The marked vertex $f$ can
see an entire colour, with every neighbour of degree three. The
[incidence proof](incidence-split.md) then has nowhere to start.
We show how to shorten a path **away from the mark** while preserving
the same bound. The crucial sign is the one picked up by a term
that uses $f$ when we copy the diagonal of a different qubit.

## The local configuration

Use the [path reduction](path-reduction.md) at a degree-two vertex
$v$ of the same colour as $f$, with neighbours $a,b$. In $G-f$ let
$a$ have just one other neighbour $w$. Write
$$
 B=G-\{f,v,a,b\},\qquad A=\{w\},\qquad D=N_G(b)\cap B,
$$
where intersection with a graph means intersection with its vertex set.
Let $\alpha,\beta$ indicate the edges $fa,fb$. We need only
$$
           \alpha=0\quad\text{or}\quad\beta=1
                       \quad\text{or}\quad w\in D.              \tag{8}
$$
Assume the smaller graphs in the reduction have certificates and
satisfy (4) at $f$ whenever it is present. We prove both conclusions
for the full coefficient of $G$. In this application we reserve
$f$ for the mark throughout, even after merging $a,b$.

Before erasing $f$, the path background is $B+f$ with contacts
$\bar A,\bar D$ obtained by restoring $f$ according to $\alpha,\beta$.
By (8), $|\bar A\setminus\bar D|\le1$. Thus the
[mask comparison](three-extra.md) (6) gives $2\bar r\bar s\ge\bar c\bar r$,
where bars denote the corresponding ratios on $B+f$.
We can use the original path preparation, copying the whole diagonal.
In its positive sector, relative to each background word, use the
following specific preparation for the difference after copying,
with $\bar F=F_{B+f}$.
$$
 (2\bar r\bar s-\bar c\bar r)\bar F
 +\bar c\bar r\big(\bar F-\bar F(-_{\bar A}z)\big).          \tag{9}
$$
The second bracket takes twice the terms odd on $\bar A$.
Both summands use the inductive preparation on $B+f$.

## The target after erasing the mark

Put $L=G-f$ and work on $B$ with $r=R_A,s=R_D,c=R_{A+D}$.
Use $P,U,V,F_0$ as in the path proof, now on $L$.
The two masks $T,N_G(f)+T$ restrict to $J,K$ on $B$.
Write $i,j$ for their two bits at $a$, and $t,u$ for those at $b$.
Thus $i\oplus j=\alpha$ and $t\oplus u=\beta$.
Set $X=R_J R_K$. In the product of ratios on $L-v$ let
$l,m$ be the coefficients of $z_a,z_b$ respectively. In the
corresponding product after merging $a,b$ let $Y$ be the coefficient
of the merged variable, using the bits $i\oplus t,j\oplus u$.

Explicitly, write $l_1=R_J(r-(-1)^i r(-_J z))$ and use
$K,j$ for $l_2$. Define $m_1,m_2$ with $s,t,u$ in place of
$r,i,j$, and $Y_1,Y_2$ with $c,i\oplus t,j\oplus u$.
Then $l=l_1 R_K+l_2 R_J$, and likewise for $m,Y$. Put
$$
 M=l_1m_2+l_2m_1,\qquad S=sl+rm+M .
$$
These series are nonnegative. The two ratios on $L$ multiply to
$$
 X+z_a l+z_b m+z_a z_b(S-Y)
       +z_v(2z_a l+2z_b m+4z_a z_b S).                       \tag{10}
$$
Indeed the mixed coefficient of the first ratio on $L-v$ is
$sl_1+rm_1-Y_1$, by multiplication by the denominator
$1-z_a r-z_b s+z_a z_b c$. Restoring $v$ adds to a ratio $g$
the term $z_v R_{\{a,b\}}^{L-v}(g-g(-_{\{a,b\}}z))$.
This gives (10).

## What the preparation costs

Compare the shifted transverse cost with the coefficient of $z_a z_b z_v$
in (10) times $F_L$. All bounds below are in the Pauli product cone.
In computing the cost, a scalar multiplier supplying $z_f$ contributes
nothing, since the missing site is then computational. Hence in scalar
multipliers we simply erase $f$.

The first group in the path proof costs at most twice the coefficient
of $z_a z_b$ in the product of the two ratios and $F_{L-v}$ on $L-v$,
dressed by the bit of $v$. The two rotations and their originals cost
at most
$$
 \big(s[X(2r+U+PU)+2l]+r[X(2s+V+PV)+2m]\big)F_0 .
$$
These follow from (4) on the smaller graphs, since the rotations
leave the axes at $f$ alone and commute with the mask shifts on the
rotated operators. Subtract both bounds. Besides $X$ times (3)
in the path proof the target still contains
$$
 \big(l(5s+V+sP+PV)+m(5r+U+rP+PU)+(S-Y)(P-1)+4M\big)F_0 .
$$
Set aside the nonnegative terms $l(2s+V+PV)F_0$ and
$m(2r+U+PU)F_0$, prepared by the same rotations on the smaller
graphs. The extra allowance beyond $X$ times (3) is now $2(Y+M)F_0$
on $P=-1$ and $4SF_0$ on $P=1$.

For the last group apply (4) at $f$ on the merged graph.
The shift there has bit $i\oplus t$ because the logical flip
reverses both physical bits. The lift acts away from $f$ and
preserves product mixtures, so we may lift the bound itself.
On $P=-1$ it gives $X$ times that sector of (3) plus $2YF_0$.
On $P=1$ it copies $2(cX+Y)\tau_A F_B$ relative to the computational
word, including the factor two of (3). To this add the cost of (9),
bounded in the same coordinates by
$$
 2(2rs-cr)X F_B+
 2cr\big(X F_B-(-1)^\alpha (X F_B)(-_A z)\big).
$$
Indeed the parity selector in (9) acts on the entire bound for
the cost of $\bar F$. Its $z_f$ already contributes parity $\alpha$.
Using $rF_B(-_A z)=\tau_A F_B$, the sum is the positive sector of
$X$ times (3) plus $2W\tau_A F_B$, where
$$
 W=Y+c\big(X-(-1)^\alpha X(-_A z)\big)\ge0.
$$
It remains to show
$$
                         2S\ge rW.                              \tag{11}
$$
Indeed $\tau_A F_B\le_P rF_B$. All mask bounds then hold on
one preparation. Averaging with its conjugate by $K_f$ exchanges
the two masks and gives the invariance in (4).

## Checking the sign by parity

On $B-w$ put $s_0=R_{D-\{w\}}$, $h=R_{N_B(w)}$ and $X_0=R_J R_K$.
Put $d=2z_w h$ and split it as $d_e+d_o$ by even and odd parity on
$D$, including $w$ itself. The logarithm terms containing $w$ in
$-\log Z_B$ are $z_w h$ by deletion. Consequently
$$
 r=1+d,\qquad s=s_0(1+d_o),\qquad c=s_0(1+d_e),\qquad
 X=X_0(1+O_J d+O_K d),
$$
where $O$ selects odd parity. We give a six-bit calculation for
$(2S-rW)/2$, factoring out $X_0$.

For a monomial of $s_0$ let $x,y$ be its parities on $J,K$ added
modulo two to $t,u$ respectively. For a monomial of $d$ let $p,q$
be its parities on $J,K$ added to $i,j$. Define
$$
\begin{aligned}
 B_0&=2(i+j+x+y)+4(iy+jx)-(i\oplus x)-(j\oplus y),\\
 B_1&=2(p+q+x+y)+4(py+qx)-(i\oplus x)-(j\oplus y),\\
 C_0&=((p\oplus i)+(q\oplus j))(B_0-1+\alpha).
\end{aligned}
$$
The weights multiplying the indicated monomial products are
$$
\begin{array}{c|l}
 s_0 & B_0-\alpha\\
 s_0 d_e & B_1-(p\oplus x)-(q\oplus y)-2\alpha+C_0\\
 s_0 d_o & B_1+2(i+j)+2(1+2j)(p\oplus i\oplus x)
              +2(1+2i)(q\oplus j\oplus y)-\alpha+C_0 .
\end{array}
$$
For example $l_1/R_J$ weights the constant by $2i$ and a term of
$d$ by $2p$. In $m_1/R_J$ the weights on $s_0,s_0 d_o$ are
$2x,2(p\oplus i\oplus x)$. Substitution gives the table, with
$C_0$ accounting for the terms of $X$ containing $w$, whose sign
reverses in $X(-_A z)$.

Substituting the 64 binary words $(i,j,x,y,p,q)$ gives the following
bounds. The first row is nonnegative. If $\alpha=0$ both other rows
are nonnegative too. If $\alpha=1$ the second row is at least
$-2(-1)^{x+y}$ and the last is at least two.
There are two ways to sum the possibly negative row.

* If $\beta=1$, the second row contributes at least
  $2X_0 s_0(-_{J+K}z)d_e\ge0$. Indeed $x+y$ has the opposite
  parity to the monomial on $J+K$. In the logarithm of
  $X_0 s_0(-_{J+K}z)$ any negative contribution from $s_0$ is
  offset by a term from $R_J$ or $R_K$.
* Otherwise (8) gives $w\in D$. Together the last two rows
  contribute at least $2X_0s_0(d_o-d_e)=4z_w X_0 s_0 h(-_{D-\{w\}}z)\ge0$,
  by the same logarithm comparison.

This proves (11) and the local step.

## Finding the path

Induct on the number of vertices. Deletion preserves the hypothesis,
so the full coefficient suffices. Without $f$ the graph is outerplanar
and we can mark any remaining vertex. Isolates factor out.
A leaf at $f$ or a degree-two neighbour of $f$ gives the
[incidence step](incidence-split.md). After merging at a degree-two neighbour,
deleting the new mark leaves a subgraph of $G-f$.

Any leaf $k$ distinct from and nonadjacent to the mark can be
glued back at its parent $g$ using the edge preparation. Write $X'$ for the two ratios multiplied
on $L-k$. At full degree gluing their target to the edge gives
$X'F_L$ at that degree. Indeed a term of $X'$ omitting $g$ uses
the ordinary gluing identity. If the term contains $g$, the remaining
operator is diagonal there, so gluing just multiplies it by $3+K_k^L$,
as required when $g$ is omitted from the quotient coefficient.
The shift at $g$ can be made on the original factor of the gluing.
If $k$ is absent from both masks, the new ratio product dominates
$X'$ by positivity. If present in both, each ratio $a$ becomes
$a+z_k(ar'+p)$ with $r'=R_{\{g\}}^{L-k}$ and $p\ge0$ by deletion.
Their product dominates $X'(1+2z_k r')=X'R_{\{k\}}^L$, paying
for the extra shift by sign comparison. This proves the leaf step.

Every leaf of $L$ either sees $f$ in $G$ or is still a leaf.
Thus we may assume $L$ has minimum degree at least two. Choose a
leaf block in one component. It is a polygon with noncrossing chords
and at most one vertex meeting the rest. Indeed in a two-connected
outerplane drawing the boundary walk of the unbounded face is a
simple cycle containing every vertex. The chords cut the polygon
into faces whose adjacency graph across chords is a tree, since
each new chord splits one face in two. If there are chords, choose
a leaf face whose boundary arc away from its chord avoids the
attachment vertex in its interior. At least two such leaf faces
exist before excluding the attachment, and their arc interiors
are disjoint. With no chords choose any boundary edge as base,
incident to the attachment if present.

The arc opposite the base edge has odd length at least three.
All its internal vertices have degree two in $L$. On an arc of
length three choose the internal vertex of the mark's colour as
$v$ and the other as $a$. The base edge gives $w\in D$. On a
longer arc take three consecutive internal vertices $a,v,b$ with
$v$ of the mark's colour. If one end misses $f$, call that end $a$.
Otherwise $\beta=1$. Thus (8) always holds.

Deleting $v$ or merging its neighbours leaves an outerplanar
graph after removal of $f$. The merger contracts the two path
edges and drops both copies of any repeated edge, a minor operation.
The local step closes the induction. The [block rule and simplex](squarefree.md)
and [local equivalence](local-separability.md) give the physical claims.

## Formalization

Written proof without Lean formalization. Run
`python3 -B outerplanar_check.py` with assertions enabled.
The [checker](outerplanar_check.py) verifies the 64 parity cases
and compares the formulas with direct quotient multiplication on
all labelled two-by-two backgrounds with a specified $w$, all $D$
and all allowed mask pairs. It checks 1,835,008 coefficients in
(10), the corresponding 1,835,008 stabilizer coefficients in the
operator accounting, and 229,376 coefficients in (11) reconstructed
from the table.
