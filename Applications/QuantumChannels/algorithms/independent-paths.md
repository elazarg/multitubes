# Shortening paths using only independent noise

An odd path can replace an edge even when the available theorem
on the original graph proves separability only at independent
noise settings. This matters for the [five-terminal theorem](squarefree-flow.md).
It also restricts a first failure of the unrestricted conjecture.

**Theorem.** Suppose the colour test implies full separability
under independent dephasing on every subgraph of a bipartite
graph $J$. Replace any edges by any number of internally disjoint
paths of odd length, allowing a direct edge as well. The same
implication holds on every subgraph of the result. If the
[joint assertion](nested-thresholds.md) holds on all connected
subgraphs of $J$, it too is preserved on connected subgraphs.

In particular this applies to arbitrary odd subdivisions of
subgraphs of $K_{5,n}$ with parallel paths. A smallest failure of
either the global or the joint assertion cannot have two adjacent
vertices of degree two.

The [squarefree path rule](path-reduction.md) takes coefficients
in a quotient. Here the inputs to every smaller problem are
physical independent states. The extra freedom is to choose
different endpoint coherences in different summands.

The [single-site reduction](independent-split.md) also removes
a degree-two site between neighbours with nested neighbourhoods
when the smaller degree is at most six or the neighbourhoods agree.

## A path and its two shorter graphs

It suffices to prove a local rule on a two-connected graph $G$
with a path $f,i,j,g$ whose internal vertices have degree two.
Take the smaller graphs obtained by deleting $i,j$ and allowing
either choice of the edge $fg$. Assume the respective assertion
on their subgraphs. We prove it on $G$.

Indeed one can induct on the number of vertices in a subgraph of
the stated construction. Use [joining at cut vertices](local-separability.md#joining-at-one-site)
and products on components. In a block containing a long path,
shorten its first three edges, or omit them. Both choices are
still in the construction, allowing deletions. If all paths are
direct, use the hypothesis. This reasoning also applies to a
smallest failure, since both smaller graphs have fewer vertices.

We can take a positive singular pass. Dropping zero sites
reduces to smaller graphs by conditioning on computational bits.
A proper induced subgraph missing a path end or internal site
reduces to the original shorter graph and pendant edges. If it
keeps the path, apply the rule inductively to its block containing
the path, with bridges handled separately. A strict input follows
by dephasing a threshold input. We may set aside the four-cycle,
which is already known.

Let $B=G-\{f,i,j,g\}$, $A=N_B(f)$ and $D=N_B(g)$. Every
component of the nonempty $B$ meets both contact sets by
two-connectivity. The background is strictly passing. Use
$Z_B(C)$ for its signed sum with reversals at $C$, and put
$$
 r=Z_B(A)/Z_B,\qquad s=Z_B(D)/Z_B,\qquad
 k=(-1)^{e}\frac{Z_B(A\cup D)}{rs Z_B},
$$
where $e$ is the edge bit of $fg$. Then $|k|<1$. In the
[signed logarithm](signed-log.md) the difference $-\log|k|$
retains four times the terms of odd parity on both contact sets.
A shortest path between the sets supplies a strictly positive
squarefree term.

Write $X=K_f/r$, $Y=K_g/s$, $U=K_i$, $V=K_j$ with the
generators of $G$. Suppress the common factor
$V_B=\prod_{h\in B}(I+t_h K_h)$ and use $1$ for identity.
The desired table is
$$
               (1+uU)(1+vV)(1+xX)(1+yY),
 \qquad (u,v,x,y)=(t_i,t_j,rt_f,st_g).
 \tag{1}
$$
Strict deletion gives $0<x,y<1$ and $1-u-v-uv>0$.
On the shorter graph with edge bit $e$, normalized endpoint
coherences $F,H$ give the threshold
$$
       1-F-H+kFH=0,\qquad 0\le F,H\le1.
 \tag{2}
$$
With the edge toggled use $-k$. These equations suffice for
passing. At $H=0$ one can increase $F$ to one by the deletion
formula. For $F<1$ the input there is strict, and increasing $H$
to the stated root gives the first zero by sign monotonicity.
The endpoint cases follow by continuity.

## Four ways to return a smaller state

Use the following four tables, with the common factor understood.
For the first three rows take (2). Use the toggled equation
for the last row.
$$
 \begin{array}{ll}
 D_0(F,H)=(1+F X)(1+H Y),&
 D_1(F,H)=(1+F XU)(1+H Y),\\
 D_2(F,H)=(1+F X)(1+H YV),&
 D_3(F,H)=(1-F XV)(1-H YU).
 \end{array}
 \tag{3}
$$
Each row preserves full separability. On the four-site path
alone, with edge bit zero for the first three rows and one
for the last, form the same row with unscaled generators and
$F=H=1$. Its two signed strings commute at each site. For
instance the last row uses opposite pairs on a square, giving
$-X_f X_j$ and $-X_g X_i$ in Pauli notation. The local product
of the two factors is therefore fully separable.

Join this table with the smaller state at $f$ and $g$, applying
$|0\rangle\langle 00|+|1\rangle\langle 11|$ separately at
each end. On a pair of strings this keeps matching selections
and adds the incident edge parities modulo two. This follows
also from the stabilizer formula
$K_S=(-1)^{e(S)}X_S Z_{\mathrm{odd}(S)}$, where
$\mathrm{odd}(S)$ lists sites with an odd number of neighbours
in $S$. Edge signs multiply, so the final edge bit is always
$e$. This proves (3) by a local operation even for arbitrary
product axes on the smaller graph.

We also use $1+XUV$ and $1+YUV$. Use the one-end threshold
and join with the single local factor on the three consecutive
sites selected, leaving the unused endpoint unselected.
Finally $(1+U)(1+\eta Y)$, $(1+V)(1+\xi X)$ for $0\le\eta,\xi\le1$
and $1+UV$ are separable. For the first, condition on the
computational bits at $f,j$. The remaining factors are a
one-qubit projector up to scale and the smaller state with
only endpoint $g$ active, with local sign changes. Interchange
ends for the second. For the third condition on $f,g$ and use
the two-qubit Pauli string on $i,j$.

## Choosing the coherences

Write $a=1/x-1$, $b=1/y-1$, $m=1-k$, $n=1+k$.
Expanding the all-minus value of (1) and dividing by $xy Z_B$
gives
$$
 ab-m=u((a+2)b+m)+v((b+2)a+m)+uv((a+2)(b+2)-m).
 \tag{4}
$$
In particular $u/a+v/b<1/2$. Choose $(p,q)=(1,n)$ if
$u/a\ge v/b$, and $(n,1)$ otherwise. Set
$$
 F_3=1/(1+q),\quad H_3=1/(1+p),\qquad
 \xi=x(1+yu/H_3),\quad \eta=y(1+xv/F_3).
$$
Since $pq=n$, the last row of (3) is at threshold. Both
$\xi,\eta$ are strictly between zero and one. Indeed
$u(1+p)<a$ and $v(1+q)<b$, since the larger fraction is
below $1/2$ and gets multiplier two, and the smaller is
below $1/4$ and gets multiplier at most three.

For the other rows take
$$
 F_1=\frac{1-y}{1-ky},\qquad H_2=\frac{1-x}{1-kx}.
$$
Subtract the following terms from (1), all with positive weights,
$$
 \begin{aligned}
 &u(1+U)(1+\eta Y)+v(1+V)(1+\xi X)+uv(1+UV)\\
 &\quad +xuv(1+XUV)+yuv(1+YUV)\\
 &\quad +\frac{xu}{F_1}D_1(F_1,y)
 +\frac{yv}{H_2}D_2(x,H_2)+\frac{xyuv}{F_3 H_3}D_3(F_3,H_3).
 \end{aligned}
 \tag{5}
$$
To see how the choice arises, the coefficient of $XYUV$ fixes
the weight of $D_3$. Its two negative entries increase what is
needed at $XV,YU$, precisely the corrections in $\xi,\eta$.
The ratios of $XYU$ to $XU$ and $XYV$ to $YV$ fix the second
argument of $D_1$ and the first of $D_2$.

Only $1,X,Y,XY$ remain. In units of $xy$ the last three
coefficients are $1+S,1+R,1$, where
$$
 \begin{aligned}
 R_0&=a-u(a+2+m/b), & R&=R_0-uv(1+q),\\
 S_0&=b-v(b+2+m/a), & S&=S_0-uv(1+p).
 \end{aligned}
$$
The constant is fixed by zero all-minus value.
We claim $R,S>0$ and $RS>m$. By (4) both $R_0,S_0$ are
positive and
$$
 R_0 S_0=m+uv\big((a+2)(b+2)-m+(a+2+m/b)(b+2+m/a)\big).
$$
The bracket exceeds $6+3(a+b)$, while passing to $RS$ loses
at most $3uv(a+b)$. Both $R,S$ being nonpositive would force
$R_0 S_0\le9u^2v^2<6uv$, since $u+v<1$. This proves the claim.

Choose $m/S<t<R$, and set $F_0=1/(1+t)$, $H_0=1/(1+m/t)$.
The remainder divided by $xy$ is exactly
$$
 \frac{D_0(F_0,H_0)}{F_0 H_0}
       +(S-m/t)(1+X)+(R-t)(1+Y).
 \tag{6}
$$
All three weights are strictly positive. This completes the
preparation.

## Why the local assertion survives

Every smaller graph used at a positive threshold is connected
because each component of $B$ touches both ends. In each of
the four rows the joining map embeds the entire smaller
coefficient space by sending each mask to one signed mask.
Its image is the coordinate space on the listed selections
of $f,i,j,g$, with arbitrary selections on $B$. The all-minus
functional pulls back to that on the smaller graph. In fact
adjoining the internal selections in rows zero through two
does not change the partition sign. In row three the two
single selections change sign, and the double selection
accounts for the toggled edge. The same check works for
$1+XUV$ and $1+YUV$. Thus each summand supplies the whole
zero hyperplane on its coordinate space, by interiority on
the smaller graph and positivity of its weight.

These six spaces all contain the identity coordinate. Together
they cover the empty selection and every selection using at
least one endpoint. Hence their hyperplanes span the zero
hyperplane on that union, by taking differences against identity.
For the three missing selections $i,j,ij$ use the first line
of (5). In each case the background, with the single active
endpoint if present, is strictly passing and interior to the
diagonal separable cone. Indeed increase its positive coherences
slightly and dephase back, obtaining a positive identity
contribution. Vary its coefficients on $B$ alone before
multiplication by $1+U$, $1+V$ or $1+UV$. The conditioning
argument still applies. These variations give every missing
coordinate modulo the ones already spanned. The positive sum
is therefore interior in the required hyperplane. $\square$

## Formalization

Written proof without Lean verification. The
[exact check](independent_path_check.py) tests 2,880 rational
settings, verifies the local commutators and partition signs,
checks coverage of the sixteen selections and reconstructs
all 46,080 coefficients.

```sh
python3 -B Applications/QuantumChannels/algorithms/independent_path_check.py
```
