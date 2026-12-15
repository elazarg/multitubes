# Long paths on an arbitrary bipartite graph

The usual [path reduction](path-reduction.md) shortens a path by
two edges. Eventually it asks for a separability proof on the
original graph. We can avoid that last assumption. A [single contraction](sharp-path.md)
gives an edge of weight $2^{2-l}$ for odd length $l\ge3$. We will
prepare the entire resulting table once these weights are small.

**Theorem.** Let $G$ be any simple bipartite graph of cycle rank
$r\ge1$. Replace each edge by an internally disjoint odd path of
length at least $2k+1$, where
$$
                       4^k\ge 6\sqrt r .
$$
On every subgraph of the result the colour partial transpose
decides full separability at all independent coherences. All
induced squarefree operators have Pauli product preparations.
The [local equivalence](local-separability.md) also follows at
connected positive singular thresholds.

One can apply the bound per block, leaving bridges alone.
The core may have arbitrarily large degree and arbitrarily many
independent cycles. There is a sharper test using its actual
cycle space. For the Heawood graph it suffices to replace every
edge by a path of odd length at least five. Summing over its 255
nonzero even edge sets gives $E<0.025$ in the test below.

At rank 100 the bound asks for length seven. Contracting
two sites at a time with the rule below would require eleven
for the same estimate.

## Attenuating the internal edges of a selection

Give each edge a number $p_e\in[0,1]$. For an edge set $A$
put $p(A)=\prod_{e\in A}p_e$. On vertex sets abbreviate the
product on induced edges to $p(S)$ and that on edges between
disjoint sets to $p(S,T)$. Keep the original stabilizers $K_i$
and signs $h_S=(-1)^{|S|+e(S)}$. In squarefree variables put
$$
 V_G=\sum_S p(S)K_S z_S,\qquad
 Z_G=\sum_S h_S p(S) z_S,\qquad
 Q_G(p)=[z_V] V_G/Z_G .
$$
The original problem has all weights one. These auxiliary weights
change the coefficients, leaving the Pauli axes unchanged.
The all-minus evaluation still sends the quotient to one.

Use $Z_A$ for restriction to $A$, and write
$R_A(u)=Z_A(uz)/Z_A(z)$ for coordinatewise multiplication by
a vector in $[-1,1]^A$. Its logarithm has nonnegative coefficients
by the [signed logarithm](signed-log.md) with interactions $-p_e$.
Indeed in the deletion proof each neighbour sign flip is
replaced by multiplication by $-p_e$. The logarithmic
multipliers below remain nonnegative, so the same induction
proves nonnegativity of $-\log Z_A$.
A log coefficient on a nonempty set $T$ is multiplied by
$1-\prod_{i\in T}u_i$ relative to $-\log Z_A$. In particular
$R_A(u)R_A(v)\ge R_A(uv)$ coefficientwise. Also $Z_B/Z_A$
has nonnegative coefficients for $B\subseteq A$. All these
comparisons take place modulo squares.

The ordinary gluing rule still applies at a single common site.
Indeed the reciprocal coefficient factors there. If the site
is present in the extraction, deleting it gives the product
of the sign ratios on the two sides times the two reciprocals.
If absent this is disjoint multiplication. The factors $p(S)$
multiply as well. An edge has table
$(2+p_e)I+K_i+K_j+p_e K_iK_j$, a sum of three positive Pauli
columns with weights $1,1,p_e$. This handles forests and
hanging paths at all weights.

## The three-edge identity

**Lemma.** Suppose $f,u,v,g$ form a path with internal vertices
of degree two, endpoints distinct and nonadjacent, and edge
weights $a,b,c$ in that order. Put
$$
                 t=1+\min(a,c),\qquad d=abc/t .
$$
To prepare the full table it suffices to have preparations on
all induced subgraphs after removing $u,v$, both with no
shortcut and with a shortcut $fg$ of weight $d$.

**Proof.** Use the [five tables](edge-replacement.md) in
the order $M,C,X,Y,Z$. Here the last letter denotes a table,
separate from the signed polynomial. For clarity, for any
interior $B$ let $R_f,R_g,R_{fg}$ be the ratios on $B$
multiplying the variables at neighbours of each indicated tag
by the negative incident weights, using both multipliers at
common neighbours. Let $V^J_B$ have its numerator variables
multiplied by the corresponding **positive** incident weights.
The five tables are coefficients on $z_B$ of
$$
  \frac1{Z_B}\left(R_fR_g V_B,\ R_{fg}V_B,\ R_g V^{f}_B,\
                              R_f V^{g}_B,\ V^{fg}_B\right).
$$
With primes for the exterior off the endpoints, the four
endpoint sectors $00,10,01,11$ are
$$
        (2M M'-C C',\ X X',\ Y Y',\ Z Z').
$$
Products here mean tensor products of coefficient tables.
Indeed before inversion the endpoint polynomial after dividing
out the two interiors is
$1-z_fR_fR'_f-z_gR_gR'_g+z_fz_g R_{fg}R'_{fg}$.
On the exterior alone with shortcut the corresponding four
tables are $(2M'+dC', X',Y',dZ')$.

Consequently a local Pauli column with sectors $(m,x,y,z)$
on the path with the shortcut contributes
$(m,-dm,x,y,dz)$ to the five tables by pairing with the
shortcut preparation. Without the shortcut the contribution
is $(m,m,x,y,z)$. Pairing keeps equal endpoint bits and
multiplies the characters. At each endpoint the two local
commutator parities add and the shortcut cancels. A final
option contributes $(m,0,x,y,0)$ if both $(m,x,0,0)$ and
$(m,0,y,0)$ have local preparations. Pair them respectively
with $(M',X',0,0)$ and $(M',0,Y',0)$. The first exterior
table comes from the quotient without $g$ multiplied by
$R'_g$ and extracted on all its sites. It is available by
nonnegativity of the ratio and induced preparations. The
other order is identical with the tags exchanged.

Here are all local columns. Subscripts concatenate sites.
Use weight $t$ on the shortcut column
$$
                   (I-K_{fv})(I-K_{gu}).
$$
Without the shortcut use the following list. In the last
two rows take both signs $\epsilon=\pm1$.
$$
\begin{array}{lc}
 \text{column} & \text{weight} \\
 I+K_{uv} & b\\
 (I+K_f)(I+K_g)& 2+b\\
 (I+K_{fu})(I+K_g)& a\\
 (I+K_f)(I+K_{gv})& c\\
 (I+\epsilon K_f)(I+K_v)& (2+a+\epsilon(1+t))/2\\
 (I+\epsilon K_g)(I+K_u)& (2+c+\epsilon(1+t))/2
\end{array}
$$
For the final option, on the $f$ side use $I+K_J$ with
$J=f,fu,fuv$ and respective weights
$$
               1+b+c+bc-t,\qquad a(1+c),\qquad ab .
$$
Reverse the path for the other side. Both diagonal tables
are $((1+a)(1+b)(1+c)-abc-t)I$. All weights are nonnegative
by the choice of $t$.

For a direct check put $L=6+2(a+b+c)$. In internal order
$\varnothing,u,v,uv$ the contributions above sum to
$$
\begin{aligned}
 C&=(L-abc,2+c,2+a,b),\\
 M&=C+((1+a)(1+b)(1+c),0,0,0),\\
 X&=((2+b)(2+c),a(2+c),1,ab),\\
 Z&=(2+b,a,c,abc).
\end{aligned}
$$
Reverse $X$ to get $Y$. These are the five required tables
by division with $Z_B=1-z_u-z_v-bz_uz_v$.
$\square$

Contract from the middle of a path outwards. Each step with
$a=c=1$ changes $b$ to $b/2$. The alternative with no shortcut
leaves only hanging paths. More formally, induct on the number
of remaining contractions, allowing middle weights already
reduced. A broken path can be stripped by gluing, and a missing
endpoint leaves no constraint from that path. Thus we need only
prepare all subgraphs of the core with the surviving weights
$2^{-(l_e-1)/2}$ for original lengths $l_e$. Simplicity ensures
that no other edge already joins the ends at a contraction.

Instead the [optimal shortcut](sharp-path.md) gives $2/4^k$
for length $2k+1$ with $k\ge1$. The same induction applies.
We use this stronger weight below.

## A test on the cycle space

Call an edge set even when all its degrees are even. Suppose
$0\le p_e\le q\le1/2$. Write
$$
          x=\frac{q}{\sqrt{1-q^2}},\qquad
          L=\frac{1+q^2}{1-q^2},\qquad
          E=L^r\sum_{A\ne\varnothing\ \mathrm{even}} x^{|A|}.
$$

**Proposition.** If $E\le1$ the table $Q_G(p)$ has a Pauli
preparation. The same bound works on every subgraph.

**Proof.** Use the triangular basis $P_S$ multiplying over
connected components. A negative connected component $T$
uses $I+K_T$. A positive one uses
$(I-h_Y K_Y)(I-h_{T-Y}K_{T-Y})$ on any nontrivial even cut
$Y,T-Y$. Such a cut exists by the alternating cycle-space
argument. Write $K_T=\sum_{S\subseteq T} F(T,S)P_S$.
Then $F(T,T)=1$, $F(T,\varnothing)=h_T$ by the all-minus
evaluation, and $|F(T,S)|\le1$. Indeed inversion on an even
cut sends a proper nonempty target into at most one side
and multiplies by a sign. Inversion on components multiplies.

Fix $S\ne\varnothing$. Put $U=V-S$, let $B$ be the vertices of
$U$ touching $S$ and put $W=U-B$. For $D\subseteq U$ set
$$
        r_D=[z_{U-D}]\frac{Z_{W-(D\cup N(D))}}{Z_{U-D}},
$$
where $N$ denotes the open neighbourhood. The coefficient of
$P_S$ is
$$
          p(S)\sum_D F(S\cup D,S)\,p(S,D)p(D)\,r_D .             \tag{1}
$$
Here each component of $D$ must touch $S$, and $D$ can be empty.
Indeed group extra selected vertices by putting in $D$ all
components of the extra selection touching $S$. The rest have
inverse multiplier equal to their sign. Summing them gives
exactly the numerator in $r_D$. This groups together the
correlations of components far from $S$ before any estimate.

The leading term in the sum is $r_\varnothing$. We will
bound all other terms in absolute value by $E r_\varnothing$.
A nonzero inverse for nonempty $D$ gives a nonempty even edge
set $A$ in $S\cup D$ containing every edge from $S$ to $D$
and no edge within $S$. Indeed collect the crossing edges of
the successive splits in the inversion. A retained site and
an adjacent discarded site must separate at some split.
The crossing sets are disjoint and each is even. Discard
components of the resulting edge set not touching $S$.

Fix such an $A$. Write $P$ for its incident vertices outside
$S$, $H=P\cap B$. Necessarily $D\cap B=H$, $P\subseteq D$,
and each component on the forced sites $P$ along edges of $A$
meets $H$. We claim
$$
           \sum_D p(S,D)p(D) r_D\ \le\ x^{|A|} L^r r_\varnothing ,
                                                               \tag{2}
$$
summing over the possible $D$ for this $A$. Overcounting a
selection with several possible certificates is harmless.

## Exposing the remaining vertices

To reserve the sites of $H$ in the leading term put
$u_i=\prod_{j\in H,\,ij\in E(G)}(-p_{ij})$ on $W$. We have
$$
 r_\varnothing\ \ge       [z_{U-H}]\frac{Z_W}{Z_{U-H}} R_W(u).                     \tag{3}
$$
In $1/Z_U=\exp(-\log Z_U)$ keep only partitions with the
sites of $H$ in distinct parts. After extracting $H$ these
give $1/Z_{U-H}$ times one sign ratio per site of $H$,
by deletion at that site in the logarithm. Multiply by $Z_W$
before comparing. The leftover terms are nonnegative because
each also has the same factor $Z_W/Z_{U-H}$, times products
of log coefficients with sites of $H$ extracted. Restrict
the sign ratios to $W$ and combine them by submultiplicativity
to obtain (3).

Explore $W$ from $H$. A site already reached by an edge from
a selected site is available for a decision. Its multiplier
is the product of the negative edge weights from all previously
selected neighbours, including those in $H$. Unreached sites
have multiplier one. On the remaining vertex set $Y$, when
deciding $i$ write $Y'=Y-i$. Deletion gives
$$
 R_Y(u)=D_0-u_i D_1,\qquad
 D_0=\frac{Z_{Y'}}{Z_Y} R_{Y'}(u),\qquad
 D_1=z_i R_{Y'}(u'),
$$
where $u'$ multiplies the remaining neighbours by the negative
weights at $i$. We have $D_0\ge D_1\ge0$ coefficientwise,
by setting $u_i=1$ in the ratio. Thus the two choices can
be charged to the current ratio as follows.

* Decide all sites of $P-H$ first, in an order reached along
  $A$. Force inclusion at $i$ and use $|u_i|D_1$. If $j$ edges
  arrive from previously selected sites, this costs at most
  $x^j R_Y(u)$. For $j=1$ the sign is negative. For $j\ge2$
  use $|u_i|/(1-u_i)\le q^j/(1-q^2)\le x^j$. Together with
  $p(S,H)p(H)$ the cost factor is at most $x^{|A|}$,
  since every edge of $A$ has been paid for and $x\le1$.
* Now allow either exclusion with $D_0$ or inclusion with
  $|u_i|D_1$. Their sum is $R_Y(u)$ for odd $j$ and at most
  $L R_Y(u)$ for even $j\ge2$. In the latter case at least
  two edges join $i$ to the growing set. The sites they reach
  might lie in different components of that set.

A new vertex joining two different components need not create
a new independent cycle. Count the **number of edges minus
the number of vertices** in the growing graph. Initially use just the
vertices incident to $A$ and its edges. This difference is
nonnegative by evenness. Add each optional site when decided,
including excluded sites, with all edges from previously
selected sites in $D$. There is at least one such edge.
Every multiple arrival increases the difference by at least
one. It can never exceed $r$, since the growing graph is a
subgraph of $G$. This proves the bound of $r$ factors $L$
on any branch. Backward induction on the decision tree now
bounds the full sum, since all transition factors are
nonnegative.

Stop when no further site is reached. The remaining ratio
is one. Each selection $J=D-H$ is encountered once under
a fixed decision rule since every component of $D$ touches
$S$. Indeed, any path in $D$ starting at $H$ reaches its next
vertex as soon as its predecessor is included. The included factors give $z_J p(H,J)p(J)$. The excluded
factors $Z_{Y'}/Z_Y$ telescope after setting the selected
variables to zero in them, which is allowed because of $z_J$.
The product is $Z_{W-(D\cup N(D))}/Z_{W-J}$. Multiplication
by $Z_W/Z_{U-H}$ in (3) therefore gives exactly the coefficient
$r_D$ after extraction. This proves (2).

Summing (2) gives the claimed error bound in (1). The empty
basis coefficient vanishes on a nonempty graph by the all-minus
evaluation, and the empty graph uses identity. Deleting edges
or vertices can only decrease the cycle sum and the rank.
$\square$

## How much attenuation suffices?

Work per two-connected block of cycle rank $r$. If $r=1$,
the only nonempty even set is a cycle and $q\le1/3$ suffices.
For $r\ge2$ compress all chains of degree-two vertices.
There are $v\le2r-2$ remaining vertices and $r+v-1$ links.
No link loops back to its start by two-connectivity. Keep
one odd link per endpoint pair at length one if there is one,
all other odd links at length three and even links at length
two. This gives a simple bipartite graph. At least $v-1$
links have length at most two. The new number of edges is
therefore
$$
                     m\le3(r+v-1)-(v-1)\le7r-6 .
$$
This compression is only for counting. Even sets take whole
links, so shortening them can only increase the sum at $x$.

For $q^2\le1/(9r)$ put $y=mx^2\le7/9$. The number of
simple cycles of length $2j$ is at most $m^j/(2j)$.
Indeed for the bipartite incidence matrix $M$ the trace of
$(MM^{\mathsf T})^j$ counts closed walks starting on the
first side, and is at most $(\operatorname{tr} MM^{\mathsf T})^j=m^j$.
Every even set is a disjoint union of cycles in the edge sense.
Allowing all subsets of simple cycles and using $1+w\le e^w$
gives
$$
 1+\sum_{A\ne\varnothing\ \mathrm{even}} x^{|A|}
 \le \exp\left(\sum_{j\ge2}\frac{y^j}{2j}\right)
 =\frac{e^{-y/2}}{\sqrt{1-y}}
 \le \frac{18}{25}\sqrt{9/2}<\frac85 .
$$
The middle expression increases with $y$. At $7/9$ use
$e^{7/18}\ge1+7/18$. Also $L^r\le e^{2r/(9r-1)}\le
e^{1/4}<4/3$. Hence $E<1$. Use $q=2/4^k$, so $q^2\le 1/(9r)$ under the
stated hypothesis. The whole-path contraction and the
[squarefree simplex](squarefree.md) now prove the theorem.

This argument does not remove the need for subdivision.
On the original graph $p_e=1$. A positive even number of
arrivals can then give $u_i=1$, so $D_0-D_1$ need not
control $D_0+D_1$. The loss is at a specific step where
the signs of two continuations are discarded. A
[separate ratio per root](feedback-paths.md) allows unit
weights throughout a spanning forest and gives a finite
bound even when every weight is one.

## Formalization

Written proof without Lean verification. The [local
construction](attenuated_paths.py) uses rational weights.
The [checker](attenuated_paths_check.py) tests 192 path
contractions by expanding both sides directly. It also checks
the triangular coordinates and the cycle bound on all 203
two-connected bipartite graphs through nine sites and on the
Heawood graph at weight $1/4$. Run
`python3 -B attenuated_paths_check.py` in this directory.
