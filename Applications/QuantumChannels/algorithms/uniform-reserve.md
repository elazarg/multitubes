# A uniform separable part at the singular face

In the [squarefree simplex](squarefree.md) the full vertex alone
can be far from independent noise. Yet it has a particularly simple
spectrum after the colour transpose. In dimension $d$ every eigenvalue
of the unnormalized transposed vertex is a multiple of $d$. Only the
all-minus eigenvalue vanishes on a connected graph.

Let $G$ be connected and bipartite with $n\ge2$ vertices, $d=2^n$,
$K_i=X_i\prod_{j\sim i}Z_j$ and $h_S=(-1)^{|S|+e(S)}$. Write
$Z_G(z)=\sum_S h_S z_S$ and $b(S)=[z_S]1/Z_G$. Set
$$
 Q_G=\sum_S b(V-S)K_S,\qquad
 U_G=\sum_{S\ne\varnothing}(I-h_SK_S),\qquad D_G=Q_G-U_G.
$$
Each summand of $U_G$ is a positive operator in a product basis.
For the colour transpose $\Gamma$,
$U_G^\Gamma=d(I-|\psi\rangle\langle\psi|)$, where every
$K_i\psi=-\psi$. Thus the normalized reserve is uniform on the
orthogonal complement of the kernel.

**Theorem.** On every such graph $D_G$ is positive under every
partial transpose, including the empty cut. If $F$ consists of the
crossing edges of any cut other than the colour cut and
$\Gamma_F$ transposes one side of that cut, then
$$
 \lambda_{\min}(Q_G^{\Gamma_F})\ge
 \frac d2\big(1+\beta(G)-\beta(F)\big),                  \tag{1}
$$
where $\beta$ is cycle rank, counting isolates in the component
count. In particular the colour cut is the only singular cut.
On a bridgeless graph the lower bound is at least $d$.

**Product theorem.** If every block has order at most twelve, is
an even cycle or is complete bipartite, $D_G$ has a Pauli product
preparation. This works at the full vertex itself. On the simplex
of any such graph, consider any point with zero empty weight and
positive full weight. In a neighbourhood of that point among
arbitrary states, colour PPT decides full separability and gives
the distance formula of the [local theorem](local-separability.md).
In particular the errors may be correlated.

The question whether $D_G$ always has a product preparation is
stronger than the squarefree conjecture. The PPT conclusion alone
does not supply one. On a single edge $D_G=0$, so the coefficient
one of $U_G$ cannot be increased uniformly.

## An integer spectrum from alternating sets

Use squarefree variables and put $R_T^G=Z_G(-_T z)/Z_G$, with signs
reversed on $T$. The colour-transposed eigenvalues of $Q_G$ are
$[z_V]R_T^G$. For any independent set $X\subseteq T$,
$$
 R_T^G=\sum_{A\subseteq X}2^{|A|}z_A
             R_{(T-X)\triangle\partial A}^G,                  \tag{2}
$$
where $\partial A$ consists of the vertices seeing $A$ oddly.
Indeed change the signs on $X$ in the numerator by adding twice
the corresponding positive selection. Fixing those selections
flips the neighbour signs. The monomial $z_A$ kills repeated
variables, so there is no need to delete $A$ explicitly.

Write $T=T_L\sqcup T_R$ in the two colours. Start with
$A_0\subseteq T_L$, then take
$A_1\subseteq T_R\triangle\partial A_0$, then always take
$A_{j+1}\subseteq\partial A_j$. Require an ordered partition of
$V$, allowing the first set to be empty and stopping as soon as
all vertices have been used. No empty intermediate step after
the initial choice can contribute. By (2) the number of such
partitions times $d$ is the eigenvalue. For $T=\varnothing$ it
is zero. Otherwise the logarithm of $R_T$ retains twice every
term of $-\log Z_G$ odd on $T$. A forest rooted at all vertices
of $T$, one per tree, gives a partition into connected sets
of this kind. The [strict logarithm](signed-log.md) and
exponentiation give a positive coefficient. On a disconnected
graph the same lower bound $d$ holds if $T$ meets each component.

The [first right set](first-layer.md) gives a product preparation
when its vertices have disjoint neighbourhoods. A star test shows
why grouping these sets separately fails in general.

## Removing the reserve on trees

Write $J$ for the [joining map](squarefree.md#what-holds-at-every-size)
at a vertex $v$ common to two pieces $G_1,G_2$. With operators on
deletions dressed by the ambient generators,
$$
 J(U_{G_1}\otimes U_{G_2})J^\dagger
       =U_G+2\widehat U_{G_1-v}\widehat U_{G_2-v}.            \tag{3}
$$
Indeed nonempty selections have coefficient $-h_S$ in $U$,
and the empty selection has coefficient $2^{|V|}-1$.
When both selections contain $v$, the joined sign $h$ is the
negative of their product. When both omit it, multiply the
two coefficients and subtract the joined coefficient to get
the second term, including when either selection is empty.
The two remaining factors are compatible at $v$ because both
are diagonal there. This term has a product preparation.

Since the $Q$ operators join exactly, preparations of both
remainders give a preparation of the joined remainder. Indeed
expand both $Q$ operators as $U+D$ and use (3) on the $U,U$
term. This proves the product theorem on trees, starting at
an edge, and reduces the general product theorem to blocks.

## Restoring the missing edges

Fix the cut and let $F$ denote the crossing graph of the current
graph $G$. On a sign label $\sigma$ the eigenvalues of the
transposes of $Q_G,U_G$ respectively are
$$
 [z_V]Z_F(\sigma z)/Z_G(z),\qquad
 d-\sum_{S\subseteq V}\sigma_S(-1)^{e_{G-F}(S)} .             \tag{4}
$$
Here $G-F$ retains the noncrossing edges. This follows by counting
one minus sign for every crossing edge in a selected set.

Start with a spanning tree containing a spanning forest of $F$
and restore the other edges in any order. In one step denote the
new edge by $ij$, write $B=G-\{i,j\}$, $F_B=F[B]$, and let $M$
be the symmetric difference of the two neighbourhoods in $B$.
The two endpoints have opposite colours, so no common neighbour
is lost. Every component of $B$ meets $M$. Put
$q=Z_{F_B}(\sigma z)/Z_B$, a nonnegative series by
[edge deletion](odd-parity.md).

* For a noncrossing edge, the increase of the first number in
  (4) is $2[z_B]q R_M^B$. This follows by changing the denominator,
  since the change has factor $2z_i z_j$ and both variables may
  then be omitted from all remaining factors. By (2) the increase
  is at least $2\cdot 2^{n-2}=d/2$. The second number changes by
  at most $d/2$, since only sets containing both endpoints change.
* For a crossing edge the second number stays fixed. The first
  increases by
  $$
  2[z_B]q\big(R_M^B-\sigma_i\sigma_j R_{M'}^{F_B}(\sigma z)\big),
  $$
  where $M'$ uses just the crossing contacts of $i,j$. The extra
  term is the numerator change. Its absolute coefficients are
  bounded using
  $R_{M'}^{F_B}\le R_{M'}^B\le R_M^B$.
  The first comparison retains the odd logarithm terms under
  edge deletion. The second uses $M'\subseteq M$ and
  [mask monotonicity](three-extra.md).

Thus the difference in (4) stays nonnegative, proving the
unrestricted PPT assertion. For a cut distinct from the colouring,
the initial tree has a noncrossing edge. In the sum in (4),
fix all bits except the ends of that edge. The remaining four
signs sum to $2$ or $-2$. The tree eigenvalue is therefore at
least $d/2$ by (3). Exactly $\beta(G)-\beta(F)$ of the restored
edges are noncrossing, giving (1). If this number vanishes,
contracting the connected components of $F$ leaves a tree with
at least one edge, giving a bridge in $G$.

## Cycles

Use the [cycle columns](squarefree.md) of the squarefree proof.
For proper subsets $S$ multiply $I+K_C$ over the components $C$
of $G[S]$. For $V$ take
$(I-h_L K_L)(I-h_R K_R)$. The full coefficient of $D_G$
in this basis is two. For nonempty proper $S$ put $H=G-S$ and
$J=V(H)-N(S)$. Its coefficient is
$$
 [z_{V(H)}]\frac{Z_J}{Z_H} + h_S 2^{|J|}
 +2(-1)^{|S|}\mathbf1_{S\subseteq L\ \mathrm{or}\ S\subseteq R}.   \tag{5}
$$
Indeed inverting a proper column allows extra components on $J$,
each discarded with a minus sign. This gives the quotient for
the $b$ terms. For the $h$ terms each discarded tree already has
sign minus, giving $h_S$ for every subset of $J$. Each of the two
full columns corrects the single-colour terms by the last sign.

Each path component of $H$ of order $l$ contributes at least
$2^{l-1}$ to the first term by retaining its full logarithm term.
On a path this coefficient of $-\log Z$ follows by deleting an
end recursively. At most $l-2$ sites of a nonsingleton path are in
$J$. Thus the first term is at least $2^{|J|}$, and at least
$2^{|J|+1}$ if any path has two or more sites. For a strict
subset of one colour some gap has length at least three, so
$|J|\ge1$ and the extra correction fits too.

The only possible deficits are $-2$ at each whole colour when
$n/2$ is odd. For that colour $C$ choose $i\in C$. Writing
$P_S$ for the columns, use
$4P_{C-i}-2P_C=2(I-K_i)P_{C-i}$.
The coefficient at $C-i$ is at least four by (5). The empty
coefficient vanishes since all nonempty columns and $D_G$
annihilate the all-minus colour witness.

## Complete bipartite graphs

Use the [two-colour columns](complete-bipartite.md#a-second-proof-by-splitting-supports).
The mixed coefficients $b(V-S)+h_S$ are nonnegative. For
nonempty $S\subseteq L$ write $u=|L-S|$, $m=|R|$. The other
side follows by symmetry. The increment in the column coefficient
from adding the $h$ terms is
$$
 (-1)^{|S|}\left(2^u+(2^{m-1}-1)
       \#\{J\subseteq L-S:|J|\equiv |S|\pmod 2\}\right).
$$
Indeed all supersets on this colour contribute the same sign.
The mixed even-even columns add one more copy of the sign
for each even superset and each nonempty even opposite set.
Only odd $|S|$ needs checking. If $u=0$ the original coefficient
is one and the increment is minus one.

For $u>0$ put $C=L-S$, $F_A=\prod_{j\in A}(1-z_j)$, and let
$E_A,O_A$ sum the even and odd monomials on $A$. The original
coefficient extracts the full remaining monomial in
$$
 \frac1{F_R}\left(1+\frac{Y-X}{1-Y}\right),\qquad
 Y=\frac{2O_C O_R}{F_C F_R},\qquad X=\frac{(E_R-1)O_C}{F_C}.
$$
This follows by expanding the single-colour columns and using
$Z_{G-S}=F_C F_R-2O_C O_R$. Since $Y\ge X$ coefficientwise,
retain just $(Y-X)/F_R$. Its contribution is
$2^{u-1}(3^m-1-(2^{m-1}-1))$ by
$[z_R]O_R/F_R^2=(3^m-1)/2$. Adding the negative increment leaves
at least $2^{u-1}(3^m-1-2^m)\ge0$. The empty coordinate again
vanishes by the colour witness.

## Correlated noise

For a normalized point $d^{-1}\sum p_S K_S$ of the simplex
assume $w_\varnothing=0$ and $p_V=w_V>0$. All other terms in
the simplex expansion have product preparations under the block
hypotheses. The full term supplies $p_V U_G/d$, giving every
nonempty column $I-h_S K_S$ with positive weight. These $d-1$
columns are linearly independent and span the diagonal hyperplane
of zero colour witness. After transposition this proves relative
interiority on the diagonal supported on $\psi^\perp$.
The [moving hyperplane proof](local-separability.md) gives the
claimed neighbourhood and nearest-state conclusion.

In the [explicit radius](local-separability.md#an-explicit-radius)
one may take $\gamma=\alpha=p_V$. The spectral gap is at least
$p_V$ by the uniform part. In subtracting a normalized product
projector on the hyperplane after twirling and transposing back,
its coefficients at $(I-h_S K_S)/d$ have modulus at most one
by the Pauli expectation bound. This gives the required reserve
of $p_V$ without any lower bound on the proper simplex weights.

If either colour can be treated as one party, the [mixed difference
construction](mixed-cut.md) gives the local result at every full
vertex without block hypotheses.

## Formalization

Written proof with exact computer checks, without Lean formalization.
Run with assertions enabled in this directory and nauty on the path.

```sh
g++ -std=c++17 -O3 squarefree_blocks.cpp -o /tmp/reserve_blocks
python3 -B reserve_check.py /tmp/reserve_blocks
python3 -B squarefree_families_check.py
```

The [spectral check](reserve_check.py) compares (2) with direct
division and verifies the cut bounds on 566,056 eigenvalues of
299 connected bipartite graphs with fixed colour classes through order six.
The [block verifier](squarefree_blocks.cpp) in `--reserve` mode
first removes all $d-1$ columns, then adds them back individually
before checking every group and the reciprocal convolution.
All [73,723 blocks](squarefree.md#exhaustion-and-scope) through
order twelve pass. The [family check](squarefree_families_check.py)
checks the cycle and complete bipartite expansions with and without
the reserve through order twelve.
