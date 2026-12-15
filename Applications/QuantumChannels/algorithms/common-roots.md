# One preparation for every root

Choosing a root before preparing a replica allows the
construction to depend on that choice. Can we defer the
choice until after the preparation? On a cycle one column
has to account for a word going all the way round. Its
cost at a root can be met from orientations of the path
left by deleting that root.

**Theorem.** On a bipartite graph with pairwise vertex-disjoint
cycles, every replica has a single Pauli preparation meeting
the [replica merge](replica-merge.md) bound at every vertex
on either side, for all shifts on the opposite side.

**Bridge theorem.** The common preparation property on
all induced subgraphs and all patterns is preserved by
joining two bipartite graphs by a bridge. For a specified
root alone it suffices to have the comparisons on the
side containing that root and preparations on the other
side, including the induced subgraphs used below.

This gives two reductions for arbitrary graphs. A smallest
failure of the specified-root comparison is bridgeless.
Also, the specified-root comparison holds whenever deleting
the root leaves a forest. We return to this last assertion
and the [parity bound](parity-cost.md) at the end.

## The comparison

Use squarefree variables, the scalar ratios $r_J=Z_J(z/2)/Z(z/2)$
and the replica $F$ with denominator $H_m=Z(z/2)Z_m(z/2)$.
At a root $x$ keep the columns with some word selecting $x$.
Their sum after dropping words selecting $x$ and erasing
$x$ is the cost $C_x$. With $L=G-x$ and $N=N_G(x)$ we need
$$
          \tau_T C_x\le_P [L]r_T^L r_{T+N}^L F_L                 \tag{1}
$$
for every opposite-colour set $T$. Use ambient generators
throughout. We use the sign bound $\tau_T F\le_P r_T^2 F$
on smaller graphs whenever the coefficients are prepared.
It follows by dropping signs in $\tau_T F=(H_m^*/H_m)F^*$,
where the star reverses variables on $T$ and the ratio is
nonnegative and bounded by $r_T^2$.

Disjoint unions take products, since (1) on the component
containing $x$ and the sign bound on the others suffice.
Odd total mark parity gives the zero replica. The right
side then uses only smaller preparations. We may assume
even total parity.

## A cycle with marks

Take a cycle of length $n$ with at least one mark. In a
partition into allowed sets, the edges inside the parts
have odd-degree set $m$. There are two complementary edge
sets with that boundary. For each, let $k$ be the number
of omitted edges. Discard $k=1$, since the endpoints of
the omitted edge would still lie in the same part.
Otherwise the components of the retained edges are $k$
path blocks, including singletons. Contract them, orient
the remaining cycle acyclically and take
$$
                       \prod_{A\text{ a sink}}(I+K_A).
$$
For $k=2$ orient the two parallel edges alike. Sum once
per orientation and per retained edge set. This is the
[orientation formula](partition-classes.md), since every
path block has $h_A=(-1)^{|A|+e(A)}=-1$.

Fix any root $x$. In one edge set let $A$ be its block.
It must be a sink for a column to be charged. Remove its
factor and write $V=G-A$, a nonempty path. Let $D$ be
$V$ without its endpoints, removing the single site just
once if $|V|=1$. As in the forest proof of the parity
bound, the charge for this edge set equals
$$
                 [V] W F_D,\qquad W=H^D_{m|D}/H^V_{m|V}.
$$
Indeed the remaining orientations are free, and no block
meeting an endpoint can be a sink. This projects the
residual replica onto words avoiding both endpoints.
The shifted cost is bounded by $[V]W(r_T^D)^2 F_D$.
The logarithm of $W$ has weight one on intervals containing
at least one endpoint and an even number of marks.

To compare both payments with (1), order $L$ as a path.
The logarithm of $r_T^L r_{T+N}^L$ has weight one on
intervals meeting exactly one endpoint of $L$. On intervals
meeting neither endpoint it has weight two for odd intersection
with $T$ and zero otherwise. On $L$ itself it has weight
$1-\chi$, where $\chi=(-1)^{|T|}$. These weights follow
from the connected coefficients on a forest.

In a partition contributing to the payment, $W$ supplies
either the full interval $V$ or two disjoint end intervals.
In the latter case extend those intervals to the ends of
$L$ by the two arms of $A-x$. This preserves the weights.
The squared-ratio intervals between them keep their weights
too, and the remaining sites carry the same induced replica.
The map is injective even across the two edge sets. The mark
parity of the extended prefix tells whether the edge from
$x$ on that side was retained. Indeed the original prefix
from $W$ has even parity, and the arm has odd parity
exactly when nonempty. This determines the edge set and
hence both arms.

It remains to pay one identity per edge set for the full
interval $V$. There are $n-2$ ways to split $L$ into two
nonempty intervals. For an edge set with $k$ blocks, the
preceding map used exactly $k-2$ such splits. These are
the cuts between consecutive blocks of $V$, since a prefix
in $V$ has even mark parity exactly at an omitted edge.
If both edge sets occur, their block counts sum to $n$,
leaving two unused splits. If one was discarded the other
has $n-1$ blocks, leaving one. This proves (1).

## The whole cycle as a word

With no marks, the empty edge set gives the ordinary
acyclic orientations with singleton blocks. The full
edge set adds $K_G-I$. Write $D(S)=I-(-1)^{|S|}K_S$,
abbreviating $D(\{i\})$ to $D(i)$. With colours $P,Q$
put
$$
             B(P)=\sum_{i\in P}D(i)-D(P)
$$
and similarly for $Q$. Remove one orientation with
unique sink $i$ for each $i$. Replace all the removed
columns and the full-cycle term by
$$
                        D(P)D(Q)+B(P)+B(Q).
$$
This is the [cycle column](reconnecting-paths.md).
Prepare each $B$ using the full character expansion on
its colour. Its values are $2j-2(j\bmod 2)$ when $j$
of the corresponding $K_i$ signs are positive.

Take $x\in P$. For the ordinary orientations the payment
above uses $V=L$ and no arms. Its two-interval terms fit
as before. Its full interval costs one whereas (1)
gives $1-\chi$. Thus after subtracting the shifted
orientation cost the difference contains $[L]F_L-\chi I$
plus prepared terms. The copy of $[L]F_L$ is untouched
because the scalar payment always uses both endpoints.

The actual shifted charge changes by
$$
                  -I+\tau_T D(Q)+\sum_{i\in P-x}D(i).
$$
Indeed every character column of $B(P)$ uses $x$, and
erasing $x$ gives exactly the displayed sum. Since
$\tau_T D(Q)=I-\chi+\chi D(Q)$, it suffices to have
$$
            [L]F_L\ge_P \sum_{i\in P-x}D(i)+\chi D(Q).
$$
On the path, orient toward each possible unique sink once.
These columns supply $\sum_{i\in L}D(i)$, which suffices
by positivity of $B(Q)$ and $D(Q)$. The construction
is symmetric between the colours.

## The bridge identity

Join a vertex $u$ on side $A$ to a vertex $v$ on side
$B$ by a bridge. Here sides mean the two graphs, each
with both colours. On $A-u$ write $F$ for the replica,
$r$ for the ratio reversing the neighbours of $u$, and
$p,p'$ for the two parts of $r$ with mark parity equal
and opposite to the bit at $u$. Let $U=[z_u]F_A$ and
$U'$ denote the same extraction after toggling the mark
at $u$. Their diagonals at $u$ are $pF,p'F$. On $B$
use $H,s,q,q',V,V'$ in place of $F,r,p,p',U,U'$.

In a product of columns let $\Pi$ keep just those words
selecting both endpoints or neither. This restricts a
character to a subspace. The two endpoint axes change
together when the bridge is included, so $\Pi(U'V')$
uses the prescribed marks. The series identity is
$$
              [z_u z_v] F_G= UqH+pFV+\Pi(U'V').                \tag{2}
$$
Indeed relative to the two deleted denominators the
denominator is $1-z_u p-z_v q-z_u z_v p'q'$. Its last
sign comes from the bridge, which toggles both mark
requirements and changes the edge sign. The numerator
selecting both endpoints is the product of the two
toggled transverse numerators. Expansion proves (2).

At full degree, if both sides have even mark parity use
the first two terms. Prepare $pF$ and $qH$ separately
as sums of induced replicas with scalar weights. If both
sides have odd parity use the last term, restricting the
two preparations as described above. These choices are
independent of the root.

## The exact scalar coefficient

Let $x$ be the root on side $A$, initially distinct from
$u$. In computing the target of (1), use the notation of
(2) with $x$ deleted. Let $X$ be the product of the two
ratios of (1) on $A-\{u,x\}$ and $Y$ their product on
$B-v$. Both masks on $B$ are the same. Let $M$ be the
coefficient of $z_u$ in the product on $A-x$, and $N'$
the coefficient of $z_v$ in the product on $B$. All
four scalars are nonnegative. The product on $G-x$ is
$$
         XY+z_u MY+z_v XN'+z_u z_v(MYs+XrN').                  \tag{3}
$$
For a verification, the contribution with the endpoints
in different logarithm parts is $MN'$. A connected part
containing both endpoints splits at the bridge. Its
connected weight is the product of the two connected
weights, by the signed connected expansion with the
bridge forced. Explicitly, on a nonempty support $C$ the
coefficient of $-2\log Z(z/2)$ is the sum of
$(-2)^{|E'|-|C|+1}$ over connected spanning edge sets $E'$.
Expand each edge factor as $1-2$ and group the chosen
edges by connected components to get this logarithm.
The exponent adds across the bridge. The sum of these weights without a mask
on side $A$ is $r$ after removing $z_u$, and similarly
$s$ on side $B$. For either mask the odd indicator on
the union is the sum of the two odd indicators minus
twice their product. Since both masks coincide on $B$,
the joint contribution after multiplication by $XY$ is
$MYs+XrN'-MN'$. This proves (3).

Combine (2) and (3). The target, with common full
extraction understood, is
$$
 \begin{aligned}
     &XU(Yq+N')H+(Xp+M)FYV+XY\Pi(U'V')\\
     &\hspace{25mm}{}+(MYs+XrN')FH .
 \end{aligned}\tag{4}
$$
In particular the two cross terms in (3) are separately
available. This is useful because the shift can change
the cost on either side.

## Spending the two terms

Suppose first both original sides have even mark parity.
In $UqH$ the shifted charge is bounded by
$(XU+MF)YqH$. Apply (1) on side $A$ and the sign
bound to the separate preparation of $qH$. In $pFV$
the charge is bounded by $XpF(YV+N'H)$. Indeed apply
(1) on the induced subgraphs in $pF$ that retain $x$.
Their outside scalar supports avoid $x$, so the ratio
and the mark projection there restrict exactly to $p$
on the deletion. On side $B$ apply the sign bound before
extracting $z_v$. Subtracting both payments from (4)
leaves
$$
           XU N'H+MFYV+XY\Pi(U'V')+(MYq'+Xp'N')FH .
$$
Every term has a preparation.

For odd parity on both original sides, a charged column
in the restricted product must already have used $x$
on side $A$. Restriction can remove that use, so retaining
all the old charged columns gives an upper bound. Erasing
$x$ commutes with restriction. Thus the shifted charge is
bounded by
$$
                 \Pi\big((XU'+MF)\tau_T V'\big)
$$
by (1) on $A$ with the toggled mark. In the $XU'$ term
bound $\tau_T V'$ by $YV'+N'H$ using the sign bound.
In the $MF$ term only the diagonal of $V'$ survives, so
use $Yq'H$ for its shifted diagonal. This gives a total
upper bound
$$
                 XY\Pi(U'V')+(Xp'N'+MYq')FH .
$$
It fits into (4) since $r=p+p'$ and $s=q+q'$.

Finally take $x=u$. The target factors because deleting
$x$ separates the sides. The factor on $A-u$ is the
old comparison target, and the one on $B$ is
$YV+YsH$. Indeed the two masks on $B$ differ at $v$
alone, so the two numerator contributions linear in
$z_v$ cancel. In the even case only $UqH$ is charged.
In the odd case erasing $x$ keeps only the diagonal at
$v$ after restriction. The same bounds use just $YqH$
or $Yq'H$ respectively from side $B$. This proves the
bridge theorem, and the cycle result now gives the common
preparation theorem by removing bridges.

## Consequences for the unrestricted problem

A smallest failure of (1) at a specified root must be
connected and bridgeless by the product and bridge rules.
If deleting the root leaves a forest, a nontrivial
bridgeless example has minimum degree at least two.
A leaf of that forest must then be adjacent to the root
and have degree two in the original graph. Apply the
degree-two replica merge at this neighbour. Deleting
the neighbour preserves the forest condition, as does
merging its two neighbours with the merged site as root.
The other required preparations are on induced forests.
Induction within this family proves (1). The bridge
argument in this induction uses the specified root on
its own side and just forest preparations on the other.

For a second application suppose the cycles are vertex
disjoint and all right degrees are at most two, with
at most one exception. The common preparation satisfies
the parity bound for every left set at once. Indeed the
[transfer proof](parity-cost.md) needs the further
single-root comparisons only on merged graphs, where
right degrees cannot increase. The one-extra-site theorem
supplies them.

In particular, start with a loopless multigraph with at
most one cycle per component, subdivide every edge once,
and add two right twins with an arbitrary common set of
original neighbours. The comparison holds for every
replica at any specified original root, also after
deletions. Repeat the induction for unmarked twins
using the preceding parity assertion on the background.
Deleting and contracting edges preserves the one-cycle
condition, with the other edge of a contracted parallel
pair giving an isolated subdivision site under binary
merging. The common preparation assertion applies to
the background. On the graph with twins the preparation
may depend on the root.

The [vertex join](vertex-join.md) treats cycles meeting
at a vertex and gives a stronger comparison that passes
through arbitrary cut vertices for a specified root.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B common_roots_check.py` with assertions enabled.
The [construction](common_roots.py) fixes one preparation
before considering the root. The [checker](common_roots_check.py)
expands every column, tests compatibility and character
signs, and compares with direct division. It checks
136 preparations and 7,232 shifted comparisons. These
cover all roots and opposite masks for every even mark
pattern on the four- and six-cycles and three graphs
formed by adding one or two leaves successively to a
square. Eight patterns each are used on the eight-cycle
and on two squares joined by a bridge. The checker
also tests 1,312 non-singleton parity comparisons by
the transfer proof.
