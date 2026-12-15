# One terminal of unbounded degree can be copied

Start with any loopless multigraph. Insert a new vertex in each edge,
then optionally add one more vertex adjacent to any subset of the original
terminals. Choose one original terminal and replace it by any number
of vertices with its neighbourhood. All these copies are independent
qubits and can have different noise levels.

**Theorem.** The resulting bipartite graph has squarefree Pauli
certificates on all induced subgraphs. This also holds when starting
with any bipartite graph $G$ with a specified terminal $f$ such that
$G-f$ is outerplanar and at most two neighbours of $f$ have degree
above two in $G$. In both cases the colour partial transpose decides
full separability under independent phase flips. The local equivalence
at a connected positive singular threshold follows as well.

For **independent noise** we can allow three extra vertices instead
of one, or seven higher-degree neighbours instead of two in the
outerplanar case. We may even put an arbitrary [marked expression](rank-one.md)
at $f$ and simultaneously substitute at every other site of core
degree at most seven.

For example, start with a complete graph on $m$ terminals and insert
one site in each edge. Replace one terminal by $k$ copies. The $m-1$
sites on its former edges now have degree $k+1$. Both colours can
have arbitrarily many vertices of high degree. Deleting the copied
terminal from the original incidence graph leaves a connected graph
meeting its whole neighbourhood, so the [branch bound](joint-substitution.md)
does not suffice.

We prove the incidence statements in the slightly more general form
where right vertices of degree zero or one are also allowed.

The [two-sided extension](copy-branches.md) permits copying both
the added site and the chosen terminal under independent noise.
It also gives a recursion for the two inequalities below.
A [weaker computational bound](terminal-reserve.md) gives the
squarefree conclusion for both incidence families with restricted
masks, including the case of adjacent copied vertices.

## Two sufficient inequalities

Use the [copy notation](squarefree-twins.md#separating-the-copies).
Put $L=G-f$, $N=N_G(f)$, $T=Z_N$ in Pauli notation,
$R=R_N^L$, $F=F_L$, $F_0=F|_{z_N=0}$, and write
$F=A+D$ for its even and odd parts under conjugation by $T$.
In a Pauli preparation of
$$
 M=[z_f]F_G=(R+X_f T)(A+Z_f D)
$$
denote the identity coefficients of the three axis groups at $f$
by $P_X,P_Y,P_Z$. Thus $P_X+P_Y+P_Z=RA$. Put $B_Z=P_Z+RD$,
the zero-bit entry of the computational group alone. We will use
the following two bounds in the coefficientwise Pauli product cone.
$$
               R P_X\ge_P F,\qquad B_Z\ge_P F-F_0.             \tag{1}
$$
We choose $P_X$ invariant under conjugation by $T$. Hence the
first bound implies $RP_X\ge_P A$ by averaging. When using the
second bound we obtain it on both computational words, conjugating
the target by $T$ on bit one. Thus averaging with the conjugate by
$K_f$ preserves this bound as well.

The first inequality alone suffices for the independent-noise claim.
Indeed the [substitution argument](substitution.md#a-coefficient-proof)
needs just $RP_X\ge_P A$ to pay for the quadratic term at $f$.
In its induction handle repeated exponents at all other sites first
by the [degree-seven estimate](joint-substitution.md). When only $f$
can have exponent two the remaining sites are ordinary, so (1)
applies. At a site of exponent at most one the usual Pauli products
lift to the substitution cone by $p\pm d=(p-b\pm d)+b$.

## Even numbers of copies

For an odd number of copies the [copy proof](squarefree-twins.md#separating-the-copies)
already uses only $RP_X\ge_P A$. Here is how to start with one
representative even when the desired count is even. Give the copies
squarefree variables $x_j$, let $h=\sum x_j$ and write
$$
 H=(\cosh h-R\sinh h)^{-1},\qquad H_k=[x_1\cdots x_k]H
$$
on any $k$ labels. The quotient is
$$
 H\prod_j(1+x_j X_j T)\left(A+\Big(\prod_j Z_j\Big)D\right).
$$
Work at full copy degree $n>0$. For each odd selection of copies in
the product multiplying $D$, use the $Y$ group with multiplier
$H_k$, where $k$ is the number of unselected copies. For even
selections the $Z$ group requires multiplier $H_k/R$. As before,
replace the Pauli at $f$ by the string with $Y$ on selected and $Z$
on remaining copies, times $(-1)^{\lfloor(n-k)/2\rfloor}$.

In fact $H_k/R$ has nonnegative coefficients for **every** $k>0$.
The odd case follows from the odd part of $H$. For even $k\ge2$ use
$$
 H_{\rm even}/R=\cosh h\left(R^{-1}
   +(R-R^{-1})\sum_{j\ge1}(R^2-1)^{j-1}\sinh^{2j}h\right).
$$
The $j=1$ multiplier $[x_1\cdots x_k]\cosh h\sinh^2 h$
is at least one, so the first two terms give $R$ plus a
nonnegative multiple of $R-R^{-1}$. This difference is nonnegative
since $R^{-1}=R(-_N z)$.

Only $k=0$ remains, when $n$ is even. Pair that selection with
one having $k=2$. Their unsigned identity cost is
$(1+H_2)P_Z/R=2RP_Z$, since $H_2=2R^2-1$. Use respectively
$$
                 A-F_0,\qquad 2RP_Z-(A-F_0).
$$
The first bounds both signs of $D$ by deletion. The second bounds
both signs of $H_2D$ because
$$
  2R(P_Z\pm RD)-(A-F_0\pm D)\ge_P0 .
$$
Indeed the two computational entries dominate $A-F_0\pm D$
by (1), and $2R\ge1$. Each string can therefore be prepared
in its own product basis. This argument would even allow
$2R B_Z\ge_P F-F_0$ and its bit-one counterpart.

The total identity costs are unchanged. For each parity the
multipliers sum to the full coefficient of $H\sinh h$ by
$H\cosh h=1+RH\sinh h$. The remaining diagonal on joint $X$
words is exactly the one in the odd-copy proof before taking
its odd part. Its positivity uses $RP_X\ge_P A$ and
$P_X\ge_P\pm TA$ and holds in every positive degree.
Apply the construction after deletion of any core sites or copies.
With no copies left use $L$.

## Keeping just the even part

For the first inequality we can instead require only
$RP_X\ge_P A$. This gives a stronger theorem in the outerplanar
case. The induction below propagates either version, provided we
use the same choice throughout. Denote the identity or the map
$Q\mapsto(Q+TQT)/2$ by $E_N$, respectively. Averaging always
preserves the product cone.

## How the inequalities propagate

For up to three neighbours, the [joint estimate](joint-substitution.md#two-bounds-from-one-calculation)
gives the first bound. More explicitly, let $b=Z_{L-N}/Z_L$
and let $l$ be its part linear in the neighbour variables.
At zero neighbour degree use $X_f$ and at singleton degree use
the leaf preparation, giving $P_X\ge_P(1+l)F_0$.
To see $F\le_P b^2F_0$, for each nonempty $U\subseteq N$
average the coefficient $[z_U]F$ over local $Z$ flips on an
odd number of vertices in $U$. Only the empty and full
selections in $U$ survive, giving
$([z_U]b)F_0-K_U^L F_0\ge_P0$. Multiplying these bounds by
$b z_U$ and summing gives the claim.
For a nonempty subset $U$ of neighbours write $r_U$ for the sign
ratio on $L-N$ at the odd neighbourhood of $U$. At one, two and
three neighbours respectively the corresponding coefficients of
$R(1+l)-b^2$ are
$$
 r_1,\qquad 2r_1r_2+2r_{12},\qquad 4\sum_i r_i r_{N-\{i\}}.
$$
They follow by multiplying $b^{-1}=\sum_U(-1)^{|U|}r_U z_U$.
At degrees above one any certificate suffices for this first
bound, after symmetrizing $P_X$.

For the even version we can go up to seven neighbours. In the
same sign average keep only even selections on the left. This
gives $A\le_P b b_{\rm even}F_0$, where the subscript now refers
to the degree in neighbour variables. The required scalar estimate
$R(1+l)\ge b b_{\rm even}$ is the second line of (13) in the
[joint estimate](joint-substitution.md#two-bounds-from-one-calculation).
Its finite proof uses the positive sums in rows four through
seven of the [partition table](joint-partitions.txt).

The second bound is automatic at zero neighbours. At one neighbour
the leaf preparation has exactly the required computational term.
At two neighbours the [path decomposition](path-reduction.md#accounting-for-the-three-generators)
at $f$ contains twice the deleted coefficient in the computational
basis, provided its merged transverse test holds. We use this last
base case only when $G-f$ is outerplanar. Deleting the merged
vertex leaves an induced subgraph of $G-f$, so the
[outerplanar theorem](outerplanar.md) supplies the test.

A leaf $i$ attached to $f$ is easy to restore. The sign ratio
acquires the factor $1+2z_i$, while the deleted quotient acquires
$1+z_i(1+X_i)$. The old $X$ contribution at zero degree in $i$
therefore suffices for the first bound, as $2I\ge_P I+X_i$.
For the even version apply $E_N$ to this last comparison
tensored with the deleted quotient on $L-i$.
Gluing the computational term of the edge to the entire old
preparation gives the old zero-bit entry $R_{N-i}^{L-i}F_{L-i}$
times $1+X_i$ at degree one. This gives the second bound.

## A degree-two neighbour

Use the [incidence step](incidence-split.md#the-step-at-a-degree-two-neighbour)
at a neighbour $i$ with other end $w$. Write $B=G-\{f,i,w\}$,
$W=N_G(w)-\{i\}$, $S=N-\{i\}$ and on $B$ put
$r=R_W^B$, $s=R_S^B$, $c=R_{W+S}^B$, with $+$ denoting
symmetric difference. Write $F_*$ for the quotient on $B$
dressed in $L$, $U=K_w^L$, $P=K_i^L$. On $L$, with $t=z_w,u=z_i$,
$$
\begin{aligned}
 R&=s+t(sr-c)+2us+4ut sr,\\
 F&=\big(1+t(r+U)+u(1+P)+ut(3r+U+rP+PU)\big)F_* .
\end{aligned}                                                     \tag{2}
$$
These are the deletion identities of the incidence step.

Write $D_0,D_w,D_i,D_{iw}$ for the four coefficients of $P_X$
in the same order. Use the induction on $G-i$ for the first two,
conditioning on the bit of $i$. Thus
$$
 sD_0\ge_P E_N F_*,\qquad sD_w+(sr-c)D_0\ge_P E_N((r+U)F_*) .
$$
Indeed the bit of $i$ is computational, so the extra conjugation
at $i$ in the even version has no effect on these coefficients.
Gluing the edge when $w$ is omitted gives $D_i\ge_P D_0$,
since $X$ glued to $X$ gives $X$. At full degree the first
group of the path decomposition is twice the preparation on
$G-i$, so $D_{iw}\ge_P2D_w$. Both lower bounds are invariant
under the required sign change, so one may average at $f$.
In particular
$$
 [ut]RP_X\ge_P 4sD_w+(sr-c)D_0+4srD_0
           \ge_P E_N((5r+U)F_*) .
$$
To compare with (2), apply $E_N$ to
$[ut]F\le_P(5r+U)F_*$. This holds since $(r+PU)F_*\le_P2r F_*$ by rotating the
signed certificate on $B+w$, and $r(1+P)F_*\le_P2r F_*$.
The $u$ coefficient uses $2sD_0\ge_P E_N((1+P)F_*)$.

When $w$ is omitted the same leaf gluing as above, conditioned
on its bit, supplies the second inequality at degree $u$.

For the second inequality at degree $ut$ suppose the merged vertex has the
factor-one bound (4) of the incidence proof. At $f=0$ the
computational terms in the second path group supply
$s(2r+U+PU)F_*$. In the last group the $P=1$ sector has
$4rs F_*$ on each word. Copying just the transverse terms
uses at most $2rs F_*$ there. Keep the remaining $2rs F_*$
on those words in the computational basis at $f$, giving
$rs(1+P)F_*$ across both sectors. Together these contributions
give exactly $s[ut]F$, which dominates $[ut]F$. The same
calculation at bit one is conjugated by $T$.

For the class with three extra sites, deleting $i$ or merging $w,f$
cannot increase any right degree. The [factor-two theorem](three-extra.md)
therefore supplies every path preparation needed for the first
inequality. With only one extra site the [factor-one theorem](incidence-split.md)
also supplies the second. In the outerplanar case deleting the
merged vertex leaves $B$, still outerplanar, so factor one
is always available. The induction at $f$ stops with at most
three neighbours for the full first bound or seven for its even
version, and at most two for the
second, or at most one in the class with one extra site. All
hypotheses persist under deletion.

## Formalization

Written proof without Lean formalization. Run
`python3 -B terminal_copies_check.py` and `python3 -B joint_check.py` with assertions enabled.
The [checker](terminal_copies_check.py) compares 32,768 entries in
the path calculation and 131,072 entries in the three-neighbour
calculation with direct division on all two-by-two backgrounds.
It also checks the paired identity through 40 copies and 1,640
derivatives of the multipliers in $\log R$ at zero.
The sign proof above applies to all orders.
