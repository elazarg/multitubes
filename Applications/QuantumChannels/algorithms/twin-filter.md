# Two marked twins in an arbitrary graph

What if the branches between two terminals interact? One
case permits all interactions in the interior. The terminals
must see exactly the same sites. In the [replica decomposition](replica.md)
a mark means odd degree within a selected set whenever the
site is selected. The terminals can then use only one
transverse axis each. We will pay for both using the even
part of an operator on the interior.

**Theorem.** Let $u,v$ be vertices of a bipartite graph with
the same neighbourhood $A$. Mark both, and mark an arbitrary
set $m$ on $L=G-\{u,v\}$. Assume that the replicas on proper
induced subgraphs with the restricted marks have Pauli
product preparations. Then the full replica has one in
each of the following cases.

* Some component of $L$ meets $A$ oddly.
* There are no four disjoint connected sets in $L$ each
  meeting $m$ evenly and $A$ oddly.

In particular the first case covers all odd common degrees
and the second covers degree two. It also covers
$|A\mathbin{\triangle}m|\le3$. If just one twin is marked,
the reduction works at every degree.

The result concerns individual replicas. The
[ordinary duplication rules](squarefree-twins.md) for their sum
use different hypotheses. We also give a spectral inequality
for the remaining even case with $m$ empty. The inequality
has a sharp factor two, with no restriction on the graph
or the placement of the sign changes.

## Separating the terms

Keep the squarefree variables $z_i^2=0$. For any induced
graph let $H$ be the sum of $h_S z_S$ on allowed sets,
where $h_S=(-1)^{|S|+e(S)}$ and the marks are restricted.
Write $F$ for the quotient with numerator $\sum K_S z_S$
on the same sets and denominator $H$. Write $[U]$ for
the coefficient on $U$. The full coefficient gives the
replica. Put $g(U)=[U](-\log H)$ on nonempty sets.
It is nonnegative and is positive exactly on connected
sets meeting the marks evenly.

Expand by [partitions](partition-classes.md). For terms with
$u,v$ in different parts sum over $U\sqcup V=V(G)$ with
$u\in U,v\in V$. Their contribution is
$$
        \sum_{U,V}\big(g(V)[U]F_U+g(U)[V]F_V\big).
$$
Indeed for a partition with $k$ parts, putting $j$ on the
first side can be done in $\binom{k-2}{j-1}$ ways. Summing
this times $(j-1)!(k-j-1)!$ gives $(k-1)!$, the required
weight for each numerator part. Use ambient generators
by conditioning on omitted computational bits. This deals
with all terms if the marks disagree, since twins have
equal degrees whenever selected together.

For the rest let $H,F$ refer to $L$ with marks $m$.
Let $\tau$ conjugate by $Z_A$ and let a star reverse the
variable signs on $A$. Define
$$
 l=\sum_{|C\cap A|\ \mathrm{odd}} g(C)z_C,\qquad
 R=H^*/H=e^{2l},\qquad E=(F+\tau F)/2,\quad O=(F-\tau F)/2 .
$$
When selected together, the twins leave all interior
parities unchanged, and require an odd selection on $A$.
Their added sign is positive. Thus the denominator
retaining just the joint or absent pair is
$H+z_u z_v(H-H^*)/2$. The numerator adds $z_u z_v K_uK_v$
times the odd part of the old numerator. This gives the
following contribution at full degree, in the generators
of $G$.
$$
        [L](D+K_uK_v O),\qquad D=(R-1)F/2 .                    \tag{1}
$$

We need a preparation of this contribution using the
actual axes at $u,v$. Any preparable series $P$ on $L$
gives a preparation in the ambient generators of
$$
        (P+\tau P)/2+K_uK_v(P-\tau P)/2 .
$$
Indeed an odd interior word acquires $Z_uZ_v$, and
$K_uK_v=X_uX_v$. Their product is $-Y_uY_v$.
Conditioning on the two $Y$ signs therefore gives either
$P$ or $\tau P$. In particular it suffices to have
$[L](D-E)$ preparable on the interior. Lift this excess
by the ordinary computational conditioning, and use
$P=F$ for the rest.

## The parity of a coefficient

The identity $\tau F=R F^*$ gives, for any $U$,
$$
             [U]\tau F=(-1)^{|U\cap A|}[U]e^{-2l} F .
$$
At odd parity it follows that
$$
       [U](D-E)=[U](\cosh(2l)-1)F .                            \tag{2}
$$
This has a preparation using only nonnegative multiples
of induced replicas. In particular it handles odd $|A|$.

More generally work on one component meeting $A$ oddly.
There $RF$ dominates $2F+\tau F$ at full degree by (2).
On each other component $RF$ dominates both $F$ and
$\tau F$ separately. For the second comparison use
$RF-\tau F=R(F-F^*)$, which retains twice the odd
coefficients of $F$ before multiplying by $R$.
These comparisons mean that the differences have Pauli
preparations. Taking products across components proves
the required dominance on $L$.

Now suppose $|A|$ is even and $l^4=0$, precisely the
second hypothesis by nonnegativity of the log coefficients.
At full degree $[L]l^3 F=0$. Indeed three disjoint odd
sets leave an odd remainder $U$. If $[U]F$ is nonzero,
every component of $U$ meets $m$ evenly, so one of them
gives a fourth set. At even parity the sign identity yields
$$
   [L]O=[L]\tfrac12(1-e^{-2l})F=[L](l-l^2)F .
$$
In $[L]lO$ the remaining support has odd parity, so
$[L]lO=[L]l(1+e^{-2l})F/2$ has exactly the same value.
Likewise $[L]lE=[L]l^2 F$, and $[L]D=[L](l+l^2)F$.
Consequently taking $P=lF$ supplies the required odd
part, leaving just $[L]lF$ for computational conditioning.
This proves the theorem.

It matters that we changed the payment. Take $L$ a square,
$A$ one colour and $m=A$. Every allowed set meets $A$
evenly, so $l=0$ and (1) vanishes. Subtracting the old
payment $E$ would leave the negative of the entire
nonzero interior replica.

## A sharp inequality for even sets

At even parity the first payment would leave
$$
                 [L](D-E)=[L](\sinh(2l)-1)F .                 \tag{3}
$$
For the zero replica we can bound this at every graph
label. In fact the next statement also allows $A$ to
meet both colours.

**Spectral theorem.** Let $L$ be any bipartite graph,
$m=\varnothing$ and $A$ a nonempty even set. Then
$$
              [L]\sinh(2l)F\ \succeq\ 2[L]F                   \tag{4}
$$
in positive semidefinite order. The difference is unchanged
by every partial transpose. The factor two cannot be
improved, even on two isolated sites with both in $A$.

Here is the splitting estimate behind (4). Fix $i\in A$
and a set $C$ containing $i$ and meeting $A$ evenly. Then
$$
  g(C)\le \sum_{\substack{C=D\sqcup B,\ i\in D\\
                  |B\cap A|\ \mathrm{odd}}}g(D)g(B).          \tag{5}
$$
Indeed the zero-pattern identity $H=Z(z/2)^2$ and
deletion of $i$ give
$$
 [z_i](-\log H)=
 \frac{Z_{L-i}((-1)^{N(i)}z/2)}{Z_{L-i}(z/2)}
 =\exp\left(\sum_{B:\ |B\cap N(i)|\ \mathrm{odd}}g(B)z_B\right).
$$
On $C-i$ every partition in this exponential contains
at least one part meeting $A$ oddly. Distinguish one
in all possible ways. The other parts contribute
$g(C-B)$ by the same identity. Dropping the neighbourhood
condition on $B$ can only increase the sum.

At label $x$ with plus signs precisely on $x$, the
eigenvalue series of $F$ is $\exp(2l_x)$, where $l_x$
uses $x$ in place of $A$. Expand both sides of (4)
on partitions with common weight $\prod_C 2g(C)$.
The right side counts twice the partitions with every
part odd on $x$. The left side chooses an odd number
of parts odd on $A$, requiring every unchosen part to
be odd on $x$.

Take a partition counted on the right. If it has any
parts odd on $A$, it has at least two. Choosing either
one suffices. Otherwise split its part containing $i$
by (5). The two new parts are odd on $A$, and exactly
one is even on $x$. Choose just that one. The split
partitions together have at least twice the original
weight, by the extra factor two per new part. They
are disjoint from the first case by their even part
on $x$. There is no double counting since the two
parts odd on $A$ identify the split. This proves (4).
Only $X,Z$ and identity letters occur. For two isolates
at the all-plus label the two sides of (4) both give
eight.

A Pauli preparation of the difference in (4) would suffice
for (3) given one for the interior replica. This stronger
assertion is at least as hard as preparing all zero
replicas. Indeed adjoining two isolates as $A$ makes
the difference $2(I-X_u X_v)$ tensored with the original
zero replica. Tracing out the isolates recovers that
replica up to scale.

## Keeping several sites in one part

There is a second interpretation of the sharp difference.
Take $A=\{i,j\}$. Every monomial of $l$ uses exactly one
of these sites, so $\sinh(2l)=2l$. The separate-part formula
at the start gives exactly $[L]lF$ for the partitions
separating $i,j$. Thus the difference in (4) is minus
twice the sum over partitions putting them together.

More generally take any nonempty $S$ inducing only even
degrees in $L$. Still use the zero replica. Sum over
partitions putting all of $S$ in one part and multiply
the resulting operator by $-h_S$. The result is positive
under every partial transpose. If every exterior vertex
also sees $S$ evenly, a Pauli preparation follows from
those of the induced zero replicas on the exterior.

To prove this put $U=L-S$ and let $P_D$ be the set of
sites in $U$ seeing $D\subseteq S$ oddly. Write $P=P_S$.
Use $F_U,H_U$ on $U$ and set
$$
 r_B=Z_U((-1)^B z/2)/Z_U(z/2),\qquad
 b=2^{-|S|}\sum_{D\subseteq S} r_{P_D}r_{P+P_D},
$$
with addition of sets modulo two. Let $G$ have denominator
$H_U$ and numerator $\sum_T z_T K_T$ over $T\subseteq U$
for which $S\cup T$ induces even degrees. The claimed
operator is
$$
                      [U](b F_U-h_S K_S G).                       \tag{6}
$$
Indeed treating $S$ as one variable gives joint denominator
coefficient $h_S b H_U$. To see this, the selected sites
of $T$ must have odd degree inside $T$ precisely on $P$.
Every site of $S$ must also have evenly many neighbours
in $T$.
Averaging sign reversals on $P_D$ imposes this last
condition, as in the [conditioning formula](mixed-colours.md).
The signs multiply since the cut has even size.
Expanding the quotient in the one new variable gives (6).

At label $x$ on $U$, the first term before extraction
has value $b r_x^2$. The second has absolute eigenvalue
after extraction equal to the full coefficient of
$$
              2^{-|S|}\sum_{D\subseteq S}
                         r_{x+P_D}r_{x+P+P_D}.
$$
Indeed only even selections on $L$ occur, so the colour
transpose changes nothing, and the label on $S$ contributes
a common sign. Each ratio is nonnegative and satisfies
$r_{x+B}\le r_x r_B$ coefficientwise by the signed logarithm.
This gives positivity. Only $X,Z$ and identity occur,
so all partial transposes agree.

When $P$ is empty, $G$ is the average of $\tau_{P_D} F_U$,
where $\tau_B$ conjugates by $Z_B$. Before dressing,
this is an average of interior preparations. The surviving
words need no dressing on $S$, and $K_S$ is supported
entirely on $S$. Thus $(I-h_S K_S)G$ has a preparation.
The remaining term $b F_U-G$ is an average of
$$
     r_B^2 F_U-\tau_B F_U
                =r_B^2\big(F_U-F_U((-1)^B z)\big),
$$
with $B=P_D$. Each difference retains twice the odd
coefficients, completing the proof.

The [joint merge](joint-merge.md) proves the Pauli version
of (4) for any left set of positive even size when at most
one right degree exceeds two. For (6) with $S$ on the left
the same degree test suffices after merging $S$.

## Formalization

Written proofs with finite checks, without Lean formalization.
Run `python3 -B twin_filter_check.py` with SciPy installed and
assertions enabled. The [checker](twin_filter_check.py)
compares the separate and joint formulas with the direct
replica and checks the payments on 11,892 examples.
For interior orders two through five take left sizes one
through half the order rounded down, every labelled graph,
every even interior mark set and every nonempty subset of
the right side as $A$.

For (4) the checker finds Pauli preparations of the
difference over the rationals. On each two-connected
bipartite representative through order seven it takes
all nonempty even sets. At order eight it takes the
independent ones. The counts from order four are
7, 15, 155, 504 and 826. It verifies all character
signs, local commutations and coefficients exactly.
The checker also tests the signed joint formula, the projection
and both spectral bounds in the proof of (6) for all 2,706 eligible sets on
the same graphs through order eight. This finite evidence
leaves the general product question open.
