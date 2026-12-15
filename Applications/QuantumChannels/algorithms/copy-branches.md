# Passing a copying argument across an edge

Replace each vertex of a tree by a nonempty independent set and
each edge by all the edges between its two sets.

**Theorem 1.** Every induced subgraph of the resulting graph has a
squarefree Pauli certificate. More generally one can attach any
number of these branches at a terminal covered by the
[two copying inequalities](terminal-copies.md#two-sufficient-inequalities)
and then copy that terminal as often as desired.

For trees the physical noise test already follows from
[rank-one composition](rank-one.md). Here we obtain the whole
noise-independent simplex. The key point is that after copying the
root we can use a new parent as the root and start again.

**Theorem 2.** Start with a loopless multigraph, subdivide every edge
once and add a right site joined to any set of original terminals.
Replace both that new site and any one original terminal by arbitrary
independent sets of copies, using complete joins along the old edges.
They may be adjacent. Under independent dephasing, positivity of the
colour partial transpose is equivalent to full separability. One can
even substitute a [marked expression](rank-one.md#expressions) at the
chosen terminal. If the two vertices are nonadjacent, copying both
preserves the entire squarefree certificate on every induced subgraph.

**Extension.** The physical conclusion, including the marked
substitution, holds for a chosen terminal in **either** family of
[the restricted sign theorem](incidence-masks.md). Thus the
repeated right site may coexist with two additional sites whose
neighbourhoods have the repeated neighbourhood as symmetric difference.

The [computational group argument](terminal-reserve.md) gives
the entire squarefree simplex in both incidence families, including
when the two copied vertices are adjacent.

For instance the underlying graph can be a complete graph on $n$
terminals and the added site can touch all $n$. The two multiplicities,
the binary rank, and the number of neighbours of either copied site
can all grow together. The two ends of a copied edge need not have
similar noise levels. Ordinary right leaves and isolates are allowed.

## Two conditions at the root

Use squarefree variables and the coefficientwise order $\ge_P$ of
the Pauli product cone. For a graph rooted at $v$, write $B=G-v$,
$C=N_G(v)$, $T=Z_C$ (a Pauli string), $r=R_C^B$ (a sign ratio) and
$$
 F=F_B,\quad E=(F+TFT)/2,\quad D=F-E,\quad F_0=F|_{z_C=0}.
$$
Here $F_B=\prod_{i\in B}(I+z_iK_i^B)/Z_B(z)$ and
$r=Z_B(-_C z)/Z_B(z)$. Assume $F$ is certified. Group a product
preparation of
$$
 [z_v]F_G=(r+X_vT)(E+Z_vD)
$$
by the axis at $v$. Denote its three identity coefficients by
$P_X,P_Y,P_Z$. Equivalently they sum to $rE$ and dominate both
signs of $TE,-iTD,rD$ respectively. Twirling by $K_v$ makes them
invariant under $T$. We ask for
$$
 rP_X\ge_P F,                                                  \tag{I}
$$
$$
 P_Z\pm rD\ge_P E\pm D-F_0.                                   \tag{II}
$$
Both hold at an isolated root, with $P_X=F$. These are series
conditions, thus include every induced restriction retaining the root.
With both conditions the [even-copy proof](terminal-copies.md#even-numbers-of-copies)
gives certificates for every number of copies. For substitution
under independent noise (I) alone suffices by the
[quadratic correction](joint-substitution.md#the-additional-terms).

### Joining branches

Identify several roots and leave the other sites disjoint.
The ratios and deleted quotients multiply. Glue preparations by
the computational copy map at the root, which multiplies its matrix
entries. An $X$ term in every branch contributes an $X$ term, so
$P_X\ge_P\prod_i P_{X,i}$ and (I) persists. A product contributes
transversely exactly when every factor is transverse. Thus at bit zero
the computational group alone supplies
$$
 \prod_i r_i F_i-\prod_i(P_{X,i}+P_{Y,i}).
$$
By (II) the second product is at most
$\prod_i((r_i-1)F_i+F_{0,i})$. Expand both products with the
common summands $(r_i-1)F_i$. Every difference is positive since
$F_i\ge_P F_{0,i}$, and the term using none of the common summands
is $\prod_i F_i-\prod_i F_{0,i}$. This proves (II) at bit zero.
Conjugate for bit one.

## When the neighbours of the new root are twins

Attach a new leaf $f$ to $v$, then replace $v$ by a class $N$ of
copies, each joined to $f$. Write $L$ for the graph after removing
$f$, $h=\sum_{j\in N}z_j$ and
$$
 c=(\cosh h-r\sinh h)^{-1},\quad
 R=R_N^L=c(\cosh h+r\sinh h),\quad F_*=E+Z_ND .
$$
In particular $c=e^h/(1-(r-1)e^h\sinh h)$ has nonnegative
coefficients. By the [copy formula](squarefree-twins.md#separating-the-copies)
$$
 F_L=c\sum_{S\subseteq N}z_S K_S^L F_*.
$$

**First condition.** Here we only need certification of the graph
with $f$ and of all its restrictions. At zero degree in $N$ use the
isolated root. At singleton degree use the
[leaf preparation](incidence-split.md#two-leaf-cases) with $f$ the
leaf. Its $X_f$ group supplies $rF_*$ and its computational group
supplies exactly the deleted coefficient at bit zero. Omitted bits
are conditioned on throughout. Thus $P_X(f)\ge_P(1+rh)F_*$, and
(II) already holds in these degrees.

For odd $|S|$ we have $rF_*\ge_P\pm K_S^L F_*$. For one site this
is the certificate on $B+v$ and its conjugate by $Z_v$. Replace
$X_v,Z_v$ by $X_S,Z_S$ and $Y_v$ by $(-1)^{(|S|-1)/2}Y_S$.
This preserves Pauli product preparations since each signed
one-site projector maps to a multiple of a Pauli string projector.
For even nonempty $S$ use
$(2r^2-1)F_*\ge_P\pm K_S^L F_*$. Indeed average the two-copy
coefficient on $L$ over $Z$ flips of fixed parity on those two
copies. Only the empty and pair selections survive, with
$[z_1z_2]c=2r^2-1$. Partition $S$ into two odd sets and apply
the same replacement to each. Consequently
$$
 F_L\le_P c\big(1+r\sinh h+2r^2(\cosh h-1)\big)F_*
     \le_P R(1+rh)F_*.
$$
The last comparison uses $h\sinh h\ge2(\cosh h-1)$. This proves
(I) at $f$ regardless of which preparations are used at higher degrees.

## Reserving the computational terms

**Second condition.** Now suppose both conditions hold at $v$ before
adding $f$. Write $z=z_f$ and $G'$ for the graph with $f$ and the
copies. At every positive degree in $N$ it suffices to prepare the
coefficient of $z$ in
$$
                        (1-z)F_{G'}.                           \tag{3}
$$
Indeed the subtracted term is $F_L$ on bit zero of $f$ and
$Z_N F_L Z_N$ on bit one. Return those certified terms in the
computational basis to obtain (II). We use (3) only above singleton
degree, retaining the earlier choices for (I).

Before copying $v$, regard the isolated $f$ as part of the background
and absorb $1-z$ into its quotient. The new data at $v$ are
$$
 r'=r(1+2z),\quad T'=TZ_f,\quad
 E'=E+zX_fD,\qquad D'=D+zX_fE.
$$
Take the old three tables at degree zero in $z$ and set
$$
 [z]P'_X=P_Y,\qquad [z]P'_Y=P_X,\qquad
 [z]P'_Z=rE+P_Z+rX_fD .
$$
Their sum is $r'E'$. The two transverse signals at degree one
are $iY_fTD$ and $Y_fTE$, so exchanging the old tables suffices.
The computational blocks are positive since
$$
 [z](P'_Z\pm r'D')=P_Z\pm rD+r(I\pm X_f)(E\pm D).
$$
Also $r'P'_X\ge_P E'$ by (I), since
$r(2P_X+P_Y)\ge_P X_fD$ follows from $rP_X\ge_P E\ge_P\pm D$.

There is a subtlety in using these tables. The scaled $E'$ need
not have positive coefficients. In the
[joint X diagonal](squarefree-twins.md#separating-the-copies)
the bare $E'$ occurs only at degree zero in the copies. All remaining
terms have nonnegative scalar coefficients multiplying
$r'P'_X-E'$ or $P'_X\pm T'E'$. For the even full selection the
[pairing with two omissions](terminal-copies.md#even-numbers-of-copies)
requires a table $W$ with
$$
 0\le_P W\pm D'\le_P 2r'(P'_Z\pm r'D').
$$
Indeed $W$ pays for the full selection and $2r'P'_Z-W$ for
the signal $(2r'^2-1)D'$ in the paired selection. The other
multipliers have the same sign proof since $r'$ is the genuine
enlarged sign ratio.

Take $W=E-F_0+zE$. At degree zero use deletion and (II).
At degree one $W\pm D'$ contributes $(I\pm X_f)E$ and the
upper bound contains $2r^2(I\pm X_f)(E\pm D)$. This suffices
since sign comparison gives $E\mp D\le_P r(E\pm D)$ and $r\ge1$.
This prepares (3) in all the required degrees.

We have passed both inequalities from $v$ to $f$. Root a tree,
start at its leaves, apply this step to each child with the required
multiplicity and identify the new parents. Finally copy the root.
This proves Theorem 1. Empty classes split the tree into a forest.

## Copying both sides of an incidence graph

First restore all copies of the added right site. The
[restricted sign theorem](incidence-masks.md) gives certification
and the factor-one transverse bound for masks constant on those
copies. Mark the original terminal $f$. Prove (I), and also (II)
in the nonadjacent case, by induction on graph size.

For an ordinary leaf at $f$ use the edge step of the
[terminal proof](terminal-copies.md#how-the-inequalities-propagate).
For an ordinary degree-two neighbour with other end $w$, use its
[degree-two calculation](terminal-copies.md#a-degree-two-neighbour).
The preparations at $f$ after deleting the neighbour or omitting $w$
come from smaller instances. The merged terminal needs the transverse
bound only for the old row of $w$ with that neighbour removed.
This mask is constant throughout the repeated class. The merged
graph still has a single repeated exceptional neighbourhood, even
when merging cancels every contact of the merged terminal with it.
Thus the factor-one bound applies. These steps preserve (I) and
preserve (II) whenever it was available in the smaller instances.

With no ordinary neighbour, $f$ is isolated or sees exactly the
class of twins. In the first case both conditions hold. In the
second the first-condition proof above applies by certification.
This gives the substitution claim and hence Theorem 2. In the
adjacent case the proof supplies no general second condition at
the original added site. The [paired construction](terminal-reserve.md) needs a weaker
condition and gives the squarefree conclusion there as well.
The unrestricted conjecture remains open.

## A twin class and one further neighbour

Here is the missing estimate for the extension. For a marked site
$f$ in **any** certified bipartite graph, suppose all but one of its
neighbours are twins. The even version of (I) holds at $f$,
sufficient for the [substitution proof](joint-substitution.md#the-additional-terms).
This imposes no condition on the rest of the graph beyond certification.

Remove $f$ and all its neighbours. On the remaining graph let $r,s,t$
be the sign ratios at the contacts of a twin, of the remaining site
and of their symmetric difference. Let $u$ be that last site's
variable (the neighbour outside the class), let $h$ sum the twin
variables and write $a=\cosh h$, $b=\sinh h$. Then, for $L=G-f$
and $N=N_G(f)$,
$$
 c=Z_{L-N}/Z_L=(a-rb-u(sa-tb))^{-1},\qquad
 R=R_N^L=c(a+rb+u(sa+tb)).
$$
These follow by separating the two parities. Let $F_*$ denote
$F_L$ at zero neighbour degree. As above the isolated and leaf terms
give $P_X(f)\ge_P(1+rh+su)F_*$. Keeping only even selections in
$N$ gives
$$
 \tfrac12(F_L+Z_N F_L Z_N)
 \le_P c\big(1+(2r^2-1)(a-1)+u(2rs-t)b\big)F_* .
$$
Indeed the extra selections consist of the singleton and an odd
number of twins. Average the certificate with one twin and the
singleton over flips of fixed parity. The identity cost is the
mixed coefficient of $c$, namely $2rs-t$. Replace the chosen twin
by the required odd string as before.

Compare the bracket with $(a+rb+u(sa+tb))(1+rh+su)$. At $u=0$
use the previous estimate. At degree one the surplus is
$$
             2sa+rs(ha-b)+2tb+rthb\ge0 .
$$
This proves the claim. In the extension run the
[even version of the path calculation](terminal-copies.md#keeping-just-the-even-part)
at ordinary neighbours. For this first inequality the factor-two
bound at the old row suffices. At termination a row in the repeated
family sees either the repeated class and at most one singleton,
or at most two singletons. In the four-site family it sees at most
three sites. Apply the estimate just proved or the
[three-neighbour bound](terminal-copies.md#how-the-inequalities-propagate).
The argument works after every deletion. This proves the extension.

The [five-type theorem](neighbour-types.md) removes the singleton
restriction from the last estimate and allows up to five arbitrary
groups of twins for the even inequality.

## Formalization

Written proof without Lean formalization. Run
`python3 -B copy_branches_check.py` for exact checks of the transfer,
`python3 -B terminal_copies_check.py` for the path and copy pairing,
and `python3 -B joint_check.py` for the substitution estimates.
