# One vertex meeting every cycle

**Theorem.** If deleting one vertex of a bipartite graph leaves
a forest, every induced subgraph has a squarefree Pauli certificate.
In particular the colour partial transpose decides full separability
under independent phase flips.

Start, for example, with a complete binary tree of positive even depth and
join all its leaves to one new vertex. There are exponentially
many independent cycles in the depth, all in a single block.
Removing the new vertex leaves the tree. Removing any tree
vertex leaves each component in contact with the new vertex.

Here is a stronger version. Call the chosen vertex $o$ the hub.
A cactus is a graph in which each edge belongs to at most one
simple cycle. We allow several components.

**Theorem.** Suppose $G-o$ is a cactus. On each cycle of $G-o$
at most one vertex of the hub's colour may have degree above two
in $G$. Then $G$ has induced squarefree Pauli certificates.
One may impose this condition separately in each block, choosing
a different hub each time. The [simplex](squarefree.md) and
[local equivalence](local-separability.md) apply.

For instance, take an even cycle and join a new vertex to any
subset of one colour. The cycle can be arbitrarily long, and
the hub can be adjacent to an entire colour. Another consequence
is that every bipartite subdivision of a wheel qualifies when
the rim is the only cycle after hub deletion and at most one
rim junction has the hub's colour. The proof below also works
with arbitrary trees growing off the cactus under the stated
degree condition.

The [marked path proof](outerplanar.md) removes the degree
condition on the cycles and lets $G-o$ be any outerplanar graph.

## Two contacts, one shared

We strengthen the [path reduction](path-reduction.md), keeping
its notation $v,a,b,B,A,D,\Delta,r,s,c$. To certify $G$ from
$H$ and $J_*$ it suffices to have any of
$$
 \min(|A|,|D|)\le1,\qquad |\Delta|\le2,\qquad
 \min(|A|,|D|)=2\ \text{ and }\ A\cap D\ne\varnothing .
$$
In testing these conditions we may first discard any common
contacts isolated in $B$. Such a vertex $i$ contributes
$1+2z_i$ to both $r$ and $s$, and one to $c$. Thus it preserves
$2rs\ge cr$, the scalar comparison sufficient for (1) in the path proof.
The disjunction persists under deletion of sites of $B$.

The new cases reduce to a single calculation. Choose $E=A$ or
$E=\Delta$ with $E=\{i,j\}$ and $j\in D$, after interchanging
$a,b$ if needed. Let $g_{pq}$ denote the part of $-\log Z_B$
of parity $p,q$ on $A,D$. Write
$$
 u=\exp(2g_{10}),\qquad h=\exp(2g_{01}),\qquad k=\exp(2g_{11}).
$$
As before $r=uk$, $s=hk$ and $c=uh$. Every term of $g_{10}$
meets $E$ oddly. Split it as $x+y$ according as it contains
$i$ or $j$. Then $x^2=y^2=0$. Write
$$
 2rs-cr=hk\big(1+2u(k-1)-(u-1)^2\big).
$$
The negative contribution has magnitude $8hkxy$.
We will cover it from $4hkx(k-1)$, using $u\ge2x$.

Delete $i,j$ from $B$, obtaining $C$. Denote by $l$ the part
of $-\log Z_C$ odd on $D\cap C$. In the part of $-\log Z_C$
odd on the surviving neighbours of $j$, write $m$ for the
terms odd on $D\cap C$ and $n$ for the even ones. Thus $m\le l$.
With $z_i=0$, the terms of $-\log Z_B$ containing $j$ sum to
$z_j\exp(2m+2n)$ by deletion. Since $j\in D$, the parts even
and odd on $D$ are respectively
$$
 y=z_j e^{2n}\sinh(2m),\qquad t=z_j e^{2n}\cosh(2m).
$$
Both meet $E$ oddly. With $L=e^{2l}$ we obtain
$$
 L(t-y)=z_j e^{2n+2(l-m)}\ge0,\qquad
 y\le 2m t\le (L-1)t .
$$
The middle comparison uses the nonnegative series of
$w\cosh w-\sinh w$. In a product already containing $i,j$
we may replace $hk$ by $L$, since $hk=s$.

* If $E=A$, then $t$ belongs to $g_{11}$. Hence
  $hkx(k-1)\ge 2hkxt=2Lxt\ge2Lxy$.
* If $E=\Delta$, then $t$ belongs to $g_{01}$, while $l$
  belongs to $g_{11}$. Hence $h\ge2t$ and $k\ge L$, so
  $hkx(k-1)\ge2txL(L-1)\ge2Lxy$.

This proves $2rs\ge cr$ in both cases and establishes the rule.

## Peeling the graph away from the hub

Induct on the order. The hypothesis survives vertex deletion,
using the cactus itself when the hub is absent. Cacti have
certificates by the block rule for edges and even cycles.
Handle isolates and leaves in $G$ by that same rule. We may
therefore suppose that the minimum degree in $G$ is at least
two. Write $R=G-o$. Every leaf of $R$ is adjacent to $o$
in $G$ and its parent has the hub's colour. In particular
$R$ has no isolated vertices.

Suppose some parent $a$ of a leaf $v$ has at most one
nonleaf neighbour in $R$. Use the rule with $b=o$. The
other leaf neighbours of $a$ are isolated common contacts
in $B$. Removing them leaves $|A|\le1$. Deleting $v$ preserves
the hypothesis. In the merged graph use $f$ as hub. Its
deletion leaves $R-\{a,v\}$, and the degrees of surviving
vertices of the hub's colour do not increase. This proves
the induction step. It settles the forest case, since the
second vertex on a longest path in a tree has the required
property.

Otherwise strip all leaves of $R$ once. The remainder has
minimum degree at least two, since every parent had at least
two nonleaf neighbours. In one component take a leaf block.
It is a cycle with at most one vertex $p$ meeting the rest of
the component. Allow $p$ to be absent. Away from $p$, a cycle
vertex of the opposite colour to $o$ has no leaf neighbours
in $R$, so its only possible contact off the cycle is $o$.

Choose a cycle vertex $v$ of the hub's colour of degree two
in $G$. If possible choose it with neither neighbour equal to
$p$. For its neighbours $a,b$ the two contact sets then each
contain just the next cycle vertex and possibly $o$. Either
one has size one or both include $o$, so the rule applies.
On a square even a neighbour equal to $p$ causes no problem.
The other neighbour has at most two contacts and shares the
fourth vertex of the square with $p$.

In these applications deletion of $v$ breaks the cycle.
Merging its two neighbours shortens it by two, or on a square
cancels both edges to the fourth vertex. Any contact with
the hub is updated by parity. Away from the hub the cycle
was attached at most at $p$, so no other cycle changes.
No surviving vertex of the hub's colour gains degree, and
$f$ is of the other colour. Thus the induction applies to
both smaller graphs.

There is only one possible exception to the choice of $v$.
On a cycle of length at least eight, at most two candidates
are adjacent to $p$ and at most one has high degree. On a
hexagon the exception requires $p$ opposite in colour to $o$
and the vertex $w$ across from $p$ to have high degree.
This $w$ has a leaf neighbour in $R$. If either cycle
neighbour of $w$ sees the hub, reduce at that leaf with
$a=w,b=o$. After ignoring its leaf siblings, $A$ consists
of the two cycle neighbours and shares one with $D$. The
merged graph satisfies the hypothesis as in the forest step.
If neither sees the hub, choose either of the other two
vertices of the hub's colour as $v$. Its neighbour towards
$w$ has degree two, giving the path reduction. This completes
the proof.

## How much of the diagonal must be copied?

The stronger contact rule still has a limit. Take four isolated
sites in $B$ and let $A,D$ partition them into two pairs. The graph
$G$ is a tree. Here $c=rs=\prod_{i\in B}(1+2z_i)$. At full
squarefree degree the operator $2rsF-c\tau_A F$ has expectation
$2\cdot2^4-4^2\cdot2^2=-32$ in the all-minus $X$ word. The same
holds on interchanging $A,D$. Thus even the operator comparison
in (1) fails.

There is an exact test for the remainder (3) in the Pauli
product cone. Use the negative sector of (3) divided by two
at fixed $X_v$ sign, with the logical bit $j$ as in the path
proof. For each coefficient choose a Pauli product preparation
on $j,B$. Define $C$ on $B$ by taking the $j=0$ diagonal entry
of just the terms using $X$ or $Y$ on the logical qubit.
Their $j=1$ entry is the same. For both signs of $X_v$, require
a choice satisfying
$$
                 C\le_P 2rsF_{ij}
       \quad\text{at both positive-sector words }(i,j).
$$
This is necessary and sufficient. For sufficiency lift the
$X,Y$ terms as before. Put each logical $Z$ projector directly
on its single computational word of negative parity sector,
without copying it. The displayed inequalities supply the
remaining positive-sector entries.

For necessity condition any product preparation of (3) on
the indicated $X_v$ outcome and divide by two. Project its
$a,b$ factors onto the negative sector. Unless both use
$X$ or $Y$, the result is diagonal on the logical qubit.
Otherwise the two surviving amplitudes have equal modulus
and their ratio is one of $1,-1,i,-i$. Thus this term gives
a transverse Pauli projector up to scale. Its two original
positive-sector diagonal entries are exactly the corresponding
contribution to $C$, and all other terms contribute positive
products there. This proves necessity.

In the tree example the logical graph is a four-leaf star.
On each edge the $X,Y$ terms at the centre in the three-term
edge preparation have diagonal sum $2I$ on the leaf.
Gluing at the centre multiplies these sums, since one diagonal
factor kills the off-diagonal entry. Hence $C=16I$ at full
degree, while each available diagonal is a product in the $X$
basis times two with smallest eigenvalue $32$. The exact test
has room to spare where copying the whole diagonal fails.
It remains open whether it can always be met under the two
smaller certification hypotheses.

The [simultaneous bound](incidence-split.md) satisfies this test
for all splits of the marked terminal of an incidence graph, even
with one additional site of arbitrary degree.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hub_reduction_check.py` with assertions enabled.
The [checker](hub_reduction_check.py) makes 1,929,216 scalar
comparisons on all labelled bipartite backgrounds with three
or four contact sites and two opposite sites. It also checks that
a valid reduction preserving the hypothesis exists on 26,778
labelled graphs of minimum degree at least two with colour sizes
$(4,4),(5,4),(4,5)$ and a specified hub in the first colour.
