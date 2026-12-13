# Nine numbers per path

**Theorem.** The [squarefree operator](squarefree.md) of any bipartite block
of cycle rank at most three is a nonnegative integer sum of locally commuting
stabilizer columns. Thus the colour partial transpose decides full separability
under independent phase noise on graphs made of such blocks. This includes
every bipartite subdivision of $K_4$.

The number of independent cycles of a connected graph is
$r=|E|-|V|+1$. It cannot increase in a connected subgraph. Thus the
theorem applies to all the induced blocks needed in the simplex proof and
can be combined with the other block classes in [Result 49](../../../RESULTS.md#result-49).

## What needs checking

Suppress degree-two vertices of a two-connected block other than a cycle.
The resulting core has no loops, since a loop would give a cut vertex.
It has at most $2r-2$ terminals since the sum of their degrees minus two
per terminal is $2r-2$. Two terminals give [parallel paths](theta-dephasing.md).
At rank three the remaining degree lists are $(4,3,3)$ and $(3,3,3,3)$.
In the cubic case a double edge forces an opposite double edge.
This gives exactly three more cores. Each link represents an arbitrary
path, with length parity fixed by the terminal colours.

| Core | Link order | Inequivalent masks for terminals of colour one |
| --- | --- | --- |
| Triangle | 01, 01, 02, 02, 12 | 0, 2, 6 |
| Square | 01, 01, 23, 23, 02, 13 | 0, 1, 3, 5, 6 |
| Complete | 01, 02, 03, 12, 13, 23 | 0, 2, 6 |

Bits run from least significant first, starting at terminal zero. The masks
are representatives under core automorphisms and colour exchange. Place
any direct edge first among parallel links.

## Columns and their inverse

Use the notation $h_X=(-1)^{|X|+e(X)}$. On a connected support $T$
choose a space $W$ of sides of cuts with even crossing degree everywhere,
including the trivial sides. Each cut crosses entire links and cannot
cross a bridge. It is determined by the crossed links $F$ and the retained
terminals. Check that $F$ has even incidence and that side membership
alternates on crossed paths and is constant on the rest. Only complete
links (paths entirely in $T$) take part. Hanging trees stay with their root.

Use the column $P_T=\sum_{X\in W}h_X\xi(X)K_X$ with a nontrivial
character $\xi$ and $\xi(T)=h_T$. Multiply on components.

* At odd rank choose the nonempty feasible $F$ with most links, breaking
  ties by smallest mask. Take the two sides with $\xi=-1$ and the trivial
  pair. Existence also follows from the alternating form on the odd
  dimensional cycle space of a bipartite graph. Its radical contains
  a nonzero cut.
* At rank two on both doubled sides use all eight sides. Put
  $\xi=(-1)^{b+j}$ where $b$ is membership at the joint or on the
  connecting bridge and $j$ counts crossed cycles.
* At rank two on the complete core with monochromatic terminals cross
  the unique four-cycle. Use the two sides and the trivial pair.
  Set $\xi=1$ on the proper side containing all terminals, $-1$ on
  its complement.
* Otherwise take $P_T=I+K_T$.

For adjacency $M$ and degree diagonal $D$ on $T$, $Mx=Dx$ modulo two for
each side. This gives common local Pauli axes. The polar form of the
exponent of $h$ is $x^\top M y=x^\top D y$. It vanishes on the span of
the all-ones vector and one side by alternation and
$\mathbf1^\top M x=x^\top D\mathbf1=x^\top Mx$. For the eight-side case,
the degree sum in the intersection is even. The cycles contribute even
degrees and each bridge has both ends together. Thus $h\xi$ is a character
and $P_T$ is a valid column with leading coefficient one.

Mark $S\subseteq T$ and let $g(T,S)$ be $h_T h_S$ times the coefficient
of $P_S$ in $K_T$. It multiplies over components and equals one for
$S=T$ or $S=\varnothing$. The empty case follows by induction using
$\sum_{X\in W}\xi(X)=0$. Otherwise on a connected component use

$$
 g(T,S)=-h_T\sum_{X\in W,\ S\subseteq X\subsetneq T}\xi(X)g(X,S).
$$

At every step each surviving vertex has even degree into the discarded
side. Thus the original coefficient is $h_{T\setminus S}g(T,S)$.
Incomplete links cannot have adjacent marked and unmarked sites in $T$,
since a bridge cannot be cut. A complete link is either unmarked, wholly
marked or partially marked in a single colour. In fact the first cut
separating a mark from its neighbour alternates along the path and
keeps all marks. Other patterns give zero. Delete crossed links after
checking their marks survive. Surviving internal sites are isolated,
and isolated terminals with their tails contribute one. Recurse on
the retained uncrossed links with unchanged types.

In the [obstruction](squarefree.md#a-limitation-at-arbitrarily-large-girth),
crossing either doubled side or both now gives $1+1-1=1$. This restores
the missing term and the negative coordinate becomes zero.

## The multilinear form

The desired coefficient is

$$
 [z_{V\setminus S}]\frac{\sum_{T\supseteq S}h_{T\setminus S}
       g(T,S)z_{T\setminus S}}{Z_{G-S}} .
$$

Fix the terminal marks. Sum over terminal sets $A$ present in $T$ and
partitions $\pi$ of the absent terminals. The weight for $u$ unmarked
terminals is $(-1)^{u+|\pi|}|\pi|!$. Indeed factor out the terminal
constant of $Z_{G-S}$, the product of signed sums on the unmarked
interiors. Expand the remaining reciprocal geometrically. Each factor
takes one block of absent terminals and reverses signs next to them.
A direct edge inside a block gives a minus. Each terminal chosen in
the numerator also reverses adjacent signs if unmarked.

Each link supplies five incomplete entries (ends absent in separate
blocks, absent together, first only present, second only present,
both present) and four complete entries (empty, full, partially marked
in colour zero or one). Use a complete entry only when both ends are
present. Multiply one entry per link, the partition weight and the
inverse $g$ on the typed complete links. Sum over the choices. This
is multilinear, so the following generators suffice.

* Unmarked direct link. Use $(1,-1,1,1,0;-1,0,0,0)$.
* Unmarked with $k>0$ interior sites $Y$. Use
  $(H,G,H,H,G+1;-1,0,0,0)$. Here $H$ extracts $z_Y$ from the product
  of the two single-end flip ratios and $G$ from the simultaneous flip.
  A flip ratio divides the sign-reversed signed sum by the original.
  Joint presence excludes the complete monomial of sign $-1$, giving
  the extra one. Log positivity gives $G\ge0$ and the path determinant
  gives $H-G=2^{k+1}$. Thus use $(H,G)=(4,0)$ and add nonnegative
  multiples of $(1,0,1,1,0)$ and $(1,1,1,1,1)$ padded by four zeros.
* Wholly marked. Use the unit vector of that complete type.
* Partially marked. Incomplete entries factor as $d(pr,pr,qr,ps,qs)$.
  Each interior run between marks loses its neighbours of marks in
  the numerator, so its restricted-to-original quotient has full-run
  coefficient at least one by [log positivity](signed-log.md). Their
  product is $d$. End pairs $(p,q)$ and $(r,s)$ give the contributions
  for absence and presence. At a marked end use $(1,1)$, filling unused
  entries arbitrarily. At an unmarked end with $k$ free sites up to
  the first mark use $(1,0)$ when $k=0$. For $k>0$ write the run as
  $Pj$ from this end. Multiply $Z_P/Z_{Pj}$ by the end-flip ratio on
  $Pj$ for absence or on $P$ for presence and extract the full run.
  Then $q\ge1$ and $p-q=2^k$ by the [two-end estimate](squarefree.md#unbounded-families-of-squarefree-certificates).
  With completion suppressed use products of pairs $(1,0),(1,1)$,
  allowing only the second at marks. These cover mixed colours.
  For a single mark colour the appropriate complete entry is a sign,
  since all interior sites are forced. Allow either sign and take
  $d=1$ with base pair $(1,1)$ at marks, $(3,1)$ at unmarked ends
  of the mark colour and $(1,0)$ elsewhere. Same colour forces
  $k\ge1$. Subtracting the base leaves a nonnegative combination of
  $(1,0),(1,1)$ at each unmarked end. On expansion all extra terms
  have completion suppressed.

## Formalization

Written proof with a finite integer calculation, without Lean formalization.
Run from this directory with Python 3 and NumPy.

```sh
python3 -B squarefree_rank3.py
python3 -B squarefree_rank3_check.py
```

The [first program](squarefree_rank3.py) checks all **13,076,768** products
of distinct generators for the eleven cases. Signed 64-bit integers
suffice. There are at most 16 terminal sets, 15 partitions of weight at most
24, and $5^6$ choices of link status. Each recursive cut destroys a cycle,
giving $|g|\le6^3$. The entries have magnitude at most nine. Even
$16\cdot15\cdot24\cdot5^6\cdot6^3\cdot9^6<2^{63}$.

The [cross-check](squarefree_rank3_check.py) verifies the colouring orbits,
the character identities and the polar form on every connected link set.
It builds actual columns on
the shortest simple subdivisions and on each single-link extension by
two edges. It compares all 120,640 coordinates on these 74 inputs with
direct triangular elimination. It also tests positivity with the same
columns on all induced supports and checks the full decompositions
using the [signed subgroup and convolution verifier](squarefree_check.py).
