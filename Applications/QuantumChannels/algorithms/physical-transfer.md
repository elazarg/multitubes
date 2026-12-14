# Using polynomial certificates at physical noise levels

In the [one-site reduction](independent-split.md), copying a diagonal
can cost too much. We will copy just part of it. A positive averaging
map turns bounds on squarefree coefficients into bounds on a physical
state. This lets us separate two tasks. Deleting the degree-two site
requires only a theorem about independent noise. On the graph with
its neighbours merged we can use polynomial certificates, even if
some noise parameters have already been fixed.

**Theorem.** Start with any subgraph of $K_{5,n}$ and choose two
sites $a,b$ on the $n$-site side, with neighbourhoods $A,D$.
Suppose
$$
   |A\setminus D|\le1,\qquad
   A\triangle D\notin\{N(w):w\ne a,b\text{ on the same side}\}.
$$
Add any number of new terminals, each adjacent just to $a,b$.
The colour test
decides full separability under independent noise on this graph
and every induced subgraph. The [local assertion](local-separability.md)
holds at positive singular passes on connected induced subgraphs.

For example take $A=\{1,2,3\}$ and $D=\{2,3,4,5\}$. All types
except $\{1,4,5\}$ can occur together with arbitrary multiplicities,
including further occurrences of both endpoint types. Neither
neighbourhood contains the other.

The [pair rule](pair-doubling.md) removes the absence hypothesis
when the symmetric difference has size at most two. The new
terminals may also be replaced by a [marked expression](physical-substitution.md).

For a repeated symmetric difference of any size the
[mixed-copy rule](mixed-copies.md) gives a result at positive
singular passes where the other copies have combined coherence
at least $(3-\sqrt5)/2$.

The [physical cost comparison](physical-twins.md) removes the
absence hypothesis entirely in the sixth-terminal theorem.

## Averaging over the formal sites

Take a strictly passing positive background $B$. Leave variables
$z_i$ on any subset $U$ and fix all others at their physical
coherences $t_i$. Discard squares of the formal variables.
Write
$$
 Z=Z_B(z),\qquad F=\prod_{i\in B}(I+z_i K_i^B)/Z,\qquad
 R_A=Z_B(-_A z)/Z .
$$
Here $-_A$ reverses signs, including those at fixed sites in $A$.
Let $V$ denote the physical numerator and $r_A=Z_B(-_A t)/Z_B(t)$
the actual ratio. Use $\le_{\rm sep}$ for the order of fully
separable operators, coefficientwise on series. The Pauli product
cone also works throughout the averaging step. For any table $L$ put
$$
             \mathcal E(L)=\sum_{S\subseteq U}
             t_S Z_{B-S}(t) [z_S]L .
$$
This is a positive map. It recovers $\mathcal E(F)=V$ by
multiaffine multiplication. It generally does not preserve products.

**Lemma.** For every $L\ge_{\rm sep}0$,
$$
 \mathcal E(R_A L)=\sum_{S\subseteq U}t_S Z_{B-S}(-_A t)[z_S]L
                    \le_{\rm sep} r_A\mathcal E(L).             \tag{1}
$$
One can apply the bound repeatedly to any product of sign ratios.

**Proof.** The average extracts all squarefree coefficients of
$ZL$ and evaluates those monomials at $t$. Multiplying $L$ by
$R_A$ simply changes the polynomial $Z$ in that description.
Deletion decreases the sign ratio, because in its logarithm
it removes precisely the terms meeting the deleted sites.
The [signed logarithm](signed-log.md) converges absolutely here
and also gives nonnegative formal coefficients of every $R_A$.
Thus after multiplying by one ratio we may apply the lemma again.
$\square$

There is a useful extension when a mask meets fixed sites.
Suppose every induced squarefree operator on $B$ is separable.
Before fixing any variables, every Taylor coefficient of $F$,
including repeated powers, is separable. In fact the
[simplex expansion](squarefree.md) gives
$$
             F=\sum_{S\subseteq B}z_S\frac{Z_{B-S}}{Z_B}\widehat Q_S .
$$
The scalar quotients have nonnegative logarithms. Consequently
$F(-_A z)\le_{\rm sep} F$ even after fixing some variables and
keeping the rest squarefree. Absolute convergence follows at
the strictly passing background. This comparison reverses
variables in both the numerator and the denominator.

## The cost of returning a logical qubit

Use $B=G-\{v,a,b\}$, $A=N_B(a)$, $D=N_B(b)$ and
$N=A\triangle D$. In this calculation $B$ may be a single
component of that background, with the masks restricted to it.
Write $r=r_A$, $s=r_D$, $c=r_N$, and $\tau_A$ for conjugation
by the Pauli $Z$ string on $A$. Add a logical site $f$ at $N$.
The unnormalized threshold table on this graph is
$(c+K_f)\widehat V$, with hats dressing the generators by
their new $Z_f$ factors.

Say that a number $d$ suffices if, when lifting this table to
two sites as in the [parity construction](independent-split.md#constructing-the-state),
the diagonal copied to either opposite-parity word costs at most
$d rs V$ in the separable order relative to the signs of that word.
The flip is inserted in the prescribed parity only. In the units
of the normalized logical state the cost bound is $d rs/c$.

Suppose $F$ and the following linear coefficient at $f$ have
fully separable coefficients,
$$
                     M=(R_N+K_f)\widehat F .
$$
The physical threshold is
$$
       (c+K_f)\widehat V=\mathcal E(M)
                         +\widehat{cV-\mathcal E(R_N F)} .     \tag{2}
$$
The second summand is separable by (1), and computational at
$f$. Place it directly on the prescribed words without copying.
There are two useful bounds for the first summand.

* If $A,D\subseteq U$ and $|A\setminus D|\le1$, then $d=2$
  suffices. Copy its diagonal at fixed bit of $b$. Relative to
  the signs at the destination the cost is
  $\mathcal E(\tau_A R_N F)$. Since
  $\tau_A F=R_A F(-_A z)$, coefficientwise
  $$
          \tau_A R_N F\le_{\rm sep}R_N R_A F
                       \le_{\rm sep}2 R_A R_D F .               \tag{3}
  $$
  The second inequality is the [one-private-contact comparison](three-extra.md).
  It remains valid with fixed sites. The deletion in that proof
  is at the formal private site. All odd-part projections are on
  formal masks. Signed ratios and deletion quotients still have
  nonnegative coefficients by absolute convergence. For mask
  inclusion, adding a formal site $i$ increases the ratio by
  $2z_i$ times a sign ratio on $B-i$ times $Z_{B-i}/Z$.
  Thus every comparison in the proof survives. Apply (1) twice.
  If $A\subseteq D$, the factor is one by mask inclusion.
  With induced squarefree certificates on $B$, it is enough to
  keep just $A\setminus D$ formal among the contacts. The preceding
  Taylor comparison gives the first inequality of (3). For the
  second, perform the one-private-contact proof before setting
  the fixed variables to their actual values, retaining all
  powers of those variables. Only the private variable is required
  to have square zero. In particular the odd-part projections
  use the parity of the full exponent sum, including repetitions.
  Evaluate the absolutely convergent inequalities afterwards.
* Suppose instead we have a Pauli preparation of $M$ with the
  [transverse bound](incidence-split.md) for this split at
  factor $d$. This means the zero-bit diagonal $C$ of the terms
  transverse at $f$ satisfies $\tau_N C=C$ and
  $\tau_A C\le_{\rm sep} d R_A R_D F$. Copy only those terms.
  Their two diagonal entries coincide. Applying (1) twice again
  gives the claimed physical cost.

## Combining different choices on different components

For the [physical threshold test](independent-split.md#the-test-at-one-threshold)
write $r,s,c$ now for the ratios on the whole background and put
$z=ct_at_b$. At a positive singular pass it suffices to have
$$
                  \prod_j d_j < (1+1/z)c/(rs),                \tag{4}
$$
where $d_j$ suffices on component $B_j$. Retain the hypotheses
of that test on the two smaller graphs for the global and
local conclusions respectively.

Indeed lift each component at the same prescribed parity, choosing
which bit to hold fixed separately. Use the computational copy
map $\sum_{i=0}^1 |i\rangle\langle i,\ldots,i|$ at each endpoint.
This preserves full separability and tensors corresponding
matrix entries. On the prescribed parity the logical blocks
multiply correctly, including their flips, since the masks are
disjoint and $c=\prod_j c_j$. Reverse the flip sign on exactly
one component when needed. The opposite sector is diagonal
and the bounds multiply by telescoping in the separable cone.
In the normalization of the physical test the allowance is
$1+1/z$, which proves sufficiency for the global conclusion.

For the diagonal span, mix in a small positive fraction of the
original lift copying the entire logical diagonal at fixed bit
of $b$. Its cost has a finite bound relative to $V$ by the
[erasure estimate](independent-split.md), or simply because
$V$ is interior at a strict pass under the smaller-graph
hypotheses. By (4) we still have a strict saving. The original
lift therefore supplies the logical variations and the excess
supplies the positive-sector variations exactly as in the
[span proof](independent-split.md#the-full-span).

The right side of (4) exceeds two. Indeed $x=rt_a$, $y=st_b$
satisfy $x+y<1+z$ and $z<1$, so
$(1+1/z)c/(rs)=(1+z)/(xy)>4/(1+z)>2$.

Consequently, in a smallest failure of either assertion at a
degree-two site, the following list cannot cover all components
of $B$. The last item may be used at most once.

* Any [outerplanar component](outerplanar.md) has factor one
  by the transverse bound at the added mark.
* If the contact sets on a component are nested and the smaller
  has size at most three, copying the whole diagonal at that end
  gives factor one. Indeed the [three-contact comparison](independent-split.md)
  costs $r$ when $A\subseteq D$, and $c\le s$. The same applies
  at arbitrary size if the component has induced squarefree
  certificates. The direction of inclusion can change between
  components.
* One component may instead have factor two. Examples include
  a merged graph satisfying (3) with the coefficient preparations,
  or one with at most three sites of degree above two in the
  colour opposite $f$, by the [factor-two bound](three-extra.md).

## A sixth terminal and its copies

To prove the theorem, consider a smallest failing induced
subgraph. It is two-connected by joining. At least one new
terminal $v$ remains by the [five-terminal theorem](squarefree-flow.md),
and both endpoints remain since otherwise $v$ would be pendant
or isolated. Deleting $v$ gives a smaller induced subgraph.
After merging its two neighbours the other new terminals are
isolated, leaving at most five original terminals. This proves
the smaller physical hypotheses. Include the other new terminals
in both contact sets, which leaves their difference unchanged.

Keep all surviving original terminals, the new isolates and $f$
formal. If an original terminal was deleted, the merged graph
apart from isolates has at most four terminals. Use its
[induced squarefree certificates](squarefree-four.md) with
all variables formal. Otherwise the absence hypothesis still
holds. We need $F,M$ on the whole background. Start with one
representative of each neighbourhood, including $f$ as the
unique representative of $N$. This graph and its induced
subgraphs have squarefree certificates by the five-terminal
calculation, with leaves and isolates included by joining.
Now [split the other representatives](squarefree-split.md)
to their actual multiplicities and coherences. Each such step
preserves coefficientwise Pauli preparations at the remaining
formal sites. The constant and linear terms at $f$ give the
required preparations, taking the zero-bit block for the
constant. Here the absence hypothesis lets us leave $f$ formal.
In either case apply (3) globally and use (4) with the
whole background as one piece. This proves the theorem. $\square$

## Adding common neighbours on the opposite side

There is a second use of the five-terminal theorem. Take $a,b$
among six terminals, with neighbourhoods $A,D$ in the opposite
colour of arbitrary size. Assume the global and joint conclusions
on the starting graph and its induced subgraphs, taking the joint
conclusion on connected graphs. Give $a,b$ any number of new
private common neighbours. The conclusions survive if either

* $A\subseteq D$, with no degree bound, or
* $A\setminus D=\{i\}$ and no site in $D\setminus A$ has the
  same neighbours as $i$ on the other four terminals.

For example, from any subgraph of $K_{5,n}$ choose a terminal
$b$ and an opposite site $i$ missing it. Add a sixth terminal
$a$ joined just to $i$, then any number of private common
neighbours of $a,b$. The second condition asks that the pattern
of $i$ on the four remaining terminals be absent among the
neighbours of $b$.

To prove the claim take a smallest failing induced subgraph.
All six terminals must remain. Use one of the new neighbours
as $v$. In this application extend $A,D$ to include all the
other new neighbours. Deleting $v$ gives a smaller instance.
Merging $a,b$ gives five terminals and the background $B$ has
only four. Thus $B$ has the [induced squarefree certificates](squarefree-four.md)
needed for the version of (3) with fixed contacts.
On the merged graph leave all five terminals formal, including
$f$. If there is a private site $i$, leave it formal too.
It has a unique neighbourhood there, since exactly the sites
of $A\triangle D$ meet $f$ and the other four incidences
distinguish $i$. Split the other representatives as before.
Apply (3) and (4) to finish. This proof needs only the global
hypotheses if only the global conclusion is desired.

The [copy calculation after merging](opposite-twins.md) removes
the uniqueness condition on $i$ at every degree.

## A bound on any oriented edge

The same averaging map applies on graphs with no low degrees.
Choose any edge $ij$, take $B=G-\{i,j\}$, $A=N_B(i)$,
$D=N_B(j)$ and $N=A\cup D$. Use $r,s,c$ as above. In this
paragraph dress all generators in $G$. If $F$,
$M_i=(R_A+K_i)F$ and
$$
          L R_D M_i+(R_N+K_i K_j)F                              \tag{5}
$$
have separable coefficients for a constant $L\ge0$, then the
[oriented cost](stationary-edges.md#a-test-with-no-choice-of-orientation)
at the physical background is at most $L$.

Indeed average (5). By (1) the first part is dominated by
$L s\mathcal E(M_i)$, in turn dominated by $Ls(r+K_i)V$.
The joint selection is exact, and $\mathcal E(R_N F)$ is
dominated by $cV$. Adding the separable differences gives
$$
                 (L s(r+K_i)+c+K_i K_j)V .
$$
This is precisely the required table. In particular, taking
all variables formal gives a finite sufficient test independent
of noise even for multipliers above one. Two orientations with
$L=4$ would exclude that edge in a smallest joint failure by the
[stationary inequality](stationary-edges.md). The argument does
not establish such certificates for every graph.

The [support-dependent test](flip-components.md) allows both
directions to contribute, at different prices on every restriction.

## Formalization

Written proof without Lean verification. The [exact check](physical_transfer_check.py)
uses 64 labelled five-site backgrounds at two choices of formal sites.
It checks 49,152 entries of (1), 82,944 entries for (3), 49,152 for
the oriented edge and 1,536 choices of computational signs in the
component construction. A separate calculation compares both signs
of each coefficient in the induced basis when a contact is fixed.

```sh
python3 -B Applications/QuantumChannels/algorithms/physical_transfer_check.py
```
