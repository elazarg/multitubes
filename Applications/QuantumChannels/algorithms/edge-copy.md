# Restoring repeated sites around an oriented edge

The [oriented operator](oriented-edge.md) allows a charge
of just two units for a split with two private contacts.
Can we prepare it once per neighbourhood type, then put
back the repetitions at the actual noise levels? The difficulty
is that deleting one site changes three sign ratios at once.
A triangular matrix keeps track of all three.

**Theorem.** Distinguish an edge $f,i$ of a bipartite graph. Suppose
the following operators have Pauli product preparations.

* The ordinary $Q$ on every induced subgraph omitting $i$.
* The oriented $E_{f,i}$ on every induced subgraph retaining both ends.

Choose any independent set outside the two ends, each chosen
site of degree at most five. Replace each chosen site by any
positive number of independent copies with its neighbourhood.
Fix arbitrary coherences in $(0,1)$ at these copies. Then all
three rows in (1) below still have Pauli product preparations
coefficientwise in the remaining squarefree variables.

In particular this conclusion keeps both ends formal. It puts
no bound on their degrees or on the size of the graph.

## Three simultaneous preparations

Use $L=G-\{f,i\}$, with $r,s,c$ the sign ratios on $L$ for the
remaining neighbours of $f$, of $i$ and of both together.
Put $P=K_f$, $U=K_i$, $V=\prod_{j\in L}(I+z_j K_j)$, $F=V/Z_L$,
using the generators of the whole graph. Use $z_f,z_i$ as tags.
The three rows, numbered from zero, are
$$
 \mathbf F=
 \begin{pmatrix}
 F\\ z_f(r+P)F\\ z_f z_i(rs+c+sP+PU)F
 \end{pmatrix}
 = M^{-1}\mathbf V,\qquad
 \mathbf V=\begin{pmatrix}1\\z_f P\\z_f z_i PU\end{pmatrix} V,
 \tag{1}
$$
where
$$
 M=Z_L\begin{pmatrix}
 1&0&0\\ -z_f r&1&0\\-z_f z_i c&-z_i s&1
 \end{pmatrix}.
$$
Before fixing any sites the hypotheses give exactly the required
preparations, by conditioning on the omitted computational bits.
All operator inequalities below are coefficientwise in the Pauli
product cone. Matrix inequalities are entrywise and coefficientwise.
Scalar series in previously fixed sites converge absolutely at the
specified values, since those sites are independent. At any given
formal degree the only denominators required are powers of the
individual $1-z_j$ there, allowing also sign changes.

Remove the next site $h$, writing (1) now on the smaller graph.
All contacts $N$ of $h$ are formal. Write a superscript minus for
reversing the signs on $N$, including any tag there. The matrix
before removal is exactly $M-z_h M^-$ by deletion, since the
tags record the selected endpoints in each entry of $M$.
Define
$$
 W=M^{-1}M^-,\quad M_0=M|_{z_N=0},\quad
 C=M^{-1}M_0,\quad B=M_0^{-1}M^-,\quad W=CB .
$$
Both $W,C$ are nonnegative. Indeed put $w=Z_L^-/Z_L$,
$x=z_f r$, $y=z_i s$, $d=z_f z_i c$. The diagonal of $W$ is $w$
and the entries $10,21,20$ are
$$
 w(x-x^-),\qquad w(y-y^-),\qquad w(d-d^-)+y W_{10}.
$$
Use $R_J R_K\ge R_{J\triangle K}$, since the difference of
the logarithms has nonnegative coefficients by the
[signed logarithm](signed-log.md). For $C$ replace $w$ by
$Z_L|_{z_N=0}/Z_L$ and each sign change by setting the contacts
to zero. The claim follows by the same logarithm and deletion.

Let $T$ be the Pauli $Z$ string on $N$ and write $E,O$ for
the even and odd parts of $\mathbf F$ under conjugation by $T$.
Before removal the constant and linear coefficients in $z_h$ are
$$
 D_0=I_h E+Z_h O,\qquad D_1=(W+X_h T)D_0 .
$$
Both are prepared by induction. Conditioning the first on the
positive computational bit gives $\mathbf F$. In the second,
group the products by the axis at $h$, writing $P_j$ for their
unsigned sums with that site erased. Thus
$$
 P_X+P_Y+P_Z=W E,\qquad P_X\pm TE\ge0.
$$
The key is to arrange
$$
                         W P_X\ge E.                         \tag{2}
$$

## The reserve

Use subscripts for total degree on $N$ from here on. We have
$C_0=B_0=I$, $C_1=B_1$ since $C=(B^-)^{-1}$. Write
$\mathbf F=C\mathbf L$ with $\mathbf L=M_0^{-1}\mathbf V$.
In $[z_J]\mathbf L$, extracting on $N$ only, precisely $J$
is selected among the contacts. This holds also for a tag
because $M_0^{-1}$ cannot supply that tag. For nonempty $J$
average $[z_J]\mathbf F$ over conjugations by the Pauli $Z$
strings on odd subsets of $J$. Only the empty and full
selections survive, with signs plus and minus. Thus
$$
 [z_J]\mathbf L\le ([z_J]C)\mathbf L_0,\qquad
 E\le C C_{\rm even}\mathbf L_0 .
$$
The last inequality retains just the even selections in
$\mathbf L$.

We can require $P_X\ge(I+B_1)\mathbf L_0$. In degrees zero
and one the even selection must be empty, so $E$ in those
degrees is exactly the right side. Make $P_X$ diagonal at the
contacts by averaging conjugations by $Z$ at each contact.
At the unique contact of degree one, if present, couple the
conjugation to conjugation by $X_h$. This fixes $D_1$ because
selection of that contact is exactly the odd parity, carried
by $Z_h,Y_h$. These averages preserve the axis groups. Now
$T$ acts by a sign in each computational sector and
$P_X\pm TE\ge0$ gives the claim. Consequently (2) follows from
the scalar matrix inequality
$$
             W(I+B_1)-C C_{\rm even}\ge0.                    \tag{3}
$$

## A finite calculation independent of the exterior

We prove (3) through contact degree five. Fix a nonempty
support in $N$, setting unused contacts to zero. If a contact
tag is omitted, entries carrying it vanish and the other
entries are unchanged by treating it as a noncontact.
Write $m$ for the number of ordinary labels in the support.
At most one tag is in the support. On the exterior obtained
by deleting all contacts and endpoints let $q_J$ be the sign
ratio for the symmetric difference of the exterior neighbourhoods
of the labels in $J$. Labels include $f,i$ and we concatenate
them for union. Thus $q_\varnothing=1$.

Here are the entries of $B$ in positive contact degree.
Strip off the factors $z_f,z_i,z_f z_i$ in entries $10,21,20$
respectively, counting any contact tag in the degree before
stripping it. For ordinary subset $S$ put
$a=(-1)^{|S\cap N(f)|}$, $b=(-1)^{|S\cap N(i)|}$.
The diagonal coefficient is $q_S$ when the extracted monomial
omits the contact tag and zero when it includes it.
When neither tag is a contact the entries in order are
$$
 q_f q_S-aq_{fS},\quad q_i q_S-bq_{iS},\quad
 q_{fi}q_S-abq_{fiS}+q_i(q_f q_S-aq_{fS}).
$$
If $i$ is a contact, keep entry $10$ without that tag and
use $q_{iS},a q_{fiS}$ for $21,20$ with it. If $f$ is a
contact, keep $21$ without that tag and use
$q_{fS},b q_{fiS}+q_i q_{fS}$ for $10,20$ with it.
Other cases give zero. These formulas follow by multiplying
$M_0^{-1}M^-$, as the ordinary contacts are independent and
the sign reversal cancels their deletion signs.

Expand $C=(B^-)^{-1}$, assigning each ordered composition
$(j_1,\ldots,j_p)$ of degree $n$ the term
$(-1)^{n+p} B_{j_1}\cdots B_{j_p}$. Multiply in order in (3),
distributing the contact labels over the factors disjointly.
Each resulting monomial in $q$ is indexed by a partition
of the ordinary labels and the endpoints used by the entry.

For a list of disjoint nonempty blocks $H_1,\ldots,H_l$ use
the nonnegative polynomial
$$
 \sum_{\pi\vdash [l]}(-1)^{l+|\pi|}(|\pi|-1)!
       \prod_{J\in\pi}q_{\bigcup_{j\in J}H_j}.                \tag{4}
$$
Indeed append independent auxiliary vertices to the exterior,
one with the mask of each block as its neighbourhood. The
mixed coefficient of minus the logarithm of their signed sum
is (4), by expansion after dividing by the exterior signed sum.
The logarithm argument works for arbitrary masks.

For each partition of the labels, group its blocks in every
possible way and multiply (4) over the groups. The exact check
expresses each target as a nonnegative rational mixture of
these products averaged under permutations of ordinary labels
preserving incidence with the endpoint on the side of $h$.
The other endpoint is adjacent to none of the ordinary labels.
Thus one may use one starting partition per orbit and compare
totals on each orbit of monomials. The target is invariant.
For each degree $n$ the check uses both sides for $h$, both
choices of tag presence, every incidence count from zero to
$m$ and the three lower entries and one diagonal. The numbers
of nonzero targets in degrees one through five are
$20,32,44,56,68$. The constant term vanishes. This proves (3).

## Putting back the copies

Let $t$ be the odd sum of coherence products on the copies
divided by the even sum $b_0$, so $0<t<1$. First fix $h$ at
$t$. With $G_t=(I-tW)^{-1}$ the full column is
$D_0+tG_t D_1$ by division. The inverse has nonnegative
coefficients since $W$ has constant matrix $I$ in the formal
variables. Assign $D_0$ to the computational axis. The new
identity and unsigned $X$ parts at $h$ are $G_t E,tG_t P_X$.
Their required difference is
$$
 tG_t P_X-t^2G_t E=t P_X+t^2G_t(WP_X-E)\ge0 .
$$
This is exactly the condition for [physical substitution](physical-substitution.md)
by the union of the copies. Indeed the parity rule replaces
the four Pauli factors by the even and odd operators of the
union, using the displayed excess for the correction.
Divide the resulting numerator substitution by $b_0$, since
summing the two parities in the denominator replaces
$M-z_h M^-$ by $b_0(M-t M^-)$. This proves the induction.
$\square$

## What remains for a degree-two terminal

Take five old terminals and add a new one adjacent just to
$a,b$ on the opposite side. Write $A,D$ for their old
neighbourhoods. In the remaining cases choose the names so
that $|A\setminus D|=2$ and $|D\setminus A|$ is two or three.
Put $N=A\triangle D$ and choose $i\in A\setminus D$.
Merge $a,b$ to $f$ with neighbourhood $N$, discarding the
new terminal. Drop every other site of type $N$ and keep
one representative of each other type of size at least two.
Whenever old terminals are deleted, repeat this pruning on
the projected graph. The result is still an induced restriction
of the first reduced graph, even when more types coalesce.

**Reduction.** It suffices to prepare $E_{f,i}$ by Pauli
products on every induced restriction of this reduced graph
retaining $f,i$. This implies the global and local conclusions
of the [sixth-terminal theorem](physical-twins.md) for the
original graph and its induced subgraphs.

To see this, the ordinary hypotheses follow from the
[five-terminal calculation](squarefree-flow.md), including
all projections to fewer terminals. Isolates factor and
omitted leaves can be glued back. For the oriented row, attaching
a leaf at a terminal $j$ gives the same gluing rule as for $Q$.
Indeed, in the coefficient containing $j$, terms selecting
$j$ gain the leaf's $Z$ factor and terms taking $j$ from
the denominator gain its sign ratio. Both acquire the
leaf quotient with generator dressed at $j$. This follows by
deletion in $M$ for an ordinary terminal and directly from
(1) for $j=i$. These are exactly the two parts of the
edge coefficient glued at $j$. When $j$ is omitted one just
conditions on its computational bit.

Use the theorem to fix all representatives other than $f$
at their actual multiplicities and coherences. Call the
background without $f$ now $H$, write $R=R_N^H$ and dress
$F_H$ at $f$. The rows with $f$ give a preparation of
$$
                 R(F_H|_{z_i=0})+K_f F_H .
$$
Indeed its constant and linear coefficients in $z_i$ are
the last two rows with tags stripped, since
$R|_{z_i=0}=r$ and $[z_i]R=rs+c$. Add the omitted
$R(F_H-F_H|_{z_i=0})$ in the computational basis at $f$,
using the ordinary splitting theorem on $H$. Only the
first preparation needs a transverse budget. Its diagonal
at bit zero after conjugation by the $Z$ string on $A$ is
bounded by $2 R_A R_D F_H$ with the dressing removed,
by the [diagonal comparison](diagonal-weights.md) with
$w(S)=\mathbf1_{i\notin S}$. The private subsets of
nonzero weight are just the empty set and the other singleton.
The comparison uses only formal contacts and positivity of
the background coefficients, so it applies after fixing the
other sites. Average the preparation with its conjugate by $K_f$ for
invariance. The same bound holds since the first operator
commutes with $K_f$ and each transverse product contributes
equally to the two diagonals.

The reserve for restoring type $N$ is available simultaneously.
On coefficients omitting $N$ assign the entire linear
coefficient to $X_f$, since it is $(I+K_f)F_H|_{z_N=0}$.
Thus $P_X\ge F_H|_{z_N=0}$, and the five-terminal
[even-part estimate](squarefree-split.md) gives $R P_X\ge E$
for the even part $E$ of $F_H$. This last step needs only the
ordinary reserve with five terminals.
The [averaging lemma](physical-transfer.md) and the
[physical comparison](physical-twins.md) therefore restore
every discarded copy of $N$ with a strict saving, exactly as
in the sixth-terminal proof. In restrictions losing $i$ the
one-private-contact theorem already applies. Losing either
endpoint leaves at most a leaf to attach.

Thus the remaining test for this approach fits inside the
five terminals and their 26 distinct nontrivial types. Only
the two choices $|N|=4,5$ are needed up to permutations.
The calculation proving (3) leaves the oriented preparations
on this finite family open.

The [two-price extension](flip-components.md) preserves
a common pair of prices for the two orientations. With two
representatives per type it also restores all copies formally.

## Formalization

Written proof with a computer-assisted inequality, without
Lean verification. Run the [checker](edge_copy_check.py) with
SciPy installed. A linear program proposes a support for each
mixture. Rational elimination solves on that support and integer
arithmetic verifies all 5,518 coordinates after clearing denominators.
The checker also compares all 280 cases with direct division of
the matrices on a two-vertex exterior at rational coherences.

```sh
python3 -B Applications/QuantumChannels/algorithms/edge_copy_check.py
```
