# Splitting a root by its selected neighbours

Fix a root $x$ of a bipartite graph. In a word selecting
$x$, specify exactly which neighbours of $x$ are selected too.
This choice determines a share of the diagonal available to
prepare the word. There is an exact formula for the shares,
even after a projection. It comes from reversing signs in
just one of the two copies of the graph polynomial.

**Theorem.** Let $U=G-x$, $A=N(x)$, $B=U-A$. Write $m$
for the marks on $U$ and $R=m\triangle A$. Suppose each
component of $U$ contains at most one site of $R$. Assume

* the replicas on induced subgraphs of $U$ with the restricted
  marks have Pauli preparations, and
* on each induced subgraph of $B-R$ with one new vertex
  $f$ joined to the odd neighbourhood of a nonempty
  $S\subseteq A-R$, the zero pattern satisfies the
  [replica merge](replica-merge.md) comparison at $f$.

Then one preparation on $G$ satisfies the
[projected comparison](vertex-join.md) at $x$ for every
avoided set $E\subseteq A$ and every shift $T\subseteq U-E$,
even shifts meeting both colours. The root can be marked
or unmarked.

In particular, both smaller hypotheses hold if deleting
the endpoints of an edge $xy$ leaves a forest. Indeed $U-y$
and $B$ are forests. The [forest deletion result](common-roots.md)
applies first at $y$ and then at $f$. This gives an
unconditional conclusion for the indicated patterns,
with no bound on the degrees of the two endpoints or of
any other site.

## What a set of neighbours costs

Use the squarefree replica notation $H_m=Z(z/2)Z_m(z/2)$,
$r_T=Z_T(z/2)/Z(z/2)$ and $F_m=\sum_Y K_Y z_Y/H_m$,
summing over allowed $Y$. Superscripts specify the graph.
For $S\subseteq A$ put
$$
 d_S=(-1)^{|S|}\left([z_S]H_R^{B\cup S}\right)
       \left([z_{A-S}]\frac{1}{H_m^{U-S}}\right).             \tag{1}
$$
Each $d_S$ is a scalar
series on $B$. No restriction on $R$ is needed for
$$
 \sum_{S\subseteq A-E}d_S
   =[z_A]r_{A-E}^{U-E}\frac{H_m^{U-E}}{H_m^U}.                \tag{2}
$$
Indeed the numerator on summing (1) is $H_R^{U-E}$ with
signs reversed on $A-E$. The first copy acquires that
reversal and the second copy has precisely the signs $m$.

Take even total mark parity, so the root bit is $|m|\bmod 2$.
At odd total parity the replica vanishes and the comparison
uses the first smaller hypothesis alone. The diagonal at
$x$ is $[U]r_A^U F_m^U$ by the replica merge identity.
Keep every term in which $F_m^U$ supplies at least one
variable on $A$ as an uncharged preparation. The remaining
diagonal is exactly $[B]\sum_S d_S F_m^B$ by (2).

Let $V_S$ be the sum of $K_Y z_Y$ over $Y\subseteq B$
with $S\cup Y$ allowed for $R$ on $U$. Put
$$
       w_S=[z_{A-S}]\frac{H_m^B}{H_m^{U-S}} .
$$
The transverse term with neighbour set $S$ is
$$
         [B] w_S K_x K_S V_S/H_m^B .                          \tag{3}
$$
Indeed selecting $x$ toggles the requirements on its
neighbours. Every $S\cup Y$ allowed for $R$ meets $m$
with parity $|S|\bmod 2$ by the handshaking lemma. The
reciprocal on the complement has even mark parity, so
the root requirement is automatic at full degree.
The weight $w_S$ is nonnegative by restriction in the
replica logarithm.

## Paying a share by a single merge

Now impose the condition on $R$. Each allowed selection
for $R$ avoids $R$ entirely, since in each component the
number of odd degrees is even. Away from $R$ the selection
must induce even degrees. Thus if $S$ meets $R$, both
(3) and $d_S$ vanish. Otherwise put $D=B-R$. We have
$H_m^B=H_0^D$ and $F_m^B=F_0^D$ since $m$ and $R$ agree
on $B$. Splitting the selected sites between the two copies
in (1) gives
$$
 d_S=w_S b_S,\qquad
 b_S=2^{-|S|}\sum_{J\subseteq S} r_{P_J}^D r_{P_{S-J}}^D,
 \qquad P_J=\partial J\cap D .                               \tag{4}
$$
There are no edges within $S$, and the two copies left
on $D$ carry the sign reversals $P_J,P_{S-J}$.

For nonempty $S$ apply the [joint merge](joint-merge.md)
on $D\cup S$. Merge $S$ to $f$ with neighbourhood $P_S$.
On the columns using $f$, project to words whose selection
on $D$ sees every site of $S$ evenly. Copy the bit of $f$
to all of $S$ and to $x$, choosing positive sign on the
copied bit in the $K$ coordinates. In the terms required
at full degree $|S|$ has the prescribed parity at $x$.
The new vertex therefore uses its required axis and the
vertices in $S$ change from unmarked to marked as required.
For bit zero all copied sites act trivially. The remaining
axes agree with those on the merged graph.

The cost is the average of the merged costs shifted by
$P_J$. The second smaller hypothesis bounds that average
by $b_S F_0^D$ coefficientwise in the column cone.
The transverse terms are exactly $K_x K_S V_S/H_0^D$.
Multiply by $w_S$ and supply the unused diagonal with
uncharged columns. For $S=\emptyset$ simply append
$I+K_x$ to the columns on $D$, where $b_\emptyset=1$.
If $|S|$ has the wrong parity the entire share vanishes
at full degree since $w_S$ then requires an odd number of
marks on the reciprocal support.

## All projections and shifts

A charged column from $S$ loses its use of $x$ precisely
when $E$ meets $S$. The cost on surviving columns has
no words selecting neighbours. Set $J=T\cap B$.
The sign bound on $F_m^B$ therefore bounds the shifted
cost by
$$
      [B](r_J^B)^2\sum_{S\subseteq A-E} d_S F_m^B.
$$
Here each $d_S$ is nonnegative by (4). On $U-E$ the
target scalar satisfies
$$
 r_T r_{T\triangle(A-E)}
   =r_{A-E}\frac{H_{A-E}((-1)^T z)}{H_{A-E}(z)}
   \ \ge\ r_{A-E}(r_J^B)^2 .                                \tag{5}
$$
The logarithm of the ratio is nonnegative. Its restriction
to $B$ is exactly the logarithm of the square on the right.
Multiply (5) by $H_m^{U-E}/H_m^U$ and extract $z_A$.
Equation (2) pays the entire cost from these terms alone.
The remaining terms of the projected target have some
neighbour variable in $F_m^{U-E}$ and use the first smaller
hypothesis. This proves all the comparisons simultaneously.

## The first negative share

The scalar identity (2) has a limit as a preparation rule.
Take a square with no marks. Then $A$ consists of the two
neighbours and $B$ is the opposite site $v$. The only
selection for $R=A$ containing both neighbours on $U$ is
the entire three-site path. It has negative sign. Thus
$d_A=-z_v$. The square itself has a preparation. Paying
each exact neighbour set separately from its prescribed
share fails, and a proof for arbitrary marks must allow
a different allocation or combinations of sets.

The [grouped neighbour identity](grouped-neighbours.md)
gives nonnegative totals when the marks lie in the closed
neighbourhood of the root. Even these groups can contain
an entangled joint operator.

## Formalization

Written proof without Lean formalization. Run
`python3 -B neighbour_sectors_check.py` with assertions enabled.
The [checker](neighbour_sectors_check.py) uses all
two-connected bipartite representatives on four through
seven sites. It checks 43,456 instances of (2) with no
avoidance for arbitrary marks, and verifies the negative
share on the square. For all 613 qualifying choices of
graph, root and even pattern, it reconstructs the full
columns and tests the signs, local axes and coefficients.
It also checks 826,416 scalar payments with all projections
on the neighbours and shifts of either or both colours.
