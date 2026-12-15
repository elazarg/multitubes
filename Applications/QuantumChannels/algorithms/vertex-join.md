# Preserving the cost at a shared vertex

Gluing preparations at one vertex preserves separability.
Preserving a cost bound is more delicate. Suppose the root
lies in the first piece. Some columns on the second
piece leave the shared vertex unused. In those terms we can
prepare the diagonal on the first piece afresh. This is
enough to reduce a stronger version of the cost comparison
to two-connected graphs.

Use the [common root notation](common-roots.md). At the
specified root $x$ put $L=G-x$ and $N=N_G(x)$. Let $C_x$
be the sum of the diagonals of the columns using $x$.
We seek one preparation with
$$
       \tau_T C_x\le_P [L]r_T^L r_{T+N}^L F_L .                 \tag{1}
$$
Allow $T$ to be contained in either colour, omitting $x$.
This strengthens the opposite-colour comparison used by
the replica merge. The mask must still lie in one colour.

**Vertex theorem.** Suppose (1) holds at each specified
root, on all induced subgraphs and for all mark patterns,
on each of two bipartite graphs. It then holds with the
same quantifiers on their union at a single vertex.
Consequently a smallest failure of this stronger comparison
must be two-connected. Every bipartite cactus satisfies it.

The choice of preparation in this theorem may depend on
$x$. There are also cases where the choice can be shared.

**Common preparation theorem.** On a union of even cycles
sharing one common vertex and otherwise disjoint, one
preparation works for every root and every opposite-colour
shift. On any bipartite cactus with all cut vertices on
the left, one preparation works for every left root and
all the shifts in (1). With just opposite-colour shifts
the left-root conclusion holds on any bipartite cactus
with all right degrees at most two.

Here a cactus has each edge in at most one cycle. The
last assertion extends the [parity and twin argument](parity-cost.md)
to subdivisions of cactus multigraphs.

## The diagonal that has to be prepared

Write $D$ for a set of sites to avoid. Project each column
to the words avoiding $D$, then charge it at $x\notin D$
only if some remaining word selects $x$. Call this cost
$C_{x|D}$. In squarefree variables write
$$
 F_{G;D}=\frac{H_{G-D}}{H_G}F_{G-D}.
$$
This keeps the full denominator and projects the numerator.
The marks are restricted throughout. The scalar factor has
nonnegative logarithm, keeping connected supports meeting
$D$ and containing an even number of marks. The projected
comparison we shall use is
$$
    \tau_T C_{x|D}\le_P [L]r_T^{L-D} r_{T+N}^{L-D} F_{L;D}.     \tag{2}
$$
Masks restrict to the graph of each ratio. Omit $D$ from
$T$. The sign bound on smaller replicas gives
$$
          \tau_T F_{G;D}\le_P (r_T^{G-D})^2 F_{G;D}
$$
by multiplication by the same scalar factor.

Let the two pieces be $A,B$ with common vertex $v$.
Assume even total mark parity and assign the bit at $v$
on each piece to make its own parity even. The two bits
sum modulo two to the given bit. Write $\star$ for
retaining equal selection bits at the two copies of $v$
and identifying them. On a pair of columns this restricts
the character to a subspace. Parities at $v$ add and
all other axis conditions are unchanged. The full replica
is the join of the two replicas, by the
[partition rule](partition-classes.md).

If $x=v$, both columns must use $v$ for the join to use
it. Their costs multiply and the target factors as well.
This also works after projection away from $v$ on other
sites. Suppose henceforth $x\in A-v$. Assign any shift
at $v$ to $A$. We first treat $v\notin D$.

## The coefficient at the shared vertex

Set $A_0=A-\{x,v\}$, $B_0=B-v$, $D_A=D\cap A$,
$D_B=D\cap B$ and abbreviate
$F=F_{A_0;D_A}$, $H=F_{B_0;D_B}$. Write
$$
 U=[z_v]F_{A-x;D_A},\qquad V=[z_v]F_{B;D_B}.
$$
Primes on these letters toggle the respective bit at $v$.
Then
$$
             [z_v]F_{L;D}=U\star V+U'\star V'.                 \tag{3}
$$
Indeed in the numerator the selection bits must agree,
and the parity condition on the selected vertex splits
in the two indicated ways. For the diagonal use deletion
in $-\log H_L$. The ratio reversing the neighbours of $v$
factors across the two sides. Splitting its required
mark parity gives the same two products of diagonals.
This proves the series identity before extracting the
remaining variables. Both choices matter when a scalar
supplies some of those variables.

On $A_0-D_A$ let $X$ be the product of the two ratios
in (2). On $B_0-D_B$ they coincide, giving a square
$Y$. Write $r,s$ for the single ratios on these graphs
reversing their respective neighbours of $v$. Put
$$
 a=Xr,\qquad b=Ys,\qquad
 S=r_J^{B_0-D_B}r_{J+N_B(v)}^{B_0-D_B},\qquad J=T\cap B_0 .
$$
Let $M$ be the coefficient of $z_v$ in the two ratios
multiplied on $(A-x)-D_A$. On $B-D_B$ the coefficient
with shift $J$ in both ratios is $n=b-S$. In particular
$M,n,S$ are nonnegative. On $L-D$ the product is
$$
                    XY+z_v(MS+a n).                            \tag{4}
$$
To see this, the derivative of a ratio at $v$ is half
the ratio on the deletion times the difference between
the neighbourhood ratio and its shifted version, with
the sign of $v$ included in the latter. For the product
on the first side the unshifted contribution is $a$,
so the subtracted contribution is $a-M$. On adjoining
the second side these become $ab$ and $(a-M)S$.
Their difference is (4).

## Joining the estimates

Take common full extraction on $A_0,B_0$ in the following
formulas. Write $P$ for the projected cost on $A$ at $x$,
already shifted. By (2) on $A$ it is at most $XU+MF$.
Split the shifted projected preparation on $B$ into the
columns using $v$ and those omitting $v$, with sums $V_1,V_0$.
Then $V_1+V_0=\tau_J V$ after extraction. The diagonal
of $V_1$ at $v$ is at most $S H$ by (2) on $B$ at $v$.
This is why we allow shifts on either colour. If $x,v$
are in opposite colours, $J$ can be on the colour of $v$.

The shifted charge paired with $V_1$ is at most
$$
             (XU+MF)\star V_1\le_P XU\star V_1+M F S H .
$$
The first estimate uses positivity of the join. A column
omitting $x$ cannot acquire it by joining. The second
uses the fact that $F$ omits $v$.

For $V_0$ we need the projected cost on $A$ with $v$
also avoided. Its target is exactly the diagonal of $XU$,
by (2) with $D_A\cup\{v\}$. Thus the total charge is
bounded by
$$
                       XU\star\tau_J V+M F S H.                \tag{5}
$$
When using the original joined columns this argument
assumes the additional projected comparison on $A$.
For the specified-root theorem $D$ is empty and we
can arrange the needed bound directly. In the unshifted
preparation, whenever the second column omits $v$,
replace the whole first diagonal by its expansion
$$
           [A-v] r_{N_A(v)}^{A-v} F_{A-v}.
$$
The bit at $v$ is forced by parity at full degree.
Prepare each induced replica in this expansion using
(1) at $x$ when present. Only outside scalar supports
avoiding $x$ can contribute to the charge. Their mark
parity is forced by the original support, and the
resulting bound is precisely the diagonal of $XU$.
This replacement is independent of $T$. The columns
paired with the active second columns are unchanged.

For empty $D$ use $\tau_J V\le_P YV+nH$ by the sign
bound on $B$ before extracting $z_v$. The diagonal of
$XU$ is bounded by $aF$, since it uses a parity part
of $r$. Thus (5) is at most
$$
                  XY(U\star V)+(MS+a n)FH .                    \tag{6}
$$
Together (3) and (4) give exactly (6) plus the positive
term $XY(U'\star V')$. This proves the specified-root
join. Odd total parity gives zero on the left and uses
only smaller preparations on the right. Together with the
product rule, induction gives the two-connected reduction.

## Keeping the projected estimates

For nonempty $D$ a small correction is needed in the
last step. Split $U=U_0+U_1$ in the defining quotient
for the projection, according as $z_v$ comes from the
replica on the smaller graph or from the scalar factor.
Thus
$$
 U_0=\frac{H_{A_0-D_A}}{H_{A_0}}[z_v]F_{(A-x)-D_A}.
$$
The other term $U_1$ is a nonnegative scalar times
$F_{A_0-D_A}$ and omits $v$. Now the diagonal of $XU_0$
is bounded by $aF$. Use $YV+nH$ for the shift paired
with $U_0$ as before. Against $U_1$ only the diagonal
of $V$ occurs, so use $Y$ times that diagonal by the
sign bound with $v$ projected out. This proves (6)
also for nonempty $D$.

If $v\in D$, first project both pieces at $v$. The
product of the bound on the first piece and the sign
bound on the second pays for the shifted cost. The
two ratios factor because $v$ was removed. The other
choice of the two mark bits at $v$ contributes a positive
product as in (3), now with only diagonals. Consequently
when all joins are at left vertices, estimates (2)
for all left roots and all other left sets $D$ pass
through every join with the same preparation.

## Both colours on a cycle

Here is one preparation on a cycle that meets (1)
for every root and both choices of shift colour.
It also meets (2) when $D$ lies on the root colour,
and when $D$ is a singleton on the other colour and
$T$ is on that other colour.

For a nonempty mark pattern use the orientations of
the [cycle proof](common-roots.md). With $D$ empty the
interval argument there did not restrict the colour of
the shift. To check the projection let $A$ be the block
of $x$ in one of the two edge patterns, skipping
any invalid pattern. If $A$ meets $D$ it no
longer contributes. Otherwise set $V=G-A$ and let $E$
be $D$ together with the endpoints of the path $V$.
The cost for that choice is $[V]F_{V;E}$, bounded after
shifting by $[V](r_T^{V-E})^2 F_{V;E}$. The projected
sinks are precisely the residual sinks avoiding $E$.

For nonempty $D$, expand the scalar factors in this last
bound by logarithms. The intervals meeting $E$ must have
even mark count and have weight one. Intervals avoiding
$E$ have weight two for odd intersection with $T$ and zero
otherwise. On the target side (2), intervals meeting $D$
have the same even-mark rule. Those avoiding $D$ and
meeting an endpoint of $L$ have weight one, since they
cannot contain both endpoints. All other weights agree.

The following injection compares these expansions, keeping
the remaining replica unchanged. At each end extend the
end interval of $V$ by the corresponding arm of $A-x$
if that interval misses $D$. When it meets $D$, leave it
unchanged and add the nonempty arm as its own interval.
If one interval covers $V$, it meets $D$, so the latter
rule applies at both ends. Every added arm avoids $D$.
As in the unprojected proof, the mark parity of the
first interval determines whether the corresponding edge at
$x$ is internal. Indeed a nonempty arm has odd mark
count, and the original end interval has even mark
count. This identifies the edge pattern and both arms.
Removing the arms and discarding empty intervals recovers
the input. The weights are preserved.

## Changing the whole-cycle correction

For zero marks the choice of columns matters. Write
$D_S=I-(-1)^{|S|}K_S$ and $D_i=I+K_i$.
Let $P,Q$ be the colours with $x\in P$. Start with
the ordinary acyclic orientations. Add the column
$D_P D_Q$ and, for each colour $Z=P,Q$, add the signed sum
$$
              \sum_{\varnothing\ne S\subseteq Z}
                    (-1)^{|S|}\prod_{i\in S}D_i=-D_Z .
$$
The total change is $K_G-I$, as required. Every subtraction
is available. For each nonempty subset of a colour there
is an acyclic orientation having precisely that sink set,
obtained by orienting toward decreasing distance to the
set. Thus the final weights are nonnegative.

Before projection the correction to the cost at $x$ is
$$
                       D_Q-I+D_{P-x}.                          \tag{7}
$$
Indeed in the signed sum on $P$ the terms containing
$x$ leave $-\prod_{i\in P-x}(1-D_i)$ after erasure.
Write $\chi_Z=(-1)^{|T\cap Z|}$. The ordinary orientation
payment in the cycle proof leaves at least
$[L]F_L-\chi_P\chi_Q I$ on subtracting its shifted cost.
Here the shift of $D_Z$ is $1-\chi_Z+\chi_Z D_Z$.
Since at least one sign is positive, subtracting the
shifted correction (7) leaves at least
$$
               [L]F_L-\chi_Q D_Q-\chi_P D_{P-x}.
$$
This has a preparation by taking one path orientation for
each unique sink and using $\sum_{i\in S}D_i\ge_P D_S$
within each colour. This proves (1).

For nonempty $D$ the interval injection pays the projected
ordinary orientation cost, using the singleton blocks.
If $D$ meets $P-x$, the column $D_P D_Q$ loses its use
of $x$, and the signed correction on $P$ contributes zero
to the projected cost by cancellation. If $D$ is a singleton
in $Q$, the correction is $D_{P-x}$, unchanged by shifts
in $Q$. For each nonempty component $Z$ of $L-D$, the
interval $L-Z$ meets $D$ and supplies an unused term
$[Z]F_Z$ of (2). Indeed it leaves an endpoint of $L$
outside the scalar, whereas the ordinary payment uses
both endpoints. Orient each such path toward each
possible unique sink once. These columns cover
$\sum_{i\in P-x}D_i$ and finish the projected proof.

## Which preparations can be shared?

An edge uses $2I+K_1+K_2$ for empty marks and
$I+K_1 K_2$ for both marks. The other patterns vanish.
With the first sum split into $D_1+D_2$, these satisfy
the same bounds by direct inspection. Isolates are
immediate. A cactus is built from edges and cycles by
vertex joins and disjoint union. This proves the cactus
assertion for a specified root.

For cycles sharing one vertex, the actual joined columns
work for every root. At the shared vertex multiply the
cycle bounds. At another root take its own cycle as
the first piece. The extra projection needed for (5)
is at most a single site. The second piece needs only
the bound at the shared vertex, available for either
shift colour. The join of the columns is independent of
the grouping since all copies must have equal selection
bits. This proves the first common preparation assertion.
If all cut vertices are on the left, the projected join
proof gives the second by induction.

If all right degrees are at most two, remove the bridges.
In each remaining component a cut vertex lies on at least
two cycles, hence is on the left. Apply the preceding
result there, then restore the bridges by the
[bridge theorem](common-roots.md). For the common left-root
assertion the bridge proof only uses comparisons at left
roots. This argument applies to all induced subgraphs.

Finally subdivide every edge of a loopless cactus multigraph
once. There is now a common preparation for all original
roots, and merging any set of these roots cannot increase
the subdivision degrees. The parity transfer thus gives
all left parity comparisons. Add two right sites with
the same arbitrary neighbourhood among the original
sites. For any specified original root the replica merge
bound holds on all induced subgraphs, by the unmarked
twin induction. Indeed contracting a cactus edge preserves
the cactus condition. If the edge has a parallel mate,
binary merging leaves the mate's subdivision site isolated.
The conclusion with the two new sites allows the preparation
to depend on the specified root.

The [overlapping cycle construction](common-cycles.md)
gives a common preparation on graphs of maximum degree
three whenever all positive components are unmarked cycles.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B vertex_join_check.py` with assertions enabled.
The [construction](vertex_join.py) implements both the
ordinary join and the separate diagonal preparation.
The [checker](vertex_join_check.py) verifies each character,
axis and coefficient against independent series division.
It checks the edge and the four- and six-cycles with
projections on the root colour. On two squares sharing a
vertex it tests all 64 even patterns, with 5,120 ordinary
comparisons on the common preparation, 13,248 comparisons
allowing projections on the shared vertex's colour at
roots of that colour, and 7,488 comparisons for the
specified-root preparations. Further tests use four
patterns on each of two successive joins, including
cut vertices on opposite colours.
