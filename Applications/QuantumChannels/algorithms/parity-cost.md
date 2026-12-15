# Charging a parity of sites

A single preparation can be asked to work at several roots.
Here is a reason to ask for that stronger property. If we
can pay separately at every site of a set in the same
preparation, we can pay at their parity. The price is a
difference of two squares. On a forest we can prove the
parity bound directly. This supplies exactly the missing
term for two unmarked twins.

**Theorem.** Subdivide every edge of a forest once. Add
two right sites with the same arbitrary neighbourhood among
the original vertices on the left. On every induced subgraph
and for every mark pattern the replica admits the simultaneous
comparison of the [replica merge](replica-merge.md) at any
specified left root. Thus the sum over patterns has the
ordinary comparison there as well.

The result concerns the preparation at a specified root.
The [three-site theorem](three-extra.md) already covers
separability of the sum on this family.

## The price of a parity

On a bipartite graph $B$ use the replica notation $F=F_B$,
$H_m=Z(z/2)Z_m(z/2)$ and $r_A=Z_A(z/2)/Z(z/2)$.
All variables are squarefree. For a left set $R$, call a
column active if some word meets $R$ oddly. Keep just
the even words of the active columns and let $C_R$ be
their sum, with weights. Put
$$
 E=(F+\tau_R F)/2,\qquad O=(F-\tau_R F)/2,\qquad
 L_J=(r_{J+R}^2-r_J^2)/2 .
$$
The full active sum is $C_R+[B]O$, and $[B]E-C_R$ is
the sum of the inactive columns. We seek
$$
              \tau_J C_R\le_P [B]L_J F
                    \qquad(J\text{ on the right}).             \tag{1}
$$
For a single site this is exactly the replica merge bound,
with the site restored in the ambient generators.

For nonempty $S\subseteq R$ put $U=B-S$, $P_D=\partial D\cap U$
for $D\subseteq S$, and
$$
 b_S(J)=2^{-|S|}\sum_{D\subseteq S}
                  r_{J+P_D}^U r_{J+P_{S-D}}^U .
$$
Here $J$ is disjoint from $S$. Let $G_S$ have denominator
$H_m$ on $U$ and numerator $\sum_Y K_Y z_Y$ over words
with $S\cup Y$ allowed on $B$. Then
$$
 \begin{aligned}
 {}[B]L_J F&=\sum_{\varnothing\ne S\subseteq R}
               2^{|S|-1}[U] b_S(J) F_U,\\
 {}[B]O&=\sum_{\varnothing\ne S\subseteq R}
               (-2)^{|S|-1}[U] K_S G_S .
 \end{aligned}\tag{2}
$$
Indeed reverse signs on $R$ in the numerator $Z_J(z/2)^2$.
A term containing $S$ in that numerator has coefficient
$(-1)^{|S|} b_S(J) Z_U(z/2)^2$ after stripping $z_S$,
by assigning each site to a copy. Inclusion-exclusion gives
the first line and proves $L_J\ge0$ coefficientwise.
The same expansion on the operator numerator gives the second.

**Transfer.** Assume a single preparation of $[B]F$ satisfies
the replica merge bound at every site of $R$. Assume also
that for each $S$ of size at least two in (2) we have the
bound at the site obtained by merging $S$. Then that same
preparation satisfies (1).

Indeed merge as in the [sharp comparison](marked-joint.md),
preserving the parity of the marks. Its projection and copy
rule gives a preparation of
$$
 [U]\left(b_S(J) F_U+(-1)^{|S|-1}\tau_J(K_S G_S)\right).      \tag{3}
$$
Use shifts $J+P_D$ at the merged site in place of $P_D$.
For a singleton $S=\{x\}$ this construction contains
the entire shifted sum of columns active at $x$, plus the
shifted-cost slack. Summing (3) with weights $2^{|S|-1}$
therefore supplies $[B](L_J F+\tau_J O)$. Every column
active at $R$ occurs at least once among the singleton
payments. Remove one shifted copy of each such column.
The remainder proves (1). This last step uses the same
columns at the different sites. The comparisons on the
smaller merged graphs can use unrelated preparations.

There is an unconditional spectral consequence. On any
bipartite graph $[B](L_J F\pm\tau_J O)$ is positive under
every partial transpose. In the spectral proof of the sharp
comparison use $T=J+P_D$ throughout the logarithm estimate
for the projected transverse term. Its label is shifted by
$J$, so the same estimate proves (3) with either sign.
The argument applies to singletons too. Sum using (2).
For zero marks the plus sign gives equality
at the all-minus label after colour transpose. There $F$ evaluates to $1$ as a series and $\tau_J O$ to
$-L_J$. Thus (1) has no room at that label, since the
shifted active sum is positive.

## A single preparation on a forest

**Forest bound.** If $B$ is a forest, one preparation
satisfies (1) for all $R,J$ simultaneously.

In a partition into allowed parts, the edges internal to
the parts have odd-degree set $m$. In a forest this fixes
the edge set uniquely by removing leaves. If it does not
exist the replica vanishes, and (2) suffices by induction
on proper induced forests. Otherwise let the blocks be
the components of this edge set, including singleton sites.
Contract them and orient the remaining forest arbitrarily.
Sum the following column once per orientation.
$$
                  \prod_{A\text{ a sink block}}(I+K_A).
$$
This gives $[B]F$ by the [orientation formula](partition-classes.md).
Indeed splitting the parts into connected components gives
precisely these blocks, and $h_A=-1$ on every tree. All
orientations are acyclic. Sink blocks are pairwise nonadjacent.

In each block meeting $R$ oddly fix one representative in
$R$. Take any nonempty collection of pairwise nonadjacent
such blocks, with union $M$ and representative set $S$.
Consider orientations in which all these blocks are sinks.
Remove their factors from the columns, leaving the other
sink factors in place. Write $D_M$ for the resulting sum.
We claim
$$
                   \tau_J D_M\le_P [B-S] b_S(J) F_{B-S}.        \tag{4}
$$
Each collection has its own summand in (2). For an active
orientation, use the collection of *all* its odd sinks,
say $k$ of them. In its even words the odd sinks contribute
the character sum over the even subspace of $k$ bits.
It is bounded by $2^{k-1}I$, since the difference is the
sum for the other characters on that subspace. Multiplying
by the remaining sink factors and shifting by $J$ preserves
the comparison. This is precisely the weight in (2).
All unused orientations in (4) have positive columns.

## Paying for prescribed sinks

Set $V=B-M$, let $N$ be the sites of $V$ adjacent to $M$
and put $D=V-N$. The orientations counted by $D_M$ are
unrestricted on the residual contracted forest. All edges
to the prescribed sinks point toward them. Thus residual
blocks meeting $N$ cannot be sinks. Project the residual
replica to words avoiding $N$ to obtain
$$
          D_M=[V] W F_D,\qquad W=H_{m|D}^{D}/H_{m|V}^{V}.
$$
The logarithm of $W$ keeps connected sets meeting $N$
and meeting the marks evenly, each with weight one. Indeed
$[z_C](-\log H_0)=1$ for a connected set in a forest,
by leaf deletion or the connected edge expansion of
$-\log Z$. The sign comparison $\tau_J F_D\le_P (r_J^D)^2 F_D$
reduces (4) to the scalar bound on the variables of $D$
$$
 [z_{(M-S)\cup N}] b_S(J)\ \ge ([z_N]W)(r_J^D)^2 .                           \tag{5}
$$
Terms on the left of (4) that this payment needs have
all of $(M-S)\cup N$ in the scalar factor on the right.
The other terms use smaller forest preparations.

Here is a partition proof of (5). On $B-S$ expand the
two ratios in $b_S(J)$ by their logarithms. A connected
part $C$ with no edge to $S$ has weight two for odd
intersection with $J$ and zero otherwise. A part with
at least one edge to $S$ has average weight one, and
these averages multiply within any partition. To see
this, an odd number of edges to $S$ gives weight one
for either assignment of the representatives to copies.
For a positive even number the weight is
$1-(-1)^{|C\cap J|+|P_T\cap C|}$ for the uniform assignment
$T\subseteq S$. The binary rows recording neighbours in
$S$ for those even parts are independent. Contracting
each part gives a forest, and each such row has degree
at least two, with no parallel edges. In any nonempty
subset of rows some column has degree one by the leaf
property. This proves independence and the product rule.

On the right of (5) take a partition from $W$ and one
from the squared ratio. Add the components of the
prescribed blocks with their representatives removed.
Join each part from $W$ to every such component it touches,
taking connected components of these joins. Every resulting
part touches $S$, either through an added component or
directly. The squared-ratio parts stay separate and have
no edge to $S$. The map is injective. Removing $M-S$
from joined parts recovers the individual $W$ parts as
components, since two parts linked through the added
components cannot also be adjacent in a forest. Those
parts are distinguished by meeting $N$. The weights
are preserved, proving (5) and the forest bound.

## Two unmarked twins

Let an unmarked left root $i$ have exactly two neighbours
$a,b$, unmarked twins. Write $H=G-i$, $B=H-\{a,b\}$,
$R=N_H(a)=N_H(b)$ and use the notation of (1) on $B$.
It suffices to have (1) there and preparations on the
smaller induced graphs used below. No degree bound enters
this implication. Assume even total mark parity.

Write $P=K_i$, $W=K_a K_b$, $r=r_R$, $d=r^2$,
$l=(d-1)/2$, and let subscripts $0,1$ on scalars
select even and odd mark supports. Put
$$
 k=r_0^2+l,\qquad D'=\tfrac12(dF-\tau_R F),\qquad
 D=kF+O=r_0^2 F+D'.
$$
Both $D'$ and $D$ have coefficientwise preparations by
the sign comparison. As in the marked twin calculation
let $Q,Q_a,Q_b$ be the replica series on $H,B+a,B+b$
after extracting all variables outside $B$. The two-site
identity of the replica merge gives
$$
 \begin{aligned}
 Q&=(k-l_1)F+r_0(Q_a+Q_b-2r_0 F)+WE,\\
 {}[G]F_G&=[B]\left(2Q+(1-W)(E-PO)+(1+P)D\right).
 \end{aligned}\tag{6}
$$
Take two copies on $H$. In each column of $F$ multiply
every $R$-odd word by $-P$, then adjoin $-W$ as a generator.
The extra $P$ cancels both computational letters at the
twins, so $W$ can use their $X$ axes. This realizes the
middle term in (6). Only active columns use $i$ there.
The last term uses $i$ throughout. Thus the charged diagonal
at $i$ is $(1-W)C_R+[B]D$.

For a right shift $T$ on $H$ put $J=T\cap B$,
$\epsilon=(-1)^{|T\cap\{a,b\}|}$, $X=r_J^2$,
and let a star reverse variable signs on $J$.
Then $Xl^*=L_J$. By the two-site scalar formula the
target of the replica merge bound is
$$
 [B]X\left(2Q+r_1(Q_a+Q_b)+l_1 F+
        D+(1-W)E+(l-\epsilon l^*)F\right).                     \tag{7}
$$
Indeed before substituting (6) the expression inside is
$Q+r(Q_a+Q_b)+(d+l-\epsilon l^*)F$.

Keep the first three terms in (7) as positive contributions.
For either sign the following difference has a preparation.
$$
          X(D+(l-l^*)F)-\tau_J D
          =(r_0^2+l-l^*)(XF-\tau_J F)+XD'-h(D')^*,             \tag{8}
$$
where $h=H_m^*/H_m$. In fact $\tau_J D'=h(D')^*+
(l-l^*)\tau_J F$. Use $X\ge h\ge0$ and drop variable
signs on the prepared coefficients of $D'$.

After (8), for $\epsilon=1$ the remaining difference is
$$
                (1-W)\left([B]XE-\tau_J C_R\right).
$$
Project $XF-\tau_J F$ onto $R$-even words and add the
shifted inactive columns. All these columns can adjoin
$-W$ since the twin letters are identities. For
$\epsilon=-1$ the remaining difference is
$$
       (1-W)\left([B]XE+\tau_J C_R\right)
             +2\left([B]L_J F-\tau_J C_R\right).
$$
Now use (1). This proves the desired comparison.

## Closing the induction

Allow arbitrary right leaves and isolates in addition to
the subdivisions and the two extra sites. If a twin is
absent, the one-extra-site theorem applies. Otherwise
induct on the order. At a specified left root incident
to a right leaf or subdivision site, use the replica
merge. Merging the endpoints of a forest edge contracts
that edge, with identical changes at the two extra sites.
Deleting vertices preserves the family as well.

A remaining nonisolated root sees just the twins. A marked
root is covered by the marked middle-site reduction.
For an unmarked root between two marked twins use the
sharp comparison on the remaining forest. For unmarked
twins use (6)--(8) and the forest bound. If the marks
of the twins disagree they cannot both be selected.
The root term is then $[B]P d F$, since
$2r_0 r_1$ is the odd mark part of $d$, and the marks
on $B$ have odd parity. Use $[B](1+P)dF$ and add
$[B](Q+r(Q_a+Q_b))$ by the unshifted scalar formula.
The shifted cost is at most $[B]XdF$, paid by the
scalar coefficient $X(d+l-\epsilon l^*)$ in the target.
Isolated roots use the ordinary isolated-site rule.
This proves the theorem.

The [common preparation](common-roots.md) extends the
twin conclusion to subdivisions of multigraphs with at
most one cycle per component.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B parity_cost_check.py` with assertions enabled.
The [construction](parity_cost.py) returns signed subgroups
with exact rational weights. The [checker](parity_cost_check.py)
reconstructs the forest preparation and (1) by direct
division on all labelled bipartite forests with both colours
present through five vertices, all even mark patterns,
nonempty left sets and right masks. It checks 59,720
comparisons. On backgrounds through four vertices it also
checks (6) and the shifted differences after removing the
first three terms of (7), with both signs. This gives
940 twin instances and 6,032 comparisons.
