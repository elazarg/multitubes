# When two centres cancel at an old site

A leaf can accept both centres together and reject either one
alone. Removing one centre can then destroy an allowed selection.
We extend the [independent checks](piece-log.md) to this case.
The old sites can already interact with each other. The key
estimate pays for erasing any set of variables from a preparation.

Here is an application to [marked replicas](replica.md).
Start with a bipartite graph on which all replicas on all
induced subgraphs have Pauli preparations. Add two centres
$a,b$ in the left colour. Add any number of marked right
sites, each adjacent to $a,b$ and one old left vertex.
Different sites can use the same old vertex. One may also
add unmarked right sites adjacent just to $a,b$.

**Theorem.** All old marks are arbitrary. If at least one
centre is unmarked, the resulting replica has a Pauli
preparation. This holds on every induced subgraph with
the restricted marks. One may repeat the construction with
fresh pairs sharing old neighbours, provided all attachments
use vertices of the original graph. In each pair's construction
one of the three-neighbour sites may also be unmarked.

For example the starting graph can be any incidence graph
with one extra site, by the [replica merge](replica-merge.md).
The new sites of degree three can have arbitrarily many
different neighbourhoods. The proof uses the restriction on their marks. Independent noise requires the sum
over all patterns.

## Erasing a set of variables

Work with squarefree variables and an old quotient
$$
 F=N/H,\qquad N=\sum_{T\ {\rm allowed}} z_T K_T,\qquad
 H=\sum_{T\ {\rm allowed}} h_T z_T.
$$
Here the empty selection is allowed, $h_\varnothing=1$,
and $K_T$ is a product of independent commuting Pauli
generators. A sign mask $s$ acts on variables by superscript
$s$ and on words by $\tau_s K_T=(-1)^{|s\cap T|}K_T$.
For graph generators the latter is conjugation by local
$Z$ operators. We use the same notation for generators
indexed by disjoint nonempty pieces, flipping one site
per piece. Write $\succeq$ for coefficientwise order in
the cone of Pauli preparations. Assume
$$
                    F\succeq0,\qquad -\log H\ge0 .
$$
Both assumptions concern all restrictions. For a replica
the scalar assertion follows from the two-copy identity.
Set $R_s=H^s/H$. The sign comparison reads
$$
           R_s F-\tau_s F=R_s(F-F^s)\succeq0.
$$
Indeed $R_s$ is the exponential of twice the terms of
$-\log H$ odd on $s$, and $F-F^s$ keeps twice the
corresponding coefficients of $F$.

**Erasure lemma.** For any set $J$, use a subscript zero
for setting its variables to zero and put $p=H_0/H$.
Then
$$
                       p^2 F_0\succeq F .
$$
The exponent two is sharp already at a single isolated site,
where $F=1+z(1+K)$ and $p=1+z$.

To prove the lemma choose $i\in J$, put
$g=[z_i](-\log H)$, and use a bar for deleting $i$ alone.
Then $H=\bar H(1-z_i g)$ and $p^2=(1+2z_i g)(H_0/\bar H)^2$.
In $F$ the words omitting $i$ contribute
$(1+z_i g)\bar F$. Hence
$$
             (1+2z_i g)\bar F-F=z_i[z_i]\tau_{\{i\}} F
                         \succeq0 .
$$
Apply induction to $\bar F$ and $J-\{i\}$ and multiply by
$1+2z_i g$. This includes the empty set as equality.

## The rule for two centres

Write $A,B$ for the two new commuting words, assumed locally
compatible with each other, and $x,y$ for their variables.
Each has negative sign in the denominator. Fix two binary
spaces $U,V$ of old selections and a set $J$ of old indices.
With $T$ allowed in the old system, impose the following
additional tests according to the centres selected.
$$
\begin{array}{c|c|c|c}
 &\text{test on }T&\text{numerator factor}&\text{denominator factor}\\ \hline
 \varnothing &\text{none}&1&1\\
 a&T\in U,\ T\cap J=\varnothing &xA&-x\\
 b&T\in V,\ T\cap J=\varnothing &yB&-y\\
 ab&T\in U\cap V&xyAB&xy
\end{array}
$$
The test at a site of $J$ thus accepts zero or two centres.
Requiring a site to miss a particular centre is a coordinate
equation in that centre's space. These choices accommodate
every binary subspace of the two centre bits at each old site.

Require local compatibility of $K_T$ with each new word
used in its row, meaning $AB$ in the last row. In that row
we also need compatibility with $A$ and $B$ separately
when $T$ misses $J$, which follows from the two single rows.
All words commute globally.

**Pair theorem.** The new quotient has Pauli preparations
on every support and the negative logarithm of its denominator
has nonnegative coefficients.

For a fixed pair of masks $s\in U^\perp,t\in V^\perp$, set
$$
 p_s=H_0^s/H,\qquad p_t=H_0^t/H,\qquad r=R_{s+t}
$$
with binary addition of masks. All are nonnegative series
and $p_s p_t\ge r$. In the logarithm, a term meeting $J$
is counted twice on the left and at most twice on the right.
Off $J$, odd parity on the sum requires odd parity on exactly
one of the two masks.

Average independently and uniformly over $s,t$, denoting
this by angle brackets. The new denominator divided by $H$
is
$$
             1-x\langle p_s\rangle-y\langle p_t\rangle
                       +xy\langle r\rangle .
$$
The coefficient of $xy$ in its negative logarithm is
$\langle p_s p_t-r\rangle\ge0$. The two linear coefficients
are nonnegative as well. For the operator the linear
coefficient at $x$ is the average of
$$
 p_s F+A p\tau_s F_0
  =(p_s F-p\tau_s F_0)+(1+A)p\tau_s F_0 .
$$
The difference equals $p_s(F-F_0^s)\succeq0$.
Averaging ensures compatibility in the second term.
The coefficient at $y$ is analogous.

For $xy$, direct division gives the average of
$$
 (2p_s p_t-r)F + A X+B Y+AB E,
$$
where
$$
 X=p_t p\tau_s F_0,\qquad Y=p_s p\tau_t F_0,\qquad
 E=\tau_{s+t}F,\qquad D=p^2\tau_{s+t}F_0.
$$
This calculation uses independence of the two masks.
We only average the displayed multilinear coefficients.

The term $D$ pays for the pair even when neither centre
could be retained by itself. Use the identity
$$
\begin{aligned}
 &(1+A)(1+B)D+(1+A)(X-D)+(1+B)(Y-D)\\
 &\hspace{15mm} +(1-AB)(D-E)+L,\\
 &L=(2p_s p_t-r)F-X-Y+E .
\end{aligned}
$$
Expanding the first two lines gives the required operator.
The erasure lemma gives $D-E\succeq0$. For $X-D$ use
$$
 X-D=p^2\tau_s\left((H_0^t/H_0)F_0-\tau_t F_0\right)
                \succeq0
$$
and similarly for $Y-D$. Finally
$$
 L=p_s p_t(2F-F_0^s-F_0^t)-r(F-F^{s+t})\succeq0 .
$$
Indeed on supports missing $J$ the first parenthesis counts
twice each odd mask, which covers the second parenthesis.
On supports meeting $J$ the multiplier two always suffices.
Now use $p_s p_t\ge r$.

Here is why the averaged products are legitimate. Twirling
an old preparation by the graph stabilizers gives a sum of
character columns on locally compatible subgroups. Projection
onto a binary space of words intersects each subgroup with
that space, preserving the preparation. Equivalently one
averages the conjugations from the annihilator. The average
of $D$ is supported on $U\cap V$ away from $J$. That of
$X-D$ is supported on $U$ away from $J$, since the scalar
$p_t$ is independent of $s$, and likewise for $Y-D$.
The average of $D-E$ is supported on $U\cap V$, with
no avoidance required. For each averaged term project the old columns onto the
space of words commuting locally with the indicated factors.
This is a binary space since each single-site commutation
test is linear. The projection leaves the term unchanged
by its support, even if forbidden words cancelled between
columns.
Every retained word now uses compatible axes. This proves
the pair theorem. For abstract generators the same proof
uses preparations by character columns on their own words.

## Applying the rule to marked sites

We prove the graph theorem. First keep both centres and
all edges incident to retained contacts. Include the unmarked
sites adjacent just to the centres as isolates in the old
system. In the geometric expansion of the reciprocal,
a term assigns each vertex to the numerator part or to
one of the ordered nonempty denominator parts. A marked
contact $j$ adjacent to $a,b,v$ sees one or three of
these vertices in its part. Thus it has exactly three
possible assignments.

* It stays with $v$. The centres then occur both or neither
  in that part.
* It goes to $a$ without $b,v$.
* It goes to $b$ without $a,v$.

Fix these assignments over the whole list. Absorb each
contact into the variable of the vertex it follows. The
sign of each part is unchanged by a pendant contact since
one vertex and one edge are added. A contact staying with
$v$ in a part with both centres adds two more edges, still
preserving the sign. For each old $v$ toggle its mark by
the parity of the number of contacts staying with it.
Thus the old quotient is a replica with these adjusted
marks. Use the old generator at $v$ multiplied by the
generators of all its assigned contacts, in the ambient
graph. This preserves preparations by character columns.
At $v$ it changes the transverse axis by a fixed amount.
Each contact assigned to an old vertex has only its own transverse axis
or identity in these old words, and at the centres only
computational letters occur. Signs are carried by the
generator products themselves.

Suppose first that all contacts stay with their old vertices.
If a centre is marked, a part with just that centre sees
no contact, and a part containing both centres gives them
equal degrees. With exactly one centre marked the group
therefore vanishes. When both are unmarked, let $J$ consist
of the old vertices receiving contacts and the extra isolates.
Let $M\subseteq J$ retain old vertices receiving odd counts
and all extra isolates. Use $A=K_a,B=K_b$ and
$U=V=\{T:|T\cap M|\text{ is even}\}$. One centre alone
requires avoidance of $J$. Together they permit exactly
the stated parity, and every selected contact sees both
centres evenly. These are the four rows of the pair theorem,
including local compatibility.

Otherwise the centre parts must be distinct. Include in
$A$ and $B$ the contacts going to their respective centres.
Their counts must have the parities of the two centre marks.
Discard the assignment if either parity fails. Forbid the
part of $a$ to contain any old neighbour of a contact going
to $a$, any old vertex receiving a contact that stays with it,
or any extra isolate. Write $J_a$ for this forbidden set,
and similarly $J_b$. These are the only remaining conditions.
For example, a contact going to $b$ can have its old neighbour
in the part of $a$, since the contact itself is absent there.

Write $F_a,F_b$ for restriction of the old quotient away
from $J_a,J_b$ respectively, and $p_a,p_b$ for the corresponding
denominator ratios to $H$. Division with no joint row gives
at $xy$
$$
 p_a p_b\big((F-F_a)+(1+A)F_a+(F-F_b)+(1+B)F_b\big).
$$
All four terms have preparations. The differences simply
drop supports, and the restrictions ensure local compatibility.
The centre words need no mutual compatibility in this case.

Expanding the absorbed variables recovers each original
ordered list once. Taking the full coefficient and summing
over assignments proves the claim. For restrictions, a marked
contact whose old neighbour was deleted must go to exactly
one centre, using the same rule without an old neighbour.
With just one centre present each remaining marked contact
follows its old vertex or the centre, forbidding the other
in that part. An unmarked extra site is then a leaf and
must avoid the centre. The one-centre calculation applies
after checking the centre mark. With neither centre the
contacts are forced pendants or isolated marked sites, the
latter giving zero. These arguments also cover deletion of
any contacts. Iterating only changes marks on the original
vertices, so the stated repeated construction follows.

## Forbidding two indices in the same part

There is a useful closure property with no graph hypothesis.
Forbid $i,j$ to occur together in a selection, in both $H$
and $N$. The two assumptions on $F,H$ survive. In addition
each output column can be chosen to avoid at least one of
the two indices throughout the column.

Indeed let $U$ omit $i$ and $V$ omit both. With subscripts
for restrictions, put $g=[z_i](-\log H)$ and $q=H_V/H_U$.
In the new negative logarithm the linear coefficient at $i$
is $q g_V$, which is nonnegative. For the new quotient the
linear coefficient is
$$
       q\left(([z_i]F)|_V+g_V(F_U-F_V)\right).
$$
This follows by writing the new coefficient of $z_i$ in
each input polynomial as the old one restricted away from
$j$. The first term uses only columns omitting $j$ and the
second only columns omitting $i$. All multipliers are
nonnegative and the difference discards supports. Terms
without $i$ are unchanged. The stronger property persists
under further exclusions by using the same construction
on all restrictions. In particular when lifting generator
words one need preserve local compatibility only on sets
that respect the exclusions.

## One unmarked three-neighbour contact

In the graph theorem one of the new sites with three
neighbours may be unmarked. Call it $j$ and its old
neighbour $v$. In a part containing $j$ the possibilities
for its neighbours are the empty set and the pairs
$ab,av,bv$. Handle the first two together. Treat $j$ as an
extra isolate of the old system, forbidding it to occur
with $v$. It then behaves exactly like an unmarked site
adjacent just to $a,b$. The extra edge to $v$ is harmless
on each column by the stronger exclusion property. In
particular no column multiplies words selecting $j$ and
$v$ separately.

Suppose instead that $j$ occurs with $a,v$. The centres
must be in distinct parts. Fix the assignments of all
marked contacts as before. The degree at $a$ now counts
one additional contact, and the degree at $b$ does not.
Check their parities with this correction. The old
vertex $v$ must avoid $J_a$, so discard this assignment
if $v\in J_a$. Absorb $j$ and the entire group following
$a$, including $a$ itself, into $v$. Toggle the old mark
at $v$ once more. The addition of $j,a$ adds two vertices
and the two edges $vj,ja$, so the old sign is unchanged.
Every marked contact following $a$ still adds one vertex
and one edge.

Forbid $v$ to share a part with any index in $J_a$.
The old quotient with these exclusions is preparable by
the closure property. On columns using $v$, all indices
in $J_a$ are absent. The new letters at $a$ and at its
contacts therefore occur only with the bit of $v$, and
the extra letter at $v$ changes its transverse axis by a
fixed amount. On columns omitting $v$ the added sites use
only computational letters. Finally insert $b$ and its
contacts by the one-centre formula with avoidance set
$J_b\cup\{v\}$. This is exactly the remaining constraint.
Exchanging the centres handles $bv$.

Deleting $v$ turns $j$ into an ordinary extra isolate in
the first case. If one centre is deleted, $j$ can occur
with neither surviving neighbour or with both. The same
two arguments apply, omitting the absent centre. With
both centres gone the unmarked pendant just excludes
its neighbour. Thus the extension also holds on restrictions.

## Private contacts

There is a separate asymmetric extension of the graph
theorem with all three-neighbour sites marked. If $b$ is unmarked, one
may also add marked right vertices adjacent just to $a$ and
one old left vertex each. Such a private contact must follow
exactly one endpoint. Absorb it into that endpoint, toggle
the mark there, and forbid the two endpoints in the same
part. For a removed old endpoint the contact must follow
$a$, with no exclusion left.

When the centres must be distinct, include these extra
exclusions in $J_a$ and proceed as before. Otherwise the
only contacts following a centre are private and follow
$a$. Replace $A$ by its product with their generators.
This word and $B$ still commute locally. If the adjusted
bit at $a$ is one there is no contribution, since the
remaining shared contacts give equal degrees at the two
centres. For bit zero use the pair theorem with the added
coordinate equations in $U$ forbidding the old endpoints
of private contacts. These tests apply also when both
centres are selected. They ensure local compatibility
at the private contacts and at their old neighbours.
If a centre is deleted the same assignment argument works
with the remaining one. In particular the pair theorem
can impose different tests at its two centres in an
actual replica.

## Why two exceptions need a different argument

Take an even cycle of length at least six with a site $a$,
and give $a$ a twin $b$. Use zero marks. Their common
neighbours are the two unmarked contacts. The old graph
is the path left after removing the centres and contacts.
Call the two long cycles $C_a,C_b$, and the square $C_4$.
Write $X_a,X_b$ for the centre sides of the long cycles
and $Y$ for their common opposite side.

Consider the groups in which at least one contact follows
an old vertex. Since every selected site has even degree
in its part, a contact following an old vertex forces the
whole path into that part. Both contacts must then follow
the same centre. This gives just the two partitions
$C_a\mid b$ and $C_b\mid a$. Their contributions are
$$
       P_a=K_{C_a}-K_b-2I,\qquad P_b=K_{C_b}-K_a-2I .
$$
Indeed each cycle has positive sign and the remaining
singleton negative sign. The identity has two orders of
the denominator parts. Each group has negative trace.

There is an exact price for repairing their sum. Write
$D(S)=I-h_SK_S$. Allow additions of nonnegative multiples
of $D(S)$ on nonempty sets other than the two long cycles.
The least total weight making $P_a+P_b$ positive is six.
This weight already suffices for a Pauli preparation, and
the rest of the zero replica can supply it.

For the lower bound, at total weight $w$ the identity
coefficient is $w-4$. The two cycle coefficients are
one and the coefficient at $K_{C_a}K_{C_b}=K_a K_b$
is nonpositive since $h_{\{a,b\}}=1$. Pair with the
positive operator $(I-K_{C_a})(I-K_{C_b})$ using normalized
trace. The result is at most $w-6$.

For the upper bound use
$$
 P_a+D(\{b\})+D(X_a)+D(Y)=D(X_a)D(Y)
$$
and its counterpart for $b$. These are compatible products
by the even colour cuts. To see that the balance is
available, apply the split criterion to the whole zero
replica. Every connected nonsingleton with even degrees
is a cycle since all degrees are at most three. Thus
the only negative pieces are singletons and the sole
partition has the ordinary zero-pattern denominator.
Its negative logarithm is nonnegative. Choose the first
cut of each long cycle to be its two colours. Each long
cycle column occurs with coefficient one in the triangular
expansion, since the cycle dominates the graph and has
no larger allowed superset. In the telescoping preparation
of that column the first product is precisely the one
displayed above. Removing both products leaves a Pauli
preparation of the remaining group after paying the six
units. The example isolates a failure of the assignment
argument even on graphs with a full preparation.

## Formalization

Written proofs without Lean formalization.
Run `python3 -B paired_centres_check.py` with assertions enabled.
The [checker](paired_centres_check.py) compares the five terms
in the pair identity with direct division for every mark pattern,
set $J$ and pair of sign masks on an edge, a three-site path
and a square. It constructs the preparations in the graph
theorem using old columns from a separate search, checks
the character law and local commutation of every output
column and compares their sum with the full marked quotient.

The construction checks use a single edge, paths on three
and five vertices and a square as old graphs. They include
repeated contacts, extra unmarked sites, and contacts whose
old neighbours were deleted. Across these examples the
checker verifies 38,803 weighted columns before combining
duplicates. For one additional unmarked three-neighbour
contact over an edge or a three-site path, a further 5,074
columns are checked, using a separate search for the two
old operators after absorption. The cycle identities are
checked at lengths six through twelve. The private-contact
extension uses the written argument above.
