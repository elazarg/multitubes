# One preparation for overlapping cycles

Two cycles can share an edge, or a long path. Preparing the
two cycle words separately can spend the same column twice.
We will account for all the cycles by averaging one sign per
retained vertex. The resulting preparation makes no reference
to a root.

Use the [replica notation](replica-merge.md). A connected
allowed set $C$ is positive if $h_C=(-1)^{|C|+e(C)}=1$.
Here allowed means that the odd-degree vertices of the
induced graph on $C$ are exactly the marks in $C$.

**Theorem.** Let $G$ be bipartite of maximum degree at most
three. Suppose every positive connected allowed set is an
unmarked cycle. Then one Pauli preparation works at every
root $x$ for every shift $T$ contained in either colour,
omitting $x$. More precisely, put $L=G-x$ and $N=N_G(x)$.
Keep the columns with some word selecting $x$, drop those
words and erase $x$ to obtain their total cost $C_x$. Then
$$
             \tau_T C_x\le_P [L]r_T^L r_{T+N}^L F_L .         \tag{1}
$$
The conclusion holds on all induced subgraphs.

This includes the zero pattern on every such graph, and
every pattern with marks confined to sites of degree at most
two. In the latter case a component containing a mark has
maximum internal degree two and an endpoint, so is a path.
It also includes all patterns on $K_{2,3}$ and $K_{3,3}$,
since a complete bipartite part is positive only when
both sides have positive even size.

## Keeping both colours of a cycle

For an independent set write $D(A)=I-(-1)^{|A|}K_A$.
For each allowed selection use the product over its
components of the following columns.
* A negative component $B$ gives $I+K_B$.
* A positive cycle $C$ with colours $X,Y$ gives $D(X)D(Y)$.

These are character columns. The two cycle words commute
locally since every vertex sees two vertices of the other
colour in the cycle. Distinct components have no edges
between them. The top word of each product has coefficient
one and all other words are proper allowed subsets. Thus
these columns form a triangular basis on allowed words.

First suppose there are no marks. Expand a singleton by
$K_i=D(\{i\})-I$ and a cycle by
$$
 K_C=D(X)D(Y)+I-D(X)-D(Y),\qquad
 -D(X)=\sum_{\emptyset\ne A\subseteq X}(-1)^{|A|}
                        \prod_{i\in A}D(\{i\}).                \tag{2}
$$
The issue is the sign when several isolates survive from
one cycle.

Fix an output selection $S$ and put $U=G-S$. Its weight is
$[U]J/H_0^U$, where $J$ counts the possible completions
in the numerator of $F_G$. The cycles of $S$ must survive
intact. Delete their neighbours in $U$. Call the isolates
of $S$ tags. Each remaining outside vertex has zero, one,
two or three contacts with tags. Delete those with three.
A selected vertex with one contact must be an endpoint
of an exterior path. A selected vertex with two contacts
must be an exterior isolate, viewed as a path between
the two tags. The other sites are ordinary. Allow only
paths whose two tags have the same colour, including
paths returning to one tag. Ordinary isolates and ordinary
cycles are allowed as usual.

Require even incidence at every tag. Indeed this gives
zero or two contacts there, since the degree is at most
three. Restoring the tags now makes disjoint cycles and
isolates. On each restored cycle all retained tags have
one colour, exactly the condition in (2). Conversely
cutting out the tags gives these paths uniquely. Give
each path a minus sign. A cycle retaining $k$ tags
produces $k$ paths, as required by (2). Ordinary components
keep their original signs. This proves the formula for $J$.

Enforce the even incidences by averaging independent
uniform signs at the tags, multiplying each path weight
by the signs at its two ends. For each fixed signing,
first omit the paths whose resulting weight is positive.
The remaining polynomial divided by $H_0^U$ is nonnegative
coefficientwise by the [restricted path comparison](reconnecting-paths.md).
Indeed the single contacts are distinguished ends of
degree at most two and we prescribe the permitted paths.
A double contact with negative weight can be left as an
ordinary site of degree at most one. It can occur only
as an isolate. Delete all other double contacts.

Now fix the whole family of positive paths used. They
must be disjoint and nonadjacent. Multiply their unsigned
monomials by the preceding restricted polynomial outside
their closed neighbourhoods, still dividing by $H_0^U$.
The same comparison applies there by restriction. Summing
over families and averaging proves nonnegativity of every
column weight.

## Restoring marked components

Start on the unmarked vertices and insert each missing
negative connected allowed set $B$ in turn. Write $H,F$
for the current denominator and quotient and $J=G-N[B]$
for the exterior of $B$. The new quotient is
$$
 F+z_B\frac{H_J}{H}
       \big((F-F_J)+(I+K_B)F_J\big).
$$
This is the [negative component identity](reconnecting-paths.md).
The logarithm of $H_J/H$ is nonnegative. Indeed $-\log H$
starts nonnegative and each insertion adds $z_B H_J/H$
to it. The first difference drops coefficients supported
on $J$, and the product appends one component to the column.
Thus the same triangular basis still has nonnegative weights.

## Reading the cost from the basis

Use series on $L$, taking full extraction at the end.
Put $D=L-N$. For a connected allowed $B$ containing $x$ let
$$
 J_B=G-N[B],\qquad q_B=z_{B-x}H_{J_B}/H_L,\qquad
 M_B=q_B F_{J_B}.
$$
The denominators carry the given marks. In particular
$q_B\ge0$ by restriction in the negative logarithm. Write
$q_x$ for the singleton term, zero when $x$ is marked.

For a positive cycle $C$ through $x$ write $P=C-x$,
with colour classes $A,B'$ on $P$. Then the cost series is
$$
 \mathcal C_x=\sum_{h_B=-1} M_B+
        \sum_C\big(D(A)+D(B')-I\big) M_C .                    \tag{3}
$$
All sums here concern components through $x$. To see this,
apply the linear cost map on the triangular basis to one
numerator word at a time. The negative component gives
identity after charging. In (2) the intact cycle leaves
the factor on the colour opposite $x$. In the signed sum
on the root colour, just the subsets containing $x$
contribute, leaving $D(A)-I$ if $A$ is on that colour.
All other components expand back to their original words.
This also explains why the choice of basis matters.

We have $q_x\ge\sum_C q_C$. For an unmarked root, perform
all negative marked insertions except those containing $x$.
The coefficient of $z_x$ in the resulting negative logarithm
is precisely the difference. For a marked root both sides
vanish. Thus the singleton and the negative identity terms
in (3) together give
$$
 (q_x-\sum_C q_C)F_D+\sum_C q_C(F_D-F_{J_C}).                 \tag{4}
$$
At zero shift the whole diagonal dominates the cost.
In series this gives $\mathcal C_x\le_P r_N^L F_L$.
Indeed the diagonal is $([z_x](-\log H_G))F_L$ and the
scalar is the restriction of $r_N^L$ to the appropriate
mark parity. The unused columns prepare the difference
to the diagonal, on every support.

## What pays for a sign change?

Write $a_U=(r_T^U)^2$, $a=a_D$, and use a star to reverse
the variables in $T$. We have
$$
 \tau_T F_U=(H_U^*/H_U) F_U^*\le_P a_U F_U.
$$
The same upper bound holds with a minus sign on the left.
For $J\subseteq D$ we will need the more precise bound
$$
 \tau_T(F_D-F_J)\le_P a F_D-a_J F_J .                         \tag{5}
$$
Indeed the scalar $H_D^*/H_D$ is the exponential of the
terms in $\log a$ of even mark parity. Hence its coefficients
are between zero and those of $a$. In the product with
$F_D^*$, subtracting the restriction to $J$ simply discards
the supports contained in $J$. Dropping the remaining signs
proves (5).

Set $\chi_P=(-1)^{|T\cap P|}$. Equations (3)--(5) give
$$
 \tau_T\mathcal C_x\le_P a\mathcal C_x+
             \sum_C q_C(a-\chi_P a_{J_C})F_{J_C}.             \tag{6}
$$
In fact (5) costs the extra $a-a_{J_C}$ on the exterior
of each cycle. For either side $A$ of $P$, the shift
takes $D(A)$ to $\chi_A D(A)+(1-\chi_A)I$. The signed
first term uses the two-sided sign bound on $F_{J_C}$,
whose words are locally compatible with $D(A)$.
At most one side changes sign, so the extra identity
costs $(1-\chi_P)a_{J_C}$. Every other negative component
uses $J_B\subseteq D$.

The scalar on the right of (1) pays exactly this type of
remainder. Superscript zero on $q_C^0$ now means that all
marks are removed. Sum over all induced cycles through $x$,
including those disallowed by the marks. Then
$$
 r_T^L r_{T+N}^L=a r_N^L+
           \sum_C q_C^0(a-\chi_P a_{J_C}).                    \tag{7}
$$
Indeed $H_N^L=H_0^D-\sum_C z_P H_0^{J_C}$ by extracting
the root from $H_0^G$. The root is isolated or lies on
one cycle. Reverse the variables on $T$ and divide by
$H_0^L$ to get the left side of (7). Subtract $a$ times
the unshifted identity divided by the same denominator.

For an allowed cycle $q_C\le q_C^0$, since the logarithm
of its denominator ratio retains just the even-mark terms
of the unmarked logarithm. Also $a-\chi_P a_{J_C}\ge0$,
and $F_{J_C}\le_P F_L$ by restriction. Substituting (7)
in (6) now proves (1).

The obstruction to this construction already occurs on
two squares sharing an edge. Mark one endpoint of that edge
and its neighbour off the edge in the second square. The
first square with that neighbour attached is a positive
allowed component. Its two colour classes no longer give
the two locally commuting words used in (2).

The [transfer theorem](common-blocks.md) extends the proof
to projections and complete bipartite graphs. The finite
test there includes the marked example above.

## Formalization

Written proof without Lean formalization. Run
`python3 -B common_cycles_check.py` with assertions enabled.
The [construction](common_cycles.py) expands the triangular
basis. The [checker](common_cycles_check.py) verifies weights,
characters, axes, coefficients and (3) at every root on
the 65 two-connected bipartite graphs of maximum degree
at most three on four through ten vertices for zero marks.
On four through six vertices it tests all 143 qualifying
graph and even-pattern pairs, including zero marks, and
checks 262,592 scalar coefficients of (7) with the
comparisons on the component weights.
