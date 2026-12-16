# Keeping every edge of the core

Can adding qubits make full separability easier to certify? Start
with **any** simple bipartite graph of cycle rank $m\ge1$. Keep
every edge. Choose a spanning forest and, for each of the $m$
other edges $fg$, add a path $f,i,j,g$ on two fresh sites.
Give the new sites common coherence $w$ just below $\sqrt2-1$.
At **every** choice of the original coherences, positivity of the
colour partial transpose now decides full separability.

What changes is the proof on the core. Each added path allows us
to reduce the weight on an edge of the [weighted table](attenuated-paths.md)
while retaining the physical controlled phase. We can make that
weight arbitrarily small. For several paths on the same edge
there is a further gain from coordinating their preparations.

## The test

Use any number of internally disjoint three-edge paths per edge.
When there are paths, the direct edge may be kept or removed.
For each path let $u,v>0$ be the coherences at $i,j$ in order.
Put
$$
\begin{aligned}
 A&=1-u-v-uv>0, & r&=(1+u-v+uv)/A,\\
 s&=(1-u+v+uv)/A, & c&=(1+u+v-uv)/A,\qquad T=rs .
\end{aligned}
$$
Here $A>0$ is an assumption. It follows at passing inputs with
positive end coherences by the induced three-site tests.

**Theorem.** Assign weight one to each unaltered core edge. On an
edge with paths, use the product over its paths of
$$
       d(u,v)=\max\left\{\frac{1+v+uv}{s(1-v)},
                          \frac{1+u+uv}{r(1-u)}\right\}<1 .
$$
The smaller weights proved below may also be used. Suppose the
weighted squarefree tables on every subgraph of the core at the
indicated weights have Pauli product preparations. Then the
colour test decides full separability for arbitrary independent
coherences on the core. At a connected positive singular threshold
the [local equivalence](local-separability.md) holds for arbitrary
perturbations as well.

For example, it suffices that the weights off a spanning forest
sum to at most $\log((1+\sqrt5)/2)$ by the
[forest bound](feedback-paths.md). Since $d(w,w)$ tends to zero
as $w$ increases to $\sqrt2-1$, this proves the opening assertion.
These examples have positive thresholds. At zero core coherence
the fixed edges pass strictly. Increasing all core coherences
together eventually violates even a two-site test. In the opposite
limit $w\to0$ the weight tends to one, so this argument leaves
the unrestricted question open. In fact the [comparison theorem](terminal-comparison.md)
forces every such weight back to one near a positive singular
threshold of the original graph.

The [finite repetition argument](branch-slack.md) uses the same
path coefficients for two ends on a fixed background. There it
suffices to check the separate one-end interiors.

## Keeping the physical variables

Use the [mixed quotient](squarefree-split.md) with squarefree
variables only on the core $U$, fixing all internal coherences.
Write $V,Z$ for the stabilizer numerator and signed denominator,
using unit edge weights on the physical graph. The constant of
$Z$ is the product of the $A$'s. Multiplication back gives
$$
             V(t)=\sum_{S\subseteq U} t_S Z_{G-S}(t)[z_S](V/Z).
$$
All scalar weights are nonnegative at a passing input. To prepare
a coefficient, omit the other core sites and lift afterwards by
conditioning on their computational bits. In stabilizer coordinates
this just retains the selected labels on the induced graph.

Take the full coefficient on the remaining core. A path with
neither end present leaves a strictly passing edge. With just
$f$ present it gives $(r+K_f)V_{\{i,j\}}/A$, proportional to
the three-site tree at threshold with end coherence $1/r$.
Indeed the signed sum is $A(1-rz_f)$ and all proper induced
tests are strict there. Such pieces join at a single formal
vertex by matching its selection bit across the pieces.
In fact, writing the two denominators as $Z_a(1-z_f R_a)$,
the joined ratio is $R_1R_2$. The two numerator coefficients
also multiply separately. This proves the matching identity,
including when other edges already carry weights.

For a bundle with both ends present use the five tables of the
[path calculation](sharp-path.md) with fixed internal variables.
On one path they are
$$
 (M,C,X,Y,Z)=(T,c,s,r,1)P/A,\qquad
 P=I+uK_i+vK_j+uvK_{ij}.
$$
The last table is distinct from the signed denominator.
Multiply corresponding tables over paths. Use primes for the
rest of the graph with the direct edge removed, extracting on
the remaining formal sites off $f,g$. For direct-edge bit $e$
the four sectors $00,10,01,11$ are
$$
       (2MM'-(-1)^e CC',\ XX',\ YY',\ ZZ').
$$
Indeed the normalized denominator in the two variables is
$1-z_f r_*R'_f-z_g s_*R'_g+(-1)^e z_f z_g c_*R'_{fg}$,
where stars mean products over the bundle and the primed
ratios multiply neighbouring variables by negative incident
weights for each indicated end.

A Pauli column is a character on a subgroup of stabilizer labels
commuting at every site, extended by zero. For $b=0,1$ use a
column $(a,x,y,z)$ on the bundle with local edge bit $b$.
Given multipliers $h_b\ge1$, allow its contribution
$$
             (a,(-1)^b a/h_b,x,y,z/h_b).
$$
Also allow $(a,0,x,y,0)$ from a pair $(a,x,0,0),(a,0,y,0)$
with the same diagonal. The two preparations in a pair may
themselves be sums of columns.

Here is why this suffices. Pair the latter preparations with
$(M',X',0,0)$ and $(M',0,Y',0)$ respectively. The first
exterior expression is the quotient without $g$ multiplied by
$R'_g$ before extraction, and similarly for the other. The
[signed logarithm](signed-log.md) gives nonnegative coefficients
of this ratio. Its series converges absolutely for the fixed
sites since they induce disjoint strictly passing edges. One can
slightly increase those radii and give the formal sites small
positive radii, preserving strictness at all signed corners.
Thus induced preparations on the exterior suffice.

For a single column match the two end bits with an exterior
having edge bit $e\mathbin{\oplus} b$. The characters multiply
and the local commutator parities add, leaving the physical edge
bit $e$. If the exterior has an edge of weight $D$, its sectors
are $(2M'+DC',X',Y',DZ')$. Use this match in proportion
$1/(Dh_b)$ for any $D\ge1/h_b$ up to one. With no exterior
edge use $(2M'-C',X',Y',Z')$ in proportion $1/h_b$.
In both cases fill the balance by the paired option obtained
by restricting the column to each single end. This gives exactly
the desired contribution.

For separate path choices the local bits add modulo two and the
multipliers multiply. A paired factor makes the result paired,
by restricting all other factors to each end in turn. Thus one
may use the largest reciprocal product over choices with
$e\mathbin{\oplus}\bigoplus b=1$. Induct on the number of bundles,
using subgraphs of the weighted core at the last step.

## The exact tradeoff on one path

Suppress $1/A$. In this rule a pair $h_0,h_1\ge1$ is feasible
exactly when
$$
 h_0 c\le T,\qquad h_0(1+v)+h_1uv\le s(1-v),\qquad
 h_1uv\le v(T-s)
$$
and the last two inequalities also hold on reversing the path
(exchange $u,v$ and $r,s$). In particular the largest common
multiplier is $1/d(u,v)$. Indeed
$$
 s(1-v)=1+v+4uv/A,\quad r(1+v)-c(1-v)=4uv/A,\quad
 T-s=2us(1+v)/A .
$$
With the direct edge kept, take $h_1=1$ and maximize $h_0$.
Without it take $h_0=1$ and
$h_1=\min(4,2s(1+v),2r(1+u))/A$.

For sufficiency put $P_D=I+K_D$. Supply the entire last table
by the following four columns.
$$
\begin{array}{c|c|c}
 b & \text{column} & \text{weight}\\ \hline
 0 & P_fP_g & h_0\\
 0 & P_{fi}P_g & h_0u\\
 0 & P_fP_{gj} & h_0v\\
 1 & (I-K_{fj})(I-K_{gi}) & h_1uv .
\end{array}
$$
Write $P=A I+uP_i+vP_j+uvP_{ij}$. In $C$ the constant
part $cA I$ is exhausted. In $M$ the remaining constant part is
$L I$ with $L=TA-h_0(1+u+v)-h_1uv$. Split the other three
terms of $M$ between the two bits to give mean
$(-1)^b/h_b=c/T$. This supplies the remaining $C$. Replace
$(sv+h_1uv)P_j$ out of $TvP_j$ by $(sv+h_1uv)P_jP_f$,
keeping the same split. Do the
reflected operation on $TuP_i$ for $g$. These products commute
sitewise for both bits.

The remaining $X$ needs $P_f,P_{fi},P_{fij}$ with weights
$$
           s(1-v)-h_0(1+v)-h_1uv,\quad (s-h_0)u,\quad suv .
$$
These are nonnegative and sum to $L$. Pair them with the
reflected list for $Y$. This completes the construction.

For necessity, label internal coordinates by $0,i,j,ij$.
Deleting $g$ and evaluating at the all-minus colour transpose
gives, on each column,
$$
          a_0-a_i-a_j-a_{ij}\ge x_0+x_i-x_j+x_{ij}.
$$
The target satisfies equality since $TA=s(1+u-v+uv)$.
Thus every contributing column attains equality, also on the
other side. This applies separately within paired sums.

In particular $x_0-x_j\ge0$ and $a_j-x_j\ge0$. To see the
first, when $f$ occurs the bit at $i$ is fixed among its
occurrences. On a tree sitewise commutation forces zero binary
determinant on each edge, by stripping leaves. Thus either
$x_0=x_j=0$ or their difference equals the nonnegative left
side. For the second, if $a_j=0$ then $x_j=1$ would force
$x_0=1$ and hence membership of $j$ in the subgroup. If
$a_j=-1$, the diagonal is $I-K_j$ by commutation on $ij$.
Equality forces $x_j=-1$, since a term selecting $i$ cannot
commute sitewise with $K_j$.

In a column with a joint selection the diagonal is $I$.
Commutation at $f,g$ forbids either internal bit on a diagonal
label. Both single selections must then occur by equality.
Their signed labels and the joint one have just six possibilities:
$$
\begin{array}{c|ccc}
 b&x&y&z\\ \hline
 0& f&g&fg\\
 0& fi&g&fgi\\
 0& f&gj&fgj\\
 1& -fj&-gi&fgij\\
 1& -fj&gij&-fgi\\
 1& fij&-gi&-fgj
\end{array}
$$
Indeed for internal bits $(p,q)$ of $x$ and $(l,n)$ of $y$,
commutation at the ends gives $q=l=b$ and at the middle
sites gives $pn=0$. Equality determines the signs.
The last table therefore forces at least the first four weights
displayed in the construction. Applying $x_0-x_j$ and $a_j-x_j$
gives the two stated bounds and reflection gives the others.
Finally the constant coordinates of $M,C$ give $h_0c\le T$.

## Coordinating parallel paths

Keep the direct edge. Index the paths by a nonempty set $B$.
Write $L=s(1-v)$ on each path. Expand $\prod_B(1+v+uv)$
and let $E,O$ collect the terms with an even or odd number
of choices of $uv$. Define
$$
       H=\min\left\{\frac{\prod_B L-O}{E},
                \ \text{the same expression on reversing all paths}\right\}.
$$
Then $1/H$ suffices as the exterior edge weight. Here $H>1$
since $L>1+v+uv$. The calculation takes linear time in the
number of paths, using two running sums for the two parities.

Take two paths with all four internal coherences $1/3$. The
best fixed independent choices give $(13/30)^2=169/900$.
Indeed the two choices of bits $00,11$ must both be allowed.
Take the coordinatewise geometric mean of the two paths'
multiplier pairs. It is feasible by the arithmetic-geometric
mean inequality applied to each bound. Its smaller coordinate
cannot exceed $30/13$. Taking both multipliers equal to $30/13$
attains the bound. The joint calculation gives
$$
           1/H=145/876<169/900 .
$$
Even choosing the second pair after seeing the first bit leaves
the all-zero choice with weight at least $(12/29)^2>145/876$
since $29/12$ is the largest possible $h_0$. We do not claim
optimality for the joint construction.

For an example where this changes the graph bound, add two paths
to each edge off a spanning forest with all internal coherences
$2/5$. The joint weight is $1241/188945$. The same
geometric-mean argument gives independent weight $169/21025$.
Even the adaptive all-zero choice requires at least $1225/185761$.
The forest sum test therefore covers cycle rank $73$ jointly,
compared with $59$ for fixed independent choices and at most
$72$ for sequential choices using these single-path bounds.

To prove the joint bound take $h_0=H,h_1=1$. As before suppress
the factors $1/A$. Match the four displayed joint selections
across paths. For each word in these four choices use the product
of the bare weights $1,u,v,uv$, multiplied by $H$ just once
if the number of fourth choices is even. The local bit is the
parity of that count. This supplies $Z$ exactly. It also supplies
the term $(\prod_B cA)I$ of $C$ in the product expansion using
$P=A I+uP_i+vP_j+uvP_{ij}$.

Every nonconstant diagonal product in $M$ is still available
in full. As in the one-path case, split each between the two
bits so that the mean signed reciprocal is $\prod_B(c/T)$.
Indeed in either orientation
$$
       H\le\prod_B\frac{L}{1+v}\le\prod_B\frac{T}{c}.
$$
This fills $C$. We must supply the remaining $X,Y$ using
the same diagonals.

Factor out $K_f$ and write $X$ in the internal basis
$I,K_i,K_{ij},P_j$ on each path. Its target is the tensor product
of $(L,su,suv,sv)$. The joint selections already used contribute
the tensor expansion choosing between
$$
          (1+v,u,0,0),\qquad (uv,0,0,-uv)
$$
on each path, with even choices of the second vector multiplied
by $H$. This uses $-K_j=I-P_j$.

First consider terms without $P_j$. Every residual coefficient
is nonnegative. A $K_{ij}$ term gets no joint contribution.
If $S$ takes $I$ and its complement takes $K_i$, cancel the
common factors $u$ on the complement. With subscripts restricting
the parity sums we need
$$
       H E_S+O_S\le \prod_S L\prod_{B-S}s .
$$
Indeed the left side times $\prod_{B-S}(1+v)$ is bounded by
$HE+O\le\prod_B L$. Each residual term can therefore use
$I+K_f K_D$ for its internal selection $D$.

Now fix the nonempty set $J$ taking $P_j$. Use the diagonal
$\prod_J P_j$, attaching $I\pm K_f K_D$ for a selection $D$
on the other paths. These commute sitewise because no selected
$j$ touches $f$ or $D$. The sum of absolute residual coefficients
is at most
$$
      \prod_J(sv)\prod_{B-J}(TA)
       +H\prod_J(uv)\prod_{B-J}((1+u)(1+v)).
$$
The first term sums the target since $L+su+suv=TA$.
The second sums the absolute contributions using $H\ge1$.
The available weight is $\prod_J(Tv)\prod_{B-J}(TA)$.
Divide by the first term. The second term divided by the first
is at most $\prod_J u$, by $H\le\prod_B (L/(1+v))$ and
$(1-v)(1+u)\le rA$. This fits since $\prod_J r\ge1+\prod_J u$.
The reflected calculation for $Y$ uses disjoint diagonals
$\prod_J P_i$. Leave any unused weight on the diagonal itself.

Finally the terms without $P_j$ and their reflections require
the same remaining weight on $I$. To see this, evaluate after
deleting $g$ at the all-minus colour transpose. The target
vanishes. Each joint column vanishes there, as its single
selection from $f$ has signed evaluation $-1$. Every nonconstant
diagonal product contains a factor with zero evaluation, also
after the attachments. The selections $fD$ in the remaining
list are connected trees with sign minus. Thus the sum of their
coefficients equals the remaining identity weight. Deleting
$f$ gives the same sum on the other side. Pair the two lists.

## Why the local assertion survives

Suppose all coherences are positive and the connected graph
passes at a singular threshold. Every nonempty $S$ in the mixed
expansion has strictly positive weight by strict deletion.
We show that the summands in our preparations span the full
kernel of the all-minus functional on stabilizer coefficients.
Every summand belongs to the kernel by positivity. We may
retain positive groups of columns as single summands.

First take $S=\{f\}$. The component at $f$ is a tree at threshold,
with any remaining fixed edges strictly passing. Expand each by
the ordinary squarefree formula. On the tree this gives positive
weight to every nonempty support and on each other edge to
every support, including the empty one. If $f$ is isolated the
tree is just the threshold qubit. Consequently we obtain every
nonempty squarefree column supported entirely on internal sites
that meets a branch incident to $f$. Here the product on
disjoint components equals the squarefree column on their union.
Varying $f$ covers all nonempty internal supports. By triangularity
these span the required hyperplane on the internal coordinates.

Next order nonempty core selections $S$ by increasing size.
Modulo terms with smaller core selections, we need every internal
coordinate at $S$. On a bundle with both ends present the four
joint choices per path give every internal label separately in
sector $11$, each with nonzero coefficient. They are retained
with positive proportion during interpolation. Following any
such choices down to the weighted core leaves a nonzero top
coefficient there, the product of positive surviving edge
weights. For a path with just one end use the three-site
squarefree expansion at threshold, retaining the supports
containing that end. For an isolated internal edge use all
supports. The resulting top rows in these last two cases are
triangular with nonzero diagonal. Matching the end bits preserves
their products. This proves the claimed span by induction.
The [diagonal neighbourhood argument](local-separability.md)
now gives the assertion for arbitrary perturbations.

## Formalization

Written proof without Lean verification. The
[construction](physical_paths.py) uses rational arithmetic. The
[checker](physical_paths_check.py) enumerates all 102 signed
subgroups for the two local graphs together, checks 51,044
contributions for 2,896 multiplier choices, and reconstructs
all five tables on 148 bundles from 129,164 contributions.
It also compares 7,680 entries with direct division on graphs
where the exterior contains a second weighted path and can
have its own fixed sites. Run

    python3 -B physical_paths_check.py
