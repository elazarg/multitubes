# Which first layers can be prepared separately?

The [alternating expansion](uniform-reserve.md) counts the eigenvalues
of the colour transpose by an ordered partition of the vertices.
Fix the first set on the right. This gives positive operators after
the colour transpose, with a simple test for preparing many of them.
Can we divide the choices into groups and prove separability group
by group?

**Theorem.** Fix a bipartite graph with colours $L,R$. Partition the
nonempty subsets of $R$ into groups. On every induced subgraph use
the same group for each surviving subset. Suppose each group sum
is positive under every partial transpose on every restriction.
If the graph is connected then all nonempty subsets are in one group.
The same conclusion holds on a connected graph if one tests the
groups only at positive singular thermal inputs on the graph itself.

In fact two sets must be together if they meet exactly the same
components. For the squarefree test only restrictions with one left vertex are needed.
At the other extreme, a set $B$ on the right gives a Pauli product
preparation by itself on every restriction retaining $B$ precisely
when no two of its vertices have a common neighbour. This includes
every singleton. For fractional groups the proof gives a sharp
factor of two on the weights.

## The positive expansion

Let $x\subseteq L,y\subseteq R$ be the plus labels after transposing
one colour. Divide the eigenvalues of the squarefree operator $Q_G$
by $2^{|V|}$. With $\partial$ denoting odd neighbourhood and $+$
between sets denoting symmetric difference, the contribution of
first right set $B$ is
$$
 p_B(x,y)=\sum_{A\subseteq x}
    {\bf1}_{B\subseteq y+\partial A}\ c(A,B),\qquad
 c(A,B)=2^{-|U|}[z_U]\frac{Z_U((-1)^{\partial B}z)}{Z_U(z)},
 \quad U=V-(A\cup B).
$$
This follows by applying the alternating expansion first to $x$
and then to $y+\partial A$. The remaining sign changes are precisely
$\partial B$ restricted to $U$. The term for empty $B$ vanishes if
any right vertex remains. We take the operator for $p_B$ to be the
inverse colour transpose of the graph diagonal with these entries.
Their sum is $Q_G/2^{|V|}$.

There is a useful partition formula for $c(A,B)$. Partition $U$ into
nonempty parts $C$ meeting $\partial B$ oddly. Multiply the weights
$$
             g(C)=2^{1-|C|}[z_C](-\log Z_C)
$$
over the parts and sum. Indeed the logarithm of the ratio keeps
twice the odd terms. All weights are nonnegative and a singleton
has weight one.

## Disjoint neighbourhoods

Suppose every left vertex has at most one neighbour in $B$.
Fix just the nonsingleton parts in the formula for $c(A,B)$.
They must cover every vertex of $R-B$ as a right singleton cannot
meet $\partial B$. Each uncovered left site missing $B$ is forced
into $A$, contributing its plus indicator. Each other uncovered
site can go into $A$ or become a singleton of weight one.

For $j\in B$ write $W$ for the uncovered neighbours of $j$.
Their total factor, including the constraint at $j$, is
$$
 \sum_{D\subseteq W\cap x}{\bf1}_{y_j+|D|=1\bmod 2}
 =\frac{\prod_{i\in W}(1+x_i)-1}{2}
 +2^{-|W|}\sum_{T\subseteq W}
            {\bf1}_{y_j+|T\cap x|=1\bmod 2},
$$
where $x_i,y_j$ are membership bits. For an empty intersection
both sides equal $y_j$. Otherwise both equal $2^{|W\cap x|-1}$.

The first term expands into nonnegative products of left plus
indicators. Each summand of the second is a single parity test.
For a test of odd parity on $S$ the inverse colour transpose is
$(I-h_S K_S)/2$, with $h_S=(-1)^{|S|+e(S)}$ and $K_S$ the product
of the graph generators. All these tests have Pauli preparations.
Factors from distinct stars, and the forced left sites, can be
multiplied. Their selected sites have no edges between factors.
At outside sites they use only computational letters. Thus the
inverse transpose respects these products and the local axes
agree. This proves the asserted preparation.

## A sharp test on one star

Give each first right set a nonnegative weight $w_B$. Retain one
left site $i$, a nonempty set $D$ of its neighbours and any set
$C$ of right sites missing it. Put $a=x_i$ and for now require all
of $C$ to be plus. Write $Y=y\cap D$. The weighted eigenvalue is
$$
 p(a,Y)= f(Y)+ w_{C\cup D}\,a\,{\bf1}_{Y=\varnothing},\qquad
 f(Y)=\sum_{E\subseteq Y,\ |E|\ {\rm odd}} w_{C\cup E}.
$$
Indeed $C$ must be in the first right set. When $A$ contains $i$
all right vertices must occur there. Otherwise $E$ must have odd
size so that $i$ can be selected next, after which the remaining
leaves are forced. If any member of $C$ is minus the value is zero.

**Star test.** For this restriction the following inequalities are
necessary for positivity under every partial transpose and sufficient
for a Pauli product preparation.
$$
               w_{C\cup D}\le 2 w_{C\cup\{j\}}
                    \qquad(j\in D).
$$

Starting with the colour transpose, transpose $j$ once more.
The term $f$ is unchanged. Split the bit $a=(1-(-1)^a)/2$.
Only the part with $(-1)^a$ selects $i$. On this part transposing
$j$ reverses precisely the words selecting $j$ as well, since those
carry $Y$ at that qubit. It therefore moves the empty-set indicator
to the singleton $\{j\}$. At $a=0,Y=\{j\}$ the new eigenvalue is
$w_{C\cup\{j\}}-w_{C\cup D}/2$.

Conversely put $b=w_{C\cup D}/2$. Reserve the function
$$
 b(1-(-1)^a {\bf1}_{Y=\varnothing})
  =2^{1-|D|}b\sum_{T\subseteq D}
      {\bf1}_{a+|Y\cap T|=1\bmod 2}.
$$
These are single parity tests. The remainder is zero at empty
$Y$ and equals $f(Y)-b$ elsewhere. It is nonnegative by the
singleton inequalities and can be prepared in the right generator
basis. Restore the isolated plus indicators. This proves the test.
For $|D|\ge2$ one may take weight two on the full set and one
on every other set, so the constant is sharp even with all
restrictions of the star required.

## The same obstruction at physical thresholds

One can dispense with the requirement on induced subgraphs in
the physical version. Write $t_S=\prod_{i\in S}t_i$. For the
unnormalized thermal table use the same formula for $p_B$ with
$$
 c_t(A,B)=2^{|A|+|B|}t_{A\cup B}Z_U((-1)^{\partial B}t).
$$
Include the empty first right set as well. The formula follows
by the two sign expansions in the numerator alone. It also
follows by summing the squarefree contributions on supports
$S\supseteq B$ with weights $2^{|S|}t_S Z_{V-S}(t)$.
Indeed at fixed $A,B$ this is multiplication of the squarefree
ratio on $U$ by its denominator, retaining disjoint supports.
At a pass the weights are nonnegative. Thus the preparation
for disjoint neighbourhoods applies at physical levels too.

Suppose a fixed nonnegative weighting gives an operator positive
under every partial transpose at every strictly positive singular
pass on the original connected graph with an edge. Then the star
inequalities hold for every $i,D,C$ as above, regardless of the
weight on the empty set. Consequently the same theorem about
partitions holds even if they are tested only on these physical
inputs.

To see this, first set the coherences outside the star and $C$
to zero. Take $0<t_k<1$ on its leaves and put
$$
 P=\prod_{k\in D}(1-t_k),\qquad
 t_i=\prod_{k\in D}\frac{1-t_k}{1+t_k}.
$$
This is a colour threshold by deletion of $i$. Give the sites in
$C$ an arbitrary common coherence below one and above zero.
Such a pass is a limit of strictly positive singular passes.
Indeed the graph off $i$ passes strictly. Give the zero sites
small positive coherences and adjust $t_i$ continuously by the
ratio of the two deletion polynomials to keep the all-minus
value zero. The off-$i$ test stays strict, and the first zero
as $t_i$ increases from zero is at all minus. Now take the
coherences on $C$ to one, with all their labels plus. Only
terms including $C$ in $B$ survive, with a common factor
$2^{|C|}$. Outside zero sites contribute no selections.

Remove that factor. At $a=0,Y=\{j\}$ the only nonzero
contribution before the extra transpose comes from $C\cup\{j\}$.
Its value is $4Pt_j w_{C\cup\{j\}}/(1-t_j^2)$ by deletion.
The coefficient of $a$ at any $Y$ is
$$
 v(Y)=2t_i\sum_{E\subseteq D-Y}
     w_{C\cup E}\,2^{|E|}t_E\prod_{k\in D-E}(1-t_k).
$$
As in the star test, transposing $j$ subtracts
$(v(\varnothing)-v(\{j\}))/2$ at the chosen label.
The resulting value is
$$
 \frac{2Pt_j}{1+t_j}
 \left(\frac{2w_{C\cup\{j\}}}{1-t_j}
      -{\mathbb E}\,w_{C\cup\{j\}\cup T}\right),
$$
where each $k\in D-\{j\}$ enters $T$ independently with
probability $2t_k/(1+t_k)$. Divide by the positive prefactor
before taking $t_j$ to zero and all other leaf coherences to
one. This proves the required inequality. Conversely on a
star, imposing the inequalities on all restrictions suffices
at every pass by the squarefree expansion. Restrictions missing
the centre consist of isolates and require only nonnegative
weights.

## Propagation

Use the indicator weights of one group. If it contains $B$ and
$i$ meets $B$, take $D=B\cap N(i)$ and $C=B-D$. The star test
places $C\cup\{j\}$ in the group for each $j\in D$. In particular,
if two members of $B$ share a neighbour, deleting either leaves
the group unchanged. Indeed the two sets reduce to the same
choice of the other member at that neighbour.

Join two right vertices when they have a common neighbour. From
a nonempty subset of a component we can add adjacent vertices
one at a time until the component is full. These moves preserve
the group. The components of this auxiliary graph are the right
parts of the original components meeting $R$. This proves the
theorem. It also proves necessity in the disjoint neighbourhood
criterion by testing just the weight on $B$.

This limits a proof by grouping terms. The result leaves open
the separability of the sum. One can still share terms fractionally
or change the groups after a deletion.

## Choosing the groups after seeing the threshold

On a connected graph with an edge, allow the partition to depend
on the positive singular input. At a generic such input all
singletons still belong to one group, together with every
nonempty subset of the neighbourhood of any left site.
Moreover, every inclusion-minimal nonempty set in any group
has disjoint neighbourhoods. Here generic excludes a finite
union of proper polynomial zero sets on the threshold.

In fact suppose the group contains $B$, let $D=B\cap N(i)$
be nonempty, put $C=B-D$ and take $j\in D$. Generically the
group must contain some nonempty subset of $C\cup\{j\}$.
Otherwise at $x=\varnothing$ both labels $y=C,C\cup\{j\}$
have value zero. Only subsets of $y$ can contribute and the
empty-set term is the all-minus value, zero at the threshold.

Transposing $j$ again preserves the sum of the two entries,
since it changes only Fourier terms selecting $j$. If the
group passes this transpose both new entries must vanish.
But the new entry at $C\cup\{j\}$ is a polynomial in the
coherences which is strictly negative at some positive
thresholds. Indeed in the star limit its singleton weight is
zero and the event $T=D-\{j\}$ has positive probability
and weight one. Thus the required equality is exceptional.
To see it has empty interior, solve the threshold equation
for $t_i$ by deletion. Both deletion polynomials are strictly
positive at a positive threshold by strict deletion. This is
a rational parametrization over an open domain in the other
variables, so clearing denominators gives a nonzero polynomial.
There are only finitely many groups and choices of $B,i,j$.

For $C=\varnothing$ the subset must be $\{j\}$. Apply this
first to pairs with a shared neighbour, then use connectivity.
For a minimal member $B$, the subset must equal $B$, forcing
$|D|=1$ whenever $D$ is nonempty. This proves both claims.

## An adaptive choice on five sites

The distinction between fixed and adaptive partitions already
occurs on a path of five sites in order, with the two ends and
the middle on the right. In a relatively open set of thresholds
we can separate the first set consisting of the two ends and
keep everything else together. This is the smallest connected
example with two right sites having disjoint neighbourhoods.

Here is an exact certificate. Give the middle site coherence
$49/289$ and the other four coherence $1/4$. Deletion of the
middle site gives a threshold since the two remaining edges
each have signed sum $7/16$, increasing to $17/16$ when the
sign at the inner vertex is reversed. The end pair has the
disjoint preparation. For the rest number the sites from
zero, giving site $i$ mask $2^i$. For nonempty mask $S$ use
the product of $I+K_C$ over connected components $C$ of $S$,
except at mask 17 where we use $I-K_{17}$. Here subscripts
given by integers denote masks. These products have common
local axes within each column. In order of increasing mask
the weights multiplied by $73984$ are
$$
\begin{gathered}
4172,8092,2023,7056,2352,2352,588,8092,3566,4384,916,\\
2352,784,784,196,4172,588,3566,98,2352,784,784,\\
196,2023,98,916,49,588,196,196,49 .
\end{gathered}
$$
To check, expand the products and multiply the coefficient on
$K_S$ by $h_S$ before the binary Fourier transform. This gives
the full signed spectrum less $p_{\{0,4\}}$, using site names
in that subscript. Every column vanishes at all minus. Their
leading coefficients are nonzero and every lower term uses a
proper subset. Hence the columns form a basis of this hyperplane.
The weights remain positive nearby by continuity. The general
theorem rules out keeping this partition throughout the threshold.

The [projection theorem](layer-projection.md) classifies fixed
weights preserving the simplex cone and gives a sharp fraction
that can be removed while keeping every partial transpose positive.

## Formalization

Written proof without Lean formalization. Run
`python3 -B first_layer_check.py` with assertions enabled.
The [checker](first_layer_check.py) compares the expansion with
direct division, reconstructs the preparations for disjoint
neighbourhoods and checks the transpose witnesses by a binary
Fourier transform. With both colours nonempty through six
vertices, 1,290 labelled graphs give 11,532 first sets including
empty sets and 7,720 disjoint preparations. There are also
4,494 transpose tests on stars with up to six leaves and two
isolates. The physical calculation uses rational thresholds
on stars through eight leaves. The last test verifies the 31
columns of the path certificate and their sum exactly.
