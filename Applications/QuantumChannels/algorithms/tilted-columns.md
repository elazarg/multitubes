# What three tilted axes buy

A product can use a non-Pauli axis on one or two sites without
adding anything to the graph-diagonal cone. The third site
changes the answer. We give an exact semidefinite description
at three sites and use it to solve the problem of matching
every coefficient that flips one prescribed bit. In the
interior only two scalar inequalities remain. On the boundary
the old Pauli components reappear.

This distinction matters even for the integer operators in the
squarefree simplex. A second singular cut can force equality.
We show that the graph structure responsible for that cut
also gives the missing Pauli moves. As a result we can match
the flips at either end of any edge of any two-connected
bipartite graph. An exact test for the joint cost of the individual moves
shows why larger groups of coefficients are essential.

Use the [flip notation](flip-components.md).
Put $W_S=h_SK_S$, with $h_S=(-1)^{|S|+e(S)}$. Work in the
coefficients of $W_S$ for a bipartite graph. After colour
transpose these strings become $(-1)^{|S|}K_S$ and hence
form the stabilizer group of the all-minus vector. Thus the
sum of coefficients is the all-minus evaluation. We can
transpose back at the end since transposition preserves
product mixtures and the distinction between Pauli and
other axes. A tilted site is one where the pure factor is
not a Pauli eigenstate. The set of such sites can vary
between products.

## A finite program

**Theorem.** A graph-diagonal table admits a product preparation
with at most three tilted sites per product exactly when it
is a sum of nonnegative multiples of Pauli columns and the
blocks below. Each block uses two positive semidefinite
matrices of order three with a shared entry. This tests the
entire table, without any zero-eigenvalue assumption.

Choose three free sites and one Pauli axis at every other
site. Let $L$ be the binary space of labels of strings
matching these axes, allowing identity. Let $D$ be the
spectator subspace acting trivially on the free sites. On the three
sites the group $L/D$ has rank three. Skip the block if
it contains a string of weight one. Otherwise exactly four
cosets have weight three. Pick representatives $A,B,C,E$
whose binary sum is zero. For each character $\chi$ of $D$
use one block. It contributes
$$
 \begin{aligned}
   d_F&=\lambda\chi(F),\\
   d_{F+J}&=c_J\chi(F)\quad(J=A,B,C,E)
 \end{aligned}
 \qquad(F\in D),                                              \tag{1}
$$
and zero elsewhere, where addition of sets is symmetric
difference. Write $(a,b,c,e)=(c_A,c_B,c_C,c_E)$ and put
$$
 \begin{aligned}
 r_0&=a+b+c+e,& r_1&=a+b-c-e,\\
 r_2&=a-b+c-e,& r_3&=a-b-c+e .
 \end{aligned}
$$
Use a real variable $q$ and require
$$
 \begin{pmatrix}
 \lambda&x&q\\x&\lambda&y\\q&y&\lambda
 \end{pmatrix}\succeq0
 \quad\text{for }(x,y)=(r_1,r_2),(r_0,r_3).                  \tag{2}
$$
This is also a second-order cone program. Rotate the first
and last coordinates of each matrix to their normalized sum
and difference. The two outer diagonal entries become
$\lambda+q,\lambda-q$ with zero coupling. Use nonnegative
$u,v$ with $u+v\le2\lambda$ and impose
$$
 (x+y)^2\le u(\lambda+q),\qquad (x-y)^2\le v(\lambda-q),
 \qquad |q|\le\lambda .
$$
Taking the Schur complement gives exactly (2), with zero
outer entries forcing their couplings to vanish.
The ordinary Pauli columns are characters on the matching
space with all axes specified, zero elsewhere.

Here is a derivation. Ignore phases temporarily and identify
Pauli strings with their binary pairs of flip and phase bits.
The full stabilizer space on $n$ sites is its own commutation
orthogonal complement, by commutation and dimension $n$.
The $n-3$ prescribed single-site Paulis impose matching by
commutation. Dependencies among those equations are products
of the prescribed Paulis in the stabilizer space, precisely
$D$. Thus $\dim L=3+\dim D$. Restriction gives a maximal
commuting group on the triple. For any given $\chi$, choose
eigenvalue signs on the fixed sites inducing that character.
This is possible since the labels in $D$ give independent
equations on a basis. After substitution we get an ordinary
signed stabilizer group on the triple. Changing representative
in a coset introduces the factor $\chi(F)$.

If a weight-one element occurs, dephase along it and reduce
to two sites. On two sites either all local axes agree or
the nonidentity group consists of the three matched Pauli
pairs in local frames. Their product expectations have
absolute sum at most one by Cauchy--Schwarz, so mixing
the individual signed correlations suffices. This also proves
the claim about at most two tilted sites.

Otherwise at each free site the local image has binary rank
two, since a missing direction would give a single-site
Pauli commuting with the whole group. Hence exactly one
nonidentity string misses that site. The three resulting
weight-two strings agree on each overlap, and the other
four strings have weight three. By local axis choices the
weight-two strings are $ZZI,ZIZ,IZZ$. A further generator
must be transverse at all three sites, since an all-diagonal
choice would generate a single-site string. Choose it to be
$XXX$. With suitable order and signs of the local axes the
four representatives give
$$
                   XXX,\quad -XYY,\quad -YYX,\quad -YXY .
$$
Indeed the last three are products with the weight-two
strings. The signs on independent generators can be adjusted
by local Pauli conjugations. The order after the first can
be arranged by permuting the triple.

It suffices to mix equatorial products and computational words
in this frame. This is the phase description for three-qubit
GHZ diagonal states, related to the
[criterion of Han and Kye](https://arxiv.org/abs/1608.01908).
For a direct proof take a pure product with amplitudes $u_w$
on the eight words. All complementary entries have the same
modulus $p=|u_w u_{\bar w}|$. Use weight $8p$ of the
equatorial product with the same local phases. It reproduces
the complementary entries. After the stabilizer twirl
the remaining diagonal at each word is
$(|u_w|^2+|u_{\bar w}|^2)/2-p\ge0$. The remaining entries
vanish. Computational words contribute Pauli columns.

At equatorial angles $\alpha,\beta,\gamma$ the four $r$'s
at unit weight are cosines of
$$
 \alpha+\beta+\gamma,\quad -\alpha+\beta+\gamma,\quad
 \alpha+\beta-\gamma,\quad \alpha-\beta+\gamma .
$$
Thus the last three angles are arbitrary and sum to the
first. These cosines describe successive inner products on
a four-cycle of unit vectors in a plane, taking the closing
angle with opposite sign. Their convex hull is exactly (2)
at $\lambda=1$. Indeed the two Gram triples can be realized
with the common pair identified, even at a singular pair.
This gives a real correlation matrix of order four. Every
such matrix is a convex combination of those of rank at most
two. For a Gram representation of rank $r\ge3$ choose a
nonzero symmetric form vanishing on each of the four vectors,
possible since $r(r+1)/2>4$. Perturb the identity metric along
the form to both endpoints of positivity. The form is
indefinite since the vectors span. Both endpoints drop rank
and their convex combination restores the original metric.
Iteration proves the assertion. Scaling proves (2) for all
$\lambda$, including zero. This completes the program.

## Exactly which flips can be matched?

Fix a site $i$ with a neighbour. Call a label selecting $i$
a flip. Divide the flips into the two classes by the letter
$X$ or $Y$ at $i$. Within each class join labels commuting
at every site, giving the Pauli components. A completion
prescribes only coefficients $a_S$ on flips and requires
zero all-minus evaluation for the full table.

**Theorem.** Suppose deletion of $i$ leaves a connected graph.
For a completion by products with at most three tilted sites,
the exact test in each class is
$$
 \sum_S a_S<0
 \quad\text{or}\quad
 \sum_{S\in C}a_S=0\ \text{for every Pauli component }C.      \tag{3}
$$
The closure consists of all data with both sums nonpositive.
When both inequalities are strict there is a construction using
explicit paths of length linear in the number of sites.

For necessity, each column in a completion has zero evaluation,
as each evaluation is nonnegative. In fact the two class sums
are nonpositive even with unrestricted product axes. After
colour transpose take a pure product and contract the all-minus
vector with all its factors except the one at $i$. The resulting
qubit is zero or orthogonal to that factor. Its projector has
Bloch vector zero or opposite to the factor's. Expanding the
all-minus projector in signed stabilizers shows that each
class sum is a positive multiple of the product of the two
corresponding Bloch coordinates, hence nonpositive.

For the sharper boundary claim, the Pauli columns have
nonpositive sum on each component by the character argument
in the flip criterion. For (1), if a label in $D$ selects $i$,
all flips in the block commute locally with this label and
lie in one component. The class inequality already suffices.

If $D$ misses $i$, each coset contributes to a single
component whenever it selects $i$. A nontrivial $\chi$
gives zero there. Otherwise $r_0=-\lambda$ and each class
uses zero, two or four of the representatives. This follows
from the four local words on a free site and from the zero
binary sum at a fixed site. Any pair of coefficients has
nonpositive sum, since twice its sum is $r_0\pm r_j$ for
some $j>0$. Moreover at zero pair sum both coefficients
vanish. Indeed in every unit equatorial term the first angle
has cosine $-1$, and the relevant other angle has cosine
$1$ or $-1$. The two remaining cosines then coincide or are
opposite as forced by the angle sum. For example if $a+b=0$
we have $r_1=1$, $r_2=-r_3$ and $a=b=0$ at unit weight.
The other pairs follow by relabelling the transverse strings.
Thus at zero class sum all component sums vanish separately.

## A move on three sites

We now reuse $D$ for a label. Let $[S,T]$ denote the sites where the two strings anticommute.
In bits this is
$(S\cap\partial T)+(T\cap\partial S)$ with $\partial$ the odd
neighbourhood. Suppose $S$ selects $i$, neither $D$ nor $E$
does, and for distinct $i,j,k$ we have
$$
 [S,D]=\{i,j\},\qquad [S,E]=\{i,k\},\qquad [D,E]=\{j,k\}.       \tag{4}
$$
Set $T=S+D+E$. The two flips have the same letter at $i$.
The move is reversible. On the triple the four strings
$S,T,D,E$ have the displayed transverse form up to local
frames. Indeed at each site both anticommutations force
two distinct nonidentity letters, each appearing twice.
For example at $i$ both $D,E$ anticommute with $S$ and
commute with one another, so they coincide and $T$ repeats
$S$.
Elsewhere they commute locally. Here one may keep just the
subgroup generated by these labels. Condition on the common
axes outside the triple, use the appropriate local frames
for the signs, and average the exterior words uniformly.
The identity and the four full strings are then the only
terms of an equatorial twirl on the triple dressed by their
exterior Paulis.

For $y>x>0$ we can therefore prepare
$$
 \lambda I+xW_S-yW_T-p(W_D+W_E),\qquad
       p=\frac{2xy}{y-x},\quad \lambda=y-x+2p.                 \tag{5}
$$
In the displayed triple frame use $\cos\alpha=(y-x)/(y+x)$
and $\beta=\gamma=(\pi-\alpha)/2$, then scale by $\lambda$.
The all-minus evaluation is zero. This places $x$ at $S$
and $-y$ at $T$ using only the following terms off the flips,
$$
                 (y-x)I+p(I-W_D)+p(I-W_E).
$$
A Pauli edge instead uses the [Pauli move](flip-components.md)
at amount $x$, with $(y-x)(I-W_T)$ added. It costs only
$x$ on the single difference $S+T$ beyond $(y-x)I$.

## Connecting a letter class

Allow both types of moves. We first reduce any flip $S$
to $i$ together with a subset of its neighbours. Drop components
of $S$ missing $i$ by a Pauli move. On a connected support,
if the binary Laplacian has any kernel vector other than zero
and the full set, its two sides give an even cut. Keep the
side containing $i$ by a Pauli move.

Otherwise delete row and column $i$ of the Laplacian to get
an invertible matrix. Indeed a vector in the reduced kernel
extends by zero to a kernel vector since the row sum is zero.
If the subgraph away from $i$ has an edge, the matrix and
therefore its inverse are nondiagonal. Take columns $j,k$ of
the inverse with a one in position $jk$ and extend by zero
at $i$ to get $D,E$. The two full Laplacian images are
$\{i,j\},\{i,k\}$, exactly the first two brackets in (4).
In the third bracket the diagonal degree terms cancel,
leaving the bit of $D$ at $k$ and that of $E$ at $j$,
both one by symmetry. Thus (4) reaches a proper subset
of $S$, since the columns are distinct. Repeating gives
a star.

Write $N=N(i)$. We must connect the stars $\{i\}\cup B$
for $B\subseteq N$ of the same parity. For any site $v$
at distance two let $U=N(v)\cap N$. Within $U$ we can
change the selection $B'=B\cap U$ to any other one of the
same parity, keeping the other leaves fixed.

If $|B'|$ is even replace $B'$ by $v$ in the selection.
This is a Pauli move since the old string is identity at $v$
and the new one is identity throughout $U$, while the letter
at $i$ stays fixed. The same intermediate selection works
for every even choice. If $|B'|$ is odd take
$D=\{v\}\cup B'$ and $E=\{j\}$ for any $j\in U$.
The brackets are $\{i,v\},\{i,j\},\{v,j\}$.
The new selection within $U\cup\{v\}$ is $\{v,j\}$,
again independent of the old choice. Thus two steps suffice
in either case.

Make a graph on $N$ by linking pairs with such a common
neighbour. Also link endpoints of induced paths in $G-i$
whose interiors miss $N$, where only the first and last
internal sites have neighbours in $N$, and their neighbour
sets within $N$ are disjoint. This graph is connected.
Indeed along a walk in $G-i$ record the sites of $N$ and
the sites adjacent to $N$. Each recorded site specifies
a single component of the common-neighbour links. Between
successive different components the two recorded sites must
both be adjacent to $N$. Shorten their intervening path to
remove chords and append one neighbour from $N$ at each end.
Their neighbour sets within $N$ are disjoint, so this gives
one of the additional links.

For such a link label the endpoints $1,n-1$ and $i$ by $0$.
The induced cycle has even length $n\ge6$. Concentrate the
selected leaves in each of the two disjoint neighbour sets
on its endpoint, keeping that leaf only for odd parity.
This takes at most four steps. The remaining selected leaves
have no edges to the cycle away from $0$ and can be included
in every flip label without changing the brackets below.

Use the following two routes on the cycle. In each row go
from the start to $S$ by a Pauli move, then to $T$ by (4)
with $E=S+T+D$. Intervals include both ends.
$$
 \begin{array}{c|c|c|c}
 \text{start}&S&T&D\\ \hline
 \{0\}&\{0,2,\ldots,n-2\}&\{0,1,n-1\}&[1,n-3]\\
 \{0,1\}&\{0,1\}\cup[3,n-2]&\{0,n-1\}
       &\{2\}\cup\{1,3,\ldots,n-3\}
 \end{array}                                                 \tag{6}
$$
The added sites of the first move miss the start.
Taking consecutive neighbour sums on the cycle gives
$j=n-2$ in both rows, with $k=2,1$ respectively.
The two routes and their reversals therefore permit toggling
both endpoints. In at most four further steps restore the
selections in the two neighbour sets with just these bits
toggled. This is possible because their parities have changed
as required.

These pair toggles connect any two selections of the same
parity. On a spanning tree, clear their difference from the
leaves inwards, using each edge at most once. Thus the two
support reductions and the star part together cost at most
$2(|V|-1)+10(|N|-1)$ steps.

## Completing the flips

In a class with negative total send each positive amount to
negative destinations proportionally to their magnitudes.
Unless there are no positive entries, send $x$ with final
magnitude $y$ in the common ratio of total negative magnitude
to total positive mass. For a route of length $l$ interpolate
the reciprocals of the intermediate amounts linearly from
$1/x$ to $1/y$. Consecutive moves cancel at every intermediate
label. If all steps use (5), the total constant coefficient is
$$
                       y-x+\frac{4l^2xy}{y-x}.                \tag{7}
$$
Indeed each $p$ is twice the reciprocal of the corresponding
decrease in reciprocal amount. Pauli steps can only lower
this bound. With no positive entries use $I-W_T$ directly.
For the other case in (3) use Pauli moves at equal amounts
within each component. This proves sufficiency. Arbitrarily
small negative increments in both classes give the closure
claim.

The divergence in (7) can be necessary. On the three-site
path with $i$ an endpoint take $S$ the incident edge and
$T$ all three sites. They are the two flips with letter $Y$
and occupy different Pauli components. The four transverse
labels are these two, the middle singleton and the opposite
edge. For $a_S=x>0$, $a_T=-y$ and all other flips zero,
(5) gives cost $(x+y)^2/(y-x)$. Conversely in any equatorial
term of zero evaluation the sum of this pair is
$-\cos^2\alpha$ and their difference has modulus at most
$|\cos\alpha|$, taking $\alpha$ on the endpoint in the
transverse frame. Computational terms give zero on both.
Cauchy--Schwarz proves the matching lower bound, even with
unrestricted axes. At $x=y$ no completion exists.

More generally fix a class of total $-\delta<0$. Let $P$
be the sum of the positive entries on singleton Pauli
components. Every completion with at most three tilted sites
has constant coefficient at least $4P^2/\delta$. To see this,
consider one block of scale $\lambda$ and class total $-u$.
Pauli columns give no positive singleton entries. Neither
can a block with nontrivial spectator space. If a spectator
selects $i$, all flips lie in its component and there is more
than one such label among the cosets in (1). Otherwise translation
by a nonzero spectator gives a distinct compatible flip. With no spectators, two entries in the class have
difference of modulus at most $\sqrt{\lambda u}$ by the same
cosine calculation as on the path. Their positive part sums
to at most $\sqrt{\lambda u}/2$. For four entries $u=\lambda$
and the absolute sum is at most $2\lambda$ by (2) and the
orthogonality of the sign rows defining the $r_j$. This gives
the same bound. Sum and apply Cauchy--Schwarz.

## Both orientations at every order

**Theorem.** On every two-connected bipartite graph orient any
edge from $f$ to $i$. The [squarefree flip vector](flip-components.md)
$$
 a_S=\begin{cases}
 h_S b(V-S)& f\in S,\\
 0& f\notin S
 \end{cases}
 \qquad (i\in S),\qquad b(T)=[z_T]1/Z_G
$$
has a completion with at most three tilted sites per product.
If the deletion $G-i$ has the uniform reserve and its proper
induced operators have Pauli preparations, the oriented
operator with adjustable price has a preparation with at
most three tilted sites per product at some finite price.

Start with the [oriented operator](oriented-edge.md)
$E_{f,i}$. Its flips are exactly the displayed vector and
its all-minus evaluation after colour transpose is zero.
Move $i$ alone to the other side of that cut. This changes
the sign of the $Y$ class alone. Reversing also the graph
label at $i$ instead changes just the $X$ class relative to
the original evaluation. Thus the two eigenvalues are minus
twice the respective class sums. The oriented operator passes
both tests, and its only possible second zero is at the
reversed label. In particular the $Y$ sum is strictly negative.

Suppose the $X$ sum vanishes. Put $J=N(i)-\{f\}$. By the
second-cut criterion, for every $j\in J$ there is a component
$T_j$ of $G-\{f,j\}$ missing $i$ such that
$$
                  C_j=T_j\cap N(f)=T_j\cap N(j)\ne\varnothing .
$$
These components are disjoint and miss $N(i)$. Indeed every
other neighbour of $i$ remains connected to $i$ on the
deletion, and in $G-f$ the only exit from $T_j$ is through
$j$, which still reaches $i$ when any other member of $J$
is deleted.

All nonzero entries of the $X$ class now lie within three
Pauli moves of $\{i\}$. Take such an $S$. It contains $f$,
so $J'=J\cap S$ is odd. For $j\in J'$ put $U_j=S\cap T_j$.
First drop all $U_j$ with $|U_j\cap C_j|$ even. This is one
Pauli move since the two selected endpoints $f,j$ have the
same contacts, and the discarded sets see both endpoints
or neither. Call the result $S'$.

Next take $R$ consisting of $i$ and one selection in each
$T_j$ for $j\in J'$. Keep $U_j$ if its contact parity was
odd and take a single contact otherwise. Each selected
neighbour of $i$ in $S'$ sees $R$ evenly, including $f$
because $|J'|$ is odd. Thus $R$ acts there by identity.
On a retained $U_j$ the removal of both endpoints preserves
all letters. A newly chosen contact was an identity site
in $S'$ since its two endpoints were selected. Everywhere
else away from $i$ the two strings either agree locally up
to identity or both have only phase letters. Hence $S',R$
commute locally. Finally $i$ is isolated in $R$, so we
can drop the rest in a single move. This proves the component
condition in (3) at equality.

The completion now follows from (3). For the price assertion
use the [reserve argument](flip-components.md) unchanged.
The moves give the same off-flip charges $p_D(I-W_D)$
with finite nonnegative $p_D$, so a multiplier at least
$\max_D p_D$ suffices. This gives no bound of one.

## Paying the charges together

There is freedom even in one step of (5). Replace the common
$p$ by separate charges $p_D,p_E$ and set
$\lambda=y-x+p_D+p_E$. For positive $x,y,p_D,p_E$ the exact
condition for this four-string block of zero evaluation is
$$
             \frac1x\ \ge\ \frac1y+\frac1{p_D}+\frac1{p_E}.     \tag{8}
$$
Indeed in a unit equatorial term of zero evaluation with
$a>0$, the other three coefficients are negative by the
pair test. Writing their magnitudes as $y,p_D,p_E$ gives
their ratios to $x=a$ as the three pairwise products of
$\tan\alpha,\tan\beta,\tan\gamma$. The tangents are finite
and nonzero. The sine of the angle sum vanishes, so the sum
of the three pairwise products of cotangents is one.
Conversely equality in (8) gives three positive tangents
with those pairwise products. Their acute angles sum to
$\pi$ by the sine identity. Scaling gives the desired
coefficients. A smaller $x$ follows by interpolation with
the same negative coefficients at $x=0$, which uses just
Pauli columns.

To see why mixtures cannot do better, the right bound on
$x$ is the minimum of
$y u^2+p_D v^2+p_E w^2$ over $u+v+w=1$, by Cauchy--Schwarz.
The minimum is superadditive, so the bound survives mixing
when the positive position is fixed. Even when positive
positions vary, (8) for the
aggregate follows by testing the square-root inequalities
below against each term, with all four positions allowed
as the positive one.

**Theorem.** Fix flip data $a_S$ and nonnegative capacities
$b_D$ on the nonempty differences omitting $i$. Use arbitrary
sums of sinks $I-W_T$, Pauli moves and tilted moves (8), with
each difference charged at most $b_D$. Such a construction
exists if and only if for every pair of nonnegative arrays
$u_S,w_D$ with
$$
 \begin{aligned}
  |u_S-u_T|&\le w_{S+T}&&\text{on Pauli edges},\\
  |\sqrt{u_S}-\sqrt{u_T}|&\le\sqrt{w_D}+\sqrt{w_E}
                        &&\text{on moves (4)},
 \end{aligned}                                                  \tag{9}
$$
we have
$$
                   \sum_S a_S u_S\le\sum_D b_D w_D .            \tag{10}
$$
This is exact for the stated moves, which can use only part
of the full program (1) and (2).

Test the linear functional given by the right side minus the
left side of (10). Unused capacity and sinks impose
nonnegativity. The two directions of a Pauli edge give the
first inequality in (9). A tilted step from $S$ gives
$$
 x u_S\le y u_T+p_D w_D+p_E w_E .
$$
For fixed $x$ the infimum of the right side subject to (8)
is $x(\sqrt{u_T}+\sqrt{w_D}+\sqrt{w_E})^2$, again by
Cauchy--Schwarz. For positive weights take the three amounts
inversely proportional to the square roots of their weights,
and use limits for zeros. Both directions give the second
inequality in (9). In particular the four-string cone with
any positive position has dual given by each square root at
most the sum of the other three. This also completes the
necessity proof of (8) for mixtures. In fact, set the three
opposing square roots to any nonnegative $u,v,w$ summing to
one and the remaining square root to one, then minimize as above.

Separation proves sufficiency since the cone of attainable
data and capacities is closed. Normalize each generator by
$\sum_D b_D-\sum_S a_S=1$. For a tilted step this denominator
is $y-x+p_D+p_E$, which bounds each charge and $x$ by (8),
hence also bounds $y$ up to a factor two. Limit points with
$x=0$ use sinks and unused capacity. Use only equal amounts for Pauli moves, absorbing
any excess in sinks. The other generators are then finite
in number after normalization. The convex hull
of this compact set is compact and lies in the normalizing
hyperplane, proving closedness.

For example, on a fixed path of tilted moves with costs
$w_D$ per unit charge, give each step length
$\sqrt{w_D}+\sqrt{w_E}$. The infimum charge cost to send
$x$ to $-y$ along the path is its total length squared
divided by $(1/x-1/y)$. Indeed allocate the decreases of
reciprocal amount proportionally to the individual square
roots over all charges along the path, using limits for
zeros. This is the weighted form of (7) after removing
the constant $y-x$.

## Applying the test at a thermal threshold

Use the notation of the [stationary edge argument](stationary-edges.md)
on an edge $ij$, leaving $j$ as the flip site. With
$B=G-\{i,j\}$, write $V_B$ for the independent table there,
$d=Z_B$, and $a,c,k$ for the sign ratios of the neighbours
of $i$, of $j$ and of both, respectively. At a positive
singular pass on a two-connected graph the required paired
flips of $K_iK_j V_B$ have total $-kd$. Their two class
sums are $-d(k+a)/2$ and $-d(k-a)/2$, by reversing the
signs at the neighbours of $j$ in $B$. Both are strictly
negative by strict sign monotonicity, since $k>a$.
The construction therefore works at every such input.

Write $p_D$ for the combined charges on $I-W_D$ off the
flips, from both kinds of step. A sufficient condition for
the factor-four preparation is full separability of
$$
 k(V_B-d I)+4ac S_i-\sum_D p_D(I-W_D),\qquad
 S_i=(I+K_i/a)V_B .                                          \tag{11}
$$
Indeed adding the constructed completion gives exactly
$4ac S_i+(k+K_iK_j)V_B$. For any simultaneous reserve
$b_D$ of the first two terms of (11), one may use (9) and
(10) to test whether the moves fit that reserve. The bound
(7) alone does not establish this condition. One can
also test the whole table directly with (1) and (2), allowing
the three tilted sites to change in every summand.

## Why groups matter

Even perfect routing with (9) cannot settle the factor-four
test. In every individual move the absolute sum of the flips
is at most twice the constant coefficient. This follows for
a tilted move since $p_D,p_E\ge x$ and the constant is
$y-x+p_D+p_E$. Sinks and Pauli steps have the same bound.
The remainder in (11) must have nonnegative constant since
it must have nonnegative trace. We would therefore need
$$
                 \prod_{v\in B}(1+t_v)\le 2(4ac+k).
$$
The left side sums the absolute values of all coefficients
of $K_iK_j V_B$.

At the [uniform threshold on an even cycle](ring-dephasing.md)
of length $n$, we have $t>3-2\sqrt2>1/6$. Write
$x=ta$, $y=tc$, $z=t^2k$. Then $x+y+z=1$, so
$4xy+z\le(1-z)^2+z\le1$. Thus the right side is below
$72$, whereas $(7/6)^{28}>72$. The proposed payment fails
on every even cycle of length at least thirty, on every
edge in either direction. The thermal state itself has a
Pauli preparation. The failure concerns the use of individual
moves to supply its factor-four test.

One can quantify the advantage required from larger groups.
For a Pauli column let $r$ be the rank of the matching space,
and for a triple block let $r=\dim D$ in (1). At scale
$\lambda$ the absolute sum of all entries, including the
constant, is at most $3\cdot 2^r\lambda$ in either case,
since the four transverse coefficients have absolute sum
at most $2\lambda$. Thus even to prepare the thermal state
directly with the full program, at least one summand needs
$$
                    r\ge\sum_v\log_2(1+t_v)-\log_2 3 .
$$
Indeed the absolute sum for the whole state with constant
one is $\prod_v(1+t_v)$. On the cycles the required rank
grows at least linearly with the length.

The [exact cycle prices](cycle-price.md) show how grouping
the coefficients before making the moves changes the cost.

## Formalization

Written proof without Lean formalization. The
[generator](tilted_columns.py) gives the sparse contributions
and the two small matrices for each block. The
[checker](tilted_columns_check.py) verifies 10,544 blocks,
1,331 rational phase triples, 1,862 exact path costs and
1,000 weighted moves at equality in the dual bound.
It checks connectivity on 47,664 flips over all bipartite
blocks of orders four through eight, including 1,252,268
directed tilted moves. It checks (6) through length 1,000
and reconstructs fifteen rational tables from their routes.
On 35,890 orientations through order ten it checks both
class sums and the second-zero criterion. At the 2,682
second zeros it verifies all 298,360 three-step routes.

Run `python3 -B tilted_columns_check.py` in this directory.
