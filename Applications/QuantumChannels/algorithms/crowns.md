# Complete bipartite graphs minus a matching

Delete any matching from a complete bipartite graph. The resulting
graph can have arbitrarily large binary rank across the colours.
In particular the crown graph on two classes of size $n$ has
crossing matrix $J-I$, of full binary rank for even $n$.

**Theorem.** Every such graph has a squarefree Pauli product
certificate, as does every induced subgraph. Consequently, under
independent dephasing, positivity after transposing one colour
decides full separability. Given the paired sites, the decision
and a draw from a product preparation on acceptance take linear
arithmetic time and space.

The global and local conclusions extend by the usual block rule.
In particular at a connected positive singular threshold the same
test still decides full separability for all sufficiently close
density matrices. We will also see why preparing one colour by
separate auxiliary edges can fail even with adaptive choices.

## Choosing the columns

Write $L,R$ for the colour classes, $V=L\sqcup R$,
$K_S$ for a product of graph generators, and
$h_S=(-1)^{|S|+e(S)}$. All series below use $z_i^2=0$. Put
$Z=\sum_S h_S z_S$ and $b(U)=[z_U]1/Z$. We must prepare
$Q=\sum_S b(V-S)K_S$.

The missing edges are called pairs. In a selection $S$ let
$L_0,R_0$ be the sites selected without a partner, including
those with no partner in the graph. Let $L_1,R_1$ be the two
sides of the doubly selected pairs. Write $l=|L_0|$, $r=|R_0|$,
$d=|L_1|=|R_1|$ and $a=l+d,\ b=r+d$ for the colour sizes in $S$,
using $b(U)$ with an argument for the reciprocal. Thus
$h_S=(-1)^{a+b+ab-d}$.

On one colour use $P_S=\prod_{i\in S}(I+K_i)$, including
$P_\varnothing=I$. On mixed selections of negative sign use
$I+K_S$. For a positive mixed selection split $S=X\sqcup Y$
and use
$$
 P_S=(I-h_XK_X)(I-h_YK_Y),\qquad
 K_S=P_S-I+h_XK_X+h_YK_Y.                                   \tag{1}
$$
Use the first applicable rule.

1. Split off $L_0$ if nonempty and $b$ even, or else $R_0$ if
   nonempty and $a$ even.
2. For even $d$ only double pairs remain. Put the left end of
   the first pair and the right ends of all other pairs in $X$.
3. For odd $d$ take $X=L_1\cup R_0$, $Y=R_1\cup L_0$.

All crossing degrees in these splits are even. Indeed for even
$d$ positivity forces $a,b$ even. For odd $d$ at least one of
$a,b$ is odd. In the first rule the removed set has even size
and sees the entire opposite side. In the second rule each
vertex has either one or $d-1$ opposite-colour sites across
the cut and sees all but its mate, hence an even number. In the third rule the double ends see $d-1$ across,
and a remaining single sees the opposite singles. If both kinds
of singles remain then $a,b$ are odd and $l,r$ even. Thus
$h_Xh_Y=1$ and the factors commute at each site, proving (1)
and positivity in a product basis.

Expand each $K_S$ recursively in these columns. The identity
coefficient is $h_S$, since every nonempty column has zero
all-minus evaluation after colour transpose. Hence the identity
weight in $Q$ is zero when the graph is nonempty. Each split
in the first rule adds its two smaller strings with plus signs.
The other two rules end in two negative-sign strings, each on
one colour or on a biclique with an odd side. These are the
only subtractions before expanding one-colour strings.

## Mixed columns

A mixed column can therefore lose weight only on a biclique
$T$ with an odd side. Suppose its left side is odd. Let $P$
be the right partners of its left sites and $Q'$ the left
partners of its right sites. Whenever a rule requires a whole
set of partners, the contribution is absent if any is missing.
Put $U=V-T$.

The third rule can produce $T$ by doubling its entire left
side. The extra sites then consist of $P$ and possibly some
left singles $E$ outside $Q'$. Indeed any additional singles
stripped before this split are on the left, since the right
singles of $T$ must remain. The cost is bounded by
$$
                \sum_E b(U-P-E).                             \tag{2}
$$
If the right side is also odd we have the reflected bound,
with $Q'$ and right singles $F$ outside $P$. Only in this
odd-odd case can the second rule also produce $T$. Its cost
is bounded by
$$
                \sum_{E,F} b(U-P-Q'-E-F).                    \tag{3}
$$
Here $E,F$ are on their respective sides outside the partner
sets. These estimates may include selections that do not split
as required.

To pay these costs use the partition expansion of $b(U)$.
A block $C$ has weight $g(C)=[z_C](-\log Z)$, nonnegative and
at least $2^{|C|-1}$ on connected sets. For the bound on a connected set, extract
one root in the logarithm. The remaining coefficient is that
of the sign ratio reversing its neighbours. The logarithm of
the ratio keeps twice $g$ on sets meeting the neighbours oddly.
Use a breadth-first forest, one tree per neighbour, and induct on
each tree's vertex set. A singleton has weight one.

Choose $p\in P$. Each term in (2) uses one unit of the block
$\{p\}\cup E$, a star, and singletons on $P-\{p\}$, with
arbitrary partitions elsewhere. Thus one direction alone costs
at most $b(U)$. If both directions apply choose $q\in Q'$ in
the same way. Since $p,q$ cannot be on each other's stars,
the overlap for fixed $E,F$ is at most $b(U-P-Q'-E-F)$.
The unused block $\{p,q\}\cup E\cup F$ is connected, because
$p,q$ are adjacent and each sees all its prescribed leaves.
It supplies at least two units, paying both the overlap and
(3), again taking singletons on the other partners. These
blocks identify $E,F$ uniquely. This proves the mixed bounds.

## One-colour columns

Fix a nonempty left column $T$. A one-colour string on a
superset $J$ contributes $(-1)^{|J|-|T|}$ by expanding
$K_i=(I+K_i)-I$. In (1) every pure left side enters with
its own sign $(-1)^{|J|}$, so every correction has sign
$(-1)^{|T|}$. We need only treat odd $|T|$.

Write $U=L-T$ and use $W$ for the right sites under
consideration. In this section $Z$ is restricted to $U,W$.
Put $F_U=\prod_{i\in U}(1-z_i)$ and likewise $F_W$.
The baseline weight from pure selections is the full
coefficient of $M=F_U/Z$. We describe the subtractions after
factoring $z_T$ and dividing their numerator by $F_U$,
so their multiplier too is $M$.

* A left side split off by rule 1 contains $T$ only when the
  selected right sites avoid all its partners. Allow $W$ to
  consist just of the right sites still available. Write $X$
  for this correction. At $z_Dz_B$ with $D\subseteq U$,
  $B\subseteq W$, put $i=|D|$, $j=|B|$ and let $m$ count
  pairs between $D,B$. Then
  $$
       [z_Dz_B]X=
       \begin{cases}2^{i-1}&j>0\text{ even and }i>m,\\
                     0&\text{otherwise}.\end{cases}           \tag{4}
  $$
  Indeed a subset of $D$ is selected, the rest coming from
  $1/F_U$. An odd number must be selected among the $i-m$
  sites without partners in $B$, making the stripped set even.
  With $j$ even this is exactly the positive-sign condition.
* A pure left side of a terminal split must be $L_1$ in
  rule 3. It requires all partners $P$ of $T$ present and
  selected. Take $W=R-P$ and factor out $z_P$. Denote this
  correction by $Y$. Its coefficient at $z_Dz_B$ is at most
  $2^i$. If nonzero, either $i>m$ or $i=j=m$ is even.
  Indeed the number of additional doubles must be even.
  If $i=m$ there are no left singles. Right singles cannot
  be stripped since the total left size is odd. None may
  remain for $L_1$ to be a pure side, so all of $B$ must be
  doubled, giving $j=m=i$.

For the last inference, when $i=m$ the selected extra left
sites could initially be a proper subset of $D$. Doubling all
of $B$ forces $j\le i$, while $m\le j$, giving equality.

### A binary sum

For any $U,W$ as above write
$$
              Z/(F_U F_W)=1-A+B_0,\qquad K=F_U F_W/Z .
$$
The coefficients of the two nonnegative polynomials are
$$
 \begin{aligned}
 {}[z_Dz_B] A &=2^{i+j-m-1} &&(i>m,\ j>m),\\
 [z_Dz_B] B_0 &=2^m &&(i=j=m>0\text{ even}),
 \end{aligned}                                               \tag{5}
$$
and zero otherwise. Indeed sum the signs over subsets of
$D,B$. For each right subset, summing over the left gives
$2^i$ precisely when every left site sees an odd selection,
and zero otherwise. If $i>m$ the right selection must be odd
and avoid all matched sites. If $i=m$ an even right selection
must contain every matched site and an odd one must avoid them.
This gives (5), including cancellation when $j>m=i$.
The series $K$ is nonnegative because its logarithm retains
exactly the mixed connected terms.

We claim coefficientwise
$$
                 (1-X)K\ge 1+A/2.                            \tag{6}
$$
It suffices to prove
$A/2+A^2/2\ge X+B_0+AB_0/2$ and multiply the resulting
$1-X\ge(1+A/2)(1-A+B_0)$ by $K$. The term $A/2$ covers
(4) whenever $j>m$. All further costs require $m\ge2$.
Measure coefficients in units of $2^{i+j-m-2}$. The uncovered
part of $X$ is at most two. The coefficient of $AB_0/2$
is at most $2^{m-1}-1$, by choosing a nonempty even subset of
the matched pairs for $B_0$, at one unit per choice. The cost
of $B_0$ is four units when present, in which case both other
costs vanish.

For $A^2$ split two specified pairs between the factors in
opposite directions. This gives both factors an unmatched
site on each side. There are two orientations, and each split
pair doubles the weight in the chosen units. Every other pair
contributes a factor six, from two unsplit placements and two
split placements of weight two. Unmatched sites can be placed
arbitrarily. Thus $A^2/2$ supplies at least $4\cdot6^{m-2}$
units, enough in every case.

### Paying both corrections

If $T$ has no full set of partners, (6) suffices on the entire
right side since $M=K/F_W$. In (4) allowing the existing
partners of $T$ as well only increases the bound on $X$.
Otherwise use $W=R-P$ and choose
$p\in P$. Let $M_+$ also include $P$. The logarithm of $M_+$
has nonnegative coefficients. Hence
$$
         [z_P]M_+=M C,\qquad C\ge Z(-_U z)/Z .               \tag{7}
$$
Indeed expand the exponential of the terms meeting $P$.
Keep just the terms meeting $P$ in $p$ alone and use singleton
terms for the other sites of $P$. The coefficient at $p$
is the sign ratio displayed, since $p$ sees every site of $U$.

It remains to show $(1-X)MC\ge MY$.
Since $(1-X)M\ge0$ we may use the lower bound in (7),
where $-_U$ reverses the signs on $U$ alone.
The ratio there is $K B_1$ with $B_1=Z(-_U z)/(F_U F_W)$.
At $D,B$ its numerator after division sums to
$$
 [z_Dz_B]B_1
     = 2^i\sum_{\substack{J\subseteq B\\
                  \text{each site of }D\text{ sees }J\text{ evenly}}}
                  (-1)^{|J|}.
$$
This is zero or $2^i$ times the size of the binary kernel.
It is at least $2^i$ whenever $i>m$ or $i=j=m$ is even.
In the first case an unmatched site forces even parity. In the
second case an odd solution would have to contain all $m$ sites.
Thus $B_1\ge Y$ and (6) gives
$(1-X)MC\ge M(1-X)K B_1\ge M Y$. This finishes the
preparation of $Q$. The class is closed under vertex deletion,
so the squarefree expansion proves the physical assertion.

## A linear scan

Order the missing pairs, then the unpaired sites. For the signed
sum keep the two colour parities. A nonempty local selection
on a pair has weight minus its coherence product, including
when both ends are selected. At the end negate the entry with
both parities odd. This counts the sign of the complete graph
between colours with a correction for each selected missing
pair. The same four entries give all prefix values, testing
the first site of a pair before processing the whole pair.
Omit zero sites. Test connected components separately, requiring
strict positivity on proper prefixes and allowing zero at the
end. Besides isolates, the only disconnected case with both
sides of size at least two consists of two disjoint edges.
These tests suffice by the first zero argument.

The column rule depends only on the selection, so it restricts
consistently to every induced subgraph. Write $F(S,T)$ for the
coefficient of $P_T$ in $K_S$. The physical column weights
$\sum_{S\supseteq T}t_S F(S,T)$ are therefore nonnegative by
the squarefree expansion. They sum to one since the columns
have the same trace.

Read $S$ as a hidden selection and $T$ as a visible selection.
The inverse rule (1) uses only bounded memory. Count singles
on either side and double pairs up to zero, odd or positive
even. In addition to the top term and the empty term, one
can retain a whole side of a split or strip one or both sets
of singles. A pure side allows any nonempty subset of it,
with one minus per retained site after including the sign
of the side. For an initially pure selection use also the sign
of that selection. The terminal split on double pairs needs
just a flag for the first pair. Guess the type of retained
term at the start and check the final counts at the end.
There are at most two stripping steps and one terminal split,
so the number of types is bounded. Weight selections by the
local coherence products and add over these types.

This gives constant-size transfer matrices per visible choice.
Store suffix products after summing the visible choices at
each site or pair. Multiplying the prefix row by each next
matrix and the corresponding suffix gives the next masses,
which can be used for an exact biased draw even though the
internal sums are signed. For the selected column draw uniform
local signs subject to the sign of each generator. First draw
outside $Z$ signs. Each generator then fixes one sign on its
own nonempty, disjoint selection. The parity of outside signs
is found from the two colour products and corrections at missing
mates. This also takes linear time, counting arithmetic,
comparisons and biased coins at unit cost.

## Why adaptive auxiliary edges can fail

Consider the [commuting-control construction](cut-preparation.md),
with one auxiliary edge per site in a chosen colour. The construction
leaves the other colour as one party. Can it prepare every individual
qubit by requiring a fully separable state on that party in each
branch? Allow an arbitrary decomposition of the tensor of auxiliary
edges into products across the cut between all auxiliaries and all
controls. This includes choosing the edge preparations successively
using previous outcomes.

Here is a test on an arbitrary bipartite graph. Assume a colour
pass and coherences strictly between zero and one. Fix two sites
$u,v$ on the remaining side. Let $C$ be their common controls and
$I$ the controls seeing exactly one of them. For each $j\in C$
write $a_j$ for its binary neighbourhood vector on the remaining
side with $u,v$ omitted and one constant coordinate $1$ appended.
Choose a set $B\subseteq C$ with independent vectors, each occurring
just once in the entire list $C$. Put
$$
 b_j=\frac{1-t_j}{1+t_j},\qquad h=t_u t_v\prod_{j\in I} b_j^{-1}.
$$

**Proposition.** Every such decomposition has a branch with a
negative partial transpose on the remaining sites if for some
$0\le p\le1$
$$
 p\sum_{j\in B}\sqrt{t_j}
 -p^3\sum_{j\in C-B}\sqrt{\frac{t_j}{1-t_j}}
 >\frac12\log(1/h).                                         \tag{8}
$$

**Proof.** The auxiliary edge has correlations $b_j,b_jt_j,t_j$
on $XZ,YY,ZX$, summing to one. Thus even a product across the
two groups in the decomposition has pure one-site marginals
on each edge, with Bloch vectors $(x_j,y_j,l_j)$ and
$(l_j,y_j,x_j)$. Indeed each pair of marginals contributes at
most one by Cauchy--Schwarz, so each attains equality almost
surely. Pure marginals force factorization. In particular the
tensor of edges gives
$$
              \mathbb E\prod_{j\in D}l_j^2=\prod_{j\in D}t_j
              \qquad\text{for every }D.                       \tag{9}
$$
These identities allow dependence between the choices.

Reweight the distribution by
$\prod_{j\in B} l_j^2\prod_{j\notin B}(1-l_j^2)$, over all
controls, and normalize. By (9) the mass before normalization
is the same expression with $t_j$ in place of $l_j^2$, hence
positive. Under the new law
$$
 \mathbb E(1/l_j^2)\le1/t_j\quad(j\in B),\qquad
 \mathbb E\frac{l_j^2}{1-l_j^2}\le\frac{t_j}{1-t_j}
       \quad(j\notin B).
$$
Cancel the corresponding factor and apply (9), allowing for
branches with zero original weight multiplier. Jensen's inequality
therefore gives $\mathbb E|l_j|\ge\sqrt{t_j}$ on $B$.
Off $B$ there are no poles, and
$|\operatorname{arctanh}l_j|\le |l_j|/\sqrt{1-l_j^2}$ bounds
its expectation by $\sqrt{t_j/(1-t_j)}$.

Condition on computational bits of the remaining sites other
than $u,v$. The auxiliary contraction evaluates each one-qubit
amplitude on its neighbourhood parity. Controls outside $C$
therefore contribute only nonzero scalars and invertible
one-site filters, which we may remove. The common controls
supply one amplitude for each parity of the two bits. Before
filtering, the diagonal entries of the inverse-scaled matrix
are constant. An entry flipping just the two bits has relative
size $h$, since precisely the private parities change.
After filtering, transposing one chosen site moves that
coherence to the opposite parity sector. The two-by-two minor
requires $h|d_+|^2\le |d_-|^2$ for either ordering $d_+,d_-$
of the parity amplitudes.

Write $w$ for the conditioning bits with a final bit specifying
which parity comes first. If some $j\in B$ is at a pole,
independence of the vectors allows us to align all of $B$ at
their larger moduli in the first parity. This gives $d_+\ne0$
and $d_-=0$, proving failure. Otherwise
$$
 \frac12\log\frac{|d_+|^2}{|d_-|^2}
      =\sum_{j\in C}(-1)^{a_j\cdot w}\operatorname{arctanh}l_j .
$$
For each branch choose the signs indexed by $B$ independently
with means $p\,\mathrm{sign}(l_j)$, then choose $w$ uniformly
among their solutions. Every vector outside their span averages
to zero. Every other vector in $C-B$ is a sum of at least
three of the chosen vectors, since the final coordinate forces odd
length and repetitions of a chosen vector are excluded.
Its sign has mean of modulus at most $p^3$. Averaging first
over $w$ and then over branches gives the left side of (8)
as a lower bound. The required minor would bound every value
above by the right side, a contradiction. $\square$

### Two applications

On a crown with $n\ge200$ sites per colour, $k=n-2$ controls
are common. Their vectors are independent since $J-I_k$ is
invertible for even $k$, and for odd $k$ its sole nonzero
kernel vector has odd weight. The extra coordinate removes
this dependence. At uniform coherence $t$ use $p=1$ and
$B=C$. The condition is $k\sqrt t>\log(b/t)$ with
$b=(1-t)/(1+t)$. At $t=1/(4n)$ even the unsigned sum of the
nonconstant terms is less than $e^{1/2}-1<1$. The threshold
is therefore higher. For $n\ge200$ one has
$(n-2)/(2\sqrt n)>\log(4n)$, first by evaluation at $200$
and then by differentiation. This proves failure from either
colour both at the threshold and already at $1/(4n)$.

More generally, on $N$ sites suppose $|B|\ge cN$ for fixed
$c>0$. At any uniform colour pass with $t\ge1/(2N)$,
the edge test gives $t\le\sqrt2-1$. Taking $p=\sqrt{c/4}$
bounds the left side of (8) below by $pcN\sqrt t/2$,
whereas the right side is at most $\log(2N)$. Thus the
obstruction holds for all sufficiently large $N$.
For example, with two equal sides and independent fair edges,
fix two sites in each colour. With probability tending to one,
each pair has between $N/16$ and $N/4$ common controls by
concentration. Conditional on the common indices, the other
neighbourhood bits are independent fair bits. The probability
of any dependence for one pair is at most
$2^{N/4-(N/2-2)}$ by a union bound over nonempty sums.
Thus both orientations fail with probability tending to one.
The argument concerns the auxiliary construction alone. Crowns
already show that a different product preparation can succeed.

The [dense graph theorem](dense-parity.md) gives a direct
preparation with high probability in the same random model.

## Formalization

Written proof without Lean formalization. The [implementation](crown.py)
uses exact rational arithmetic. The [checker](crown_check.py)
verifies 154 integer decompositions through thirteen sites and
reconstructs the physical coefficients in 106 ordered cases
through nine sites. It checks all local sign choices through
six sites. Run with Python 3 and assertions enabled.
See the [squarefree expansion](squarefree.md), [local theorem](local-separability.md)
and [commuting controls](cut-preparation.md).
