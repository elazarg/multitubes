# Exactness from shared neighbours and disjoint stars

Consider independent phase flips on a bipartite graph with colours
$L,R$ and retained coherences $t_i$. On $R$ put $q_j=(1-t_j)/(1+t_j)$.
Join two sites on the left in $H$ when they share a neighbour.
Define
$$
 e_i=\max_{k\sim_H i}\sqrt{\prod_{j\sim i,k}q_j},\qquad
 a(U)=\max_{I\subseteq U\text{ independent in }H}\sum_{i\in I}e_i .
$$
The product uses all common neighbours and an empty maximum is zero.

**Theorem.** If $a(L)\le1/10$, positivity under partial transpose on
$L$ (PPT) decides full separability for **all** left coherences.
On a connected graph with at least two sites and positive coherences,
the equivalence extends to an open neighbourhood of each singular
PPT input, allowing arbitrary perturbations of the density matrix.

If at most $\alpha$ left stars have pairwise disjoint sets of leaves,
it suffices to have
$$
                \prod_{j\sim i,k}q_j\le 1/(100\alpha^2)
                       \qquad(ik\in E(H)).
$$

* If every pair overlaps, **seven** common right neighbours per
  pair at coherence $1/3$ suffice, since $2^{-7}<1/100$. They may
  differ from pair to pair. A single universal right neighbour at
  coherence $99/101$ also suffices. Further right neighbourhoods
  and their coherences are arbitrary in both examples.
* In general at coherence $1/3$ one needs at most
  $\lceil\log_2(100\alpha^2)\rceil$ copies per overlapping pair
  for this guarantee. The [relative bound](colour-overlap.md)
  allows a gap at every finite stage. Here the gap vanishes after
  finitely many repetitions. The allowed left coherences themselves
  can be exponentially small by the star test.
* On an arbitrary graph apply the theorem to the graph of crossing
  edges of a fixed cut. Internal controlled-Z gates act within one
  party and commute with dephasing. Undoing and restoring those gates
  gives equivalence for separability **across that cut**.

The [packing test](overlap_packing.py) takes pairs of left neighbour
masks and rational right coherences. It uses a maximum weight
independent set calculation with upward rounding of irrational roots.
A returned bound above $1/10$ is inconclusive. One can also certify
a bound by covering the vertices with cliques and summing the maximum
weight in each clique. The unrestricted implication remains open.

## A quotient with one colour fixed

Use the [notation of the three polynomials](colour-overlap.md#one-graph-of-shared-neighbours).
In particular $a_i=\prod_{j\sim i}q_j$, $t_i=a_i\lambda_i$ on $L$
and $P$ is the rescaled signed polynomial. Work with $0<t_i<1$,
discarding zero sites as classical controls and isolated sites as
separate factors. A unit coherence at PPT forces its neighbours to
zero. The hypothesis persists on every left restriction, as the products
on surviving pairs stay unchanged and the weights cannot increase.
A zero right coherence may instead be handled by a limit in the
quotient certificates below, increasing it slightly before taking
the limit to keep the overlap graph fixed.

Put $K_i=X_i\prod_{j\sim i}Z_j$, $F_R=\prod_{j\in R}(I+t_jK_j)$
and $b(S)=[z_S]1/P(z)$. As in the [quotient identity](squarefree-split.md),
$$
 C_T=F_R\sum_{A\subseteq T} b(T-A)a_A K_A,\qquad
 2^{|V|}\rho=\sum_{T\subseteq L}\lambda_T P_{L-T}(\lambda)C_T.
$$
Multiply the quotient back by $P$ in squarefree variables.
PPT gives nonnegative weights by averaging signs. Prepare $C_L$
on each left restriction, conditioning on the omitted computational
bits. Connected components factor, so assume connectivity and at
least one edge. The functional $\ell(K_S)=h_S=(-1)^{|S|+e(S)}$
gives the all-minus transpose eigenvalue. We have $\ell(C_L)=0$
since it maps the quotient to the constant $\prod_R(1-t_j)$.

## A weighted deletion inequality

Write $P(z)=\sum_F(-1)^{|F|} w(F)z_F$. For $r_i\in[0,1]$ on $S$
let $p_i=1-r_i$ and
$$
  d(S,r)=[z_S]\frac{P_S(pz)}{P_S(z)},\qquad
  d_F=d(S-F,r^F).
$$
Here $r^F$ sets all surviving neighbours of $F$ in $H$ to one,
leaving other entries alone. Use $d_i$ for $d_{\{i\}}$. Expanding
the exponential of the log ratio gives a sum over partitions,
each block $C$ contributing $(1-p_C)[z_C](-\log P)$. The
[logarithmic comparison](colour-overlap.md#why-the-comparison-holds)
makes these terms nonnegative and the logarithmic coefficient
positive for connected $C$.

**Lemma.** Under the theorem's condition, for every $U\subseteq S$,
$$
                      \sum_{i\in U}e_i r_i d_i\le1.05\,a(U)d(S,r).
$$
Induct on $|S|$ from the empty set. Iterating on smaller sets,
the sum over $k$ successive deletions of products of the current
$e_i r_i$ times the final $d$ is at most $K^k$ times the initial
$d$, where $K=0.105$. First use this after one vertex has been
deleted.

Group numerator selections containing $i$ by the component $F$ of
$i$. Remaining numerator sites must avoid the closed neighbourhood
of $F$, giving exactly the update in $d_F$. Hence
$$
 \partial_{r_i}d(S,r)=
 \sum_{i\in F\subseteq S,\ H[F]\text{ connected}}
               (-1)^{|F|-1}w(F)p_{F-\{i\}}d_F.
$$
The singleton term is $d_i$. For any larger connected $F$,
$w(F)\le\prod_{j\in F} e_j$. Indeed a right site meeting $F$ in
$k\ge2$ places contributes exponent $2\lfloor k/2\rfloor\ge k/2$.
Give half a power to each incident vertex. Each vertex then has all
the half powers shared with a neighbour in $F$. Order $F$ from $i$
with every new vertex touching an earlier one, hence having updated
$r$ equal to one. Bounding by all such deletion sequences gives
$$
             |\partial_{r_i}d-d_i|\le e_i\sum_{k\ge1} K^k d_i
                                      \le(e_i/8)d_i .
$$

Order $U$ and turn its $r_j$ to zero one after another. Let $r(j)$
be the vector just before changing $j$ and $b_j=d_j(r(j))$.
Multiaffinity, the derivative estimate and nonnegativity give
$\sum_j r_j(1-e_j/8)b_j\le d(S,r)$. Telescope each $d_i(r)$ down
to $b_i$. An earlier neighbour $j$ has no effect because it is
already set to one in $d_i$. An earlier non-neighbour costs at most
$r_j(1+e_j/8)d_{\{i,j\}}(r(j))$. For fixed $j$ its later non-neighbours
in $U$ have maximum independent weight at most $a(U)-e_j$ since
$j$ can be added. Apply induction on $S-\{j\}$ to these sites,
with the neighbours of $j$ set to one, obtaining
$$
 \sum_{i\in U} e_i r_i d_i
 \le\sum_{j\in U}r_j b_j
       \bigl(e_j+(1+e_j/8)\,1.05(a(U)-e_j)\bigr).
$$
The bracket is at most $1.05\,a(U)(1-e_j/8)$ since $a(U)\le1/10$.
This proves the lemma.

## A product column for every left set and right selection

For $A\subseteq L$ and $J\subseteq N(A)$ construct $U(A,J)$
with leading term $K_{A\cup J}$ and all remaining terms on proper
left subsets and right subsets of $N(A)$. Multiply across components
of $H[A]$. Right neighbourhoods are disjoint and other left sites
carry only identity or Z. Take the empty product for empty $A$.

For connected $A$ put $S=A\cup J$ and $W_S=h_SK_S$.
For $h_S=-1$ use $I+K_S$. This includes all singletons.
Otherwise we want locally commuting strings $X,Y$ which split $A$
nontrivially and have symmetric difference $S$. Local commutation
implies $W_XW_Y=W_{X\triangle Y}$ by summing local commutators on
the left. Thus $(I-W_X)(I-W_Y)$ works. A change of $J$ may be needed.

Let $M$ be the binary incidence matrix on $A$ and $N(A)$, with odd
columns $O$ and even columns $E$. We may forbid any even columns
outside $J$, deleting them from this calculation. Put $o=O\cap J$.
Choose a shortest subset $w$ of allowed even columns with the column
sum of $E\cap J$. Put $J'=o\cup w$, $S'=A\cup J'$.

* If $h_{S'}=1$, take a nontrivial cut with even crossing degrees.
  Separate components if disconnected. Otherwise the cycle space
  has odd dimension and alternating dot product by bipartiteness,
  so a nonzero radical vector is both an even subgraph and a cut.
  Neither side can be purely right. It could contain only columns
  of $w$ and these are independent.
* If $h_{S'}=-1$, the difference $J\triangle J'$ is an odd
  dependence. Thus $|w|<r$, the rank of the allowed even columns.
  If $w$ were a basis, either all columns duplicate its elements
  or one column replaces at least two elements. The first excludes
  odd dependence, the second shortens $w$. The implementation only
  needs to try single exchanges starting with a basis representation.
  When shortened this way the new column uses basis positions
  absent from the new representation, so independence is preserved.

For the second case allow overlap on right sites outside $J'$.
Write $B,x$ for the left and right bits of $X$, and $Y=X\triangle S'$.
Local commutation is equivalent to
$$
 x_O=\mathbf1_o\odot M_O^\top B,\qquad M_w^\top B=0,\qquad
 Mx=\operatorname{diag}(M\mathbf1_{J'})B .
$$
After substitution the required vector for $M_E x_E$ already has
even coordinate sum by $M_w^\top B=0$. Membership in the image
costs at most $|A|-1-r$ further conditions. The solution dimension
for $B$ is at least $1+r-|w|\ge2$, giving a proper nonempty part.

If $C=J\triangle J'$ is nonempty use
$$
 (I+W_S)(I-W_C)+(I-W_X)(I-W_Y)=2I-W_C+W_S-W_X-W_Y .
$$
The first pair commutes locally because $C$ has even columns and
zero column sum. Each product is positive in a product basis and
annihilated by $\ell$. The absolute coefficient sum is at most
six per connected component. For the four sites of types
$12,13,23,123$ labelled $a,b,c,d$, taking all seven sites forces
all left bits equal in a direct split. With $C=abc$ use
$X=\{2,3,c\}$ and $Y=\{1,c,d\}$. The site $c$ cancels.

## Randomly allowing more positions

For each $J$ sample $V'\supseteq J$ by adding missing sites of
$N(A)$ independently with probabilities $t_j$. Fix a basis of the
even columns in $V'$ as a function of $A,V'$ alone. Allow only
the basis positions and the selected even sites. Once the left
split is known, at sites touching just one part give that part
its original bit in $J$ and determine the opposite bit by $J'$.
Odd columns already obey this rule. On even sites touching both
parts start with zero on the first side. Solve the left equation
by adjusting just the basis bits. In each term retaining $B$,

* the bits on $N(B)-N(A-B)$ match $J$ except at basis positions,
* anywhere on the right, only a basis position can add a one.

Take the average of these columns independently on each component.
The point of the superset is the identity
$$
             t_J\Pr(V'|J)=t_{V'}\prod_{j\in N(A)-V'}(1-t_j)
                    \qquad(J\subseteq V').
$$
For fixed $V'$ every original selection now has equal weight.

## Changing the rows

Write $E_A=R-N(A)$ and $F_D(\sigma)=\prod_{j\in D}(1+t_j\sigma_j)$.
For exterior sign word $\sigma$ use the scaled column
$$
       a_A t_J F_{E_A}(\sigma) U(A,J)
                   \prod_{j\in E_A}\frac{I+\sigma_jK_j}{2}.
$$
The factors commute locally. Triangularity on the left and the
exterior sign transform give independence. Only the empty left set
with all signs minus has nonzero $\ell$.

At row $(B,J_0,\tau)$ extract the left coefficient $B$, fixing the
bits $J_0$ on $N(B)$, evaluate the exterior word and divide by
$a_B t_{J_0}F_{E_B}(\tau)$. This gives a unit triangular system
with target $b(L-B)$. The implementation solves this system.
For the bound use the following additional terms in the rows.

Put $S=L-B$. Let $p_i=0$ on neighbours of $B$ in $H$ and
$p_i=\prod_{j\sim i:\tau_j=+1}q_j$ elsewhere in $S$. Set
$r_i=1-p_i$. Include every left set $B\cup C$ with $C\subseteq S$
having no edge to $B$. For a term $K_{B\cup C\cup D}$ with $D$
on the right require $D\cap N(B)=J_0$ and give it value
$$
 \frac{p_C}{a_B t_{J_0}}
 \frac{h_{C\cup(D\cap N(C))}}{\prod_{j\in N(C)}(1-t_j)}
 \frac{\tau_{D\cap E_{B\cup C}}}{F_{E_{B\cup C}}(\tau)} .
$$
All other terms give zero. For $C$ empty this is the original row.
For nonempty $C$ take the all-minus transpose eigenvalue on $C$
and its right neighbours. Summing the right terms of $C_L$ gives
$\sum_{C\subseteq S}(-1)^{|C|}w(C)p_C b(S-C)=d(S,r)$.

For an upper column with $A=B\cup F$ only $\sigma=\tau|_{E_A}$
contributes. Its own target is exactly $d_F$ since other surviving
sites keep their $r_i$. Put $\Delta=N(A)-N(B)$ and $k_j=|N(j)\cap F|$.
For an admitted term $uK_{B\cup C\cup D}$ of the unaveraged
$U(A,J)$, cancelling the scales gives
$$
 u h_{C\cup(D\cap N(C))}\tau_{D\cap(\Delta-N(C))}
 p_C\prod_{j\in\Delta-N(C):\tau_j=+1} q_j
 \frac{t_J}{t_{J_0}}\prod_{j\in N(B)}q_j^{k_j}
 \prod_{j\in\Delta}\frac{q_j^{k_j-1}}{1+t_j}.
$$

## Bounding a row by its own target

Sum absolute entries over $J$ for fixed $A$. Everything factors
across components of $H[A]$, so restrict the letters to one such
component. Unchanged components contribute one.

**Component meeting $B$ and losing vertices.** For each input
and random choice at most one proper term can retain $B$, because
the split has disjoint left parts. The leading term is excluded by
connectivity. Call a site in $N(B)$ crossing if $k_j>0$. Fix
$V'\supseteq J_0$. Specify the input bits on $\Delta$ and the
crossing bits off the basis. At the latter sites an output one
forces an input one. Noncrossing bits off the basis are fixed by
the output.

The retained vertices have the same neighbour parity in the original
and output strings. Both select each retained vertex. The output commutes with
$K_{S'}$ at this vertex and the transfer has zero column sum,
so it leaves the original axis there unchanged.
Thus the remaining basis bits have prescribed incidence sum on $B$.
Their columns are independent on $A$. Deleting $|F|$ rows loses
at most $|F|$ in rank, so at most $2^{|F|}$ inputs remain.

Summing the equal weights over $V'$ pays $t_{J_0}$ for requiring
$J_0$. Each further crossing site costs at most $1+t_j$ for the
two choices when present. On $\Delta$ the same factor cancels the
denominator. This bounds the row sum by
$$
 2^{|F|}\prod_{j\text{ crossing}} q_j^{k_j}(1+t_j)
          \prod_{j\in\Delta}q_j^{k_j-1}
              \le 2^{|F|}\prod_{i\in F} e_i .
$$
Indeed $q_j(1+t_j)\le\sqrt{q_j}$, and $k_j-1\ge k_j/2$ for
$k_j\ge2$. Each deleted site has a neighbour in this component.

**Component missing $B$.** A singleton gives $p_i-p_i=0$ after
removing common factors. For larger components $F$ take out
$\prod_{\Delta}q_j^{k_j-1}\le\prod_{i\in F}e_i$. The remaining
weights of $(V',J)$ sum to one. Under this law the sites of $V'$
are independent with probabilities $2t_j/(1+t_j)=1-q_j$.
The terms cancel at all-minus by $\ell$. Changing the word moves
each nonnegative multiplier from one into $[\prod_{i\in F}p_i,1]$.
Positive and negative masses initially agree and are each at most
three. Thus this costs at most $3\sum_{i\in F}r_i$. A sign itself
can change only if $V'$ contains a plus site. The probability is at
most $\sum_{i\in F}r_i$ by taking the union over vertices. Only the
transfer term and the two proper parts can flip, so this costs at
most $6\sum_{i\in F}r_i$ more.

**Summation.** Since $9\le3^k$ for $k\ge2$, the whole row sum
for this upper set is bounded by
$$
 3^{|F|}\prod_{i\in F} e_i
   \prod_{D\text{ component of } H[B\cup F],\, D\cap B=\varnothing}
                                    \sum_{i\in D}r_i .
$$
Choose a root in each component missing $B$ by expanding this
product. Order $F$ by growing from $B$ and the chosen roots. Fix
one such order per choice. Each root is recoverable as first in
its component and every nonroot has updated value one. These are
therefore among the ordered deletions of the lemma.

For the transformed matrix $T$ and vector of targets $d$ this gives
$|T-I|d\le\sum_{k\ge1}(3K)^k d=(63/137)d$ entrywise.
The finite triangular inverse gives $|T^{-1}d-d|\le(63/74)d$.
All coordinates are nonnegative. On a connected graph every component
of $H[S]$ touches a nonempty $B$. For empty $B$ any plus site
has a neighbour with positive $r_i$. The partition formula gives
$d>0$ except for the empty all-minus row. At a positive singular
PPT input the coefficient of $C_L$ is positive. Its independent
columns span the diagonal kernel face after transposition with
positive weights. The [moving hyperplane argument](local-separability.md)
gives the local equivalence.

The [marked construction](independent-columns.md) allows
edges among the sites being eliminated first and avoids introducing
any new mark in a lower term. It gives an inverse estimate in
terms of the number of ordinary sites discarded.

## Formalization

Written proof and exact Python checks, without Lean formalization.
OpenAI Codex assisted with the proof, code and writing.
Run `python3 -B overlap_frame_check.py` here. The [test](overlap_frame_check.py)
checks 216,862 columns including 10,418 using transfers, compares
4,944 limiting entries with independent-set inversion and reconstructs
6,096 raw stabilizer coefficients. It includes a shared coherence of
$10^{-9}$ and the independent random supersets.
Run `python3 -B overlap_packing_check.py` for the [second test](overlap_packing_check.py).
It checks 429,084 deletion bounds and 12,304 transformed rows on
68 graphs, including every labelled overlap graph on four vertices.
It constructs the transformed matrix directly from raw stabilizer
coefficients, independently summing the supersets.

The [implementation](overlap_frame.py) is exponential. Use
`Frame(m, neighbourhood_masks).coefficients(right_coherences)` with
rational inputs. Each returned entry multiplies the scaled column
above. Nonnegativity on every left restriction suffices for every
PPT input with those right coherences. A negative entry is inconclusive.
For example the path with right masks 3, 6, 12 and coherence $1/10$
has an entry $-1090/1331$. The fixed basis option
`averaged=False` succeeds on all 63 nonempty left restrictions
of the subdivided six-cycle with a common right neighbour at
coherence $1/2$ throughout the right side.
