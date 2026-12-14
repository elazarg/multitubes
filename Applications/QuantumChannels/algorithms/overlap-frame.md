# Exactness from many shared neighbours

Take a bipartite graph with colours $L,R$, $m=|L|\ge1$ and independent
phase flips. Write $t_i$ for retained coherence. Put $q_j=(1-t_j)/(1+t_j)$
on $R$ and join vertices of $L$ in $H$ when they share a neighbour.

**Theorem.** Suppose that for every edge $ik$ of $H$,
$$
           \prod_{j\sim i,k}q_j\le 2^{-20(m+1)^2}.
$$
Then positivity under partial transpose on $L$ (PPT) decides full
separability for **all** left coherences. On a connected graph with
at least two sites and positive coherences, the equivalence extends
to an open neighbourhood of each singular PPT input, allowing
arbitrary perturbations of the density matrix.

For example, at coherence $1/3$ on the right, $20(m+1)^2$ common
neighbours per overlapping pair suffice. These can be the same
sites for several pairs. The bound is conservative. One can check
the actual columns at specific coherences well outside this region.

The [relative estimate](colour-overlap.md) allows a gap between the
two thresholds at every finite stage of a sequence. This theorem
closes it after finitely many repetitions at any fixed positive
coherence. The qualification matters. The star test forces
$t_i\le\prod_{j\sim i}q_j$ on the left. Even with exponentially small
thresholds the result covers the whole allowed range in these units.
It leaves open the case of arbitrary overlaps at arbitrary noise.

## A quotient with one colour fixed

Use the [notation of the three polynomials](colour-overlap.md#one-graph-of-shared-neighbours).
In particular $a_i=\prod_{j\sim i}q_j$, $t_i=a_i\lambda_i$ on $L$
and $P$ is the rescaled signed polynomial. Work with $0<t_i<1$,
discarding zero sites as classical controls and isolated sites as
separate factors. A unit coherence at PPT forces its neighbours to
zero. None of these operations increases a surviving pair product.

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
$6^m$ across all components. For the four sites of types
$12,13,23,123$ labelled $a,b,c,d$, taking all seven sites forces
all left bits equal in a direct split. With $C=abc$ use
$X=\{2,3,c\}$ and $Y=\{1,c,d\}$. The site $c$ cancels.

## Choosing where to correct the bits

Group sites by neighbourhood in $A$. For even groups $g$ write
$s=\sum_{j\in g}t_j$, $n=|J\cap g|$. Choose a basis from the
group vectors with $n>0$ or $s\ge1$, spanning their column space.
For each basis group choose a representative independently. If
$n\ge s$ take a uniform selected site. Otherwise $s\ge1$ and
we choose with probabilities $t_j/s$. Average the resulting columns.
Only selected even sites and these representatives are allowed.

In either split solve the left equation by adjusting the representative
bits alone. First copy the original bit on the touching side at any
site meeting just one side, determining the opposite bit by $J'$.
Odd columns already obey this rule. For even sites touching both
sides start at zero on the first side. Thus in a term with left set $B$,

* on $N(B)-N(A-B)$ bits can change only at representatives,
* any added one must be a representative, even in the transfer term.

## Coordinates and inversion

Write $E_A=R-N(A)$ and take the basis
$$
 U(A,J)D_\sigma,\qquad
 D_\sigma=\prod_{j\in E_A}(I+\sigma_jK_j)/2
$$
for exterior sign words $\sigma$. The factors commute locally.
Triangularity on the left and the exterior sign transform give
independence. Only the empty left set with all signs minus has
nonzero $\ell$. Evaluate each stabilizer row $(A,J)$ on its
exterior word. Scale the corresponding column up and row down by
$$
                      a_A t_J\prod_{j\in E_A}(1+t_j\sigma_j).
$$
The target row is now $b(L-A)$ and the diagonal entry one.
For a term $u K_{B\cup D}$ with $B\subsetneq A$ write
$\Delta=N(A)-N(B)$, $k_j=|N(j)\cap(A-B)|$. Its contribution to
$(B,D\cap N(B),\tau)$ requires $\sigma=\tau|_{E_A}$ and equals
$$
 u\,\tau_{D\cap\Delta}
 \prod_{j\in N(B)}q_j^{k_j}t_j^{[j\in J]-[j\in D]}
 \prod_{j\in\Delta}\frac{t_j^{[j\in J]}}{1+t_j}
                     q_j^{k_j-1+[\tau_j=+1]} .
$$
This follows by cancellation. Denote this system by $T$.

Keep just deletions of singleton components of $H[A]$, including
the diagonal, to obtain $T_*$. Each deletion uses the identity in
the singleton column. The right bits on $\Delta$ are averaged with
the displayed probabilities. The multiplier per deleted site is
$p_i=\prod_{j\sim i:\tau_j=+1}q_j$. Thus extensions of $B$ are
independent sets avoiding the closed neighbourhood of $B$.
The inverse has the same terms with sign $(-1)^{\#\text{added}}$.
Successive extensions use disjoint right sets, so their averages
compose and inclusion-exclusion cancels every nonempty extension.

For $b_0(S)=[z_S]1/I_H$ this gives
$$
 c^*_B=(T_*^{-1}b_0)_B
    =\mathbb E [z_{L-B}]\frac{I_W}{I_{L-B}},
$$
where $W$ admits eligible sites independently with probabilities
$p_i$. The logarithm counts connected sets meeting the complement
of $W$, by the [connected count](colour-overlap.md#why-the-comparison-holds).
For $B\ne\varnothing$ each component of $H[L-B]$ meets that
complement by connectivity. Taking these components in the exponential
gives at least one. For empty $B$ the same holds unless $W=L$.
Hence the margin there is at least $1-\prod_i p_i\ge w(\tau)/2$
where $w(\tau)=\min(1,\sum_{\tau_j=+1}t_j)$, since $q_j\le e^{-2t_j}$.

## Uniform error estimate

Use the maximum of absolute entries and differences from the all-minus
word divided by $w(\tau)$ for other words in the same row.
Then $\|T_*^{-1}\|\le L_m=3\cdot2^m$. Each extension restricts the
input word, averages independently of the signs and changes its
multiplier by at most $2w(\tau)$. Write
$\eta=\max_{ik\in E(H)}\prod_{j\sim i,k}\sqrt{q_j}$, or zero if empty.

For fixed $B,A$ in $T-T_*$ a deleted site shares a neighbour
with some other site in $A$. On $\Delta$ sum the input bits with
their displayed probabilities. Each common neighbour of this pair
there has $k_j\ge2$. On $N(B)$ fix the output bits. When $k_j=0$
ordinary bits agree. For $k_j>0$ ordinary input bits dominate
output bits, costing at most $q_j^{k_j}(1+t_j)\le\sqrt{q_j}$
after summation. For exceptions keep $q_j^{k_j}\le\sqrt{q_j}$
when $k_j>0$. Thus the whole pair gives a factor at most $\eta$.

Only one exception per basis group is possible. The value of $k_j$
is constant within each group.

* Losing a one with $k_j=0$ fixes $n$ to the output count plus one.
  The total cost over possible positions is at most $s/n\le1$
  if $n\ge s$, and $\sum_{j\in g}t_j^2/s\le1$ otherwise.
* Adding a one requires $n<s$. The probability $t_j/s$ pays the
  factor $1/t_j$ up to $1/s$. At most $s+1$ output ones can occur
  since the output count is at most $n+1$. Allowing ordinary choices
  elsewhere gives an extra factor at most two.

Drop the condition that the groups were chosen for the basis, keeping
their independent representative probabilities given the input.
At most $m$ exceptional groups among $2^m$ choices cost at most
$(1+4\cdot2^m)^m$ in total. For each input and representative choice
the absolute column sum costs at most $6^m$.

The word difference costs at most another $7w(\tau)$. Restricting
the input costs $w(\tau)$ and the extra powers on $\Delta$ cost
$2w(\tau)$. A sign can change only on a plus site in $D\cap\Delta$.
Its input bit is selected with probability at most $t_j$ and an
unselected bit can be added with probability at most $t_j$.
Groups in $\Delta$ are separate from those on $N(B)$, so the same
bound applies after dropping the basis selection condition above.
A union bound times two gives the remaining $4w(\tau)$.
Summing over $A$ proves
$$
        \|T-T_*\|\le D_m\eta,\qquad D_m=7\cdot12^m(1+4\cdot2^m)^m .
$$

Expanding the reciprocal into ordered partitions gives
$\|b_0\|\le M_m=2^m m!$ and $\|b-b_0\|\le\eta^4 M_m$.
Encode a partition by a permutation with separators. A changed
term contains a pair in one block giving all their common factors
squared. The theorem gives $\eta\le1/(16 L_m^2 D_m M_m)$.
A geometric series gives $\|T^{-1}\|\le2L_m$ and
$$
       \|T^{-1}b-c^*\|\le 2L_m M_m(\eta^4+D_m\eta L_m)<1/2.
$$
For empty left set both solutions vanish at all-minus by the
functional and the inverse formula. Thus the difference bound
beats the small margin as well. At a positive singular PPT input
the coefficient of $C_L$ is positive. Its independent columns
span the diagonal kernel face after transposition, with positive
weights. The [moving hyperplane argument](local-separability.md)
now gives the local equivalence.

## Formalization

Written proof and exact Python checks, without Lean formalization.
OpenAI Codex assisted with the proof, code and writing.
Run `python3 -B overlap_frame_check.py` here. The [test](overlap_frame_check.py)
checks 217,180 columns including 10,666 using transfers, compares
4,944 limiting entries with independent-set inversion and reconstructs
6,096 raw stabilizer coefficients. It includes a shared coherence of
$10^{-9}$ and both branches of the representative rule.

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
