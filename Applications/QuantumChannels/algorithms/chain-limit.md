# Connecting a graph while recovering its marked operators

The [eight-qubit example](shared-branches.md) uses 36 zeros to
force a contradiction. Can we still get entanglement if the mark
is chosen to leave only two singular cuts? The answer is yes.

**Theorem.** The marked operator $C$ can be entangled even when
both $G$ and $G-f$ are two-connected. The minimum degree of
$G$ can be arbitrarily large. The operator passes every partial
transpose test. Exactly two cuts up to complementation give
singular transposes, both with simple kernels.

On this same class of blocks, for any prescribed finite bound,
there are examples where every decreasing choice of weights giving
a fully separable $M_w$ exceeds the bound on both sides of one
split. In particular the symmetric singleton choice fails there.

If any transverse price exceeds one, then for every fixed
minimum degree threshold there are $n$-vertex graphs meeting it
with both $G$ and $G-f$ two-connected and price at least $c^n$
for some $c>1$ and arbitrarily large $n$.
Deleting three vertices leaves components of bounded size along
this sequence. Thus even a subexponential bound for each fixed
component size limit would give factor one everywhere.

The proof connects the graph through a new vertex. We can almost
undo the connection by operations preserving full separability.
The error can be made small even when every added vertex must
have high degree.

## A chain with an exact parameter

In a connected graph $U$ let $P,W$ be the attachment sets at
the two ends. With ratios taken on $U$ put
$$
 A=[z_U]R_P R_W,\qquad B=[z_U]R_{P+W},\qquad \eta=B/A .
$$
We only use nonempty ends, so $A>0$. Connect two chains by a
new vertex adjacent to $W_1$ and $P_2$ and retain ends $P_1,W_2$.
Then
$$
 A=A_1 A_2(2-\eta_1-\eta_2),\qquad
 B=A_1 A_2(1-\eta_1\eta_2).
$$
Indeed extract the new variable by deletion. The unshifted ratio
of its neighbours is $R_{W_1}R_{P_2}$. Signing by an outer end
replaces $R_{P_i}R_{W_i}$ by $R_{P_i+W_i}$ on that piece.
The first extraction subtracts the two single shifts from twice
the unshifted term. The second subtracts the joint shift once.

Thus $1/(1-\eta)$ adds in series when both parameters are
below one. Use $m$ copies of the complete bipartite graph
$K_{d,d}$ with $P=W$ one entire colour in each copy. A single
copy has $\eta=0$, so the chain has $\eta=1-1/m$.
For $d\ge2$ the joining vertices have degree $2d$ and all
other internal degrees are at least $d$.

## Recovering the operators

Take any set $S$ of vertices of one colour in $H=G-f$.
Attach a separate such chain from each $g\in S$ to the same new
vertex $h$, joining $g$ to $P$ and $h$ to $W$. Choose the
colours so that $h$ has the colour of $S$. No new vertex sees
$f$. Project $h$ onto the computational zero. At each $g$
apply the [piece removal map](joined-weights.md#removing-whole-pieces-exactly)
with its own chain, dividing now by $A$. These operations
preserve both the full product cone and the Pauli product cone.
They act away from $f$.

Write $F=F_H$, $R_T=R_T^H$ and use
$$
 q=Z_H(z_g\leftarrow\eta z_g,\ g\in S)/Z_H(z),\qquad
 q_T=q(-_Tz).
$$
For a series $L$ let $(L)_w$ weight each coefficient by $w$
of its intersection with $N$. The image of the enlarged $M_w$
has diagonal at zero and flip part respectively
$$
 [z_H]R_N\big((qF)_w+(q-q_N)F_w\big),\qquad
 [z_H]K_f q\widehat F .
$$
The other diagonal is obtained by $\tau_N$. The image of the
enlarged allowance for a mask $T$ confined to the original sites is
$$
           \tau_T[z_H] R_T R_{N+T}(3q-q_T-q_{N+T}) F .
$$
In particular all these expressions converge to the original
ones as $m$ increases, uniformly for weights in $[0,1]$.

To prove the formulas let $Y$ consist of $H$ and its chains
before adding $h$, and let $s$ be the ratio on $Y$ for the
union of the far ends. At bit zero of $h$ the quotient gains
a factor $1+z_h s$. Each ratio for an original mask $T$ gains
$1+z_h(s-s(-_Tz))$. The hub is outside $N$, so extracting
$z_h$ gives the indicated expressions with $Y,s$ in place of
$H,q$ before contraction.

Write $r_g=R_P^U$ on each chain. Summing its variables in the
signed polynomial gives
$$
 Z_Y=\Big(\prod_g Z_{U_g}\Big) Z_H(z_g\leftarrow z_g r_g).
$$
The contraction on the quotient makes exactly the same
substitution in $F$. Indeed for a core stabilizer with selection
bit $p$ at $g$ the chain numerator sums to
$Z_{U_g}((-1)^{p\mathbf1_P}z)$ by the removal formula.
This cancels the chain denominator for $p=0$ and gives $r_g$
for $p=1$. The calculation commutes with all coefficient
weights on original sites and with the original sign shifts.

In $s$, the far ends contribute $\prod_g R_W^{U_g}$ and
the core contributes the quotient of two copies of $Z_H$.
The numerator uses $z_g r_g(-_W z)$ and the denominator uses
$z_g r_g$. Each term has exactly one occurrence of $s$ or
its shift. At full core degree each $z_g$ comes from just one
factor. Chain extraction against $R_W$ therefore gives $A$
for $r_g$ and $B$ for $r_g(-_Wz)$. Dividing by $A$ leaves
exactly the substitution by $\eta$ in the numerator defining
$q$. This proves the identities.

## What survives the limit

Start with one two-connected block, or several such blocks
joined at $f$. First use all vertices of the opposite colour as
$S$. After deleting $f$ each component of the original graph
meets this set, so the remainder is now connected. Its minimum
degree is at least two. Indeed the vertices that could have lost
a neighbour at $f$ have all received new neighbours.

Repeat on the enlarged remainder with all vertices of the colour
of $f$. The resulting remainder is two-connected. Deleting the
new hub leaves a connected graph. After deleting any old vertex,
each surviving component still contains a site of the chosen
colour, since every opposite site had at least two neighbours.
Thus every component reaches the hub. Inside a chain a single
deletion either leaves the connection intact or leaves two parts
attached to the two ends. There is always another chain, since
the old remainder has minimum degree two. Adding back $f$ with
at least two neighbours preserves two-connectivity. Every vertex
except $f$ now has degree at least $d$.

Use the limits successively, fixing the first enlargement while
taking the second limit. Full separability is closed. For the
weighted problem the allowed weights are in a compact cube,
with monotonicity and each upper price bound closed. Thus
feasibility on arbitrarily long chains would imply feasibility
on the original graph by taking a subsequence. This applies
also to the choice of either side of one split.

Take the joined examples of the [diagonal gap](joined-weights.md),
using enough copies that the degree of $f$ is at least $d$ and
the prescribed bound is exceeded on both sides. The same
infeasibility holds after two sufficiently long enlargements.
In particular $C$ is entangled, since its price on either side
in the diagonal comparison is one. Here we can always take the
prescribed bound at least two. The [cut count](mark-choice.md)
gives exactly two simple singular transposes. The symmetric
singleton weights cost at most two on the smaller side, proving
their failure as well.

## When a failure would grow exponentially

Suppose some price exceeds one. Take a smallest such graph
$G$ with mark $f$. By the block rule it is two-connected,
and the proper induced graphs have Pauli preparations.
In the dual take $x,y_T$ with $x(b)>1$. The normalization
sum lies in $[0,1]$ since each $D_T$ is in the cone.

Join $k\ge2$ copies at $f$. This time add two hubs simultaneously,
one of each colour. Connect each original vertex except $f$ to
the hub of its colour through its own chain of length $m$.
After deleting $f$ each copy of $H$ connects the two hubs.
Even after one more deletion the remainder stays connected.
If a hub goes, each copy reaches the other one. If a core or
chain vertex goes, the hubs stay connected through another copy
and each surviving core vertex reaches its hub or, for a broken
chain, a neighbour in its copy. Every chain fragment reaches
a surviving end. Thus both required graphs are two-connected.
For large $k$ the minimum degree is at least $d$.

We keep $m$ fixed as $k$ increases. Here is why this works.
Let $q_1,q_2,q_{12}$ denote the previous $q$ with scaling
on the first colour, the second or both, on the disjoint
union of the $k$ copies of $H$. For squarefree hub variables
$u,v$ put
$$
 L=1-u q_1-v q_2+uv q_{12},\qquad L_T=L(-_T z).
$$
After projecting both hubs onto zero and contracting the chains,
the flip series acquires the multiplier
$$
 [uv]L^{-1}=2q_1q_2-q_{12}.
$$
The diagonal allowance before the shift acquires the multiplier
$$
                  [uv]L_T L_{N+T} L^{-3}.
$$
Here $N,T$ are unions of the original contact sets and masks.
Indeed before contraction the signed polynomial gains the factor
$L$ with the three ratios on the corresponding far ends in
place of the $q$'s. Each term at $uv$ uses every far end once,
so the same chain extraction proves both formulas.

Compress any feasible solution, keeping the old masks, and twirl
again. The result supplies these modified targets on the join
at the same factor, since dropping columns without flips only
reduces the cost. Apply the tensor power of the original dual
inequalities. The flip evaluation is
$$
                       2a_m^k-b_m^k ,
$$
where $a_m,b_m$ are the single-copy evaluations with multipliers
$q_1q_2,q_{12}$ respectively. Both tend to $x(b)$ as $m$ grows.
The normalization sum is a fixed linear combination of powers
$c_{j,m}^k$. Indeed expanding the allowance multiplier leaves
products of signed shifts of the $q$'s, each factoring across
copies. The tensor functional and the sum over mask tuples
therefore factor term by term. Each $c_{j,m}$ tends to the
original normalization sum. Since
$[uv]L^{-3}=12q_1q_2-3q_{12}$, the sum of absolute
coefficients is bounded by $15+12+4=31$, grouping terms by
the degree supplied by $L^{-3}$. Thus every feasible factor
$\lambda$ satisfies
$$
  |2a_m^k-b_m^k|\le\lambda\sum_j |\gamma_j|\,|c_{j,m}|^k,
  \qquad \sum_j|\gamma_j|\le31 ,
$$
where $\gamma_j$ are the expansion coefficients.

Choose $1<r<t<x(b)$ and fix $m$ so large that $a_m,b_m>t$
and every $|c_{j,m}|<r$. For all sufficiently large $k$,
$|2a_m^k-b_m^k|\ge t^k$. This is immediate if $b_m\le a_m$,
and otherwise the second power eventually dominates. Hence
any feasible factor is at least $(t/r)^k/31$. The order
is linear in $k$. Moreover deleting just $f$ and the two hubs
leaves components of bounded order, independent of $k$.
This proves the asserted exponential alternative.

The proof gives no numerical chain length for entanglement.
It excludes the sufficiency of the two singular cuts. It leaves
open the existence of some successful mark in each block and
the full-separability question for $Q_G$ itself.

With just [two shared vertices](two-hub-rate.md) the exponential
rate can be computed exactly from two linear programs on the
repeated component. A single extra path suffices for the
unrestricted test if the connectivity conditions are relaxed.

## Formalization

Written proof without Lean formalization. Run
`python3 -B chain_limit_check.py` with assertions enabled.
The [checker](chain_limit_check.py) verifies the series law on
chains including complete bipartite cells. It compares 72,128
stabilizer coefficients with direct squarefree division, separately
testing the flips, the split targets and every basis weight on
the contacts. Another 5,472 coefficients test the two-hub
formulas. The finite identities use singleton cells as well
as complete bipartite cells. The degree assertion uses $d\ge2$.
