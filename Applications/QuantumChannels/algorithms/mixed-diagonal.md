# The cost of a common contact

How much is lost by paying for the entire diagonal in the
[zero-replica merge](mixed-incidence.md)? With two neighbours
and a single extra contact, even the better of the two
orders can cost $11/3$. The merge has room for three.
Yet on the same spectral test the charged columns cost
exactly one, regardless of graph size or degree.

## The exact charge on one colour

Mark a left site $b$ of a bipartite graph. Use the notation
of the merge, with $L=G-b$, $N=N_G(b)$ and $T,D$ right
masks with $T+D=N$. On $L$ use $r_A=Z_A(z/2)/Z(z/2)$
and the zero-replica quotient $F$. Let $[L]$ extract full
squarefree degree there. For a right label $y$ evaluate
at the joint generator signs with plus signs precisely
on $y$. Write $C(y)$ for this evaluation of the charged
diagonal in any admissible preparation.

**Theorem.** In every degree,
$$
 C(y)=[L]r_y r_{N+y},\qquad
 (\tau_T C)(y)\le [L]r_T r_D F(y).
                                                               \tag{1}
$$
Equality holds in the inequality at $y=\varnothing$.

**Proof.** Let $\lambda$ be the spectrum of the zero
replica on $G$. Consider the difference
$(\lambda_{y+b}-\lambda_y)/2$. Columns omitting $b$
give zero. If one of these columns was charged then
its right space was zero, so its left character is
nontrivial and its diagonal also vanishes here.
The identity alone cannot occur with positive weight
since $\lambda_\varnothing=0$.

In each column using $b$, the left character sums to
zero when all left signs are minus. Toggling $b$ therefore
gives twice the sum on words avoiding $b$, precisely twice
the diagonal contribution. This proves that the difference
is $C(y)$. The [single-site formula](joint-bias.md) gives
$[L]r_y r_{N+y}$ for this difference. Also $F(y)=r_y^2$.
Now use $r_{T+y}\le r_T r_y$ and $r_{D+y}\le r_D r_y$.
This proves (1).

Thus every right label passes the comparison already
with factor one. This says nothing yet about labels with
left plus signs or the required product decomposition
of the difference.

## A sharp bound for the full diagonal

Assume $N=\{i,j\}$ and put $J=T\cap D$. We compare
the shifted full diagonal $[L]r_N\tau_T F$ with $[L]r_T r_D F$.
On every induced subgraph of $L$ suppose that the zero
replica has an admissible preparation.

**Theorem.** If $T,D$ separate $i,j$, average the two
shifts. Otherwise choose $T=J$. For either prescription
the full diagonal comparison holds in $\mathcal L$ with
factor four, or $11/3$ if $|J|\le1$. Both factors are sharp
even allowing the choice of any convex combination of the
two shifts. They also give upper bounds on the corresponding
charged comparisons.

**Proof.** We prove scalar inequalities coefficientwise.
The numerator to bound is
$$
  r_N(r_T^2+r_D^2)/2 \quad\text{or}\quad r_N r_J^2
$$
respectively, and the comparison series is $r_T r_D$.
These suffice since $\tau_T F=r_T^2 F((-1)^Tz)$,
and dropping signs uses nonnegative multiples of smaller
preparations. The uncharged remainder stays in $\mathcal L$
after shifting and $\tau_T C=\tau_D C$.

Expand in partitions with weight
$g(B)=[z_B](-2\log Z(z/2))$ per part $B$. Each ratio
in a product contributes one to the additional factor of
a part meeting its mask oddly. Thus on a part meeting $N$
evenly all three products $r_T r_D,r_N r_T^2,r_N r_D^2$
have the same factor. On a part meeting $N$ oddly the
comparison factor is one. The other factors are one and
three in some order. Only two odd parts can occur, and
if fewer occur factor three suffices.

For two odd parts $B_i,B_j$, write
$e_k=(-1)^{|B_k\cap J|}$. When $T,D$ separate the
neighbours the averaged factor is $4-e_i e_j$.
When $T=J$ the factor is $(2-e_i)(2-e_j)$.
Although the pointwise factors can exceed four, their
weighted sums obey the bound.

Indeed on $L-\{i,j\}$ put $h=r_J$ and
$w_k=r_{N_L(k)}$ for $k=i,j$. The two distinguished parts
and all remaining parts give $h^2 w_i w_j$, after removing
the variables of $i,j$. This follows by deletion, since
the coefficient at $z_k$ of the connected series
$-2\log Z(z/2)$ is $w_k$ with the other site absent.
Including $e_k$ replaces $w_k$ by
$w'_k=w_k((-1)^J z)$. In particular
$$
              0\le h w'_k=r_{J+N_L(k)}\le h w_k .
$$
The averaged saving from four is therefore
$(h w'_i)(h w'_j)\ge0$ in the separated case.
In the other case each factor $h(2w_k-w'_k)$ lies
between zero and $2h w_k$. This proves the factor four.

## One common contact

If $J$ is empty the two-odd-part factors are at most three.
Let $J=\{u\}$. In the case $T=J$ at most one of the
two signs $e_k$ can be negative, so three still suffices.
In the separated case consider a coefficient containing
all three sites. Other coefficients again need at most
three. Work on their deletion, writing $v_k$ for the
ratio of the remaining neighbours of $k$, for $k=i,j,u$.
The common weight for three separate parts is
$A=2v_i v_j v_u$. The weight when $u$ joins either
of the two distinguished parts is
$$
 B=\tfrac12(v_i v_u-v_{iu})v_j
    +\tfrac12(v_j v_u-v_{ju})v_i\le A/2,
$$
where $v_{ku}$ is the ratio for the symmetric difference
of the two neighbourhoods. Indeed extracting the two
variables $z_k,z_u$ in the connected series gives the
displayed half-difference since the sites are nonadjacent.
No part missing all three can contribute. The average costs
$3A+5B\le(11/3)(A+B)$.

Take $L$ to be two squares meeting at $u$, with $i,j$
opposite $u$ in their respective squares. At full degree
both subtractions in $B$ vanish since the two neighbourhoods
within either square coincide. No part containing all three
sites contributes, as both masks meet it evenly.
Thus $B=A/2$ at full degree and reflection exchanges the
two shifts. At the all-minus label $F(\varnothing)=1$,
so the scalar ratio is the actual ratio of operator
evaluations. This gives the sharp $11/3$. The graph $G$
including $b$ has three right sites of degree above two.

## Many common contacts

For each of $i,j$ attach $m$ disjoint two-edge paths
ending at new right sites. Use their $2m$ ends as $J$,
and separate $i,j$ between the masks. On each side a path
can lie entirely in the distinguished part, contributing
one. Otherwise its end is a separate singleton or forms
a separate part with the middle vertex, contributing two
in either case. These are all possibilities since an
unattached middle vertex alone has zero factor. Every
connected part is a tree and has $g=1$ by leaf deletion.
Consequently the total weight per arm is five and the sum
signed by membership of its end in the distinguished part
is three. The two sides are disjoint, so the averaged ratio
at full degree is
$$
                        4-(3/5)^{2m}.
$$
Again reflection equalizes the two shifts and the all-minus
evaluation attains the same ratio. This proves sharpness.
In both examples $L$ has at most two right sites of degree
above two, so its induced graphs have the required
preparations by the merge theorem.

The obstruction concerns a particular upper bound on the
cost. It vanishes on the same label as soon as we account
for which columns are actually charged.

## Formalization

Written proof without Lean formalization. Run
`python3 -B mixed_diagonal_check.py` with assertions enabled.
The [checker](mixed_diagonal_check.py) verifies (1) for
160 evaluations of explicit charges. It compares the two
scalar products by integer convolution for 39,168 choices
of background and masks, using four right sites and up
to three left sites of positive degree. It also checks
the two sharpness formulas, including variants of the
square example with one or three common neighbours per pair.
