# Full separability on parallel paths

Let two sites $u,v$ be joined by $r\ge2$ internally disjoint paths,
with no other vertices or edges. All paths have the same parity of
length, so that the graph is bipartite. Prepare the controlled-Z
graph state and independently retain a fraction $t_j\in[0,1]$ of
each site's coherence under Z dephasing.

**Theorem.** The state is fully separable exactly when the partial
transpose on one color is positive semidefinite (PPT). The test
uses a linear number of arithmetic operations. The proof gives a
product-basis decomposition, whose enumeration can take exponential
time.

A direct edge $uv$ is covered by [rings sharing one edge](fused-rings.md).
Here we prove the theorem
when $u,v$ are nonadjacent. This includes rings sharing a longer
path, with all other paths disjoint away from the common ends. In
particular it covers every complete bipartite graph $K_{2,r}$.

Two changes matter when the shared edge is absent. The PPT
inequality now contains a positive mixed term. To bound corrections
to the decomposition we can charge the same path to changes at
**both** ends. Also, when the ends have the same color they can
both occur in a correction. A sum over even subsets keeps these
coefficients nonnegative.

## A linear test

Write $X_i$ for the list of $m_i\ge1$ internal vertices of path $i$,
in order from $u$ to $v$. Write $x=t_u$, $y=t_v$,
$t_T=\prod_{j\in T}t_j$, $h_T=(-1)^{|T|+e(T)}$ with $e(T)$ the
number of induced edges, and $Z(W)=\sum_{T\subseteq W}h_T t_T$.
For each $X_i$ write $F_i,L_i,H_i,D_i$ for its sum with no sign
reversed, the first reversed, the last reversed or both reversed.
If $m_i=1$ the two reversals cancel and $D_i=F_i$.

Check the interiors for PPT. If any fails, reject. For strict
interiors put
$$
 \alpha_i=L_i/F_i,\qquad \beta_i=H_i/F_i,\qquad \gamma_i=D_i/F_i,
 \qquad U_0=x\prod_i\alpha_i,\qquad V_0=y\prod_i\beta_i .
$$
By the [boundary test](ppt-boundary.md) the remaining conditions are
$$
 U_0\le1,\qquad V_0\le1,\qquad
             1-U_0-V_0+xy\prod_i\gamma_i\ge0 .                \tag{1}
$$
Indeed, selecting both terminals contributes sign $+1$.
A zero-coherence vertex cuts its path. A singular passing interior
component forces every adjacent terminal to zero and can then be
discarded. The [path scan and transfer matrices](ring-dephasing.md)
give the stated cost.

For $K_{2,r}$, with internal coherences $b_i<1$, (1) reduces to
$$
              (x+y)\prod_i\frac{1+b_i}{1-b_i}\le1+xy .
$$
The singleton inequalities follow since $x,y\le1$ and the product
is at least one. Any $b_i=1$ forces $x=y=0$.

## The decomposition

Let $K_j$ be Pauli $X$ at $j$ times Pauli $Z$ at its neighbors,
and put $K_T=\prod_{j\in T}K_j$. Then
$2^{|V|}\rho=\sum_T t_T K_T$. Assume PPT. By the
[signed partition sum](ring-dephasing.md#the-signed-partition-sum)
all induced sums with arbitrary signs are nonnegative. We may assume
strict positivity by multiplying all coherences by a common factor
$0<\lambda<1$. This averages the signs with strictly positive
probabilities. The coefficients below are polynomials, so their
nonnegativity persists in the limit.

For a support $T$ take $P_T$ to be a product over the connected
components $C$ of the induced graph on $T$. Ordinarily use $I+K_C$.
A component containing both ends and $c$ complete paths has cycle
rank $c-1$. Every other component is a tree. Make an exception
exactly for **even $c\ge2$**. In that case let $A$ consist of both
ends and the interiors of those $c$ complete paths. Split $A$ by
color and place each hanging tail with its attachment vertex.
For the resulting parts $B_1,B_2$ of $C$ use
$$
                 (I-h_{B_1}K_{B_1})(I-h_{B_2}K_{B_2}).
$$

The crossing degrees are $c$ at the terminals, two at internal
vertices in $A$ and zero elsewhere in $C$. Thus these factors
use compatible one-site Pauli bases. Outside a component its factors
use only $Z$ or the identity, and distinct components do not touch.
Each $P_T$ is positive and diagonal in a product basis. Each part
is a forest with one tree per core vertex of its color. The size
$|A|=2+\sum_{i\text{ complete}}m_i$ is even by common parity and
even $c$. Hence $h_{B_1}h_{B_2}=1$, giving leading coefficient one
on $K_T$.

In $2^{|V|}\rho=\sum_S w_S P_S$ put $R=V\setminus(S\cup N(S))$.
The baseline of $w_S$ is $t_S Z(R)$. Add a correction for each
$T\supseteq S$ having an exceptional core $A$ such that

1. $I_A=S\cap A$ is nonempty and lies in one color of $A$.
2. Every edge from $S$ to $T\setminus S$ lies inside $A$.

With $J=T\setminus(A\cup S)$ the correction is
$$
             t_T(-1)^{|I_A|} h_J(-1)^{e(J,A)},                 \tag{2}
$$
where $e(J,A)$ counts edges between the two sets.

Indeed, an ordinary component gives $K_C=P_C-I$ with $h_C=-1$.
An exceptional component gives
$K_C=P_C-I+h_{B_1}K_{B_1}+h_{B_2}K_{B_2}$. Each $h_B K_B$
expands as $\prod_Q(I-P_Q)$ over its tree components. The total
constant is $+1=h_C$. Keeping or dropping whole components gives
the baseline. Keeping a nonempty selection of trees from one part
gives sign $(-1)^{|I_A|}$, since each such tree has one core vertex.
A dropped tail has sign $+1$ because it is a tree attached by one
edge. Each dropped detached component contributes $-1$. These are
exactly the signs in (2).

## Estimates on one path

Use primes for the quantities on $X'_i=X_i\cap R$. Only flip the
original endpoints that remain. Empty sums of products here have
value one. Put $S_i=S\cap X_i$ and
$$
 a_i=\frac{t_{X_i\setminus S_i}}{F'_i},\qquad
 \Delta\alpha_i=\alpha_i-\alpha'_i,\qquad
 \Delta\beta_i=\beta_i-\beta'_i .
$$

We use the [path estimates](fused-rings.md#path-estimates). In
particular $\alpha_i,\beta_i,\gamma_i$ dominate the primed values,
all at least one. For a path of $m\ge1$ internal vertices,
$$
 LH-FD=2^{m+1}t_X,\qquad
 \alpha'\beta'=\gamma'\quad\text{if any vertex is missing}.   \tag{3}
$$
For $m=1$ the first identity is $(1+t)^2-(1-t)^2=4t$.

For the next bound mark the positions of $S$ on one path,
including positions $0,m+1$ for $u,v$ if selected. Suppose there
is at least one mark. Then $a_i\le1$. Moreover, include a factor
$\Delta\alpha_i$ on the right if $u$ is unmarked and the first
internal vertex is unmarked, and a factor $\Delta\beta_i$ if
$v$ and the last internal vertex are unmarked. These improvements
hold **simultaneously**. In particular if $S_i\ne\varnothing$
and both terminals lie in $R$, then
$$
                   a_i\le\Delta\alpha_i\Delta\beta_i .         \tag{4}
$$

To prove the bound, split the unmarked internal positions into
gaps at the marks. Each gap between two marks loses its first and
last positions from $R$, possibly the same position. For a surviving
run $P$ and an adjoining deleted vertex of coherence $b$, PPT on
the extended path gives $F_P\ge bL_P\ge b\,t_P$, orienting the
path from that vertex. The last inequality follows by iterating
$L_{aP}=F_P+aL_P$ with $a$ the prepended coherence. Thus each
gap costs at most one, including an empty surviving run.

A prefix before the first mark loses only its last position, of
coherence $b$. If nonempty it costs $b\,t_P/F_P\le1$ for the
remaining prefix $P$. Appending that lost position raises the
first-end ratio by
$$
            \frac{b(L_PH_P-F_PD_P)}{F_P(F_P-bH_P)}
                      \ge\frac{b\,t_P}{F_P}
$$
when $P$ is nonempty, by (3) and $F_P-bH_P\le1$ from successive
deletions. For empty $P$ the increase is $2b/(1-b)\ge b$.
The first-end ratio on $X'_i$ is just that on $P$, and extending
to the full path only increases it. This proves the prefix bound
by $\Delta\alpha_i$. The suffix gives $\Delta\beta_i$ independently.
Multiplying proves the claim.

## Bounding the corrections

For fixed $S$, sum (2) over incomplete paths first, holding the
set of complete paths fixed. Factor out $t_S\prod_i F'_i$ from
the baseline and corrections. This requires no division by $t_S$.
Each unselected terminal contributes its coherence to a correction.
A complete path costs $a_i$ and its marks in the core must respect
the single-color condition.

An incomplete path is forbidden if a selected internal vertex
touches an unselected terminal. Otherwise its free vertices are
$X'_i$, with signs flipped next to unselected terminals, by (2).
We must exclude the full choice if possible. A full path in this
sum could have no edge between selected and unselected vertices,
so it would have to be wholly selected or wholly unselected.
A wholly selected path precludes any correction, since it forces
both colors into $I_A$. On a wholly unselected path the excluded
monomial is $-t_{X_i}$, including when $m_i=1$ since the two
terminal flips cancel. Its exclusion adds $t_{X_i}$.

Write $U=x\prod_i\alpha'_i$ and $V=y\prod_i\beta'_i$.

**Neither terminal selected.** On a path with $S_i=\varnothing$,
the sum of both options costs at most
$(D_i+2t_{X_i})/F_i\le\alpha_i\beta_i$ by (3). On each path with
$S_i\ne\varnothing$ the incomplete option costs at most
$\alpha'_i\beta'_i$ by (3). At least one such path must be complete,
since $I_A$ is nonempty.

If both terminals remain in $R$, (4) bounds the sum of absolute
corrections after the indicated grouping by
$$
                        (U_0-U)(V_0-V).
$$
Indeed, expand each product difference using the increments
$\Delta\alpha_i$ or $\Delta\beta_i$. Take the same nonempty set
of paths with $S_i\ne\varnothing$ complete in both expansions.
These terms cover all the costs, since the empty $S_i$ paths have
unchanged ratios. The other terms are nonnegative.

The normalized baseline is
$$
        (1-U)(1-V)-xy\left(\prod_i\alpha'_i\beta'_i-
                                    \prod_i\gamma'_i\right).
$$
The parenthesis can only increase on removing primes. Expand the
product difference using $\alpha_i\beta_i-\gamma_i$. Each such
increment is unchanged on an intact path and has primed value zero
on a broken path by (3), while $\gamma_i\ge\gamma'_i$. By (1)
the baseline is therefore at least
$(1-U)(1-V)-(1-U_0)(1-V_0)\ge(U_0-U)(V_0-V)$.

If only $v$ remains in $R$, the baseline is $1-V$. On each path
with $S_i\ne\varnothing$ the complete option costs at most
$\Delta\beta_i$. Expanding just the second product difference
bounds the corrections by $U_0(V_0-V)\le1-V$. The other case
follows by reflection. If neither terminal remains, the baseline
is one. On a path with $S_i\ne\varnothing$ the two options together
cost at most $\alpha_i\beta_i$. This follows from (4) if neither
internal end is marked, and from $a_i\le1$ with the incomplete
option forbidden otherwise. Hence the corrections cost at most
$U_0V_0\le1$.

**Only $u$ selected.** Each incomplete option costs at most
$\beta'_i$. If the last position is unmarked the complete option
costs at most $\Delta\beta_i$, using the mark at zero. Otherwise
only completion is possible and costs at most one. If $v\in R$,
all last positions are unmarked and at least one path must be
complete. Thus the corrections cost at most $V_0-V\le1-V$, the
baseline. If $v\notin R$, the bound is $V_0\le1$, again sufficient.
Reflection covers the other choice.

**Both terminals selected.** There is no correction if the terminals
have opposite colors or if a path is wholly selected. Otherwise each
incomplete option contributes one. Call a path eligible if its
selected internal positions all have the color of $u,v$. Put
$z_i=(-1)^{|S_i|}a_i$ on eligible paths and zero elsewhere.
We have $|z_i|\le1$ by the gap bound. The sign in (2) uses
$|I_A|=2+\sum_{i\text{ complete}}|S_i|$. Adding the baseline one
to the sum over even nonempty sets of complete paths gives
$$
                \frac{\prod_i(1+z_i)+\prod_i(1-z_i)}{2}\ge0 .
$$

This proves every $w_S\ge0$. The product-basis expansion gives
full separability. Conversely every mixture of product states
passes the partial-transpose test. $\square$

## Lengthening the paths

At uniform coherence let $t_*$ be the full separability threshold,
and let $q$ of the $r$ paths have just two edges. Uniformly in
the path lengths as $r\to\infty$,
$$
 2rt_* = \log r-\log\log r+
         \log\frac{2}{1+\sqrt{1-r^{-2q/r}}}+o(1).              \tag{5}
$$
In particular, starting at $K_{2,r}$ and lengthening every path
to four edges **raises** the threshold for large $r$. Lengthening
only one path to four edges **lowers** it for large $r$.

Already for $r=12$, direct substitution in (1) gives strict ordering.
At $t=77/1000$ the original graph passes and the single extension
fails. At $t=78/1000$ the original fails while the graph with all
twelve paths extended passes.

Indeed, at the threshold every interior is strict by
[strictness on proper induced subgraphs](ring-dephasing.md#the-signed-partition-sum).
The threshold lies strictly between zero and one, by continuity
at zero and the single-edge test. The last inequality in (1) is
tight by strictness of the singleton tests and continuity. Put
$U_0=V_0=t_*\prod_i\alpha_i$ and $Q=\prod_i(\gamma_i/\alpha_i^2)$.
Solving $1-2U_0+QU_0^2=0$ with $U_0\le1$ gives
$$
                     U_0=\frac{1}{1+\sqrt{1-Q}} .
$$
Since $\alpha_i\ge (1+t_*)/(1-t_*)\ge e^{2t_*}$ we have
$t_*=O(\log r/r)$. The [uniform path estimates](fused-rings.md)
give $\alpha_i=1+2t_*+O(t_*^2)$ for all lengths and
$\gamma_i=1+4t_*+O(t_*^2)$ for $m_i\ge2$. For $m_i=1$ we have
$\gamma_i=1$. Thus with $z=2rt_*$,
$$
 z+\log z=\log r+\log(2U_0)+o(1),\qquad
 Q=\exp(-2qz/r+o(1)).
$$
Since $1/2\le U_0\le1$, $z/\log r\to1$ uniformly. This gives
$Q=r^{-2q/r}+o(1)$ uniformly, using
$|e^{-a z/\log r}-e^{-a}|\le a e^{-a/2}|z/\log r-1|$ for $a\ge0$
and large $r$. Substitution yields (5). At $q=r$ the logarithmic
correction tends to zero, and at $q=0$ it is $\log 2$.

For the one-path change write $t$ for the original threshold on
$K_{2,r}$. Let $a_m$ denote the first-end ratio at length $m$
in internal vertices. The recurrence
$a_m=(1+t a_{m-1})/(1-t a_{m-1})$ with $a_0=1$ gives
$a_3/a_1=1+4t^2+O(t^3)$. Replacing one path changes the last
left side in (1) by
$$
          -(1+t^2)(a_3/a_1-1)+t^2(\gamma_{m=3}-1)
                       =-4t^2+O(t^3)<0
$$
for large $r$, using $2U_0=1+t^2$ on the original graph. Thus
the original threshold fails the new test. The passing interval
is closed and downward closed under local dephasing.

## Sampling without enumeration

[The product-state sampler](parallel-sampler.md) draws from the
decomposition using linear arithmetic and storage and at most two
biased coin tosses per site. It contracts signed contributions to
prefix probabilities before making each random choice.

## Formalization

These are written proofs by Codex without Lean verification.
The stabilizer spectrum and compatible-product approach follow
[Kay](https://arxiv.org/abs/1008.2316). The decomposition extends
the [shared-edge argument](fused-rings.md).

## Checks

[Exact profile and decomposition](theta_dephasing.py) ·
[Tests](theta_dephasing_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/theta_dephasing_check.py
```
