# Several components near their separability thresholds

A qubit can touch several nearly singular pieces of a graph at once.
Its permitted coherence can then be as small as a product of several
small eigenvalues. Different qubits can share some of those factors
and have completely different scales. We show that in the limit this
sharing has a simple effect. Two sites touching the same piece exclude
one another in a scalar partition sum. In the operator calculation
the coefficients selecting both sites can be supplied with either sign.

**Theorem.** In a finite connected bipartite graph choose $m\ge1$ disjoint
nonempty connected induced subgraphs $H_1,\ldots,H_m$ with no edges
between them. Write $U$ for the remaining sites. Fix on each $H_i$ a
positive-coherence singular colour-PPT point with the interior property
of the [connected extension theorem](weak-extension.md). That is,
the colour transpose is interior to the separable face on its
support, relative to trace-one Hermitian operators there. A single
qubit at coherence one is allowed.

Call $D\subseteq U$ admissible if each $H_i$ touches at most one
site in $D$, where touching means having a neighbour there.
Suppose that on every nonempty connected admissible
set $D$ the [squarefree operator](squarefree.md) $Q_D$ is interior
to the graph-diagonal separable cone relative to the hyperplane
of zero all-minus colour eigenvalue.

Then for independent dephasing, whenever the settings on the $H_i$
are sufficiently close to their specified points, colour PPT decides
full separability on the whole graph **for all settings on $U$**.
At every singular passing input with positive coherences in this range the test also
works locally for arbitrary perturbations of the state.

The [uniform separable part](uniform-reserve.md) gives the hypothesis
if every block of every admissible set is an even cycle, complete
bipartite or has at most twelve vertices. In particular it suffices
that every cycle in $U$ contains two sites touching a common $H_i$.
If $U$ has no internal edges there is no restriction on the pattern
of attachments. At the other extreme, $U$ itself can be any bipartite
graph if the components are arranged so that no thirteen sites are
admissible. For example, add two old qubits, one of each colour, without
an edge between them. Join each to all opposite-colour sites of $U$. Then at most two sites are admissible.

The size of the neighbourhood can depend on the graph. The distances to the
different thresholds can tend to zero at arbitrary relative rates.
Sites with no old neighbour need not be close to complete dephasing.

## Eliminating the old sites

Use unnormalized stabilizer tables. Write $h_X=(-1)^{|X|+e(X)}$,
$K_X$ for the product of the generators on $X$, and
$\ell_i(v)=\sum_{X\subseteq H_i}h_Xv_X$. A subscript $N$ on
$\ell_{i,N}$ reverses the signs on $N$, multiplying each summand by
$(-1)^{|X\cap N|}$. Denote the old independent tables by $v_i$,
their limiting values by $v_i^0$, and put
$$
 \lambda_i=\ell_i(v_i),\qquad N_{ij}=H_i\cap N_G(j),\qquad
 M(j)=\{i:N_{ij}\ne\varnothing\},\qquad M(S)=\bigcup_{j\in S}M(j).
$$
Assume a pass with $\lambda_i>0$. For $i\in M(j)$ put
$\mu_{ij}=\ell_{i,N_{ij}}(v_i)$. These numbers have strictly
positive limits by simplicity of the old kernels. Define
$$
 a_j=\prod_{i\in M(j)}\frac{\lambda_i}{\mu_{ij}},\qquad x_j=t_j/a_j .
$$
As usual subscripts on scalar variables denote products. The test
on the old sites together with $j$ gives $x_j\le1$.

Write $B$ for the product of the old tables, with all generators
dressed in the full graph. Substitute $t_j=a_j z_j$ on $U$. The
all-minus eigenvalue divided by $\prod_i\lambda_i$ becomes
$$
 P(z)=\sum_{S\subseteq U} h_S z_S a_S
    \prod_i\frac{\ell_{i,\,\triangle_{j\in S}N_{ij}}(v_i)}{\lambda_i}.
$$
Indeed a selection in $H_i$ sees exactly the indicated parity of
crossing edges. On an admissible set the coefficient is $h_S$.
If $k$ selected sites touch $H_i$, with $k\ge2$, the corresponding
factor including its share of $a_S$ is $O(\lambda_i^{k-1})$.
Thus $P$ tends coefficientwise to
$$
 P^*(z)=\sum_{S\text{ admissible}} h_S z_S .
$$

Work modulo $z_j^2=0$. Define $b_P(A)=[z_A]1/P$ and
$$
 C_T=[z_T]\frac{B\prod_{j\in U}(I+a_j z_j K_j)}{P(z)}
     =\sum_{S\subseteq T} b_P(T-S)a_S B K_S .
$$
Multiplying back gives the original unnormalized state as
$$
              \sum_{T\subseteq U} x_T P_{U-T}(x) C_T ,
$$
where a restriction sets the omitted variables to zero.
All weights are nonnegative by averaging the transpose spectrum
over signs on deleted sites. Every nonempty coefficient has zero
all-minus evaluation since the numerator evaluates to
$(\prod_i\lambda_i)P$.

It suffices to treat $C_U$ for a connected graph with $U$ nonempty.
Every other coefficient comes from restricting to the old sites
and $T$, factoring over connected components and dressing omitted
sites by computational bits. An isolated old component is separable
by the old interior property, subtracting $\lambda_i I$ and adding
it back. A component entirely in $T$ has its ordinary squarefree
operator. There are only finitely many restrictions.

## Coordinates that stay finite

Write $E_i$ for the old table space and $L_i=\ker\ell_i$. At each
exterior selection $S$ split the old coefficients by using
$E_i=L_i\oplus\mathbb R I$ for $i\notin M(S)$ only. Index a
resulting space by $(S,F)$, where $F$ consists of the indices
using $L_i$. It has factors $E_i$ on $M(S)$, $L_i$ on $F$ and
identity elsewhere. Divide this coordinate by
$$
             r(S,F)=a_S\prod_{i\notin M(S)\cup F}\lambda_i .
$$
Discard the single scalar coordinate $(\varnothing,\varnothing)$.
This is an isomorphism on the all-minus hyperplane since the omitted
identity has evaluation one. In these coordinates $C_U$ tends to
the vector with entries
$$
           b_{P^*}(U-S)\bigotimes_{i\in M(S)\cup F}v_i^0 .       \tag{1}
$$
Indeed the splitting on untouched components uses
$v_i=(v_i-\lambda_i I)+\lambda_i I$.

We will realize (1) in the interior of a cone generated by limits
of rescaled separable tables of zero evaluation. This suffices.
In finite dimensions an interior point lies in the interior of a
cone generated by finitely many of the generators. Take a small
simplex around the point and represent its vertices. A strictly positive combination
of a spanning family persists under small changes of the
generators and target, by solving for the adjustments on a basis.
This argument will use limits independent of the relative rates.

## Coefficients with a repeated contact

Start with a separable table of zero evaluation on $S$ and the
old components in $M(S)$. Tensor with separable tables in $L_i$
on $F$, use identity elsewhere, dress and multiply by $r(S,F)$.
The entry at $(S,F)$ is exactly the tensor of the top
coefficient with those factors on $F$. A lower selection $R\subseteq S$ can occur only
with $F'=F\cup J$, $J\subseteq M(S)-M(R)$. Its multiplier is
$$
 \frac{r(S,F)}{r(R,F')}=
 \frac{a_{S-R}}{\prod_{i\in M(S)-(M(R)\cup J)}\lambda_i}.
$$
Each denominator factor cancels against at least one dropped
contact. All ratios have finite limits. A released component
retained in $J$ costs a vanishing factor. So does dropping any
site sharing a component with another site of $S$, whether or
not that other site is dropped.

If $S$ is inadmissible, its projected coefficient on the touched
old components ranges over the whole real tensor space. Use the
[two-contact projection proof](weak-extension.md#two-or-more-sites-touching-the-core)
with a pair sharing some $H_i$. In the kernel equation
$a+bu+cw+duw=0$ each coefficient now factors over old components.
The factor of $a$ on that $H_i$ is irreducible and divides
neither $b$ nor $c$. Thus $ad/(bc)$ is still nonconstant. The
same two phases force every dual functional to vanish. This
argument allows disconnected induced graphs.

Since the available factors on $F$ span their hyperplanes,
the limiting cone contains the whole subspace on inadmissible
coordinates. Indeed these tables contribute nothing at admissible
coordinates, and one can prescribe arbitrary top entries, proceeding in descending order of $|S|$. We may therefore
project away all inadmissible coordinates. The cone is the entire
preimage of its projection, since it contains the projection kernel.

## Lifting ordinary squarefree operators

Fix $F$ and an admissible $D$ avoiding all contacts with $F$.
Take $Q_D$, using identity for the empty set. At each $j\in D$
join the one-site sections on $H_i+j$ for every $i\in M(j)$,
with top $v_i^0$. They exist by the
[one-site projection](weak-extension.md#one-new-site-touching-the-core)
and these tops may vary in open sets. Admissibility ensures that
each old component is used only once. Tensor with $v_i^0$ on
$F$, again allowing variation within $L_i$. Multiply by $r(D,F)$
and dress as before. Omit the case $D=F=\varnothing$.

The joined table is separable and has zero evaluation. In fact
if the top of a one-site section is $w$, its bottom has old
evaluation $\ell_{i,N_{ij}}(w)$ by the zero witness. Thus either
selection bit at $j$ contributes the same old factor to the
evaluation of the join. The same construction works with any
separable table of zero evaluation on $D$ in place of $Q_D$
when $D$ is nonempty.

In the limit the entry at $(S,F)$ for $S\subseteq D$ is exactly
$$
            b_{Z}(D-S)\bigotimes_{i\in M(S)\cup F} v_i^0 ,       \tag{2}
$$
where $b_Z(A)=[z_A]1/Z$ for the ordinary signed polynomial $Z$ on $U$. Indeed an
omitted contact leaves the bottom evaluation divided by the
limiting $\mu_{ij}$, hence one. All other coordinates vanish in the limit.
For $D$ empty and $F$ nonempty this construction simply tensors
the old hyperplane factors.

## The weights and the span

Join two exterior sites in a graph $J$ if adjacent in $G$ or if
they touch a common old component. It is connected by contraction
of paths through the old components. The pair factors in $P^*$
are zero for shared contacts, minus one for other edges of $J$
and one otherwise. Thus $-\log P^*$ has nonnegative coefficients,
strictly positive on connected nonempty squarefree supports in
$J$. The [deletion proof](signed-log.md) applies unchanged except
that a neighbour variable can also be set to zero. In the logarithm
of the deletion ratio the multiplier is one minus a product of
pair factors. For strictness partition the other vertices of a
connected support into connected trees grown from the neighbours
of the deleted vertex, one neighbour per tree. Each tree gives
a strictly positive term.

Let $A_F$ be the sites avoiding contacts with $F$. For admissible
$D\subseteq A_F$ let $B_D$ consist of sites in $A_F-D$ sharing
no old component with $D$. Give (2) weight
$$
             q_D=[z_{U-D}]\frac{P^*_{B_D}}{P^*_{U-D}} .          \tag{3}
$$
This reproduces (1) on all the remaining coordinates. Indeed
inverting the ordinary reciprocal convolution in (2) gives
$$
 q_D=\sum_{A\supseteq D,\ A\subseteq A_F\text{ admissible}}
                  h_{A-D}\,b_{P^*}(U-A),
$$
which is (3). The allowed sets form a down-set, so all intervals
used in this inversion are full Boolean intervals.

The logarithm of the quotient in (3) keeps precisely the terms
of $-\log P^*_{U-D}$ meeting $(U-D)-B_D$. Thus $q_D\ge0$,
with strict inequality exactly when every component of $J[U-D]$
meets that difference. Each such component supplies a positive
term in the exponential. In particular $q_\varnothing=0$ when
$F=\varnothing$.

For every retained $(S,F)$ we can choose a $D$ of positive weight
such that every component of $G[D]$ meets $S$. Start at $D=S$
and add sites in $A_F$ adjacent in $G$ to the current set as
long as admissibility permits. Every remaining component in $J$
has a neighbour in $D$ if $D$ is nonempty. That adjacency either
shares an old component or the outside endpoint was blocked from
being added. In both cases the component meets $(U-D)-B_D$.
If $S$ is empty, $F$ is nonempty and some site touches $F$,
so take $D$ empty.

Finally, for each positive weight take spanning positive
decompositions of the factors in the lift. These exist by the
interior hypotheses on each component of $Q_D$, on each old
hyperplane factor and on the one-site projections. By multilinearity
all combinations occur with positive coefficients. Their span
allows replacing the factor on each component $C$ of $G[D]$ by
$$
                    I-h_{S\cap C}K_{S\cap C}.
$$
This lies in its zero hyperplane since $S\cap C$ is nonempty.
The resulting directions have no exterior selections outside
subsets of $S$. At $S$ they span the required tensor space by
varying the one-site tops for $M(S)$ and the factors on $F$.
For $S$ empty just vary the latter. Triangularity proves full
span after the projection. Restoring the unrestricted subspace
of inadmissible coordinates proves interiority before projection
as well. This finishes the construction of $C_U$.

## Returning to the physical parameters

If $U$ is empty use the old interior property directly.
For positive coherences every proper induced subgraph passes
strictly at a pass, so the assumptions $\lambda_i>0$ hold when
$U$ is nonempty. At a singular pass $C_U$ has positive weight
$x_U$ and is interior in the diagonal witness hyperplane. All other
nonzero terms are separable in that hyperplane. The
[twirl and moving-kernel argument](local-separability.md) gives
the assertion for arbitrary perturbations. Zero coherences
follow by continuity. First decrease all coherences slightly by
local dephasing, making the colour transpose strictly positive by
the identity contribution, then perturb zeros to positive values
while retaining strictness. The separable cone is closed.

## A reduction using only independent noise

The same limit also gives a route around the squarefree hypothesis.
First impose a lower bound on the rescaled activities. The
[nested argument](nested-thresholds.md) removes it by repeating
the reduction. Recall that
$a_j$ is the largest coherence at $j$ permitted by the old sites
alone when their colour transposes are strictly positive. Indeed
the induced all-minus eigenvalue is proportional to $1-t_j/a_j$,
and a first colour singularity must have all-minus eigenvalue zero.

**Theorem.** Keep the assumptions on the old components. On each
connected admissible exterior set assume only that independent
noise obeys the colour test, with the diagonal interior property
at positive singular passing inputs. For every $\delta>0$ the
conclusions above hold sufficiently near the specified old points
for positive inputs with $\lambda_i>0$ and $t_j\ge\delta a_j$
on $U$.

In particular the independent-noise results for all subgraphs of
$K_{5,n}$ now apply to admissible sets. More generally, in a
smallest counterexample to the joint assertion of equivalence
and local interiority at positive singular inputs, all the
smaller graphs in this reduction satisfy the assumptions. Along
a sequence of such failures approaching the specified old
thresholds, some exterior activity must go to zero after passage
to a subsequence.

We first prove a scalar statement on $J$. Call its edges of pair
factor zero conflicts. Use coordinates on admissible subsets only.
For a positive vector $y$ with $P^*_A(y)\ge0$ on every restriction,
consider the table with entries $y_S$ on these coordinates.
We claim that it is a positive combination of ordinary separable
tables supported on admissible vertex sets. If the full sum is
strictly positive, the summands can be chosen to span the whole
space. If $J$ is connected and the full sum vanishes, they can be
chosen to have zero signed sum and to span that hyperplane.
Here an ordinary table is extended by zeros on selections using
omitted sites. Its signed sum uses $h_S$.

First note that on any restriction, the polynomial is minimized
on the box $[-y,y]$ at $y$. Indeed its derivative in a site is
minus the polynomial on the deletion with neighbour variables
multiplied by their pair factors. Induction gives nonnegativity
on the smaller box. On a connected passing graph every proper
restriction is strict. Otherwise take a minimal zero set. All
its single-site derivatives are strictly negative throughout its
box by minimality. Adding an adjacent site therefore makes the
sum negative, since the neighbour substitution strictly increases
the zero sum.

Prove the claim by induction. Strict disconnected components
combine by tensor products. With no conflict use the ordinary
independent-noise hypothesis. Nonnegativity on the box gives
colour PPT. At a strict pass with all coherences below one,
increase them slightly and dephase back to obtain an identity
contribution and hence interiority. A coherence of one forces
a zero singleton sum and cannot occur at a strict pass.

For a connected graph choose a conflict $j,k$. Holding all other
activities fixed, the sum has the form
$$
                       A-B y_j-C y_k
$$
with $B,C>0$ by strict deletion. Put $p=B y_j/(B y_j+C y_k)$.
With weight $p$ set the pair to $(y_j/p,0)$ and with weight
$1-p$ to $(0,y_k/(1-p))$. Both full sums are unchanged and
every admissible monomial is reproduced in expectation.

Both branches pass. For the first, delete $k$ and raise the
activity at $j$. Components away from $j$ stay strict. In the
component of $j$ a first zero must occur on the whole component
by strict deletion, and the full sum decreases linearly to a
nonnegative endpoint. This proves the assertion, and at a zero
endpoint exactly the component of $j$ is singular. Exchange $j,k$
for the second branch.

In the strict case the two inductive spans cover all coordinates,
since none selects both sites. At equality write $C_j$ for the
component of $j$ after deleting $k$, and define $C_k$ symmetrically.
In the first branch induction gives the zero hyperplane on $C_j$
tensored with the full space on the rest of $J-k$. To see that the
two spans suffice, let a functional $w$ annihilate both. On masks
avoiding $k$ it satisfies
$$
                 w_S/h_S=w_{S-C_j}/h_{S-C_j}
$$
since the signs factor across components. The other branch gives
the symmetric rule on masks avoiding $j$. Every vertex belongs to
$C_j$ or $C_k$, by following a path to the nearer endpoint.
Starting with a rule that applies to $S$, then using the other,
reduces the ratio to $w_\varnothing$. Thus the only annihilator
up to scale is the signed sum. This proves the scalar claim.

Return to the original graph with $U$ nonempty. It suffices to
handle singular passes. At a strict pass increase the exterior
coherences proportionally until reaching a first singularity and
then dephase back. A positive pass cannot reach a unit coherence
on a vertex with a neighbour, by the two-site test.

Take any sequence of singular passes tending to the old thresholds.
Pass to a subsequence on which the activities converge to $y$ in
$[\delta,1]^U$. All restrictions of $P^*$ pass there and the full
sum vanishes. In the rescaled coordinates above the original
operator now tends to the vector (1) with $b_{P^*}(U-S)$ replaced
by $y_S$. As before we can discard inadmissible coordinates.

For each $F$ apply the scalar claim on $A_F$, which is a strict
restriction if $F$ is nonempty. Lift each summand on its admissible
support as before. For $F$ empty the summand has zero evaluation.
Otherwise an old factor in $F$ ensures zero evaluation regardless
of the summand. Use the one-site sections with tops $w_{ij}$
near $v_i^0$ restricted to the affine slices
$$
          \ell_{i,N_{ij}}(w_{ij})=\ell_{i,N_{ij}}(v_i^0).
$$
These slices still span $E_i$ since their right sides are nonzero.
They make the omitted-contact multiplier exactly one in the limit,
independently of the support of the summand. Consequently the
limiting lift at $S$ simply tensors its scalar coefficient with
the tops for contacts of $S$ and with the chosen factors on $F$.

Choose finite spanning variations averaging to the original tops
and old factors with strictly positive weights. Use every combination
for every summand, so for any fixed choice we have the entire
scalar span under this common lift. For $F$ empty that span
contains $I-h_SK_S$ for every nonempty admissible $S$. For $F$
nonempty it contains each individual coordinate on $A_F$.
Varying the tensor factors gives the full span after discarding
the scalar identity coordinate. The same finite-dimensional
interior argument proves the conclusion along the subsequence.
A sequence of failures would contradict this, giving uniformity
for each fixed $\delta$.

## Formalization

Written proof without Lean formalization. The
[integer check](multiple_threshold_check.py) compares descending
elimination with (3), tests the strictness criterion and checks
coverage of every required coordinate. It uses every exterior
edge set with colour sizes $(1,2),(2,2),(2,3)$ and respectively
three, two and two old components, trying every incidence pattern
that makes the union connected. It checks the scalar calculation,
independently of the product-state projection arguments.

```sh
python3 -B Applications/QuantumChannels/algorithms/multiple_threshold_check.py
```

The run gives 49,742 connected cases, 1,217,000 weights and
1,167,258 covered coordinates. A separate test uses all 586 connected
four-site graphs with pair factors in $\{-1,0,1\}$ and at least
one conflict. At a rational singular point on each graph it
checks all 1,344 conflict splits. It verifies the two branches,
the mixture identity and the dimension of the combined span
by rational elimination. This scalar test also includes graphs
whose ordinary edges are not bipartite.
