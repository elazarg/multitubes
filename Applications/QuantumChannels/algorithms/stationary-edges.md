# One functional must detect every edge

Consider the [joint assertion](nested-thresholds.md) for independent
dephasing on connected bipartite graphs. It asks for full
separability at every colour-PPT input and relative interior in
the separable diagonal cone of zero all-minus value at every
positive singular pass. Suppose it fails, and take a smallest
failing graph. Can we test a single edge of our choice?

Write $V_B=\prod_{k\in B}(I+t_k K_k)$ with the generators of the
ambient graph $G$. Put $V=V_G$, $\ell(K_S)=(-1)^{|S|+e(S)}$,
$Z_B=\ell(V_B)$, $Z=Z_G$. Write $Z_B(C)$ for reversal of
the signs at $C$. All separable cones below use arbitrary
one-qubit axes.

At a positive singular pass, fix an edge $ij$. Write $H=G-\{i,j\}$,
$A=N_H(i)$ and $D=N_H(j)$. Put
$$
 d=Z_H,\qquad a=Z_H(A)/d,\qquad c=Z_H(D)/d,\qquad
 k=Z_H(A\cup D)/d .
$$
These numbers are positive by strict deletion. The contact sets
are disjoint by bipartiteness. The terms selecting $i$, $j$ or
both in $Z/d$ all enter with a minus. Hence
$$
 x=t_i a,\qquad y=t_j c,\qquad z=t_i t_j k,\qquad x+y+z=1.
$$
This gives a convex decomposition into three tables of zero
all-minus value,
$$
 \begin{aligned}
 S_i&=V_H(I+K_i/a), & S_j&=V_H(I+K_j/c),\\
 T_{ij}&=V_H(I+K_iK_j/k), & V&=x S_i+y S_j+z T_{ij}.
 \end{aligned}
 \tag{1}
$$
The first two are ordinary thresholds with one endpoint erased.
The third retains the joint selection of the endpoints and
erases both single selections. We call it the paired term.

**Theorem.** On a smallest graph failing the joint assertion
there is a positive singular pass and a common nonzero linear
functional $W$ on $\ker\ell$, nonnegative on its fully separable
tables, with $W(V)=0$. There are distinct Euclidean points $p_i$
such that, writing $d_i=Z_{G-i}$ and
$b_{ij}=d_i d_j\|p_i-p_j\|^2$, we have
$0<b_{ij}\le Z_{G-\{i,j\}}$ for all distinct sites. On every edge,
$$
 x W(S_i)=b_{ij}(1-x),\quad
 y W(S_j)=b_{ij}(1-y),\quad
 z W(T_{ij})=-b_{ij}(1+z).
 \tag{2}
$$

Thus even $x S_i+z T_{ij}$ and $y S_j+z T_{ij}$ are entangled,
since their values are $-b_{ij}(1-y)$ and $-b_{ij}(1-x)$.
It suffices to prepare either sum on one edge at each candidate
point. The test below removes the endpoint coherences from the
operator to be prepared. They only choose the orientation.

## Finding a minimum

By the [joining argument](local-separability.md#joining-at-one-site)
the graph is two-connected. Some positive singular pass fails.
Indeed zero sites reduce to smaller graphs by conditioning on
computational bits, and one may increase all positive coherences
proportionally to the first threshold and dephase back.

We need a consequence of minimality. On every proper induced
subgraph $B$ at any passing input,
$$
                       V_B-Z_B I
$$
is separable in $\ker\ell$. On a connected $B$ with all
coherences positive it is interior there in the coordinates of
$B$. To see this, induct on order, starting with the empty
difference zero. Zero sites can be dropped. For disconnected
graphs expand each component as its difference plus its
nonnegative scalar times identity. The term with no difference
cancels, and every other term has zero evaluation and is
separable. For a connected positive singular input use the
joint assertion. At a strict pass, increase one coherence until
the first zero. The singleton test ensures a zero by
coherence one. Interpolate the difference between zero coherence and
this threshold by multiaffinity. The threshold enters with
positive weight and supplies interiority. Dressing by ambient
generators preserves separability by conditioning.

The separable cone in $\ker\ell$ spans that hyperplane. For
each nonempty $S$, the table $I-\ell(K_S) K_S$ is diagonal
in a product basis, and these tables form a basis. Separate
a failing singular table from the interior of this closed cone
in $\ker\ell$. This gives a
nonzero functional nonnegative on that cone and nonpositive
at the table. Extend it by $W(I)=0$. Its minimum $m$ on all
singular passes is attained by compactness and is nonpositive.
At passes with zero sites the difference argument gives
nonnegativity, so a minimum occurs at a positive point $t$
(use the original failure if $m=0$). Subtract
$m(\pi_\varnothing-\ell)$ from $W$, where $\pi_\varnothing$
extracts the identity coefficient. This preserves $W(I)=0$
and nonnegativity on the cone, makes the minimum zero and
keeps the restriction nonzero. For $m<0$ the added functional
is strictly positive on nonzero separable tables in the hyperplane.

For each $i$, $W$ restricts nontrivially to the zero hyperplane
on $G-i$. Otherwise $W(I)=0$ would leave only coefficients
selecting $i$. Apply the [one-site dual calculation](weak-extension.md#one-new-site-touching-the-core)
with connected core $B=G-i$. On terms $K_i V_B$ it gives
$$
 W(K_i V_B)=\alpha Z_B(N_B(i))+\beta Z_B,
 \qquad \alpha\ge |\beta|,\quad \alpha>0 .
$$
Indeed the two off-diagonal matrix units there pair with
the old transpose at the flipped and original graph labels.
The spanning of product projectors orthogonal to the old
normal follows from connectivity and the [face dimension argument](local-separability.md).
Strict deletion and the nonempty flip make this value positive,
contradicting $W(V)=0$. Consequently $W$ is strictly positive
on every positive singular table of $G-i$, and also on $V_{G-i}$
at $t$, by interiority of the difference.

## What the second derivatives say

Near $t$ the only active constraint is $Z=0$, with
$t_i\partial_i Z=-d_i<0$. Stationarity gives
$\nabla W(V)=\lambda\nabla Z$, hence
$W(V_{G-i})=\lambda d_i$ by multiaffinity. The preceding
positivity allows us to rescale to $\lambda=1$.
Vary any two coherences by factors $u,v$, leaving the others
fixed. The value and both first derivatives of $Z-W(V)$
vanish at $(1,1)$, so identically
$$
 Z-W(V)=b_{ij}(1-u)(1-v),\qquad
 b_{ij}=Z_H-W(V_H),\quad H=G-\{i,j\}.
 \tag{3}
$$
This gives the upper bound by the difference argument. Set
$v=0$ and increase $u$ to the threshold on $G-j$. This takes
$u>1$ by strict deletion. There $Z=0$ and $W(V)>0$, proving
$b_{ij}>0$ even for nonedges.

On the smooth hypersurface $Z=0$, the function $Z-W(V)$
has a local maximum zero. Since its ambient gradient vanishes,
its Hessian is nonpositive on the tangent space. In multiplicative
coordinates that Hessian has off-diagonal entries $b_{ij}$
and diagonal zero. Hence $D_{ij}=b_{ij}/(d_i d_j)$, $D_{ii}=0$,
satisfies $q^T Dq\le0$ whenever $\sum_i q_i=0$. Fix a site $o$.
The matrix $(D_{io}+D_{jo}-D_{ij})/2$ on the other sites is
positive semidefinite by taking $q_o=-\sum_{i\ne o}q_i$.
Its Gram vectors together with $p_o=0$ have the asserted
squared distances.

Finally, on an edge take $v=0$, $u=1/x$ in (3) to obtain
the first equality of (2). Interchanging sites gives the second
and (1) gives the third. $\square$

## A factor of four

**Corollary.** Put $\kappa=k/(ac)$. At the point in the theorem,
on every edge oriented so that $x\ge y$, the table
$$
 4ac S_i+k T_{ij}
     = V_H\big((4ac+k)I+4c K_i+K_i K_j\big)
 \tag{4}
$$
is entangled. Thus to establish the joint assertion everywhere
it suffices to prepare (4) on one such edge per candidate.
The multiplier four applies to the entire single-endpoint term
in the [oriented edge argument](oriented-edge.md).

**Proof.** In units of $b_{ij}/(xy)$ the value of $4S_i+\kappa T_{ij}$
is $4y(1-x)-(1+z)$ by (2) and $z=\kappa xy$. It is strictly
negative since $4y(1-x)\le4x(1-x)\le1$. $\square$

For the global claim alone there is also a direct way to use
both orientations. Fix one edge and suppose the two tables (4)
are separable, as are $S_i,S_j$. Their combination with
coefficients $x/(4ac),y/(4ac)$ respectively contains exactly
$x S_i+y S_j$ and has paired weight $\kappa(x+y)/4\ge z$,
since $4xy\le(x+y)^2\le x+y$. Interpolate with the same
single-endpoint sum without the paired term. Stationarity
is what lets us use just one orientation and still address
local interiority.

## A test with no choice of orientation

The preferred orientation need not be guessed. For each ordered
edge $ij$ let $L_{ij}$ be the least $L\ge0$ for which
$$
                    L ac S_i+k T_{ij}
$$
is fully separable. This number depends on the background alone
and can be bounded above by any explicit preparation. Both
directions may be used, so a directed cycle can have length two.

**Corollary.** On a smallest failing graph every $L_{ij}$ is
finite at every positive singular pass. At the point given by
the theorem, every directed cycle $C$ satisfies
$$
 L_{ij}>1\quad\text{on each edge},\qquad
             \prod_{ij\in C}(\sqrt{L_{ij}}-1)>1 .
 \tag{5}
$$
In particular two upper bounds $9$ and $9/4$ on opposite
orientations exclude a candidate, just as two bounds of $4$ do.
More generally one can certify a cycle using only bounds computed
on the respective backgrounds.

**Proof.** First establish finiteness. Regard $j$ as the new
site and $G-j$ as its connected core. The coefficients selecting
$j$ in $k T_{ij}$ are the core table $K_i V_H$. Its evaluations
on the core at the all-minus label and after reversal at the
neighbours of $j$ are respectively $-ad$ and $kd$. The second
flip includes $i$ and every site of $D$. Since $D$ is nonempty
by two-connectivity, strict sign monotonicity gives $k>a$.
Thus every nonzero functional in the one-site projection dual
has strictly positive value $d(\alpha k-\beta a)$ on the table.
It lies in the interior of the projection. Lift it to a separable
table $B$ of zero all-minus value. Now $k T_{ij}-B$ belongs to
the zero hyperplane on $G-j$, where $S_i$ is interior by
minimality. Adding enough $S_i$ absorbs the difference. Closedness
gives attainment.

The [three-site construction](tilted-columns.md) gives
the lift explicitly, with a list of charges for the core.

At the stationary point apply $W$ to an optimal preparation.
Equation (2) gives
$$
 L_{ij}\ge\frac{1+z}{y(1-x)}
          =\frac{1+d_i/d_j}{y}
          >(1+d_i/d_j)^2 .
$$
Indeed $d_i/d_j=(1-y)/(1-x)$ and $1-x=y+z>y$.
Taking square roots, subtracting one and multiplying around
the cycle cancels all the $d_i$. $\square$

One can keep the exact dependence on the background in the
two-direction test. With $u=1/L_{ij}$ and $v=1/L_{ji}$ the same
bounds give
$$
                 u+v+2\sqrt{(1+\kappa)uv}\le1.
$$
Substitute $u\le y(1-x)/(1+z)$ and $v\le x(1-y)/(1+z)$
and use $(1-x)(1-y)=(1+\kappa)xy$. In particular equal
upper bounds strictly below $2+2\sqrt{1+\kappa}$ suffice.

The [averaging lemma](physical-transfer.md#a-bound-on-any-oriented-edge)
gives a sufficient coefficient test for an upper bound on either
cost, with any subset of the background coherences fixed.

The [integer table limit](merged-copies.md) uses the strict
second derivative in (3) to detect even a failure of relative
interiority by entangled squarefree operators.

## Formalization

Written proof without Lean verification. The functional is
nonnegative on the separable part of the zero hyperplane.
The argument does not assert that a failure of interiority
would itself give an entangled independent input. See the
[parity calculation](paired-parity.md) for the paired terms.

The [rational check](paired_parity_check.py) tests (1)–(3)
on a six-site graph using a synthetic stationary functional.
It checks the identities independently of dual feasibility.
