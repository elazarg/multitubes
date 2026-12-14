# Recovering a thermal threshold from integer tables

The squarefree reduction asks for a product preparation of one
integer operator per graph. Could it be asking for too much?
There is a version with an exact converse. It still uses integers,
and the test for a fixed graph always acts on the original qubits.
The limit tests full separability. The first correction, of
order $1/k$ for $k$ copies per site, tests whether the threshold
lies in the relative interior of the separable face.

Take a connected bipartite graph $G$ with an edge. Replace vertex
$i$ by $m_i\ge1$ independent copies, joining adjacent classes
completely. Call the graph $G[m]$. Take $Q_{G[m]}$, the
[squarefree operator](squarefree.md) on that graph. Merge
each class into one qubit by sending a
computational word to its parity, with common amplitude
$2^{(1-m_i)/2}$. Denote the output by $C_m$ and divide by its
identity coefficient to get $D_m$. The merge preserves full
separability since each class gives just one output factor.
In the other direction an entangled $D_m$ certifies an entangled
squarefree operator on the larger graph.

Write $V$ for the vertex set. Use the stabilizers
$K_i=X_i Z_{N(i)}$, the signs
$h_S=(-1)^{|S|+e(S)}$ and the functional $\ell(K_S)=h_S$.
Let $\mathcal F$ be the compact convex set of fully separable
graph-diagonal tables with identity coefficient one and $\ell=0$.
Distances use Euclidean stabilizer coordinates. A positive threshold
means $V(t)=\prod_i(I+t_i K_i)$ with all $t_i>0$, passing the
colour test with $Z_G(t)=\ell(V(t))=0$.

The global implication asks whether positivity under partial
transpose on one colour implies full separability for every
independently dephased input.

**Theorem.** The following equivalences hold with the tests
quantified over every such graph $G$.

* The unrestricted global implication holds if and only if
  for each positive integer vector $b$,
  $\liminf_{k\to\infty}\operatorname{dist}(D_{kb},\mathcal F)=0$.
  In fact it suffices to use $b=\mathbf1$ throughout.
* The global implication together with relative interior in
  $\mathcal F$ at every positive threshold holds if and only if
  for every $\delta>0$, all sufficiently large $m$ with
  $\min_i m_i\ge\delta\sum_i m_i$ have $D_m\in\mathcal F$.
  Equivalently one may allow distance $o(1/\sum_i m_i)$ on
  these sets.

In particular a global failure would force entangled squarefree
operators on every sufficiently large uniform enlargement of
one fixed graph. A failure of relative interior alone would also
force entangled squarefree operators, with possibly unequal
class sizes. These conclusions concern correlated noise on the
enlargements. The theorem does not assume a converse to merging.

**Proof.** We first compute the tables, then identify the limit
and the direction of approach.

## The integer calculation

Write $x^m=\prod_i x_i^{m_i}$, $m!=\prod_i m_i!$ and put
$$
 P_G(x)=\sum_S h_S\prod_{i\in S}\sinh x_i
                     \prod_{i\notin S}\cosh x_i,\qquad
 C_m=m![x^m]\frac{\exp(\sum_i x_i K_i)}{P_G(x)} .             \tag{1}
$$
Indeed the sign of a selection on the enlarged graph is $h_S$
for its vector of class parities $S$. Its stabilizer becomes
$K_S$ under the merge. A flip toggles the class parity and
the product of all $Z$ matrices in a class reads that parity.
The normalized map times its adjoint is identity. Grouping
labelled subsets by their counts gives exponential generating
functions, since choosing a subset in each class contributes
the product of binomial coefficients. This gives (1) by the
squarefree quotient formula.

Every $D_m$ lies in the original simplex. For the coefficient
list $p_S$ of $C_m$, the weight
$\sum_{U\subseteq V-T}h_U p_{T\cup U}$ is
$$
      m![x^m]\left(\prod_{i\in T}\sinh x_i\right)
                                  \frac{P_{G-T}(x)}{P_G(x)} .
$$
It is nonnegative. In $-\log P_G$ the coefficient at any nonzero
multi-index $a$, multiplied by $a!$, is the full squarefree
coefficient of the negative logarithm on the corresponding
labelled copies, omitting absent classes. Thus it is positive
exactly when that graph is connected by the [signed logarithm](signed-log.md).
Taking the log ratio retains just the terms meeting $T$.
The empty weight is zero, so $\ell(D_m)=0$. Positivity of the
identity coefficient follows already from the empty selection
of the enlarged operator.

## Where the class proportions point

Set $x_i=\operatorname{arctanh} t_i$ at a positive threshold.
The coordinates are finite by the edge test. In logarithmic
coordinates $u_i=\log x_i$ take the outward normal to the
passing region, proportional to $-\nabla_u P_G(e^u)$ and
normalized to sum one. Call it $\alpha(x)$. Every entry is
positive by strict deletion.

We show that this gives a continuous bijection with continuous
inverse between positive thresholds and the open probability
simplex. Mark a vertex $f$, put $B=G-f$, $N=N_G(f)$ and
write $x'$ for the unmarked variables. Then
$$
 P_G=e^{-x_f}P_B(1-q),\qquad
 q(x)=\tfrac12(e^{2x_f}-1)(R(x')-1),\qquad
 R(x')=P_B(-_N x')/P_B(x').                                 \tag{2}
$$
Here $-_N$ reverses signs on $N$. The identity follows by
separating selections containing $f$. The log of $R$ retains
twice the terms odd on $N$ in $-\log P_B$. All the series in
this argument for $B$ converge absolutely on a slightly larger
closed polydisc at a strict pass. Indeed along a slightly
enlarged positive ray the logarithm is analytic up through
the indicated radii by strict passing and monotonicity.
A series with nonnegative coefficients cannot have a finite
radius and be analytic at its positive endpoint. To see this,
take all derivatives from below by monotone convergence and
expand at the endpoint. Summing the resulting nonnegative
series a little farther gives a contradiction. Exponentiating
the logarithm also excludes zeros of $P_B$ on the polydisc.

In particular $q$ has nonnegative coefficients, and $q(x)=1$
at the threshold. Its exponent vectors span affinely the full
space. Varying the positive power at $f$ gives that direction.
On $B$ take a singleton at any neighbour of $f$, then the
successive initial segments of a shortest path from $N$ to
any other vertex. Each meets $N$ once and is connected, so
each occurs in $\log R$ and hence in $R-1$. Taking differences
gives the other directions, using also twice the singleton
in $R-1$. As a result the closed polydisc at $x$ has just
one zero of $P_G$. Equality $q=1$ forces every monomial to
have its full positive value and the differences just used
generate the integer lattice.

The Hessian of $\log q(e^u)$ is the covariance of the exponent
vectors with weights proportional to their monomials, hence
positive definite. Write the surface locally as
$u_f=g(u')$, so $H=-g''(u')$ is positive definite by implicit
differentiation. In particular
$\nabla g=-\alpha'/\alpha_f$.
The passing region in $u$ is convex by the same logarithm
argument for $G$. Its strict interior is the convergence region
with a little room to spare, by exponentiation and continuity
from the origin, and Hölder's inequality gives convexity.
For any positive probability vector $\alpha$, maximizing
$\alpha\cdot u$ gives a finite maximizer. Indeed on every edge
$(e^{2x_i}-1)(e^{2x_j}-1)\le2$. If the largest $x_i$ tends to
infinity, a neighbour is exponentially small in that maximum.
If the maximum stays bounded and a coordinate tends to zero,
the objective again tends to minus infinity. The maximizer
lies at a positive threshold and strict curvature makes it
unique. Conversely, every positive threshold maximizes the
objective for its own normal by convexity. The same bounds are uniform on compact sets of positive
directions, giving continuity of the inverse.

## The first correction

For $m/\sum_i m_i\to\alpha(x)$ we claim
$$
                         D_m\longrightarrow V(t).             \tag{3}
$$
There is a more precise statement at a stationary point. Let
$W$ be a linear functional and let $w(u')$ denote its value
on $V(\tanh x)$ along the threshold $u_f=g(u')$. If $w=0$
and $\nabla w=0$ there, then for
$m_f=k$, $m'=k\alpha'/\alpha_f+O(1)$,
$$
               W(D_m)=-\frac{\operatorname{tr}(H^{-1}w'')}{2k}
                              +o(k^{-1}).                     \tag{4}
$$

Here are details of the coefficient estimate. Use the Cauchy
integral on the unmarked circles $x'_j e^{i\theta_j}$ and first
extract the power $k$ at $f$. Near $\theta=0$ the simple pole
is at $\rho=\exp g(u'+i\theta)$, using the analytic continuation
of the implicit solution. For numerator $A$ in (1), moving the
$f$ circle past this pole gives
$$
          \rho^{-k}\frac{-A}{\rho\,\partial_f P_G}
$$
evaluated at the pole, plus an exponentially smaller error
relative to $x_f^{-k}$. Indeed at zero angle one can take a
slightly larger circle enclosing just that pole, and retain
the circle on a small closed patch. Off the patch a possibly
smaller enlargement encloses no poles by uniqueness and
compactness. The initial small circle is allowed uniformly
by (2). Common factorials and powers of the radii cancel in
the quotient with the identity coefficient.

For bounded rounding errors the remaining exponential is
$$
 \exp\big(-k(g(u'+i\theta)-g(u'))-i m'\cdot\theta\big).
$$
After $\theta=v/\sqrt{k}$ it tends to
$\exp(-v^\top H v/2)$ and is bounded on the patch by
$\exp(-c\|v\|^2)$ for some $c>0$. The identity amplitude at
zero is strictly positive. The ratio of amplitudes at the pole
is exactly $V(\tanh x)$ there, by factoring out the hyperbolic
cosines in (1). This proves (3) for bounded rounding.
For arbitrary converging directions take the radii for the
actual directions $m/\sum_i m_i$. They converge to the same
point, and the circle choices, Taylor bounds and Gaussian
domination persist on a neighbourhood by compactness and
strict curvature. This proves (3) as stated.

For (4) keep the limiting radii. The ratio of amplitudes after
application of $W$ is $w(u'+i\theta)$. Multiplying by $k$
gives the limit $-v^\top w''v/2$, bounded in modulus by a
constant times $\|v\|^2$ on the scaled patch. Integrating
against the normalized Gaussian gives (4). The minus sign is
essential. The displacement in the coefficient integral is
imaginary.

## Two consequences for the conjecture

If the global implication holds, (3) gives the distance test.
Conversely the test for all $b$ gives separability at every
positive threshold by closedness, density of rational directions
and continuity. Uniform counts suffice since one can first
replace $G$ by $G[b]$, then merge its outputs class by class.
The two parity maps compose exactly, including their normalization.
For fixed $b$ this second merge is a fixed linear map. On
$D_{k\mathbf1}$ for $G[b]$ the output identity coefficient
is at least one since identity maps to identity and all
stabilizer coefficients are nonnegative. Thus approximation by
separable tables survives renormalization. In particular the
limit of $D_{kb}$ is separable, and is in $\mathcal F$ since
its all-minus value vanishes.
All remaining passing inputs follow by conditioning on zero
sites, factoring components and dephasing back from thresholds.

If the joint assertion holds, (3) and compactness of the allowed
directions give eventual membership in $\mathcal F$. Indeed every
limit is interior relative to the two fixed affine constraints,
which all the approximants satisfy. These constraints give the
affine hull since the tables $I-h_S K_S$ for nonempty $S$
are affinely independent members. Conversely suppose the
joint assertion fails and choose a smallest failing graph.
The [stationary argument](stationary-edges.md) gives a positive
threshold and $W$ nonnegative on $\mathcal F$ with $w=0$ at
its minimum on the threshold surface. Its Hessian there is
positive semidefinite and nonzero. In fact when two coherences
are multiplied by $a,b$, keeping all others fixed, that argument
gives $Z_G-W(V)=b_{ij}(1-a)(1-b)$ with $b_{ij}>0$. On the
threshold curve through $(1,1)$ the two derivatives have
opposite signs, giving strictly positive second derivative of
$W(V)$ along the curve. Thus (4) gives a negative value of
order $1/k$ for every sufficiently large $k$ with rounded
counts. By the norm inequality the distance from $\mathcal F$
is at least a positive constant times $1/k$. This excludes
even the stated approximate test. $\square$

## Why mixtures of independent inputs fall short

Let $\mathcal I$ be the convex hull of the passing independent
tables on $G$, with identity coefficient one. A preparation
of the large integer tables cannot in general use just these
inputs, even if we allow a different mixture at each size.

**Theorem.** Every positive threshold $V(t)$ is exposed in
$\mathcal I$. For the rounded counts of (4),
$$
             \operatorname{dist}(D_m,\mathcal I)=\Theta(1/k).
$$
In particular the merged tables eventually lie outside this
convex hull on every positive threshold direction.

**Proof.** For an input $v$ put $Z=Z_G(v)$,
$A_i=Z_{G-i}(v)$ and $B_i=Z_{G-i}(-_{N(i)}v)$.
Thus $Z=A_i-v_i B_i$, and both $Z,B_i$ are nonnegative
on passing inputs by the sign test and deletion. Consider
$$
 L(v)= Z+\sum_i\big((v_i-t_i)(A_i-t_i B_i)+t_i Z\big)
     = (1+\sum_i v_i)Z+\sum_i(v_i-t_i)^2 B_i .
$$
The first expression is multiaffine and so defines a linear
functional of the table. The second proves nonnegativity.
At $t$ all $B_i>0$. Thus $L$ vanishes there with positive
definite Hessian along the threshold.

For exposure we must also account for zero sites. At any other
zero of $L$ we claim all $B_i=0$. Discard the sites of zero
coherence. At least one remaining component is singular.
If two are singular, deleting any active site leaves another
singular component whose signs are unchanged in $B_i$.
A zero site has $B_i=0$ by $L=0$ and $t_i>0$.
If just one is singular and a zero site touches it, reversing
the signs at that site's neighbours makes the singular factor
strictly positive by uniqueness of its zero label. All other
factors are strict, contradicting $B_i=0$ at the zero site.
This includes a singular singleton. By connectivity, in the
remaining case all sites are active and $v=t$.

Choose the multiaffine function
$$
 J(v)=1-B_1(v)/B_1(t)+\sum_i c_i(v_i-t_i)B_i(v)
$$
with $c_i$ making its full gradient vanish at $t$. This is
possible since the added gradients are $B_i(t)$ times the
coordinate vectors. It vanishes at $t$ and equals one at
all other zeros of $L$. Hence $L+\epsilon J$ exposes $V(t)$
for sufficiently small $\epsilon>0$. Near $t$, $L$ bounds
a positive multiple of $\|v-t\|^2$ and $J$ is of that order
or smaller. Near the remaining zeros $J$ is positive, and on
the compact remainder $L$ has positive minimum.

Apply (4) to $L$. Strict curvature gives the lower distance
bound. For the upper bound the integral estimate gives
$D_m=V(t)+O(1/k)$. Explicitly, subtract the limiting value
times the identity amplitude in each coordinate. The remaining
amplitude has a linear part in $\theta$ and error $O(\|\theta\|^2)$.
The linear part integrates to zero against the centred Gaussian
on a symmetric patch. The difference of the scaled exponential
from that Gaussian is bounded by
$C k^{-1/2}(\|v\|+\|v\|^3)\exp(-c\|v\|^2)$ by Taylor expansion
of the exponent and integration along the segment between
the two exponents. Multiplying by the linear part gives the
claimed order after division by the identity integral. $\square$

**Corollary.** For arbitrary counts with even one $m_i=1$,
$D_m$ already lies outside $\mathcal I$.

**Proof.** Mark such an $i$ and take just
$(v_i-a)(A_i-a B_i)+a Z$ from the nonnegative terms above,
with $0<a<1$. In (1) the term $a Z$ contributes zero.
The quotient for the other term is
$$
      (\sinh x_i-a\cosh x_i)\frac{1-aR}{\cosh x_i-R\sinh x_i}.
$$
Its linear coefficient in $x_i$ is $(1-aR)^2$.
The coefficient of $(x')^{m'}$ in $R$ is strictly positive.
On the labelled copies of $B$ every component meets a copy
of $N$. Partition the copies by a forest rooted at all those
contacts, with one root in each tree. Each tree supplies a
strictly positive term of $\log R$ since its contact count
is odd. Exponentiation gives the claim. Thus the coefficient
in $(1-aR)^2$ is negative for sufficiently small positive $a$.
$\square$

## An edge shows the scale

On one edge put $r=\sqrt2-1$ and $s=\operatorname{arctanh} r$.
Take equal counts $k$ and let $W$ add the two singleton
coefficients and subtract $2r$ times the identity coefficient.
This functional has a minimum zero on the independent threshold
curve. It can take negative values on separable tables, so it
is only a check of the correction. The boundary in the $x$
variables is $x_1=\tfrac12\log\coth x_2$. Differentiating
gives $H=2-2\sqrt2\,s$ and
$$
        -kW(D_{(k,k)})\longrightarrow
         \frac{s^2(1-r^2)(2\sqrt2-4r)}{2H}
                    =0.1250667\ldots .
$$
At $k=512$ the left side lies strictly between $0.12503$ and
$0.12504$. Thus even on an edge the merged tables approach
the threshold from outside the convex hull of independent
thresholds.

A [finite simplex](threshold-window.md) gives an exact test
at one threshold. It detects failure of relative interior at
that point without assuming minimality.

## Formalization

Written proof without Lean verification. The [integer algorithm](merged_copies.py)
uses the reciprocal convolution on counts. Its separate edge
recurrence expands $1/(1-q)$ in (2), using
$q=(e^{2x_1}-1)(e^{2x_2}-1)/2$.
The [direct check](merged_copies_check.py) compares 426 labelled
enlargements with the count algorithm, tests 9,564 simplex weights
and 491 one-copy separations from the independent hull, and checks
the edge bracket by integer arithmetic.

Run `python3 -B merged_copies_check.py` in this directory.
