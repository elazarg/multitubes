# A fully PPT obstruction to the marked induction

On the [parallel paths](branch-routing.md) there is one internal
vertex $b_i$ between each $x_i$ and $v$. What if several paths
share $x_i$? The first example below has eight qubits. Its marked
operator passes every partial transpose but is entangled.

**Theorem.** Take the edge $av$, vertices $x_1,\ldots,x_k$
adjacent to $a$, and disjoint sets $B_i$ of $m_i$ vertices each
adjacent just to $x_i,v$. There are no other edges. Suppose
$k\ge2$ is even and every $m_i\ge2$. At the mark $v$ the full
coefficient $C$ of [the series $\mathcal C$](odd-parity.md)
is positive under every partial transpose and is not fully
separable. Adding a leaf to the mark gives the same conclusions
for the full coefficient of $\mathcal Y$.

The graphs themselves have squarefree Pauli preparations by the
[incidence theorem](incidence-split.md). Indeed in the colour
containing $a$ only that vertex can have degree above two.
Thus the obstruction concerns how much of the diagonal one
can remove in an induction. It leaves the independent-noise
conjecture open.

## A correlation and a family of zeros

Use $A=K_a$, $P=K_v$, $W_i=K_{x_i}$ and write $U_S$ for the
product of generators at the vertices of $S\subseteq\bigcup B_i$.
The correlation to test is the expectation of
$$
 M= AP\prod_i\left(W_i\sum_{\substack{S\subseteq B_i\\|S|\ {\rm odd}}}U_S\right)
   =Y_aY_v\prod_i\left(X_{x_i}\sum_{\substack{S\subseteq B_i\\|S|\ {\rm odd}}} X_S\right).
$$
Here $X_S$ is the product of Pauli $X$ matrices. Each selection
has two $Y$ sites and an odd number of induced edges, giving the
positive sign. Every summand has coefficient one in $C$. Indeed
it comes from $P F$, and the omitted vertices form an independent
set, whose reciprocal coefficient is one. For $k=m_1=m_2=2$ the
identity coefficient is $3104$ by direct division, so the
normalized expectation is $4/3104$.

Start with the colour transpose on $N=\{a\}\cup\bigcup_i B_i$
and evaluate at the all-minus graph label. On each branch
independently switch any subset of $B_i\cup\{x_i\}$ to the
opposite side and change the graph label to plus at the
switched members of $B_i$. Require that at least one member
of $B_i$ has the same switch status as $x_i$.

All these evaluations on $C$ are zero. For the initial one,
$R F_0$ evaluates to $R$ and $P F$ to $-R$ by the colour sign
rule. Indeed the edges to $v$ reverse exactly the signs on $N$.
The first term involves only the $W_i$ and its evaluation is
unchanged under switching. In the second term strings selecting
no $x_i$ are unchanged, since each lost edge to $v$ compensates
the changed label at its other end. For a string selecting $x_i$,
toggle a fixed member of $B_i$ with matching switch status.
The coefficients agree since that member is isolated in the
omitted graph when omitted. Its edge to $x_i$ still crosses, so
the two evaluations have opposite sign. This proves the zeros.
Positivity on every cut follows from the [signed quotient
comparison](odd-parity.md#a-comparison-with-an-independent-set).

## Each product on the common zero set has zero correlation

Every pure product in a separable preparation would have to
satisfy all these zeros, since each evaluation is a squared
overlap. Suppose one has nonzero expectation on $M$. Its endpoint
$Y$ coordinates and every $X_{x_i}$ coordinate are nonzero. On
each branch the sum of products of $X$ coordinates over odd
subsets is nonzero.

As in the [overlap calculation](branch-parity.md), apply stabilizers
to avoid vanishing first amplitudes, conjugate on $N$, and use
minus the ratio of second to first amplitude. Denote the endpoint
ratios by $\alpha,\nu$ at $a,v$ and the branch ratios by $x$ at
$x_i$ and $b_j$ at its neighbours in $B_i$. Write $r,s$ for the
signs of the two computational endpoint bits. In particular
$\Re x\ne0$ and $\alpha,\nu$ are nonreal.

First keep $x_i$ unswitched. For each proper subset $T$ of $B_i$
switch just those members and put
$$
 G_s(T)=\prod_{j\notin T}(1+s b_j)\prod_{j\in T}(1-s\bar b_j).
$$
The local sum over computational bits is $G_s(T)+rxG_{-s}(T)$.
At the empty subset, $|G_+|\ne|G_-|$. Indeed dividing their
squared magnitudes by $\prod_j(1+|b_j|^2)$ gives the two products
of $1\mp X_j$ in Bloch coordinates. Their difference detects
exactly the odd sum.

We can linearly map the vector of branch overlaps indexed by
allowed switches to two coordinates of the form
$$
 s=+1:\ (1,r u_i),\qquad s=-1:\ (r w_i,1),
 \qquad u_i w_i\notin\{0,-1\}.
$$
If $G_+,G_-$ are independent vectors on proper subsets, send
them to the coordinate basis. Then $u_i=w_i=x$, which works
since $\Re x\ne0$.

To check independence, first suppose both initial entries are
nonzero. Some factor has unequal moduli $|1+b_j|,|1-b_j|$.
Switching just that member changes the modulus ratio and is
allowed since $m_i\ge2$. If one initial entry vanishes, say
$G_-$, switch all indices with $b_j=1$. This makes $G_-$
nonzero since no $b_j=-1$ was present. The choice is proper
unless every $b_j=1$. The other case is symmetric.

Thus the only exceptions have all $b_j=1$ or all $b_j=-1$.
Use $K_{x_i}$ to change the latter to the former, changing
at most the sign of the ratio at $a$ and preserving all the
tests. Take the two entries switching nothing and switching
the whole branch, including $x_i$. Dividing by $2^{m_i}$ gives
the displayed form with $u_i=\bar x,w_i=x$.

Finally, at fixed endpoint bits the branch overlaps multiply.
Apply the two-coordinate maps to the tensor of vanishing
overlaps after removing first-amplitude factors. At the entry
using second coordinates on branches $D$ and first elsewhere,
summing the endpoint bits gives
$$
 (1+(-1)^{|D|}\alpha)\prod_{i\in D}u_i+
 \nu(1-(-1)^{|D|}\alpha)\prod_{i\notin D}w_i=0 .
$$
Indeed the bit at $v$ contributes $r\nu$ when selected because
of the edge $av$, and $k$ is even. Divide by the empty-set
relation. For each singleton we obtain
$$
 u_i w_i=\left(\frac{1-\alpha}{1+\alpha}\right)^2,
$$
and for every pair the two such values multiply to one.
Their common value must be $+1$ or $-1$. The branch calculation
excludes $-1$, and $+1$ forces $\alpha=0$. This contradicts the
nonzero endpoint $Y$ coordinate.

Hence the correlation of any fully separable state satisfying
these zeros must vanish. The positive expectation on $C$ proves
entanglement. The [leaf conditioning](odd-parity.md#a-sufficient-test-at-every-size)
gives the assertion for $\mathcal Y$, since conditioning a
fully separable state on one qubit preserves full separability.

The [choice of mark](mark-choice.md) avoids these extra zero
constraints in a sufficient reduction for the unrestricted problem.

## Formalization

Written proof without Lean formalization. Run
`python3 -B shared_branches_check.py` with assertions enabled.
The [check](shared_branches_check.py) computes the coefficients
by direct division and tests 2,008 vanishing evaluations over six
graphs through fourteen vertices. It tests the correlation masks
for even branch counts, 1,212,416 eigenvalues over all cuts of
four two-branch graphs, and the branch rank argument on 3,138
tuples of Gaussian integers with unequal initial moduli.
