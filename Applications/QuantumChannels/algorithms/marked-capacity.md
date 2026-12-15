# Full-separability thresholds multiply at a shared qubit

How large could the gap in the unrestricted conjecture be?
Hold all coherences but one fixed and compare the largest values
of that last coherence allowed by colour PPT and by full separability.
If the thresholds ever differ, their ratio can grow exponentially
even when deleting two sites leaves identical pieces of bounded size.

The key is an exact rule for the full-separability threshold itself.
It applies to arbitrary Hermitian operators, including ones with
correlations and without graph symmetry.

A [long path](remote-threshold.md) converts any failure into
an additive threshold gap arbitrarily close to one, with bounded
degree along each sequence. With [several shared qubits](hubcost.md)
a variational formula gives the exponential rates of full separability.

## Joining two operators

Mark one qubit in each of two disjoint systems. Let $A_{pq}$ and
$B_{pq}$ be the four blocks at their marks in the computational
basis. Write $\Delta_s$ for multiplying the two off-diagonal
blocks by $s$ and leaving both diagonal blocks unchanged.
Write $J(A,B)$ for the operator with blocks $A_{pq}\otimes B_{pq}$
at a single common qubit. The local map taking $00,11$ to $0,1$
and killing $01,10$ implements this join. In particular joining
fully separable operators gives a fully separable operator.
All cones here are unnormalized.

Suppose $\Delta_s B$ is fully separable for some $s>0$ and $B$
has a nonzero off-diagonal block. Put
$$
 c(B)=\max\{s\ge0:\Delta_s B\text{ is fully separable}\}.
$$
The feasible set is a closed interval from zero by local dephasing
and closedness. Positivity bounds $s$ by a two-by-two minor.

**Theorem.** For every Hermitian $A$,
$$
       J(A,B)\text{ is fully separable}\quad\Longleftrightarrow\quad
       \Delta_{1/c(B)} A\text{ is fully separable}.              \tag{1}
$$
In particular when both capacities are defined,
$c(J(A,B))=c(A)c(B)$.

**Proof.** Put $c=c(B)$. Since
$J(A,B)=J(\Delta_{1/c}A,\Delta_c B)$, one implication follows
from the joining map. It remains to remove a fully separable
factor $C=\Delta_c B$ at its exact boundary.

For every $\epsilon>0$, separate $\Delta_{1+\epsilon}C$ from
the fully separable cone by a Hermitian functional $W$ nonnegative
on that cone and strictly negative at the indicated operator.
Define a map on operators $Y$ on the joined system by keeping
the mark and taking partial traces over the other sites $C^\circ$ of $C$,
$$
 (\mathcal R_W Y)_{pq}
   =(-1)^{p+q}\operatorname{Tr}_{C^\circ}
                \big[(I\otimes W_{qp})Y_{pq}\big].             \tag{2}
$$
It preserves full separability. For a product on the erased sites
the contraction of $W$ against those factors is a positive
two-by-two matrix, by testing all one-qubit states at the mark.
Transpose it, conjugate by $Z$ and multiply entrywise with the
input at the mark. The result is positive by the Schur product
theorem and the other product factors stay unchanged.

Let $M_{pq}=\operatorname{Tr}(W_{qp}C_{pq})$. This Hermitian
matrix is positive semidefinite, since testing $W$ on $C$ after
arbitrary diagonal filtering at the mark gives its quadratic form.
The strict separation says
$$
              M_{00}+M_{11}+2(1+\epsilon)\Re M_{01}<0 .
$$
Thus the trace is positive. Normalize it to two. Now
$1/(1+\epsilon)<-\Re M_{01}\le |M_{01}|
\le\sqrt{M_{00}M_{11}}\le1$. As $\epsilon$ tends to zero both
diagonal entries tend to one and $M_{01}$ tends to minus one.
Consequently $\mathcal R_W J(X,C)$ tends to $X$ for every fixed
$X$, block by block. Closedness gives the reverse implication
with $X=\Delta_{1/c}A$. No common limiting functional is needed.
Applying (1) to $\Delta_s A$ proves multiplication. $\square$

## The size of a possible counterexample

For an independently dephased graph state use the unnormalized
operator $V=\prod_i(I+t_iK_i)$ with marked coherence set to one.
Scaling the marked off-diagonal blocks sets that coherence to $s$.
Joining the operators gives the corresponding graph operator
because the computational flips agree at the mark and their graph
phases multiply. Thus $c(V)$ is the full-separability threshold.

At a strict colour pass on the deletion $H$ with neighbourhood
$N$ of the mark, the colour-PPT threshold is
$$
                           p=Z_H/Z_H(N),                       \tag{3}
$$
where $Z_H(N)$ reverses the signs at $N$. Indeed the all-minus
sum is $Z_H-s Z_H(N)$ and is the first to vanish by the
[sign test](signed-log.md). Both numerator and denominator
multiply across disjoint pieces, giving multiplication of $p$.

**Corollary.** If the unrestricted global conjecture fails,
there are constants $0<c<p<1$ and a fixed connected graph $H$
with fixed positive coherences such that for every $k\ge2$ the
following hold.

* On $k$ identical copies of $H$ attached in the same way to
  one mark, the full-separability and colour-PPT thresholds at
  the mark are exactly $c^k,p^k$.
* There are two-connected examples on $k|H|+2$ vertices with
  strictly positive coherences off the mark, where the colour-PPT
  threshold is at least $p^k/2$ and the full-separability threshold
  is at most $c^k$. Removing two sites leaves the $k$ identical
  copies. The deletion of the mark alone is fully separable.

**Proof.** Take a smallest counterexample. It has positive
coherences by conditioning on dephased sites. It is two-connected
by the [one-site join](local-separability.md). Explicitly, at
an articulation the bound (3) is a product. Assign the local
thresholds to the pieces, join their full preparations by minimality
and dephase back. Disconnected components factor. A single edge
already satisfies the assertion.

Choose any mark. Its deletion $H$ is connected and strictly
passing by strict deletion. Its state is interior to the fully
separable cone. Indeed slightly increase all its coherences
together while keeping a pass, use minimality and dephase back.
Complete dephasing at every site occurs with positive weight
and gives identity, an interior point since the one-qubit Pauli
eigenprojectors span and sum to a multiple of identity.
At marked coherence zero the two computational blocks are
this interior state and a local conjugate. Both dominate a
positive multiple of identity in the separable order, so the
enlarged operator is interior as well. Thus $c>0$.
Failure gives $c<p$, and $p<1$ by strict sign increase.
The first assertion follows by multiplication.

Add a second mark with the same neighbours in each copy.
The graph remains connected after deleting either mark. After
deleting a site in a copy, each surviving component of that
copy still reaches the original mark by two-connectivity of
the starting graph. Another copy links the two marks.
Give the new site coherence $u$ with $0<u<c^k/2$.
The deletion of the original mark is interior to the fully
separable cone, by interpolating between zero and $c^k$ at the
new mark. At zero we have the same identity argument as before.
In particular the threshold at the original mark is positive.

For original coherence $s$ the all-minus polynomial is a positive
factor times $1+su-(s+u)/p^k$. The two marks have identical
neighbourhoods, so selecting both cancels the sign changes.
By (3) the new colour-PPT threshold is
$(p^k-u)/(1-p^k u)>p^k/2$. On the other hand we can merge the
marks by keeping equal $X$ signs on the two sites. Explicitly apply the map $|a,b\rangle\mapsto
2^{-1/2}|a\oplus b\rangle$ in the computational basis.
The graph phases depend only on this parity. On the two input
qubits before the gates the map therefore produces coherence $(s+u)/(1+su)$. It takes product inputs to products
up to scale because it returns one qubit. Thus separability
requires $(s+u)/(1+su)\le c^k$, giving even the upper bound
$(c^k-u)/(1-c^k u)$. $\square$

Consequently a subexponential bound on the threshold ratio on
just the second family, for each fixed piece and contacts,
would settle the unrestricted global conjecture. It suffices to
take $u=2^{-k^2}$ for all sufficiently large $k$, independently
of the unknown $c$. This uses the true full-separability
threshold, allowing arbitrary axes. The [transverse price](transverse-price.md)
and its [chain limit](chain-limit.md) instead concern the extra
requirements of a particular Pauli induction.

## Returning to one temperature without changing any cycle

There is a different consequence for the temperature restriction.
The [repeated-vertex argument](cut-ppt.md) removes that restriction
across all graphs. Here we can preserve every nontrivial block.

First consider a leaf with coherence $y<1$ next to a parent with
coherence $x$. Put $r(y)=(1+y)/(1-y)$. The leaf edge by itself
has full-separability threshold $1/r(y)$ at its parent, by the
two-site calculation. Apply (1) with the marked edge at coherence
one on its parent. Removing the leaf and setting the parent to
$x r(y)$ preserves the full-separability decision exactly.
It also preserves the colour-PPT decision. The all-minus
polynomial factors by $1-y$ after the substitution, as do all
induced all-minus tests retaining both sites. The tests deleting
the leaf use a smaller parent coherence. A value above one
fails both tests.

The same leaf equivalence holds for Pauli preparations. At the
threshold of the edge the forward join preserves Pauli products
by multiplying computational amplitudes at the two copies.
For the reverse map transpose the leaf, apply its controlled-$Z$
edge and project the leaf onto the minus $X$ word. On each
diagonal block of the threshold edge the multiplier is $1-y$.
On each off-diagonal block it is $(1+y)/r(y)=1-y$.
This inverse up to scale uses only a Clifford gate and postselected
Pauli measurement after transposition. On two Pauli projectors the
one-qubit output is therefore zero or a multiple of a Pauli
projector, as in the [piece removal](transverse-price.md) argument.

For example attach a right leaf to a left site of the
[thermal budget example](thermal-budget.md), reducing the old
parent coherence by the factor $1/r(y)$. Any withdrawal $B(x)$
on the old right side lifts to $(1+yw)B(x)$ with $w$ the leaf
sign. Indeed the withdrawal never selects the parent, so only
the diagonal blocks of the edge enter its join. The two
directions above preserve feasibility exactly. Iterating gives
the same three competing demands on arbitrarily large connected
graphs with independent noise. These demands scale with the leaf
factors and need not be proportional to the enlarged budget.

**Theorem.** Fix a graph $G$ and $0<\tau\le1/16$. To prove the
global implication on $G$ for all $t_i\in[2\tau,1]$ it suffices
to prove it at common coherence $\tau$ after attaching one tree
to each vertex by a single edge. Each tree consists of a path
with leaves attached to its vertices. For fixed $\tau$, degrees
in the trees are bounded independently of the accuracy required.
No cycle changes and each old degree increases by just one.

**Proof.** Write
$$
 M=\left\lceil\frac{\log(1/\tau)}{\log r(\tau)}\right\rceil,
 \qquad I=[2\tau,4\tau],\qquad
 F_m(u)=\tau\,r(\tau)^m r(u).
$$
This is the effective coherence at a path vertex with $m$ leaves
and continuing child of effective coherence $u$. Every
$y\in[2\tau,1)$ can be written $F_m(u)$ with $0\le m\le M$
and $u\in I$. Indeed $r(2\tau)<2$ and
$r(2\tau)r(\tau)\le r(4\tau)$. The successive image intervals
overlap and reach one. The same argument covers
$y=(t_i-\tau)/(t_i+\tau)$ since $y\ge1/3$.

Choose a representation of this $y$ and then represent its
continuing child recursively $k$ more times. Replace the final
argument in $I$ by zero, meaning no further child. Every
approximation is from below. On the interval from zero to each
exact argument, the derivative
$F_m'(u)=2F_m(u)/(1-u^2)$ is at most $8/15$ when the exact
output is in $I$, and at most $32/15$ at the outer step.
Thus the error in $y$ is at most $4\tau(32/15)(8/15)^k$.
After removal the old site has coherence approximating
$\tau r(y)=t_i$ from below. Since the last derivative is at most
$(1+\tau)^2/(2\tau)$, its error is at most $5(8/15)^k$.
The tree uses at most $(k+1)(M+1)$ new sites.

If the requested input passes, so do the lower approximations
by dephasing. Restoring every leaf gives a passing uniform input.
Under the hypothesis it is fully separable, so exact elimination
gives a fully separable approximation on the original graph.
Take the limit in the closed cone. $\square$

For the unrestricted global question one may therefore use
any sequence of common coherences tending to zero. Choose one
level below half the least positive coherence in the instance.
Zero sites can be removed and restored by conditioning.
The reduction makes no assertion about the size of an open
neighbourhood at the limiting input.

## Formalization

Written proofs without Lean verification. Run `python3 -B marked_capacity_check.py`
in this directory for rational checks of 256 product thresholds,
16 twin thresholds, 64 parity projections, 52 edge blocks and
510 tree approximations.
The [tree constructor](marked_capacity.py) uses rational arithmetic.
