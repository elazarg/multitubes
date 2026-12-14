# A weak closing gate can raise the separability threshold

Take the four-site path $1$–$2$–$3$–$4$ with retained coherences
$t=(1/3,1/4,1/6,1/3)$. Multiply every coherence by a common $s$.
For controlled-Z gates the largest $s$ allowing full separability
is one. Change the edge angles from $\pi$ to $\pi+\delta_{ij}$ and
add a closing gate of angle $\delta_{14}$. Angles are in radians,
and a gate of angle $\alpha$ multiplies $|11\rangle$ by $e^{i\alpha}$.

For sufficiently small perturbations the new limit is
$$
 s_*=1+\frac{12}{245}(\delta_{12}^2+\delta_{23}^2)
       +\frac{9}{245}\delta_{34}^2
       +\frac{1863}{19600}\delta_{14}^2+O(\|\delta\|^4).
$$
The coefficient on the previously missing edge is larger than any
single existing-edge coefficient. In particular, at $s=1$ the state
becomes interior to full separability under a small nonzero closing
phase. At the full closing angle $\pi$, however, the all-minus signed sum
is $-2t_1t_4(1+t_2+t_3-t_2t_3)=-11/36$ at $s=1$.
Thus the threshold must turn back. The [edge-deletion comparison](odd-parity.md)
gives this strict drop at a full closing gate on any connected
bipartite graph with a missing opposite-colour edge and positive
coherences at the colour threshold.

For a single variable gate the [exact interval](phase-interval.md)
gives all angles passing PPT across every cut. It also gives
fully separable examples at intermediate angles where both deleting
the gate and applying the full controlled-$Z$ gate create entanglement.

## General response

Let the unperturbed controlled-Z graph be connected and bipartite on
at least two vertices. Use independent positive retained coherences
$t_i$ at a singular positive partial transpose (PPT) on one color $L$.
Write $A=\rho(t)^\Gamma$ for that partial transpose and $\psi$ for
the joint all-minus stabilizer eigenvector. Let
$\psi_S=Z_S\psi$ with $Z_S$ the product of Pauli Z operators, and
$A\psi_S=\lambda_S\psi_S$. Write $\lambda_i,\lambda_{ij}$ for singleton
and pair masks. By [strict deletion](ring-dephasing.md#the-signed-partition-sum)
$\lambda_\varnothing=0$ is simple, the other eigenvalues are positive,
and $0<t_i<1$.

Perturb any set of distinct opposite-color pairs, including missing
edges. As above scale all coherences by $s$. The largest $s$ giving
PPT is real analytic in the angle changes near zero and satisfies
$$
 s_*(\delta)=1+\frac{1}{8\sum_k\lambda_k}
    \sum_{i\in L,\ j\notin L}\left(
      \lambda_{ij}-\frac{(\lambda_i-\lambda_j)^2}{\lambda_{ij}}
    \right)\delta_{ij}^2+O(\|\delta\|^4).                       \tag{1}
$$
Each coefficient is **strictly positive** because flipping another
sign raises the eigenvalue, so
$\lambda_{ij}\ge\max(\lambda_i,\lambda_j)>0$.
The Hessian is diagonal, with entries twice the displayed coefficients.

For all the [blocks admitting local equivalence](local-separability.md)
the same limit is the exact full-separability threshold for sufficiently
small angle changes. The neighborhood size is unspecified. For general
connected bipartite graphs the calculation only asserts the PPT threshold.
Angles on pairs within one side leave the cut spectrum unchanged,
as they give a local unitary for that cut. In the local equivalence
regime they also leave the full-separability threshold unchanged.

## Proof

Drop irrelevant one-site phases and an overall phase. A change
$\delta_{ij}$ gives the unitary $\exp(i\theta Z_i Z_j)$ with
$\theta=\delta_{ij}/4$, commuting with dephasing. After partial
transposition on the side of $i$ the operation on $A$ becomes
$$
 \cos^2\theta\,A+\sin^2\theta\,Z_iZ_j A Z_iZ_j
   + i\sin\theta\cos\theta\,(Z_j A Z_i-Z_i A Z_j).
$$
The first-order term on $\psi$ is
$i\theta(\lambda_i-\lambda_j)\psi_{ij}$. The second-order diagonal
entry at $\psi$ is $\theta^2\lambda_{ij}$. Different pairs have
orthogonal first-order vectors. In the mixed second-order terms the
two flips together give the nonempty symmetric difference of the
two masks, hence no diagonal entry. Consequently the lowest eigenvalue
to second order is the sum of the individual contributions
$$
    \theta^2\left(\lambda_{ij}
                      -(\lambda_i-\lambda_j)^2/\lambda_{ij}\right).
$$
Indeed the first-order eigenvector correction orthogonal to $\psi$
is obtained by dividing each first-order vector by $-\lambda_{ij}$.
Substituting it into the eigenvalue equation gives the negative term.

At zero angles the derivative of the least eigenvalue with respect
to $s$ at one is $-\sum_k\lambda_k/2$. The unperturbed eigenvalue is
multiaffine in the site coherences and changing the sign of $t_k$
changes its value by $-2t_k$ times the partial derivative. The
derivative is strictly negative, so the simple eigenvalue defines
an analytic threshold by the implicit function theorem. Complex
conjugation reverses all angles simultaneously and preserves the
spectrum, eliminating odd total orders. Substitution proves (1).

Decreasing $s$ amounts to further independent local dephasing,
preserving PPT and separability. Thus the local crossing is the
global limit in $0\le s\le 1/\max_i t_i$ for PPT, and for full
separability whenever the local theorem applies.

## Computing all coefficients together

[The solver](phase_response.py) accepts exact rational coherences at
the unperturbed threshold. It contracts the signed polynomial
$Z=\sum_S(-1)^{|S|+e(S)}t_S$ by binary variable elimination, using
one factor per site and one per actual or requested extra pair.
Each extra pair has factor one at every assignment. Introducing this
factor lets the algorithm differentiate its both-selected entry.
Only actual edges give a minus sign at that entry.

Write $M_i,M_{ij}$ for the signed sums restricted to sets containing
the indicated sites. Multiplying a factor's selected entry by the
derivative of $Z$ with respect to that entry gives the corresponding
restricted sum. At the threshold $Z=0$, so
$$
            d\lambda_i=-2M_i,\qquad
            d\lambda_{ij}=-2M_i-2M_j+4M_{ij},\qquad d=2^n.
$$
The common scale cancels out of (1).

A reverse pass differentiates every table sum and product. For
products use stored prefixes and running suffixes, avoiding division
even at zero entries. At induced width $w$ including the extra pairs,
$n$ sites and $m$ total pairs, each of the $O(n+m)$ input and
intermediate factors participates in one elimination over at most
$2^{w+1}$ assignments. The arithmetic cost and stored tape are
$O((n+m)2^w)$, excluding rational bit costs and order search.
Projecting assignment bits to noncontiguous scopes can cost an
additional factor $O(w+1)$ in index operations. The preliminary PPT
test uses the actual graph and the same order.

## Formalization

The perturbation and complexity arguments are written proofs by
Codex without Lean verification. The response calculation uses
ordinary simple-eigenvalue perturbation theory. Its interpretation
for full separability uses [the neighborhood theorem](local-separability.md).

## Checks

```sh
OPENBLAS_NUM_THREADS=1 python3 -B Applications/QuantumChannels/algorithms/phase_response_check.py
```

[The check](phase_response_check.py) compares against exact subset
sums, reconstructs the complex density matrices independently and
bisects their thresholds numerically. It checks simultaneous angle
changes and each of the four individual gates in the example. A
200-site path exercises the small-width algorithm. The numerical
tests concern PPT. The extension to full separability is analytic.
