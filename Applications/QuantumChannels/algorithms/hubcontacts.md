# Which shared qubits need a joint test?

Fix a nonempty selection of shared qubits (hubs) in the
[repetition problem](hubcost.md). Assume the bipartite background
$H$ is interior to the fully separable cone and every induced
squarefree operator on $H$ is separable. Write $A_h$ for the
neighbours in $H$ of each selected hub $h$. These sets may
intersect. Put
$$
 E=\bigcup_h A_h,\qquad B=H-E,\qquad
 P_h=A_h\setminus\bigcup_{j\ne h} A_j .
$$
A vertex in $P_h$ touches only $h$ among the selected hubs.

> **Component test.** For each $h$, every component of the
> induced graph on $B\cup P_h$ contains at most one site of
> $P_h$. Equivalently, every path joining two exclusive contacts
> of one hub meets a contact of another hub.

**Theorem.** If the test passes, the selected flip satisfies
$$
                    L\le C(1)\le\prod_h R_{A_h}^H.             \tag{1}
$$
It therefore adds no restriction beyond the colour test to the
closed region of exponential rates. At positive background
coherences equality with the product holds exactly when every
component of $H$ has at most one edge to the selected hubs.
Otherwise even the one-copy upper bound is strict.

This takes one component search per selected hub. It covers
arbitrarily long alternating lists of two hub labels along a
path, for instance $a,b,a,b$, with arbitrary gaps of untouched
vertices. The [connected zero-sum test](hubsyndrome.md) fails
already on these four contacts. Every success of that test
passes here. A dependent mask cannot remove a site exclusive
to another hub or contain one of its own. A shortest offending
path through $B$ would survive all deletions with zero label sum.

There is a converse for the scalar estimate used in this proof.
The component test characterizes exactly when that estimate
works at **all** strictly passing background coherences. Failure
of the estimate need not imply entanglement.

For nonadjacent hubs this test can certify the hypotheses
of the [limiting region theorem](hub-limit.md).

## Erase every contact

Use $Z$ for the signed partition function and
$R_A^H=Z_H(-_A t)/Z_H(t)$. Put $a=Z_H/Z_B$. Give each site
of $E$ a separate scaling variable $z_i$ and let
$$
 q=\sum_{J\subseteq E}[z_J]\frac{Z_B}{Z_H(z)}.
$$
Here we sum only squarefree coefficients. The variables
include sites touching an **even** number of hubs. This
choice removes all signs from the remaining diagonal.

Indeed write $V$ for the background table and $V_0$ for the
table erasing $E$. In the [one-copy list](hubcost.md#one-pair-of-words)
the signal is $V U_T$ for the Pauli $Z$ string on
$T=\triangle_h A_h$. Every diagonal is a sign conjugate of $V$
on a subset of $E$, hence dominates $a V_0$ in separable order
by [successive erasure](hubxor.md#paying-for-the-surviving-contacts-only).
The signal has a product expansion of absolute cost at most
$q V_0$ in that order. To see this, use the
[contact expansion](hubxor.md#linear-dependencies-can-pay-for-all-the-contacts)
with $E$ in place of $T$. For each nonempty $J\subseteq E$ it
prepares both
$$
               b_J V_0\pm X_J,\qquad
 b_J=[z_J] Z_B/Z_H(z),\qquad X_J=t_J K_J V_0 .
$$
Take half their difference. Condition on the computational bits
of $T-J$ and multiply by the required signs. On $J\cap T$ rotate
the off-diagonal part of each factor as in the contact expansion,
leaving $J-T$ alone. The cost on the two preparations together
is at most $b_J V_0$ because dephasing these sites fixes $V_0$.
The empty selection uses $V_0$ directly. Taking all diagonal
weights equal to the absolute signal weights gives
$$
                         C(1)\le q/a.                        \tag{2}
$$

## Counting the hubs touched by a logarithm term

Let $D=\log(Z_B/Z_H(z))$. Its terms have nonnegative coefficients
and connected support in the full set of variables by the
[signed logarithm](signed-log.md). A term meets at least
one contact. Count the number $k$ of **distinct hubs** touched
by its support, irrespective of parity or multiplicity. Write
$D_h$ for terms touching only $h$ and $M$ for terms with $k\ge2$.
Use evaluation at one unless a variable is displayed. Then
$$
 D_h=\log(Z_B/Z_{B\cup P_h}),\quad
 q_h=\sum_{J\subseteq P_h}[z_J]\exp D_h(z),\quad
 r_h=Z_{B\cup P_h}(-_{P_h}t)/Z_B .
$$
Truncate to squarefree terms in $\exp D$. Dropping all restrictions
on the factor $\exp M$ only increases the sum. Thus
$$
        q\le e^M\prod_h q_h,\qquad
        1/a=\exp\left(M+\sum_h D_h\right).                  \tag{3}
$$
By the component test $Z_{B\cup P_h}/Z_B$ is a product of
factors $1-u_i z_i$, one per exclusive contact, with
$0\le u_i<1$. Therefore
$q_h=\prod_{i\in P_h}(1+u_i)=r_h$.

For the opposite bound factor each ratio as
$$
 R_{A_h}^H=
 \frac{Z_H(-_{A_h}t)}{Z_{H-A_h}}\frac{Z_{H-A_h}}{Z_H}.
$$
The first factor is at least $r_h$. Indeed $A_h$ is independent,
so the first factor is the sum over $J\subseteq A_h$ of
$t_J R_{N(J)}^{H-A_h}$, with $N(J)$ the odd neighbourhood.
Keep $J\subseteq P_h$ and restrict the sign ratios to $B$.
Deletion decreases them by the signed logarithm, and the sum
retained is $r_h$. In the log of the product of the second
factors a term of $D$ occurs exactly $k$ times. Thus
$$
 \prod_h R_{A_h}^H
 \ \ge\ \exp\left(2M+\sum_h D_h\right)\prod_h r_h.            \tag{4}
$$
This proves (1). Even without the component test, the loss
in (1) is bounded by $\prod_h q_h/r_h$. Each factor splits
over the components of $B\cup P_h$.

## Strictness and the limit of the estimate

At positive coherences a component touching two different
hubs gives $M>0$ by connected support. The first inequality
in (3) is then strict, since the square of a positive term
of $M$ repeats a contact. A component touching just one hub
meets it at most once by the test. Conversely, when each
component meets the hubs in at most one edge, compress the
two constant hub words to one qubit in the $k$-copy problem.
This takes products to products up to scale. Each component
can be independently recoloured to put its contact opposite
the new qubit. The colour test there requires
$C(k)\ge(\prod_h R_{A_h}^H)^k$, proving equality.

If the component test fails, keep two exclusive contacts
$i,j$ of the same hub connected through $B$, and erase all
other contacts. Take all remaining rates positive and small.
There is only one active mask. Write
$$
 Z_H(z)/Z_B=1-u z_i-v z_j+w z_i z_j.
$$
Then $q=1+u+v+2uv-w$, whereas the colour bound times $a$
is $1+u+v+w$. The coefficient of $z_i z_j$ in $D$ is
$uv-w>0$ by connected support through $B$. Thus $q/a$
strictly exceeds the colour bound. This persists on making
the erased rates small and positive by continuity. It can
occur even on a path with the added hub closing an [even cycle](ring-dephasing.md),
where full separability at the threshold is already known.
Any proof by (2) with this scalar $q$ must address this loss.

## Formalization

Written proof without Lean formalization. Run
`python3 -B hubcontacts_check.py` for exact tests of the
scalar estimates, strictness and the two-contact obstruction.
