# One sufficiently coherent common neighbour

**Theorem.** Fix a connected bipartite background $H$ at strictly
passing positive coherences. Add two ends $f,g$ of the same colour
with nonempty contact sets $A,B$ in $H$. Assume the two separate
one-end thresholds are interior in their all-minus zero hyperplanes
in the graph-diagonal separable cone. Add a new qubit $v$ adjacent
just to the two ends, at coherence $p<1$ sufficiently close to one.
The colour partial transpose then decides full separability for
**every** pair of end coherences.

One may instead add any number of private common neighbours with
coherences $p_i\in(0,1)$ provided
$$
                  \prod_i\frac{1-p_i}{1+p_i}
$$
is sufficiently small. In particular any fixed positive coherence
below one works after finitely many repetitions.

There is no inclusion or size condition on $A,B$. We need neither
the two-end conclusion before adding $v$ nor a threshold theorem
after merging the ends. The [opposite-colour theorem](branch-slack.md)
uses paths of length three in place of these length-two paths.
Both results concern a fixed background. The bounds need not be
uniform as that background approaches its own threshold.

The [arbitrary-degree theorem](coherent-site.md) removes the
restriction to two ends and proves the local conclusion as well.

## A logical flip with a free diagonal

Use $V,\ell_D,r,s$ from the [table notation](branch-slack.md#the-tables).
Write $\Delta=A\triangle B$, $c=\ell_\Delta(V)/\ell(V)$ and
$\kappa=c/(rs)$. We need a graph-diagonal table $D$ with
$$
          (D,V/c)\succeq0,\qquad \ell(D)=\ell(V)                \tag{1}
$$
on adding a single logical site with contacts $\Delta$. The order is
full separability. For empty $\Delta$ take $D=V$. Otherwise the
[one-site projection proof](weak-extension.md#one-new-site-touching-the-core)
works with a strict background as follows.

Write $L=V^\Gamma$ in operator notation, $\psi$ for the all-minus
graph vector on $H$, $R=Z_\Delta$ and $\phi=R\psi$. The projection
of the all-minus zero face onto the new flip in colour-transposed
coordinates has dual
$$
 \alpha|\psi\rangle\langle\phi|+\beta|\phi\rangle\langle\psi|,
                       \qquad \alpha\ge|\beta|.
$$
The full span of product projectors on each normal's orthogonal
complement used in that proof follows directly from
[Chen and Djoković, Corollary 7](https://arxiv.org/abs/1501.00745).
Connectivity gives Schmidt rank at least two on every nontrivial
cut by a crossing-edge minor. For one background qubit the span
is immediate. The target block $RL/c$ therefore pairs to
$(\alpha\ell_\Delta(V)+\beta\ell(V))/c$, strictly positive on
every nonzero dual element by strict sign monotonicity. Thus it
lies in the interior of the projection. Convexity lets us take
the lift in the cone itself. This proves (1). Fix one such $D$.

## Three terms

Use the full graph generators and suppress the embedding of
background tables by these generators. Set
$$
 q=\frac{1-p}{1+p},\quad z=\kappa q^2,\quad
 P=K_v,\quad U=K_f/r,\quad W=K_g/s,\quad T=K_f K_g/c .
$$
The one-end multipliers become $r/q,s/q$ since a single contact
reverses the sign at $v$. Selecting both leaves it unchanged.
Thus the [mixed table](branch-slack.md#the-tables) to prepare is
$$
                 (1+pP)(2-z+qU+qW+zT)V.
$$
Here the target is an operator, so $1$ denotes identity.
Split it into
$$
\begin{aligned}
 S&=2qV+q(U+W)V+(1+p)zTV-(1-p)zV-2pzD,\\
 Y_*&=pq(2+PU+PW)V,\\
 X_*&=p(1+P)((2-z)V+zD)+pz(1-P)(D-TV).
\end{aligned}                                                   \tag{2}
$$
The constants add by $q(1+p)=1-p$. The last line supplies both
the required $PT$ and a negative $T$ which the first line repays.

* $S$ uses the computational basis at $v$. Delete $v$ and divide
  by $q$. This is an $O(q)$ perturbation of the sum of the
  one-end thresholds, preserving the all-minus equality by (1).
  It is separable for small $q$. Indeed the sum is interior in
  the full zero hyperplane by the
  [two-site projection and splitting argument](branch-slack.md#why-an-exceptional-branch-can-be-arbitrary-at-the-joint-level).
  To see interiority, lift both signs of each joint basis vector
  once and linearly bound the resulting lower-sector changes.
  The argument works equally for same-colour ends.
* $Y_*$ uses the $Y_v$ basis. For each end separately rotate the
  one-end preparation, conditioning on the other end. For example
  $K_v K_f=Y_v Y_f Z_g Z_A$, so rotate $X_f$ to $Y_f$ and use the
  two signs from $Y_v,Z_g$. Background generators use only $Z_f$
  or identity on $f$ and are unchanged by this rotation.
* $X_*$ uses the $X_v$ basis. In a fixed outcome, $P$ is signed
  computational parity on $f,g$. Divide by $2p$. On negative
  parity use $z(D-TV)$, the logical table (1) with flip reversed.
  Precisely, for bits $i=j\oplus e$ on this parity, conjugate
  the background by $Z_A^e$ and use $j$ as logical bit. Both
  diagonals and the off-diagonal then agree, since the physical
  double flip carries $Z_\Delta$. Use the
  [parity lift](independent-split.md#constructing-the-state)
  copying the diagonal at fixed $j$ to positive parity. For a
  logical rank-one factor with amplitudes $a,b$, average the
  product of $(1,e^{i\theta})$ and $(a,b e^{-i\theta})$ over
  fourth roots of unity, reversing the first bit if needed.
  The only surviving coherence connects $00,11$ before reversal.
  This costs $z\tau_A D$ on the positive side in the local
  background frame, with $\tau_A$ conjugation by $Z_A$.
  The available $(2-z)V+zD$ covers it for small $q$.

For that last step $V$ is interior in the separable diagonal cone
of $H$. Indeed restriction of the first singleton maps its zero
hyperplane onto every background direction by adjusting its flip.
The one-end tables $(1+pP)(1+qU)V$ and its reflection are prepared
by joining singletons at one vertex, or directly as
$$
        q(1+U)V+pq(1+PU)V+p(1+P)V.                              \tag{3}
$$
The two-end expansion now proves the theorem for one neighbour.

## Restoring many neighbours

The [physical substitution rule](physical-substitution.md#what-a-preparation-must-supply)
replaces $v$ by a union of marked singletons with effective
$q=\prod_i(1-p_i)/(1+p_i)$. It requires preparations using Pauli
axes at $v$ and $P_X-p^2E\succeq0$, where $E$ is the coefficient of
identity at $v$ and $P_X$ the part contributed by the $X_v$ group.
For (2) the difference divided by $p(1-p)$ is
$$
 (2-z)V-\frac{p}{1+p}(U+W)V+
         \frac{z}{1-p}(2D-(1+p)TV).
$$
Here delete $v$ from the generators. The limit is
$2V-(U+W)V/2$, interior since it is $V$ plus half the two
sign-reversed singleton preparations, with $V$ extended by two
computational controls. Such an extension is interior in the
full cone. Indeed $V$ dominates a positive multiple of identity
by diagonal interiority, and identity is interior by the spanning
Pauli products. For (3) the analogous limit is $V-UV/2$ with
the same argument. The background alone has the direct product
preparation after deleting both ends.

For clarity the substitution acts on the four Pauli coefficients
linearly, so it applies to these tables individually. The odd
selection of the common neighbours replaces a factor $p$ and
the even selection replaces identity, giving exactly the tables
at the product value of $q$. The colour constraints follow by
the same even and odd sums. This proves the repetition assertion.

## Formalization

Written proof without Lean formalization. The rational identities
and parity lift are checked by `python3 -B strong_neighbour_check.py`.
The proof is existential in the choice of $D$ and in the size of
the relative neighbourhoods. The check does not estimate them.
