# A nearly noiseless site of arbitrary degree

**Theorem.** Remove a nonisolated site $v$ and all its neighbours $I$ from
a bipartite graph. Suppose the remaining background $H$ is
connected, strictly passing at fixed positive coherences, and
each $i\in I$ has nonempty contacts $A_i$ there. Test each
neighbour **alone** on $H$. Assume its threshold table is
interior in the all-minus hyperplane of the graph-diagonal
separable cone. Then for $p=t_v<1$ sufficiently close to one,
colour PPT decides full separability for **all** coherences
on $I$. At positive singular passes the equivalence extends
locally to arbitrary perturbations.

One may replace $v$ by any number of sites with this same open
neighbourhood if $q=\prod_j(1-p_j)/(1+p_j)$ is sufficiently
small, $0<p_j<1$. The bound depends on the background and its
contacts, independently of the number of copies. For instance
a fixed positive coherence at the repeated site suffices after
finitely many copies. The other pairs of sites in its colour
need not share any neighbours.

The [two-neighbour proof](strong-neighbour.md) illustrates the
role of parity. At arbitrary degree there is a new issue. We
must prescribe the simultaneous flips of four, six or more
neighbours in one parity sector, using only product states.
In fact **every real direction** is available for those flips.

The [general classification](equatorial-faces.md) explains why
this happens. The conditional normal on an even set of size
at least four has at least eight measured words. Its conditional
support is a parity class, which cannot factor over disjoint
blocks. The classification also treats arbitrary pure vectors.

## Three groups of selections

Use [stabilizer tables](branch-slack.md#the-tables) and write
$V$ for the background, $r_i=\ell_{A_i}(V)/\ell(V)$, $P=K_v$,
$K_S=\prod_{i\in S}K_i$, $t_S=\prod_{i\in S}t_i$. Put
$q=(1-p)/(1+p)$ for one site. The target is
$$
                    (1+pP)\sum_{S\subseteq I}t_S K_S V.         \tag{1}
$$
All-minus evaluation means the graph-basis eigenvalue after
transposing the colour containing $v$, with every generator
sign negative. It is nonnegative on separable operators. At a
pass $r_i t_i\le q$ by deleting the other neighbours and taking
that evaluation. We use the following groups of products.

* **$Z_v$** prepares selections omitting $v$, by conditioning.
* **$Y_v$** prepares selections $K_S$ for even $S$ and $P K_S$
  for odd $S$, with arbitrary background masks. These are the
  products of the generators $P K_i$, together with those of
  $H$. At fixed $Y_v=1$ the former are
  $Y_i Z_{I-\{i\}} Z_{A_i}$. At the other sign conjugate by
  $Z_I$. A local phase rotation thus gives the graph on $H+I$
  with a clique on $I$. Its all-minus functional after transposing
  the old colour on $H$ agrees exactly. The clique edges are
  internal and selecting $v$ for odd $S$ adds sign
  $(-1)^{1+|S|}=1$.
* **$X_v$** prepares selections with even $S$, with or without
  $P$. This group must supply all coefficients of $P K_S$ for
  even $S$. It can spend some ordinary even coefficients too.

When constructing a term on a subset of neighbours, reinsert
the omitted neighbours in the computational basis, applying
the corresponding $Z$ signs. This preserves each axis at $v$.
All tables below can be twirled by stabilizers, which also
preserves the axes up to sign.

## Prescribing the even flips in the X group

Work on $H+S+v$ for nonempty even $S$. Consider separable
tables of all-minus evaluation zero prepared on the $X_v$ axis.
Project onto the coefficients selecting $v$ and all of $S$.

**Pairs.** For $S=\{i,j\}$ the projection contains $V$ in its
ordinary interior. In the [logical flip proof](strong-neighbour.md#a-logical-flip-with-a-free-diagonal),
take a flip $B$ in a neighbourhood of $V$ and choose $D$ with
$(D,B)$ separable at zero evaluation on the logical graph
with contacts $A_i\triangle A_j$. This just rescales (1) there.
For identical contacts take $D=B$, possible since $V$ is
interior by restriction of any one-end threshold. With
$E=\tau_{A_i}D$, the parity lift gives
$$
               (1+P)E+(1-P)(D-K_i K_j B).
$$
Indeed in the negative parity subspace use the logical table
with reversed flip and copy its diagonals to positive parity.
The table has zero evaluation since the first term vanishes
there and $\ell(D)=\ell_{A_i\triangle A_j}(B)$.
Its requested coefficient is $B$.

**Even sets of size at least four.** The projection is the whole
space. Work after transposition, which just changes coefficient
signs. A dual functional is represented by a graph-diagonal
Hermitian matrix supported on these selections. On an $X_v=-1$
eigenvector, a generic product $z$ on $H$, and factors $(1,u_i)$
on $S$, its expectation is
$$
                   \prod_{i\in S}|u_i|\ F_z(\arg u).
$$
The only frequencies in each argument are $\pm1$. It is
nonnegative whenever the product is orthogonal to the all-minus
graph vector. Indeed twirl that product projector and transpose
back. The orthogonality condition takes the form
$$
              \sum_{J\subseteq S,\ |J|\text{ even}}
                  a_J(z)\prod_{i\in J}u_i=0.                    \tag{2}
$$
The minus outcome at $v$ selects even parity in the graph
amplitudes. Each coefficient is a nonzero signed graph overlap
for generic $z$.

Fix any pair $i,j$. Send all other moduli to zero with phases
arbitrary, keep $u_i$ fixed and nonzero, and solve (2) for
$u_j$. The denominator tends to $a_{ij}u_i\ne0$. Thus $F_z$
is nonnegative whenever
$\theta_i+\theta_j=\arg(-a_\varnothing/a_{ij})$.
Averaging over one remaining phase gives zero, so it vanishes
on this slice. Each frequency with opposite signs at $i,j$
is then zero individually. Indeed on substitution it has
frequency $2$ or $-2$ in $\theta_i$, with all other frequencies
unchanged, and is unique there. Repeat for every pair. Only
the two constant sign patterns remain. Even these have distinct
frequencies on the first slice since other phases remain.
Hence the expectation vanishes identically. Products span the
Hermitian space on the other sites, and the observable has
only $X_v$ at $v$, so the functional vanishes. The projection
is a convex cone with trivial dual, hence the whole space.

## Completing the preparation uniformly

Choose finite lifts of both signs of every basis direction in
each surjective projection. This bounds the total norm of
the lifted tables by a constant times the prescribed norm.
For a pair choose lifts at the vertices of a small simplex
surrounding $V$ and use convex combinations. Constants below
are for the fixed finite graph. Take positive $t_i$ first.

In decreasing order of nonempty even $S$, prescribe $p t_S V$
at $P K_S$ after subtracting earlier contributions. Each lift
is $O(t_S)$ and only affects subsets of $S$. At a pair the
request divided by $p t_S$ is $V+O(q^2)$, since each larger
even set adds at least two factors bounded by $q$. Thus all
lifts exist. Their total size is $O(q^2)$. If they contribute
$D'$ at $P$ alone, add
$$
                         (1+P)(pV-D').
$$
This is separable by interiority of $V$, using computational
controls at $I$, and has zero evaluation. This finishes the
$X_v$ group. It uses $pV+O(q^2)$ at the empty neighbour
selection without $P$, and $O(t_S)$ at nonempty ordinary even
selections.

For the $Y_v$ group prescribe all odd $P K_S$ as in (1) and
**zero** ordinary nonempty even selections. For the $Z_v$
group prescribe the remaining ordinary nonempty selections.
On either graph the projection at any $S$ of size at least two
of the zero face onto the full $S$ sector is surjective by
the [two-site phase argument](weak-extension.md#two-or-more-sites-touching-the-core).
The clique only changes fixed signs in the kernel polynomial.
In detail, keep two new ratios $u,w$ and send the others to
zero. The four coefficients of $a+bu+cw+duw$ are signed overlaps
on $H$, and $ad/(bc)$ is generically nonreal since the connected
graph overlap $a$ is irreducible and divides neither $b$ nor $c$.
Take $|u|$ to zero and infinity while solving for $w$. The
dual first harmonic vanishes at two phases of $w$ distinct
modulo $\pi$, by averaging over the phase of $u$.

Use these lifts in decreasing size again, at cost $O(t_S)$.
The unfilled singleton signals in the two groups respectively
are $p t_i V+O(qt_i)$ and $t_i V+O(qt_i)$. Each is feasible
using the assumed one-end interior. In fact for a flip $B$
near $V$ take the diagonal $\ell_{A_i}(B)V/\ell(V)$, near
$r_i V$, and scale. This completes all signals at zero
evaluation. The remaining background table $R$ has
$\ell(R)\ge0$ by the passing test. Its component transverse to
the line of $V$ is $O(\sum_{|S|\ge2} t_S)$, since singleton
diagonals were chosen along $V$.

Absorb $R-\ell(R)V/\ell(V)$ into a largest $Z_v$ singleton.
This change is $O(q\max_i t_i)$ and has zero evaluation, so the
available relative neighbourhood suffices. Add the nonnegative
multiple of $V$ separately. For zero $t_i$ use the same proof
on the surviving neighbours and take the minimum cutoff over
the finitely many subsets. With no neighbours use the product.

**Local assertion.** At fixed positive $t_i$ all choices above
work on an open neighbourhood in the zero hyperplane. Indeed
the lifts using signed bases are continuous by taking positive
and negative parts, the pair requests lie strictly inside their
simplices, and the singleton and background changes have strict
room. Keep the chosen largest index fixed. This gives diagonal
interiority and hence [local equivalence](local-separability.md#getting-an-interior-point-from-a-diagonal-calculation)
by the full-span argument.

## Repetition

Write $E$ for the identity coefficient at $v$ and $P_X$ for the
part of it from the $X_v$ group. On deleting $v$ the difference
required by [physical substitution](physical-substitution.md#what-a-preparation-must-supply)
is
$$
     P_X-p^2E=p(1-p)V-p^2\sum_i t_i K_i V+O(q^2).
$$
At a pass $\sum r_i t_i\le q+O(q^2)$ by the full all-minus
evaluation of (1). After division by $p(1-p)$ the negative
singleton coefficients in units of $1/r_i$ therefore sum in
magnitude to at most $1/2+O(q)$. Use the sign-reversed singleton
preparations. A fixed fraction of $V$ remains to absorb $O(q)$
since the extension by computational controls dominates a
positive multiple of identity. The difference is interior.
The substitution thus gives the claimed repetition rule and
its local conclusion. In fact it allows any marked expression
built by the union and join operations in that rule, provided its
internal nodes pass strictly and its effective coherence is
sufficiently close to one. For local use the finite lifted tables
above can each be given fixed product decompositions. Taking
an average of preparations at a small spanning simplex around
the threshold gives the required positive list on the zero
hyperplane, still with strict difference by continuity.

## Formalization

Written proof without Lean formalization. Run
`python3 -B coherent_site_check.py` for independent enumeration of
the frequency restriction and Pauli signs in the three groups.
The finite checks do not bound the small parameter in the proof.
