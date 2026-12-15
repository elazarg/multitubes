# Forgetting the order at a boundary

For the ordinary squarefree operator one can keep the ties
between boundary sites and forget the order of their groups.
This gives a smaller replacement test at any number of sites.
The following application uses three. It removes a square
attached at three sites even when all its vertices have
degree three.

## A square with three attachments

Let $B$ be a square with parts $\{0,1\}$ and $\{2,3\}$.
Its only exterior neighbours are distinct sites $a,b,c$.
Site $b$ meets just $2$ in the square, $c$ meets just $3$,
and $a$ meets $0$ or both $0,1$. The exterior is arbitrary
subject to bipartiteness.

**Theorem.** Delete the square. Independently choose whether
each of $ab,ac$ is present and whether to add one auxiliary
site adjacent just to $b,c$. If all eight smaller graphs have
Pauli preparations of $Q$ on every induced subgraph, the full
$Q_G$ has a Pauli preparation.

This assertion concerns the full coefficient. If sites in
the square are deleted one must check the new piece separately.

**Consequence.** In a smallest failure of squarefree Pauli
preparation, two degree-three vertices with identical
neighbourhoods can have at most one neighbour of degree
three. Indeed choose two such neighbours for $2,3$ and
take the identical pair for $0,1$. Their third neighbour
is $a$. The remaining neighbours of $2,3$ give $b,c$.
If distinct, apply the theorem. If equal, apply the
[opposite-colour replacement rule](edge-replacement.md)
at $a,b$. In particular a cubic smallest failure has no
twins.

## Averaging the boundary orders

Use the [auxiliary construction](same-colour.md) on any
boundary $S$. Write $J\subseteq S$ for the numerator
selection, and $\pi$ for a partition of the remaining
boundary sites into nonempty blocks. For an interior $H$
put
$$
       L_H(\pi)=[z_H] F_H\prod_{T\in\pi} R^H_{N_{\rm odd}(T)}.
$$
Here the neighbourhood is taken in $H$ and the tables use
the selection basis. Put $h_T=(-1)^{|T|+e(T)}$ with edges
inside $S$ counted on the exterior side only.

For a fixed order of the blocks, the contribution to the
full ordinary coefficient is
$$
        K_J \prod_{T\in\pi}(-h_T)
                 \ L_B(\pi)\otimes L_E(\pi),                  \tag{1}
$$
where $E$ consists of the exterior sites off the boundary.
Indeed sum over all other sites at once in the layer
expansion. Upon removal of $S$ the two interiors are
disjoint, so their numerator, denominator and sign ratios
factor. In particular the exterior factor in (1) is
independent of the order.

A template may add auxiliary sites, toggle boundary edges
and impose strict comparisons between boundary sites.
Its remaining table on $B$ after the matching rule likewise
depends only on $J,\pi$, apart from whether the comparisons
hold. Thus weight this table by the fraction of orders
obeying its comparisons. Matching the sum of the weighted
tables to $L_B(\pi)$ suffices, by summing (1) over the
orders. This uses just one table for each partition of
$S$ together with a distinguished extra element, whose
block records $J$. With three sites there are fifteen such
tables in place of twenty-six ordered ones.

## Checking the three-site rule

For clarity here are all the equations used by the finite
proof. For each of the eight choices let $D$ be the subset
of $ab,ac$ toggled relative to the original graph. Use
separate templates for different sets of strict comparisons
on $a,b,c$. Write $\theta$ for the fraction of orders
satisfying the comparisons, counting the numerator as layer
zero. With no auxiliary site take a local Pauli preparation
on $B$ with its attachments and $D$. Write $U_J$ for its
table at $J$. Its contribution is
$$
                  \theta (-1)^{\sum_{T\in\pi}e_D(T)} U_J .
$$
With an auxiliary site $w$, include $wb,wc$ locally as
well. Use the three preparations of the auxiliary construction,
agreeing wherever $w$ has identity. Write $U_{J,t}$ for the
table in the row indicated by the letter at $w$, with
$t$ its selection bit. Replace $U_J$ in the contribution by
$$
                   (1+2d) U_{J,0}+U_{J,1},\qquad
        d=\#\{T\in\pi: |T\cap\{b,c\}|=1\}.
$$
Indeed every such block supplies $1+2z_w$ and every other
block supplies one. The sum of the contributions must equal
$L_B(\pi)$ on all sixteen internal selections. These
equations prove the theorem by the strict comparison lemma
and the auxiliary construction.

The two rational certificates use 280 and 307 columns
respectively. They satisfy all 240 equations per square.
In 63 and 77 of these equations respectively the contributions
summed over templates actually vary with the order. Thus these
certificates use the averaging step.

## Formalization

Written proof with exact certificates, without Lean verification.
The [checker](three_ports_check.py) uses the [signed bases](three_ports.txt)
and the Python standard library. Run
 `python3 -B three_ports_check.py` in this directory.

Each certificate line records the mask of the contacts of
$a$, the two toggle bits, the strict comparisons, the auxiliary
axis, the weight and the signed binary generators. A dash
means no comparisons or no auxiliary site. Bits zero through
three are the square, then $a,b,c,w$. A negative generator
denotes a character value of minus one. The checker expands
each basis, verifies every local commutator and character,
checks agreement between the three axes and evaluates the
equations over the rationals. It also compares the full
operator with direct reciprocal expansion on 128 nine-site
examples.
