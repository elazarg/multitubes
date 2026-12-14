# Substitution at a physical threshold

Start with any subgraph of $K_{5,n}$ and two sites $a,b$ on the
$n$-site side with neighbourhoods $A,D$. Take a separate graph
with marks in one colour, built from single marked sites by two
operations. A union keeps all marks. A join connects every mark
of the first child to every mark of the second, keeping only the
first child's marks. Orient the colours at each step accordingly.
Connect both $a,b$ to every final mark.

**Theorem.** Suppose $|A\setminus D|\le1$ and either
$|A\triangle D|\le2$ or no other site on that side has
neighbourhood $A\triangle D$. Then the colour test decides
full separability under independent noise on every induced
subgraph of the result. At a positive singular pass on a
connected induced subgraph with an edge the same equivalence
holds locally for arbitrary perturbations.

For example, take $A=\{1,2,3\}$ and $D=\{2,3,4\}$.
All types, including $\{1,4\}$, may occur with arbitrary
multiplicities. Attach an arbitrarily long chain of independent
sets with complete joins between consecutive sets, marking the
first set. Build it from the far end. Only that first set sees
$a,b$.

More generally this substitution for a degree-two site $v$
works whenever the [physical construction](independent-split.md#the-test-at-one-threshold)
applies with a strict saving, including the
[component version](physical-transfer.md#combining-different-choices-on-different-components).
Require its smaller-graph hypotheses and the saving on each
two-connected induced core containing $v$, and the corresponding
conclusions on induced subgraphs away from $v$. This also allows
the [opposite orientation](physical-transfer.md#adding-common-neighbours-on-the-opposite-side).
The useful feature is that the argument on the smaller graphs
can use arbitrary product axes.

The [physical cost comparison](physical-twins.md) proves this
theorem with just $|A\setminus D|\le1$, allowing arbitrary
repetitions of the symmetric difference.

## What a preparation must supply

In fact consider any site $v$ of a connected core with an edge.
Take a positive singular pass on the expanded graph. Each node
of the expression passes strictly by deletion. Split its signed
sum according to the parity of selected marks into $a_*$ and
$-a_*p$, respectively. Then $a_*>0$ and $0<p<1$ by the
[node recursions](rank-one.md#the-scalar-test). The expanded
signed sum is $a_*$ times the core sum at $t_v=p$. Reversing
the signs of all marks reverses the effective sign at $v$.
Thus this is a positive singular pass on the core.

Write its unnormalized table in the form
$$
 I_v E+\sum_{j=X,Y,Z} j_v B_j,\qquad E=P_X+P_Y+P_Z .
$$
We ask for separable $P_j\pm B_j$ on the other sites and one
additional separable difference
$$
                         P_X-p^2 E .                            \tag{1}
$$
For the local conclusion require the difference interior in
the full separable cone and the core preparation to have the
diagonal span in the zero hyperplane, using Pauli axes at $v$.

Here is why these conditions suffice. Let $T_*$ be the product of
Pauli $Z$ on the marks. Write the expression's own table as
$A_*+D_*$, even and odd under conjugation by $T_*$, and put
$X_*=T_*A_*$ and $Y_*=iD_*T_*$. The
[rank-one construction](rank-one.md#the-product-preparations-to-carry)
gives Pauli product preparations for
$$
 P_*\pm X_*,\qquad pP_*\pm Y_*,\qquad R_*\pm D_*,\qquad
 \delta=pP_*-R_*,\qquad A_*=P_*-p\delta ,
$$
where the last equality identifies the even part. Only the
first four expressions require preparations. The expanded table
is obtained by the [parity rule](substitution.md#seven-local-generators)
$$
 (I_v,X_v,Y_v,Z_v)\longmapsto(A_*,D_*/p,Y_*/p,X_*) .
$$
Indeed selecting $v$ means odd marked parity and contributes
the old factor $p$. An odd selection of exterior neighbours
multiplies by the marked $Z$ string, with $D_*T_*=-iY_*$.

For the $Z,Y$ groups replace identity by $P_*$, and for
the $X$ group by $R_*/p$. Each group is separable by averaging
the two correlated sign choices. The exact remainder is
$$
                   (\delta/p)\otimes(P_X-p^2 E).
$$

For clarity, the span condition concerns a finite list of product
projectors entering with positive weights. Twirl the core list
by its stabilizers. Pauli axes at $v$ are preserved up to sign
and the difference in (1) is averaged by local unitaries, so
interiority persists. Every nearby singular core table is obtained
by continuously varying the positive weights on this same list,
using a linear right inverse on the span. Thus (1) stays interior
and can itself use a fixed list locally. Indeed one can first
subtract a small positive sum of spanning product projectors
from an interior point and then vary their weights. The expression
preparations have fixed support since every node is strict.
The expanded table therefore uses the same product list with
positive weights on a relatively open patch of singular passes.

Twirl this list on the expanded graph. Its diagonal columns
span the zero hyperplane. A functional annihilating them gives
a multiaffine polynomial vanishing on that patch. Solve the
signed sum $Z=0$ for one coherence, possible by strict deletion.
The polynomial then vanishes identically after the rational
substitution. Connectedness makes $Z$ irreducible, since factors
use disjoint variables and an edge across factors would have
the wrong sign. Thus $Z$ divides the polynomial, which is then
a constant multiple of $Z$. This proves the span and hence the
[local assertion](local-separability.md#moving-a-hyperplane-of-product-vectors).

## The difference at degree two

Use the [two-end notation](independent-split.md#constructing-the-state)
$x=rt_a$, $y=st_b$, $z=ct_at_b$, $p=t_v$, $T=K_a K_b/c$.
Suppress identity on $v$. Write $V$ for the background with
the generators dressed at $a,b$. The first three terms of the
physical construction use the $Z_v$ basis and the next two use
$Y_v$. Its last group uses $X_v$. Consequently
$$
 E=(1+zT)V,\qquad P_X=p(1+2z-zT)V .
$$
Since $1-x-y+z=p(1+x+y+z)$,
$$
             P_X-p^2 E=p(1+p)(x+y+z-zT)V .                   \tag{2}
$$
Increase both endpoint coherences on the deletion of $v$
by a common factor $l>1$ to threshold. Then
$1-l(x+y)+l^2z=0$. Reverse one endpoint sign, averaging the
two choices. This prepares $(1-l^2 zT)V$ by the smaller-graph
hypothesis. Its multiple by $1/l^2$ leaves
$(x+y+z-1/l^2)V$ inside the right side of (2) after removing
$p(1+p)$. This is a strictly positive multiple since
$x+y=1/l+lz$.

The dressed $V$ is interior. Increase the background coherences
a little within the strict region and dephase back. Completely
dephasing all background sites is a branch of positive weight
and gives identity. Dressing preserves separability by conditioning
on the two endpoint bits. Identity itself is interior, as seen
by summing a spanning set of Pauli product projectors.

The [span argument](independent-split.md#the-full-span) uses
only the indicated axes at $v$. More explicitly take small
variations in both directions along a basis in each of its
smaller spaces and average each opposite pair. Decompose the
resulting summands into products, retaining the indicated bit
at $v$. The twirled list spans all those variations with positive
weights at the original input. In the component construction
retain the small fraction of the full lift used for the span.
This changes neither $P_X$ nor (2).

## Passing to induced subgraphs

Deleting sites of an expression leaves an expression on the
components still carrying marks, plus detached components of
rank-width at most one. This follows recursively by dropping a
child with no surviving marks and retaining its detached pieces.
If only one endpoint survives, the attachment is a join with
a singleton, glued at that endpoint. If $v$ separates the core,
join the expression with the union of the two endpoint singletons
and glue the exterior pieces at their respective endpoints.
These central graphs have the [rank-one theorem](rank-one.md).
Otherwise work on the block containing both edges at $v$
and glue the remaining blocks back. These reductions preserve
the joint conclusion by [joining](local-separability.md#joining-at-one-site).
Zero sites reduce by conditioning and strict inputs by dephasing
from threshold.

In the stated five-terminal application the strict saving follows
from the [sixth-terminal comparison](physical-transfer.md#a-sixth-terminal-and-its-copies)
and the [pair rule](pair-doubling.md). When an original terminal
is deleted the merged graph has at most four terminals, so no
absence condition is needed. This proves the theorem. $\square$

## Formalization

Written proof without Lean verification. The [rational check](physical_substitution_check.py)
uses the six-cycle with one site replaced by each of the 275
ordered expressions on up to five leaves. It checks the saving
in (2), the singular equation and all 252,224 Pauli coefficients
against direct expansion, using the [rank-one circuits](rank_one.py).

```sh
python3 -B Applications/QuantumChannels/algorithms/physical_substitution_check.py
```
