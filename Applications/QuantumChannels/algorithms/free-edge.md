# Two free endpoints

Pick any edge $if$ of a bipartite graph. Let $U$ be the other
vertices and put $p=\prod_{j\in U}(1+t_j)$. The
[first path argument](colour-overlap.md#a-free-site-and-the-first-paths)
allowed one arbitrary coherence. We can leave both ends of
the edge free. They may have arbitrarily many neighbours.

**Theorem.** For $p\le\sqrt2$, the colour partial transpose
decides full separability under independent dephasing at any
$t_i,t_f\in[0,1]$. The preparation uses Pauli eigenstates.
On a connected graph, at a singular pass with positive
coherences and $p<\sqrt2$, this equivalence holds in an open
neighbourhood among arbitrary states.

For example take a four-cycle with background coherences
$1/10$ and both ends at $x$. The threshold is the positive
root of $79-202x-119x^2=0$, above $3/10$. Even omitting the
largest coherence leaves a product above $\sqrt2$, while
omitting the edge gives $121/100$.

## A stronger statement on the boundary

Use the generators $K_j=X_j Z_{N(j)}$ of the full graph,
$h_S=(-1)^{|S|+e(S)}$, $\ell(K_S)=h_S$ and
$V_U=\prod_{j\in U}(I+t_j K_j)$. For nonnegative $a,b,c$ consider
$$
              T=V_U(I+aK_i+bK_f+cK_iK_f).
$$
Suppose $\ell(T)=0$, $p\le\sqrt2$ and
$$
                         (p-1)c\le\min(a,b).                 \tag{1}
$$
Then $T$ has a Pauli product preparation. In the connected
positive case with $a,b,c>0$ and strict bounds, all nonempty
triangular columns have positive weight.

Here are the details. On each connected support $J$ of negative
sign take the column $I+K_J$. On a connected support of positive
sign choose an even cut $J=D\sqcup E$ with both sides nonempty
and all crossing degrees even. Take
$(I-h_D K_D)(I-h_E K_E)$. Such a cut exists by the alternating
form on the binary cycle space, whose dimension is odd.
Indeed its nonzero radical vector belongs to the cut space
and is an even subgraph. Multiply columns over components,
using identity for empty support. Call these columns $P_J$.
All are positive in product bases. Write
$K_J=\sum_{S\subseteq J}F(J,S)P_S$. We have
$F(J,J)=1$, $F(J,\varnothing)=h_J$, $|F(J,S)|\le1$,
and $F(J,S)$ vanishes if any retained site sees the discarded
set oddly. This follows by induction on the cut since a proper
nonempty retained set can survive in only one side. Each
nonempty column has zero all-minus value.

If $S$ retains both ends its coefficient divided by $t_{S\cap U}$
is at least $c(2-p)$. With just $i$ retained the lower bound is
$a-(p-1)\max(a,c)$. For each fixed extra selection in $U$,
parity at $i$ determines whether $f$ can occur. Interchange
the ends for the other case. These bounds are nonnegative
by (1). Dividing out a monomial here means taking the
remaining polynomial, including when a coherence is zero.

Now take nonempty $S\subseteq U$. For $D$ one of
$\{i\},\{f\},\{i,f\}$ let $N_D$ be the neighbours in $U$
of sites in $D$ and put
$$
 A=Z_U,\qquad B_D=Z_U(-_{N_D}t),\qquad
 F_D=\sum_{J\subseteq U-S} F(S\cup J\cup D,S)t_J .
$$
Use $F_\varnothing$ for the same sum without endpoints.
The three $h_D$ are all negative and the two ends have no
common neighbour. Hence $A=a B_i+b B_f+c B_{if}$.
All four signed sums are positive by the absolute bound.
The coefficient divided by $t_S$ is a convex combination of
$$
                 F_\varnothing+(A/B_D)F_D
$$
with weights $aB_i/A,bB_f/A,cB_{if}/A$.

**The path bound.** With $P$ ranging over inclusion-minimal
sets in $U-S$ connecting $D$ to $S$ in the graph on
$D\cup U$,
$$
 B_D F_\varnothing+A F_D
            \ \ge\ (2-p^2)\sum_P 2^{|P|}t_P .                \tag{2}
$$
To prove it, a surviving monomial must cover a path. Otherwise
on its support with $S,D$ adjoined, the component containing
$D$ misses $S$. It contributes its two deletion sums to
$A,B_D$ respectively, and those same factors with the second
negated to $F_\varnothing,F_D$, with equal remaining factors
within each pair. This cancels because $D$ is connected and
$h_D=-1$.

With just the variables of a minimal $P$ present, the polynomial
is exactly $2^{|P|}t_P$. For empty $P$ this follows by parity
at a neighbour of $D$ in $S$, which sees just one endpoint.
Otherwise the path $p_1,\ldots,p_k$ is induced, with only its
first vertex adjacent to $D$ and only its last touching $S$.
The first vertex sees just one site of $D$. The last cannot
occur in either inverse coefficient by parity. Thus with the
two signed sums $A_j,B_j$ on successive prefixes, the expression
is $B_k A_{k-1}-A_k B_{k-1}$. This starts at $2t_{p_1}$ and
multiplies by $2t_{p_j}$ on appending a site, since each sequence
satisfies $L_j=(1+t_{p_j})L_{j-1}-2t_{p_j}L_{j-2}$.

To bound all terms covering $P$, allow each path variable in
either factor or both. At the final vertex with exponent one,
parity at an adjacent site of $S$ permits only one placement
per product. With exponent two allow both products. Thus even
including the choice of product the bound is $2t_j(1+t_j)$
per path site and $(1+t_j)^2$ elsewhere. With $P$ empty,
parity at the neighbour in $S$ determines the product itself.
This gives $2^{|P|}t_P p^2$. Subtract the leading monomial
from the error budget before summing over paths. The leading
monomials are distinct and none covers another. This proves (2).

The empty coefficient vanishes by hypothesis. The bounds prove
the claim, including strictness because $D=\{i,f\}$ reaches
every nonempty $S$ in a connected graph and has positive weight.

**Proof of the theorem.** At an independent threshold take
$(a,b,c)=(t_i,t_f,t_i t_f)$, which satisfies (1). At a strict
pass increase $t_i$ to its first zero and dephase back.
Such a zero occurs by coherence one by the singleton test.
The all-minus value vanishes there by sign monotonicity.
For the local assertion the positive weights give relative
interior by triangularity, so the [local theorem](local-separability.md)
applies. $\square$

## Descent for the oriented edge

The [component test](flip-components.md) asks whether each
positive weight at a mask selecting both ends can reach enough
negative weight by local commutation, keeping $i$ selected.
The following gives a path to a smaller negative mask without
any noise hypothesis.

**Lemma.** For every $S$ containing $i,f$ with $h_S=1$, there
is a proper subset containing both ends reachable in at most
two steps, each a locally commuting pair containing $i$ and
contained in $S$. In particular there is a negative mask
containing both ends reachable within $2(|S|-2)$ steps.

**Proof.** On a disconnected support drop every component
except the one containing the edge. Otherwise choose an even
cut $S=X\sqcup Y$ with $i\in X$. This permits the move to
$X$. If $f\in X$ we are done.

Work over the binary field. Write $M$ for adjacency and $L_X$
for the Laplacian of the subgraph induced on $X$. A mask
with bits $x$ on $X$ and $y$ on $Y$ commutes locally with
$K_X$ precisely when
$$
                        L_X x=M_{XY} y .
$$
Indeed this is the condition on $X$, and each site in $Y$
already sees $X$ evenly. We require $x_i=y_f=1$.
If the kernel has dimension above one, take $y$ all ones
and a nonconstant kernel vector $x$, complementing if needed.
Otherwise the image is the even vectors by symmetry. Take
$y$ supported just at $f$, whose column has even weight.
Solve for $x$ and complement if needed. This is a proper
subset because $Y$ cannot consist just of $f$, by parity
at $i$. Iterate to a negative mask, using $h_{if}=-1$.
$\square$

**Consequence.** Up to $p\le2$ the flip vector of the paired
term has a Pauli completion in the face. Normalize the joint
coefficient to one. In signed coordinates
the desired entries selecting both ends are $h_S t_{S-\{i,f\}}$
and those selecting $i$ alone vanish. Send each positive
entry down a path from the lemma. Each negative destination
$T$ receives at most its magnitude times
$\prod_{j\notin T}(1+t_j)-1\le1$ since only proper supersets
can send to it. Use the two-generator columns of the component
test along the paths. This leaves the cost on masks omitting
$i$ unspecified. For general squarefree weights the lemma
rules out failure from absence of any negative destination.
Whether all destinations together have enough weight remains
open.

## Formalization

Written proof without Lean verification. The [direct check](free_edge_check.py)
tests 112,158 inequalities over 1,206 edges of 205 labelled
six-site graphs, including correlated coefficients at equality
in (1). On all two-connected blocks through nine vertices, it checks 272,796
positive masks with oriented edges, including 117,384 requiring
an intermediate mask. Run the checker with Python 3 and assertions enabled.
