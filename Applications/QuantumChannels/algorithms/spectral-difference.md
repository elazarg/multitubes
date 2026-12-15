# Superadditivity of squared eigenvalue gains

How much does an eigenvalue rise when we change two disjoint
sets of signs? For the square of the eigenvalue the two
separate gains give a lower bound. Even a single edge needs
the square. At its uniform threshold the four eigenvalues,
up to a common factor, are $0,1,1,\sqrt2$. Thus no positive
power below two works uniformly.

Write $Z_x(z)=Z((-1)^x z)$ for the signed partition sum
with the signs on $x$ reversed, and $Z=Z_\varnothing$.
In the graph case the interaction on every edge is $-1$.
On a bipartite graph $2^{-|V|}Z_x(t)$ is the colour-transpose
eigenvalue with plus signs on $x$.

**Theorem.** On any simple graph, for disjoint sets $x,y$,
the ordinary Taylor series
$$
 D_G(x,y)=\frac{Z_{x\cup y}^2+Z^2-Z_x^2-Z_y^2}{Z^2}             \tag{1}
$$
has nonnegative coefficients. Consequently on a bipartite
graph throughout the colour-PPT region,
$$
 Z_{x\cup y}(t)^2-Z(t)^2
 \ge (Z_x(t)^2-Z(t)^2)+(Z_y(t)^2-Z(t)^2).                       \tag{2}
$$
If $t_i>0$ and every signed value is positive, equality holds
exactly when all pairs in $x\times y$ are edges and no component
of $G-(x\cup y)$ touches both sets.

There is also an exact support test. Write
$f_G(x,y)=2^{-|V|}[z_V]D_G(x,y)$. On any simple graph
$f_G(x,y)>0$ exactly when every component meets $x\cup y$
and at least one of the following holds.

* Some pair in $x\times y$ is missing.
* Some component of $G-(x\cup y)$ touches both sets.

Whenever positive, $f_G(x,y)$ is at least four.

## Deleting an edge or merging its ends

Work first in squarefree variables. Temporarily allow a
pair interaction $w_{ij}$ in place of the edge sign $-1$,
with $+1$ denoting absence. For a pair $e=ij$ with
$w_{ij}\ne1$, let $G-e$ set this interaction to one.
In $G/e$ replace the two ends by one vertex $v$ with
$w_{vk}=w_{ik}w_{jk}$ for every other vertex $k$.
In particular two ordinary edges cancel when made parallel.
Transfer each label by parity, so $v$ belongs to $x'$
if exactly one end belonged to $x$, and likewise for $y'$.
Unless the pair runs between $x$ and $y$, the labels
stay disjoint and
$$
 f_G(x,y)= f_{G-e}(x,y)
       +\frac{1-w_{ij}}2 f_{G/e}(x',y').                       \tag{3}
$$

Indeed $Z_G-Z_{G-e}$ is precisely the term containing
$z_v$ in $Z_{G/e}$ with $z_v=(1-w_{ij})z_i z_j$.
The minus sign at $v$ accounts for $w_{ij}-1$.
The same holds for each of the three sign reversals.
In forming (1), products of two corrections vanish.
In any term with one correction we can set $z_i=z_j=0$
in all uncorrected factors, since the correction already
contains both variables. These factors then coincide
with those of $G/e$ at $z_v=0$. This proves (3), with
the factor $1/2$ coming from the normalization.

For ordinary graphs, apply (3) to any edge outside
$x\times y$. Both branches have weight one. Induct
on the number of vertices and then on the number of
edges. At termination all edges run between $x$ and
$y$. An unlabelled vertex is isolated, so its factor
cancels in (1) and the full coefficient is zero.
Otherwise $x,y$ exhaust the two sides. Then
$$
 Z^2=\sum_{T\ {\rm even}}(-2)^{|T|}z_T
$$
by the [two-copy identity](replica.md), where even means
all degrees in $G[T]$ are even. The numerator in (1)
keeps four times the terms meeting each side oddly.
These all have even order and hence positive sign.
In particular the normalized full coefficient is
$$
 4\sum_{\substack{T\ {\rm even}\\
         |T\cap x|,|T\cap y|\ {\rm odd}}} c(V-T),
 \qquad c(U)=[z_U]1/Z(z/2)^2 .
$$
Here $c(U)\ge1$ since $-2\log Z(z/2)$ has nonnegative
coefficients and singleton coefficients one by the
[signed logarithm](signed-log.md). Thus the terminal
value is positive precisely if there is a missing pair.
Such a pair itself contributes at least four, whereas
in a complete bipartite graph no selection meeting both
sides oddly is even.

## Which entries survive?

A component disjoint from both labels cancels in (1).
Suppose every component meets a label. Keep all edges
between $x$ and $y$. If there is already a missing pair,
choose a spanning forest rooted at $x\cup y$, with
one root per tree. Delete all other edges outside
$x\times y$ and contract each tree towards its root.
The missing pair survives. If instead there is an outside
path between the sets, keep that path as well as the
cross edges. Root the forest at all labelled and path
vertices. After the same deletions and tree contractions,
contract the path from its $x$ end up to its last edge.
This cancels the original edge between its ends.
Either construction gives a positive branch of (3).

Conversely suppose all cross pairs are edges and no
outside component touches both sets. No even induced
selection can meet both sets oddly. Indeed the selected
edges directly between the sets would then be odd in
number. Include with $x$ every outside component touching
it. In the selected graph the resulting cut would have
odd size, impossible at even degrees. In ordinary powers
of $Z^2$, fix the vertices selected in both copies.
Their interactions with the once-selected vertices
are independent of which copy gets each such vertex.
Summing over these assignments cancels unless every
once-selected vertex has even degree among them, since
switching one assignment changes the sign by its degree
parity. Only the once-selected vertices affect the sign
reversals. Thus the numerator vanishes identically.

## Repeated powers and physical noise

To extract $[z^m]$, replace each vertex $i$ by $m_i$
copies carrying its label. Use interaction zero within
each group and copy all interactions between groups.
This replaces $z_i$ by the sum of the copy variables,
since at most one copy can occur in each partition sum.
The squarefree full coefficient is therefore $\prod_i m_i!$
times the desired coefficient. Apply (3) first to pairs
of interaction zero. They remain internal to the original
groups, and each group carries at most one type of label.
These steps have nonnegative weights and leave ordinary
graphs. This proves coefficientwise nonnegativity.

At a strict pass the logarithm converges absolutely.
Write $Z=P-z_v P(w_v z)$ by deleting $v$, with $w_v$
negating the neighbour variables. Smaller graphs pass
strictly by sign averaging,
so by induction the ratio $P(w_v t)/P(t)$ above has a
convergent series. Its product with $t_v$ is below one
by $Z(t)>0$. The logarithm expansion therefore converges,
as does (1). This proves (2) there. Radially shrinking
a weak pass gives a strict pass by averaging all corners,
so continuity gives (2) also on the boundary.

If either condition in the support test holds, restrict
to the component containing the path, or the union of
the components containing the missing pair. The full
coefficient there is positive, so the series is strictly
positive at any positive strict pass. Together with the
identically vanishing case this proves the equality rule.

## What remains of the mixed problem

For the zero pattern put $\lambda_x=2^{-|V|}[z_V]Z_x^2/Z^2$,
the colour-transpose spectrum of $R_0$ by rescaling the
two-copy formula. For nonempty $V$ we have $\lambda_0=0$.
For $x\subseteq A,y\subseteq B$ the previous result gives
$$
 d(x,y)=\lambda_{x\cup y}-\lambda_x-\lambda_y\ge0.
$$
This solves the [mixed problem](mixed-colours.md) with
the local commutation requirement dropped. Indeed if
$\chi_x(X)=(-1)^{|x\cap X|}$, double Fourier inversion
at nonempty $X,Y$ gives
$$
 r_{X\cup Y}=2^{-|V|}\sum_{x\ne0,\ y\ne0}
               d(x,y)\chi_x(X)\chi_y(Y).
$$
The subtracted terms disappear because each depends on
only one label. The two characters here can use the full
colour spaces, which need not commute locally.

More precisely the mixed criterion is equivalent to
writing $d$ as a nonnegative sum of rectangle indicators
$$
 \{x:\chi_x|_P=\alpha\}\times\{y:\chi_y|_Q=\beta\}
$$
with the two compatible subspaces and nontrivial
characters of that criterion. A lifted product contributes
$|P||Q|$ times this indicator by character orthogonality,
and one-colour terms cancel in the difference. Conversely
Fourier inversion recovers the mixed array. The inequality
gives $d\ge0$. It leaves open whether these particular
rectangles suffice. The [mixed face](mixed-face.md) gives a
case where rectangles are necessary even with arbitrary
local axes and an example separating the two tests.

## Formalization

Written proof, without Lean formalization. Run
`python3 -B spectral_difference_check.py` with assertions
enabled. The [integer check](spectral_difference_check.py)
tests every disjoint pair on all 33,866 labelled simple
graphs of orders two through six. It checks the squarefree
full coefficient, the exact support test and the inequality
with integers at $t_i=1/(2|V|)$, and the equality criterion
on all bipartite inputs.
