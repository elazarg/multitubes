# When all the weights must return to one

Can choosing a [smaller simplex](weighted-simplex.md) separately
at every thermal input bypass the squarefree conjecture?
There is an obstruction even if we can choose the weights after
seeing the exact threshold and prepare only the vertices that
receive positive mass.

**Theorem.** The following assertions are equivalent.

1. On every bipartite graph the squarefree operator $Q_G$ is
   fully separable.
2. At every positive uniform colour threshold on every connected
   bipartite graph one can choose positive edge weights at most
   one so that the state belongs to the weighted simplex and
   all vertices used with positive mass are fully separable.

The same equivalence holds with preparations by Pauli products.
The first assertion implies the second by taking all weights one.
The converse will follow by adding leaves at a single site.
It concerns this particular way of proving the physical conjecture.
A product mixture for the physical state need not prepare the
vertices of any one simplex. Even allowing
[groups of subexponential size](simplex-groups.md) at positive
independent thresholds would force the squarefree conjecture.

## The freedom left at a single root

Fix a connected bipartite graph $G$ with at least two sites.
Choose a root $o$ and give every other site coherence $u$.
Take $u>0$ small. On $U=V-\{o\}$ write
$$
 R(z)=\frac{Z_U(-_{N(o)}z)}{Z_U(z)},\qquad t_o=1/R(u).
$$
Here $u$ in a multivariate argument denotes the constant vector.
This gives a singular pass. The graph off the root passes
strictly for small $u$. Starting at zero root coherence, the
first zero must occur at the all-minus label, where the value
is $Z_U(u)(1-t_o R(u))$.

Let $d_j$ be the distance from $o$ to $j$, and $m_j$ the number
of shortest paths, including $m_o=1$. Direct every edge outwards
from the root. Bipartiteness ensures that its ends are always
in consecutive layers. Write $i\to j$ for this orientation.

**Proposition.** In any weighted simplex containing this input,
every $p_{ij}=1-O(u)$. More precisely, in the coordinates
$$
                 c_{ij}=\frac{-\log p_{ij}}{2u}
$$
the admissible sets converge as $u\downarrow0$ to the polytope
$$
    c\ge0,\qquad \sum_{i\to j}m_i c_{ij}\le m_j
                            \quad(j\ne o).
$$
Each sum is over the immediate predecessors of a fixed site.
Thus at first order the constraints separate by the more distant
endpoint. For a unique shortest path one gets $c_{ij}\le1$.
If two paths reach a site via different predecessors, each with
one path, their two variables have sum at most two.

**Proof.** Consider bounded nonnegative $c$ and delete a nonempty
set $T$ missing $o$. Boost the remaining coherences as in the
membership test. Write $R_{-T}$ for the ratio on $U-T$ and
$u'_i=u\exp(2u\sum_{j\in T\cap N(i)} c_{ij})$ for $i\in U-T$,
using symmetric edge subscripts. With $k=\min_{j\in T} d_j$,
the logarithmic margin at the root is
$$
\begin{aligned}
 &\log R(u)-\log R_{-T}(u')-2u\sum_{j\in T\cap N(o)}c_{oj}\\
 &\qquad=(2u)^k\sum_{j\in T,\ d_j=k}
          \left(m_j-\sum_{i\to j}m_i c_{ij}\right)
           +O(u^{k+1}).
\end{aligned}
$$
Nonnegativity is exactly the boosted colour test, since the
graph off the root still passes strictly. If $T$ contains the
root, the whole boosted graph passes strictly for small $u$.

To prove the expansion, $\log R$ retains twice the coefficients
of $-\log Z_U$ with odd total exponent at neighbours of $o$.
Each monomial has connected support meeting the first layer.
The first terms lost on deleting $T$ must therefore have degree
at least $k$. At equality they are precisely shortest paths to
the nearest deleted sites, omitting $o$. Every such path is
induced and has just one first-layer site. The squarefree
coefficient of $-\log Z$ on a path of $k$ sites is $2^{k-1}$.
Indeed extracting one endpoint gives the sign ratio flipping
its neighbour. To extract all remaining sites in its exponential,
only one logarithm term can occur, since each term must use
that neighbour. This doubles the coefficient on the shorter
path, starting at one.

For $k\ge2$ a boost can first affect a term reaching layer $k-1$.
Only shortest paths to that layer contribute at order $u^k$,
each with one boosted endpoint. For $k=1$ the root boost itself
supplies the entire subtraction at order $u$. This proves the
formula with uniform remainder on bounded sets by analyticity
at zero.

It remains to justify boundedness. For one edge $i\to j$ take
$c_{ij}>m_j/m_i$ fixed and all other coordinates zero. Deleting
just $j$ fails for small $u$. By nesting, every admissible
vector must have a smaller coordinate there. There are finitely
many edges. Now every limit point satisfies the claimed inequalities
by singleton deletions. Conversely for any fixed $0<\eta<1$,
multiplying the whole polytope by $1-\eta$ gives strictly
positive leading margins for every nonempty deletion missing
the root. These margins are uniformly bounded away from zero
after division by $(2u)^k$. The scaled polytope is therefore
admissible for small $u$, proving Hausdorff convergence. $\square$

## Forcing the original operator with uniform noise

**Proof of the theorem.** Attach $a$ new leaves to $o$.
There are uniform thresholds $u_a\to0$ satisfying
$$
          u_a\left(\frac{1+u_a}{1-u_a}\right)^a R(u_a)=1 .
$$
Indeed the left side vanishes at zero and tends to infinity
with $a$ at any fixed sufficiently small positive argument.
It is increasing near zero since $\log R$ has nonnegative
coefficients. Summing out each leaf with its all-minus sign
multiplies the polynomial by $1-u_a$ and the root coherence
by $(1+u_a)/(1-u_a)$. The other sign inverts this last factor
and gives prefactor $1+u_a$. Thus the uniform state passes
with equality by the rooted construction and local dephasing.

Choose weights as in assertion 2. Every boosted deletion of
core sites alone must pass. Summing out the leaves with all
minus signs gives the corresponding boosted deletion of the
rooted input on $G$. If the root was deleted the leaves are
isolated and one can simply average over their signs. Thus
the restrictions of the weights to $G$ are admissible in
the proposition, so they tend to one.

The vertex indexed by exactly the core sites has positive mass
for all large $a$. Indeed if $l$ is a leaf, delete just $l$.
After summing out the others, the boosted root coherence is
the old threshold times
$(1-u_a)/((1+u_a)p_{ol})$. It cannot exceed the threshold.
Hence $p_{ol}\ge(1-u_a)/(1+u_a)>u_a$ for large $a$.
The coefficient of the core vertex contains the strictly
positive factor $\prod_l(1-u_a/p_{ol})$ times a positive
monomial divided by the product of internal weights.

Condition this prepared vertex on computational zeroes at all
leaves. Up to normalization we get $Q_G(p)$ with the restricted
weights. Take the limit on the fixed graph $G$. The separable
cone is closed, as is the cone generated by Pauli products.
This proves assertion 1 for connected graphs of order at least
two. Singletons are immediate and components multiply. $\square$

## A concrete obstruction to changing only the weights

On the [eight-site example](weighted-simplex.md#repairing-a-negative-coordinate)
take root $0$ and $u=1/256$. Every edge weight must exceed
$97/100$. This follows by the single-edge test, since nesting
allows all other edges to return to one. The smallest of the
ten lower bounds is
$$
             \frac{71205442645592835}{72331358926732031}.
$$
In the triangular expansion, the same coordinate as before
is at most $3-4(97/100)^6<0$. The two positive cycles have
weight at most one and all four negative cycles have six
edges. Thus no admissible weights repair the rule at this
input, although the graph has a different product preparation.
The same obstruction occurs on the induced core for all
sufficiently large uniform leaf extensions.

## Formalization

Written proof without Lean verification. The [checker](rooted_weights_check.py)
expands the boosted deletion polynomials through their first
possible order in 4,561 cases on bipartite blocks from four
through seven sites. It uses $1/p_e=1+2u c_e$, which has
the same first derivative as the exponential. It also checks
every induced sum and all edge bounds in the example by exact
rational arithmetic. Run `python3 -B rooted_weights_check.py`
in this directory.
