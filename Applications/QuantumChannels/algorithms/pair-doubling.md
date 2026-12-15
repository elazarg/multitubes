# One representative for a pair

Call a graph certified if the squarefree operators of all its
induced subgraphs are sums of products of one-qubit Pauli
eigenprojectors with nonnegative weights.

**Theorem.** In a bipartite graph, keep just one site of a given
degree-two neighbourhood. The original graph is certified if and
only if the reduced graph is certified. There is no bound on
either colour.

The issue is the first doubling. The odd-copy rule already takes
one site to three, but deleting a site from a certificate of the
full operator need not give the smaller operator. Here the two
odd parts that must be prepared turn out to be proportional at
each degree in the two neighbours.

**Proof.** It suffices to add one twin $g$ to $f$ with neighbours
$N=\{a,b\}$. Work on any induced subgraph retaining both copies.
If a neighbour is absent use the block rule at leaves or isolates.
Remove both copies to obtain $H$. Use squarefree variables and put
$$
 F=\prod_{i\in H}(I+z_i K_i^H)/Z_H,\quad
 R=Z_H(-_N z)/Z_H,\quad T=Z_a Z_b,\quad
 A=(F+TFT)/2,\quad D=F-A .
$$
Here $-_N$ flips the two signs. Write $C\succeq_\pm L$ if
both $C\pm L$ are in the Pauli product cone coefficientwise.
As in the [odd-copy proof](squarefree-twins.md#separating-the-copies),
group a preparation of the linear coefficient
$(R+X_f T)(A+Z_f D)$ by its axis at $f$. The identity parts obey
$$
 P_X+P_Y+P_Z=RA,\qquad
 P_X\succeq_\pm TA,\quad P_Y\succeq_\pm -iTD,\quad
 P_Z\succeq_\pm RD .
$$
We can require $RP_X-A$ in the cone. Indeed assign all terms
omitting $z_a,z_b$ to the $X$ axis, resolving $a,b$ in the
computational basis. This gives $P_X\ge F_0$ for $F_0=F|_{z_a=z_b=0}$.
Use the [even-part bound](squarefree-twins.md#what-has-to-be-paid-for)
$RF_0\ge A$ and nonnegativity of $R$.

Write $Z_H/Z_{H-N}=1-r_a z_a-r_b z_b+r_{ab}z_a z_b$.
With $K_i=K_i^H$ we have
$$
 D=\big(z_a K_a+z_b K_b+z_a z_b(r_a K_b+r_b K_a)\big)F_0,
 \qquad [z_i]R=2r_i\quad(i=a,b).
$$
Thus $RD$ agrees with $D$ in contact degree one and equals
$3D$ in degree two. Let $L$ multiply coefficients in contact
degrees zero, one and two by $0,1,1/3$ respectively. Both
$L$ and $2R-L$ preserve the cone, since $R$ has constant
one and nonnegative coefficients. With $W=L(P_Z)$ this gives
$$
 W\succeq_\pm D,\qquad 2RP_Z-W\succeq_\pm (2R^2-1)D .
$$

The two-copy denominator is $Z_H(1-(z_f+z_g)R+z_fz_g)$.
Hence the coefficient of $z_f z_g$ in the quotient is
$$
 \big(2R^2-1+R(X_f+X_g)T+X_fX_g\big)(A+Z_fZ_g D).
$$
Take the four preparations
$$
 \begin{aligned}
 &W-Y_fY_gD, &&2RP_Z-W+Z_fZ_g(2R^2-1)D,\\
 &R(P_Y-iY_fZ_gTD), &&R(P_Y-iZ_fY_gTD).
 \end{aligned}
$$
Each follows by conditioning on the displayed axes. What remains
is diagonal in $X_f,X_g$. Equal signs $\epsilon$ give
$2R(P_X+\epsilon TA)$ and opposite signs give $2(RP_X-A)$.
Both are in the cone. This covers the full coefficient, and
deletion gives the converse. $\square$

At three contacts the shortcut breaks down. In contact degree
three the coefficient of $K_1 K_2 K_3 F_0$ is one in both
odd parts, whereas that of $K_1 F_0$ changes from
$2r_2r_3-r_{23}$ to $10r_2r_3-r_{23}$. The ratios here use
the background with all three contacts removed.

There is a [different parity calculation](mixed-copies.md)
at any degree if some copies already have fixed noise levels.

## Replacing links by networks

Suppose every subgraph of a bipartite graph is certified, allowing
edge deletions. Replace an edge or a two-edge path with an internal
vertex of degree two by a bipartite two-terminal series-parallel
network with the same endpoint colours. All subgraphs are still
certified. One may repeat the operation. A network starts with an
edge and uses series or parallel composition with fresh interiors,
identifying coincident edges.

To prove this, represent a link by an edge between opposite colours
or a two-edge path between equal colours. Expand one composition at
a time, starting at the root. Parallel children give the same edge
or two copies of the same pair, covered by the theorem. Series
children give a path of length two, three or four. Length two is
the old link. At length three the [path rule](path-reduction.md)
requires both choices of the endpoint edge, available by deletion.
At length four the shortcut gives a two-edge path and the other
choice gives a hanging edge. A broken path leaves only hanging
paths and isolated pieces. These arguments allow arbitrary deletions
elsewhere. If a direct edge occurs twice in a parallel composition,
expand one occurrence retaining the edge for the other, using the
same two choices at length three. This proves the assertion by
induction.

## Two consequences on five terminals

For the whole simplex on five terminals it now suffices to certify
one graph on $47$ sites including its induced subgraphs. Take one
site per pair and two per larger type, using the
[two-copy theorem](squarefree-twins.md) on the latter. Requiring
terminal degrees at least two leaves $373{,}479{,}904$ families
up to terminal permutations, including solved cases. In the
[orbit count](squarefree_layer_counts.py) allow multiplicities
zero and one on cycles of pairs and zero through two elsewhere.
In particular arbitrary repetitions of pairs are allowed alongside
one occurrence of every larger type by the
[distinct-type calculation](squarefree-flow.md).

In the [sixth-terminal theorem](physical-transfer.md) the absence
condition may be dropped when $|A\triangle D|\le2$. In its
opposite orientation the uniqueness condition on $i$ may be
dropped when $i$ meets at most one of the other four terminals.
Indeed the site that must stay formal has degree at most two in
the merged graph. Keep it and one further representative of its
type if needed. This is certified by the theorem or the leaf rule.
Split the further representative and the remaining types as before.

The [same-colour replacement rule](same-colour.md)
allows any bipartite piece of order at most eight in place
of a two-edge path with an internal site of degree two.

## Formalization

Written proof without Lean verification. The [integer check](pair_doubling_check.py)
compares the contact multipliers and the two-copy expansion against
direct reciprocals, and checks both orbit counts.

```sh
python3 -B Applications/QuantumChannels/algorithms/pair_doubling_check.py
```
