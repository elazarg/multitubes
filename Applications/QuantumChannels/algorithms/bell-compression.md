# Compressing the joint party to one qubit per control

Choose $m$ sites of a graph. The question is whether a positive
colour transpose has a product preparation over those sites
individually and everything else as one party. The graph may have
millions of qubits. Each test below uses only $m$ pairs of qubits.
One half of each pair belongs to the joint party. A single real
polynomial of degree at most $m$ specifies the allowed noise along
each ray.

There are two reductions. The first is exact on any graph-diagonal
input, even with correlated noise. The second describes which tests
suffice over **all** environments for independent noise. It uses
the [signed logarithm](signed-log.md) and sharpens the
[auxiliary graph construction](three-controls.md).

## A test on pairs

Let $B$ be the chosen sites, $F=G[B]$, $H=G-B$. Use binary
vectors and write $N$ for the adjacency of $F$, $M$ for the
adjacency from $B$ to $H$. Put $\chi_x(y)=(-1)^{x\cdot y}$.
Use the graph basis with plus signs at the indicated sites and
minus signs elsewhere. Write $p(x,b)$ for the diagonal entries,
with $x$ on $H$ and $b$ on $B$.

On a new register of $m$ qubits and the $m$ chosen sites put
$$
 |\Phi_{u,v}\rangle=(I\otimes X^u Z^v)
             2^{-m/2}\sum_z|z\rangle|z\rangle .
$$
The register is a single party. Its factors may be entangled.

**Orbit theorem.** An input is separable over the stated parties
if and only if, for one $x$ per coset of $\operatorname{im}M$,
the Bell-diagonal operator with entries
$$
             d_x(u,v)=p(x+Mu,v+Nu)                               \tag{1}
$$
is separable over the register and the $m$ individual controls.
Repeated entries when $M$ has a kernel must be retained.

**Proof.** In the graph basis of $H$ the full graph vector is
$$
 2^{-m/2}\sum_z(-1)^{|z|+e_F(z)}\chi_b(z)
                   |x+Mz\rangle_H |z\rangle_B .
$$
The cosets are orthogonal sectors of the joint party, so each
can be projected out locally. On the register use instead
$$
 |\psi_{u,b}\rangle=2^{-m/2}\sum_z(-1)^{|z|+e_F(z)}\chi_b(z)
                           |u+z\rangle |z\rangle .
$$
Multiplying register basis vector $|w\rangle$ by
$(-1)^{|w|+e_F(w)}$ takes this to $|\Phi_{u,b+Nu}\rangle$
up to sign, by polarization of the edge count.

Map $|w\rangle$ to $|x+Mw\rangle_H$. The projectors then
give the desired sector with multiplicity $k=|\ker M|$.
Conversely map $|x+Mw\rangle_H$ to
$k^{-1/2}\sum_{a\in\ker M}\chi_c(w+a)|w+a\rangle$, and apply
$Z^c$ on the controls. This is independent of the representative
$w$. The graph vector labelled $(x+Mu,b)$ becomes a superposition
of $|\psi_{u+a,b}\rangle$ with coefficients $\chi_c(u+a)/\sqrt k$.
Averaging over $c$ gives exactly the uniform mixture. Both
operations preserve the product cone. This proves (1).

## One polynomial for all environments

For every simple graph, let $K_S$ be its stabilizer products,
$t_S=\prod_{i\in S}t_i$, $h_G(S)=(-1)^{|S|+e_G(S)}$ and put
$$
 A_G(t)=\sum_S(-1)^{e_G(S)}t_S K_S,\qquad
 Z_G(x)=\sum_S h_G(S)t_S\chi_x(S).
$$
Here $Z_G(x)$ are the eigenvalues of $A_G(t)$. On bipartite
graphs this is the colour transpose multiplied by $2^{|G|}$.
On other graphs it is a signed operator defined by the formula.

For one positive number $a_d$ per nonzero binary mask on $B$ put
$$
 L_a(u)=\prod_{d:\,d\cdot u=1}a_d,\qquad
 c_d=\max(a_d,1/a_d),\qquad
 P(s)=\sum_{S\subseteq B} h_F(S)t_S L_c(S)s^{|S|}.              \tag{2}
$$
**Universal test.** Fix $F$. The following are equivalent.

1. In every simple graph inducing $F$, every positive semidefinite
   $A_G(t)$ is separable over the controls and their complement.
2. For every choice of $a_d>0$ and $0\le t_i\le1$ on $B$ with
   $P(s)>0$ throughout $[0,1]$, the Bell table
   $$
   d(u,v)=\sum_{S\subseteq B} h_F(S)t_S
             \chi_{v+Nu}(S)L_a(u+S)                             \tag{3}
   $$
   has a product preparation over the register and the controls.

The second assertion suffices for the physical bipartite problem.
Necessity here uses arbitrary signed graphs. A failure on a
nonbipartite auxiliary graph would require a further argument
to produce a physical counterexample.

**Realizing (3).** For each nonempty $d$ add one auxiliary vertex
adjacent to exactly $d$, with coherence $(c_d-1)/(c_d+1)$.
The auxiliaries are independent. At all minus on the auxiliaries,
a control selection $S$ multiplies their contribution by $L_c(S)$
relative to the empty selection. Hence the all-minus value when
the controls are scaled by $s$ is a positive constant times $P(s)$.
At $s=0$ all signs are strictly positive. Until the first zero,
the all-minus value is smallest by the signed logarithm. Thus
the polynomial test ensures strict positivity of every sign.
Conversely a strict pass at one remains strict as the controls
shrink by averaging signs. Choose plus signs exactly at the
auxiliaries with $a_d<1$. Flipping the auxiliary signs at $Mu$
gives the multiplier $L_a(u+S)$ instead, again up to a positive
constant. Equation (1) gives (3).

**Exhaustion.** At a strict pass on the original graph let
$$
 -\log Z_H(x+Mu)=\sum_d g_d(x)\chi_d(u).
$$
The convergent series for the negative logarithm has nonnegative
coefficients. Group exponents by their parity image under $M^T$.
Then $|g_d(x)|\le g_d(0)$. In particular
$Z_H(x+Mu)/Z_H(x)=L_a(u)$ with $a_d=\exp(2g_d(x))$.
Fixing the control selection now gives (3) from (1).
At $x=0$ the corresponding polynomial is strictly positive
because it is the all-minus value divided by $Z_H(0)$ along the
control ray. Realize this case on the auxiliary graph as above.
Replacing $\exp(2g_d(0))$ by $\exp(2|g_d(x)|)$ only decreases
auxiliary coherences, preserving strict positivity by averaging
signs. Hence (2) passes also for this $x$. Take limits from
strict passes by uniform dephasing for singular inputs.

In fact only the first zero on each nonzero ray of control
coherences needs testing. Fix $a$ and raise the controls
proportionally. Until the first zero of $P$ the auxiliary graph
passes strictly. A zero occurs no later than the first control
reaching coherence one, because averaging down to that site then
gives a zero. At the first zero take a limit. All earlier Bell
tables are obtained by dephasing the controls, which mixes their
$v$ labels independently in (3). The ray with all controls zero
is diagonal in their computational basis.

For one control write $a=a_1$ and $t=t_1$. The four Bell weights
are $1\pm ta$ and $a\pm t$. The polynomial $1-st\max(a,1/a)$
reaches zero at $st=\min(a,1/a)$. Up to this threshold each
weight is at most $1+a$, half the total, so the table is a
mixture of pairs. Indeed the polytope of entries between zero
and one summing to two has just pair indicators as vertices.

This proof needs no search over ambient graph sizes. It also
explains why arbitrary input weights on the all-minus slice
are too permissive. The [path obstruction](path-transfer.md)
applies to that larger class.

At fixed control settings, [convex mixing](bell-extremes.md)
removes many auxiliary neighbourhoods. It also has a limit.
Some signed tables need quadratically many active masks even
when the mixture may use arbitrary signs and neighbourhoods.

## A common product cone

For a Bell table a product of Pauli eigenstates on the controls
with an arbitrary state of the register yields a mixture of
indicators of boxes. A box chooses any two of the four labels
$(u_i,v_i)$ at each site and takes the Cartesian product.
Indeed a control Pauli translates the label by one nonzero bit
pair. The graph probabilities of its eigenstates are invariant
under that translation. Conversely, a box projector is invariant
under those single-site dephasings. Conditioning on their joint
outcomes gives the required product mixture. Thus nonnegative
box decomposition is an exact test with Pauli controls. More
general product decompositions allow tilted axes.

The dimension $4^m$ concerns each sector. A given input may
have exponentially many sectors, and deciding membership in the
unrestricted product cone can be expensive even on the smaller
system. The [four-control calculation](four-controls.md) uses
the same boxes across all graphs.

## Formalization

Written proof without Lean formalization. The
[checks](bell_compression_check.py) compare direct graph spectra,
polynomial tables and the two local maps, including repeated
preimages at deficient rank.
