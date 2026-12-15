# A coherence budget independent of the surrounding graph

Does a separability test valid near a fixed threshold survive
the addition of a million nearly dephased qubits? The
[connected extension theorem](weak-extension.md) gives a
neighbourhood for each finite graph. Here one budget works for
all of them. The exceptional sites may interact across the two
colours, and the surrounding graph need not be random.

**Theorem.** Fix a connected bipartite graph $H$ and a positive
singular colour-PPT input on it. Suppose its colour transpose is
interior to the separable face on its support relative to all
trace-one Hermitian operators on that support. There are a
neighbourhood of the old coherences and a number $\eta>0$
such that the following holds in every connected bipartite
graph containing $H$ as an induced subgraph. Use any old
coherences in the neighbourhood. On the added sites $U$ allow
arbitrary nonnegative coherences with
$$
                        \sum_{j\in U} t_j < \eta .
$$
Then the all-minus colour eigenvalue decides full separability.
At a positive singular pass the test also works locally among
arbitrary states. The latter neighbourhood may depend on the
whole graph.

In particular, suppose the hypothesis holds at every positive
singular pass of $H$. Then for each $\beta>0$ a single budget
works for all old coherences at least $\beta$, with colour PPT
as the test. Thus on a graph with $n$ sites per colour one can
put coherence $c/n$ outside the core for every sufficiently small
fixed $c>0$. The restriction on the core is essential to the
argument. Measuring the exterior in the computational basis
recovers the old input up to local signs.

Two uniformity problems arise. A projection on many new sites
may need product vectors whose coefficients are extremely small.
We show how to free just three qubits in a Pauli measurement.
Even with bounded lifts, elimination along a long path could
multiply losses at every step. We show that an unbranched
interval costs a bounded number of steps in total.

## Three free qubits

Use the connected extension notation, with $h_A=(-1)^{|A|+e(A)}$
and $K_A$ the corresponding stabilizer product. For an ordinary set $T$
work on $H\cup T$ and write $k=|H|$. A top entry means the
coefficient of $K_{T\cup J}$ for some $J\subseteq H$. We seek
fully separable tables of zero all-minus evaluation with
prescribed top entries. Use unnormalized tables, so the
constant coefficient is trace divided by dimension.

Let $M$ be the binary adjacency matrix from $T$ to $H$.
Whenever
$$
                     |T|-\operatorname{rank}M\ge3,             \tag{1}
$$
every top vector is attainable. A signed coordinate vector
has a lift with constant coefficient at most eight. This is
sharp, even with no old sites. Only three qubits need axes
outside the Pauli bases. Neither connectivity nor any
assumption on the old state is needed for this projection.

Work after colour transpose, which only changes coefficient
signs. The allowed products are orthogonal to the all-minus
graph vector, and we take their stabilizer twirls. Scale a
normalized product projector by the dimension so its coefficients
after twirling are Pauli expectations. Group the top strings
according to their local axes on $T$. These are $X$ or $Y$
at every site, with the choice determined by $M{\bf1}_J$
and the internal degrees in $T$.

Choose three sites whose removal leaves the row span of $M$
unchanged. Fix the target pattern and put the other sites
of $T$ in plus eigenstates of those axes. Every other pattern
has zero expectation, since disagreement must occur also on
the fixed rows. Put the old sites in a product eigenbasis of
the target old Pauli string, using $Z$ at identities, and
range over all its words. For each word we will realize
either sign of the product of the three remaining axial
expectations, with magnitude at least $1/8$.

Indeed contract the all-minus graph vector against the fixed
eigenstates, including the old word. In the target eigenbases
on the last three qubits the resulting normal is zero or has
a definite parity, by the target stabilizer. We need a product
orthogonal to this normal. For a desired parity with a missing
word, take that word. Otherwise it has all four amplitudes
of equal modulus. To see this, the conditional normal is a
stabilizer state. A Pauli measurement either has fixed outcome
or replaces one anticommuting stabilizer generator by the
measured Pauli, after making the others commute with it.
The eigenbasis changes are Clifford operations. The diagonal
of a stabilizer projector is uniform on the solutions of
the diagonal stabilizer equations, by character summation.

Relabel the desired parity as even by a bit flip if necessary.
Single-site phases make the four amplitudes equal, since the
three pair sums of three phases can be prescribed arbitrarily.
In these coordinates take
$$
             \left(\frac{\sqrt3|0\rangle+i|1\rangle}{2}
                         \right)^{\otimes3}.                   \tag{2}
$$
The three weight-two terms cancel the constant in the overlap.
Each axial expectation is $1/2$, giving the claimed product
after undoing the relabelling.

Choose the sign for each old word so the target expectation
has the requested sign, accounting for its old eigenvalue and
the Pauli string sign. Scale by the reciprocal magnitude and
average uniformly over old words. The target coefficient is
now exactly $+1$ or $-1$. For any other entry of the same
pattern the axial product cancels in the ratio to the target.
The average is zero by orthogonality of distinct old Pauli
strings, since the old flip sets differ. Thus the lift has
only the requested top entry and costs at most eight.

For sharpness take $T$ to be a three-site path with no old
sites. The all-site axes are $Y,X,Y$. In those bases the
normal fills its parity class. Indeed a diagonal stabilizer
must select each leaf exactly when it selects the centre,
so only the all-site constraint remains. Orient the axes
to make that parity even. For a product with positive axial
product, flip an even number of bits to make the three
expectations positive. Let $r_i<1$ be the resulting absolute
amplitude ratios. Orthogonality and the triangle inequality give
$$
           1\le\sum_{i<j} r_i r_j\le\sum_i r_i^2 .
$$
Concavity and monotonic decrease of $\log((1-x)/(1+x))$
on $[0,1)$ give $\prod_i\frac{1-r_i^2}{1+r_i^2}\le1/8$, where
the product is over the ratios. Thus reaching the positive
unit coordinate costs at least eight, even by mixing.

The three in (1) is sharp for this universal projection claim.
Take no old sites and just one edge. Its graph normal is a
Bell vector. In local bases taking it to
$(|00\rangle+|11\rangle)/\sqrt2$, a product $u\otimes v$
orthogonal to it has $v$ orthogonal to $\bar u$. Each signed
nonidentity stabilizer fixing this Bell vector has form
$P\otimes\bar P$ in these bases, using a local Clifford
change. Its expectation is $-\langle u|P|u\rangle^2$ for
unit factors. In particular the sole top coordinate is
confined to a half-line.

## The cost tends to one

In fact let $m=|T|-\operatorname{rank}M$ grow and free all
$m$ redundant rows at first. The same lifting cost tends to
one uniformly. In the missing-word case the cost is already
one. Otherwise orient the desired parity as even. Label its
words by the first $m-1$ bits $x$, with the last bit given
by their parity. Up to a global scalar the amplitudes are
$$
          \prod_i \xi_i^{x_i}
                 (-1)^{\sum_{i<j} b_{ij}x_i x_j}
$$
for phases $\xi_i$ and binary $b_{ij}$. Indeed the flip
sets of the stabilizers span the even words. Their dimension
is $m-1$ since the diagonal subgroup has order two. Choose
a stabilizer flipping each bit together with the last one.
The ratio when setting that bit from zero to one is a phase
times a parity character of the other bits. Setting the bits
in order gives the displayed form.

Pick a set of $q$ positions on which all pair labels agree,
and fix the other first bits to zero. We may take $q$ tending
to infinity at least logarithmically. Successively keep a
vertex and restrict candidates to the larger class by its
edge label, then take the larger class of kept vertices by
their chosen label. If the common label is one, the quadratic
sign at weight $l$ is $i^l(-i)^{l\bmod 2}$, removable by
single-site phases including one on the last bit. Thus the
remaining $s=q+1$ sites have constant even amplitudes after
phase changes. Use the unit vector with entries
$\cos(\pi/(2s)),i\sin(\pi/(2s))$ at each. The even sum in
the overlap is $\cos(\pi/2)=0$. For $s\ge3$ the cost is at most
$\cos(\pi/s)^{-s}=1+O(1/s)$, tending to one. No lift can cost less than
one since the absolute expectation of a Pauli is at most one.

## Keeping the number of lower terms bounded

We use the linear sections $J_T$ of the connected extension
proof. Each has identity top block. For nonempty $T$ it has
zero all-minus evaluation. On components of $T$ not touching
$H$ always factor out the scalar triangular columns $P_D$.
Their inverse entries $f(D,R)$ have modulus at most one, by
the [scalar inversion argument](dense-parity.md#retaining-a-support).
Call the remaining ordinary set active. A contact is a site
adjacent to $H$.

For no contacts use the old table times $P_T$. With just one
contact $j$ use the one-site section joined to $P_T$ as before.
There are only finitely many old neighbour sets. With at least
two contacts we need a section on the active set, now denoted
by $T$, having at most $C$ nonzero ordinary blocks of norm at
most $C$ each, for a constant depending only on the fixed core
and old point. Use any fixed norm on old tables. For
$|T|\le k+2$ the two-contact projection of the connected
extension proof and finiteness suffice.

For larger $T$ choose a triple as in (1) among the first
$k+3$ sites in order of distance from $H$ in $H\cup T$.
These sites have distance at most $k+3$. For each pattern
let $Y_0$ denote the sites of $T$ with axis $Y$ in that pattern,
and write $O(B)$ for the odd neighbourhood of $B$ in $H\cup T$.
Consider the binary space
$$
            B\subseteq T,\qquad O(B)=B\cap Y_0.                 \tag{3}
$$
Its strings act trivially on $H$ and use the prescribed axes
or identity on $T$.

If (3) contains a nonempty proper $B$, each top string
$K_A$ of the pattern can be lifted with either sign by
$$
               (I-h_B K_B)(I\mp h_B K_{A\triangle B}).
$$
The factors commute locally, the first enforces zero
evaluation and the only top term is $\pm K_A$. Otherwise (3) has dimension
at most one. Use the three free qubits. Any surviving string
$K_E$ must obey $O(E)=E\cap Y_0$ on the fixed sites of $T$.
These equations are independent. By symmetry of adjacency,
a dependence would give a nonempty solution of (3) supported
on the fixed sites, hence proper. The solution space therefore
has dimension $k+3$. Thus at most $2^{k+3}$ strings survive,
and each coefficient is bounded by the constant coefficient.

Let $A_J^+,A_J^-$ be the resulting lifts of the two signs of
each top coordinate. To get a linear section on a uniform
neighbourhood of the old point $v^0$ use
$$
 J_T(v)=\sum_{J\subseteq H}
 \frac{(2v_\varnothing+v_J)A_J^+
              +(2v_\varnothing-v_J)A_J^-}{2}.
$$
Indeed $v^0_\varnothing=1$ and $|v_J^0|\le1$. All coefficients
in this combination stay positive. This proves the block bounds.
It also gives a restriction on every surviving lower term.
At a site farther than $k+3$ from $H$, its Pauli must be
identity or the prescribed top axis. This holds in both
constructions, including after transposing back.

## Inverting along a path

For $S\subseteq T$ write $F(T,S)$ for the linear map to the
old coefficient at $J_S$ when inverting the table with only
ordinary mask $T$ and arbitrary old vector there. The old
vector always uses the dressed generators of the ambient graph.
In the expansion of the independent exterior we have
$$
 v_S=\sum_{D\subseteq U-S}t_D F(S\cup D,S)v,\qquad
 F(S,S)=I, \qquad t_D=\prod_{i\in D}t_i .                     \tag{4}
$$
Here $v$ is the old input table. All choices are made once per
active set, so taking a restriction keeps the same sections.

In inversion, immediately factor out all components disjoint
from the core, paying a single scalar inverse coefficient of
modulus at most one for the prescribed output on them.
This is valid because no new ordinary site is introduced.
If only one contact $j$ remains, stop as well. Let $B$ be
the bottom map of the one-site section, whose top is identity.
The inverse is $f(T,S)$ times identity for $j\in S$ and
$f(T,S)B$ otherwise. To see this, expand $K_T$ in scalar
columns. On masks omitting $j$, applying $B$ to all the old
coefficients leaves their zero sum unchanged. On masks
containing $j$ nothing changes. This gives exactly the
joined-column expansion.

Otherwise subtract the leading section and recurse at each
proper lower block still containing the required active output.
There are at most $C$ choices with norms at most $C$.
Every such step loses a site outside $S$. Increasing a
constant $C_1$ if necessary gives
$$
                   \|F(S\cup D,S)\|\le C_1^{1+|D|}.
$$
Hence $v_S-v$ tends uniformly to zero with $\sum_U t_j$,
by bounding the nonempty terms in (4) by a constant times
$\exp(C_1\sum_U t_j)-1$. This prepares every output touching
$H$ once the budget and old neighbourhood are small enough.

For a nonempty output $S$ with no contact, we need a different
bound. In $H\cup S\cup X$, where $X\subseteq U-S$, choose a
shortest path from $H$ to $S$ if one exists. Write $P$ for
its internal sites in order $j_1,\ldots,j_m$ and put
$r=|X-P|$. For every $D\subseteq X$ we claim
$$
                    \|F(S\cup D,S)\|\le C_2^{1+r}.             \tag{5}
$$
In particular the bound is independent of path length.

Distinguish the first $k+3$ sites of $P$ if present, the last
site, and all sites of $P$ adjacent to $X-P$. There are at
most $k+4+3r$ distinguished sites. A neighbour off the path
can meet only three consecutive positions, by shortestness.
The other sites form at most $k+5+3r$ intervals. In the full
support each interval has only the two path edges per vertex.
All its vertices are farther than $k+3$ from $H$, even before
any deletions. Thus at every recursive step involving them
the frozen-axis rule applies. The bounded-size exceptions to
that rule cannot reach such distances in an active set.

Consider one interval. Initially its active part is either
intact or consists of at most two end segments, since any
piece reaching neither end is detached from $H$. A proper
end segment has a free end of degree one. At any step the
retention bits at the two neighbours of a degree-two internal
vertex must agree, since its prescribed axis is $X$. This
applies even when the vertex is dropped, as a lone $Z$ is
also forbidden. At a free end the axis is $Y$, so its
retention bit must equal that of its sole neighbour.
Thus a proper end segment stays or disappears as a whole.
Shortening by detaching a component can only remove the
entire segment.

On an intact interval the bits repeat with period two.
At the first actual loss no two consecutive sites survive,
so all but at most the two endpoints factor out immediately.
This includes intervals of length one or two. Thus at most
three steps can remove sites of any one interval on a
recursive branch. All remaining steps lose a distinguished
site or a site of $X-P$, since the required sites of $S$
cannot be lost. The depth is at most
$$
                 k+4+4r+3(k+5+3r).
$$
The uniform branching and norm bounds prove (5).

## Paying for the first connection

Use $\ell$ for the old all-minus evaluation, $\ell_N$ for
its sign reversal on $N$, and $L(v,t)$ for the full evaluation.
Let $Z_U$ be the exterior signed polynomial and $p_S$ the
coefficient in (4) for the scalar columns alone with old
input one. Both are uniformly close to one. As in the
connected extension proof consider
$$
               E_S=Z_U\ell(v_S)-L(v,t)p_S .
$$
By component factorization a monomial with nonzero coefficient
must contain a path from $H$ to $S$ among its variables.
On any inclusion-minimal set $P$ of connecting sites the
restriction is exactly
$$
             2^{m-1}t_P(\ell_{N_H(j_1)}(v)-\ell(v)).           \tag{6}
$$
Indeed there is just one contact and the last path site
cannot be dropped while retaining $S$ by the one-contact
inverse and scalar parity. This gives the same determinant
of successive prefix evaluations as in the connected
extension proof. It starts at $t_{j_1}$ times the difference
in (6) and each further step multiplies by $2t_j$.
Simplicity of the old kernel and the finite list of nonempty
contact sets give a fixed lower bound $\gamma 2^m t_P$
with $\gamma>0$ throughout a small old neighbourhood.

For every other monomial choose a shortest path within its
support $X$ together with $H,S$. Its internal set $P$ is
inclusion-minimal and $r=|X-P|\ge1$. Bound the terms of
the two products defining $E_S$ before cancellation.
For each allocation to the two factors the coefficient in
absolute value is at most $C_3^{1+r}$ by (5), the bounded
old vector and the scalar inverse bound. Each site must
occur in the first factor, the second or both. Thus for a
fixed support $X$ the absolute cost is at most
$$
                 C_3^{1+r}\prod_{j\in X}(2t_j+t_j^2).
$$
With $\sigma=\sum_U t_j\le1$, summing over all nonempty
extra sets for a fixed $P$ costs at most
$$
               2^m t_P C_3 e^{\sigma/2}
                        (\exp(3C_3\sigma)-1).
$$
We may sum over all extra sets in this numerical bound after
using (5) only for the assigned ones. Choose $\eta$ so the
multiplier of $2^m t_P$ is below $\gamma$. This proves
$E_S\ge0$, strictly at positive rates. Hence $L(v,t)\ge0$
gives $\ell(v_S)\ge0$. At the empty output
$\ell(v_\varnothing)=L(v,t)$ holds exactly. All these old vectors are close to
$v^0$, so the old face hypothesis gives their preparations
by subtracting their all-minus value times identity and
adding it back.

This proves the first assertion, including zero exterior rates
by the undivided expansion with coefficients $t_S v_S$.
At positive rates all nonempty blocks allow small independent
perturbations. The empty block allows all small perturbations
in the old equality hyperplane at a singular pass. Triangular
invertibility therefore gives relative diagonal interior and
the same local conclusion as in the connected extension proof.

For the assertion with an old floor $\beta$, use compactness
of the passing old settings. The singular points have just been
treated. At a strict pass one can increase old coherences
slightly and then dephase back, obtaining a positive identity
reserve by complete dephasing. Here separability at the larger
input follows by increasing to a singular pass and dephasing.
A unit coherence on a connected nonsingleton core is excluded
by the edge test at positive rates. A singleton is immediate.
The reserve persists in a neighbourhood, and extends unchanged
by conditioning on exterior computational bits. The sum of
absolute coefficients using any new site is at most
$2^k(e^\sigma-1)$, which the reserve absorbs via the product
mixtures $I\pm K_A$. Deletion makes an old pass necessary.
A finite subcover now gives the common budget.

## Formalization

Written proof without Lean formalization. The
[checker](uniform_extension_check.py) tests both signs in
8,192 three-site calculations with Gaussian integers, including
3,836 uses of the phase correction. It verifies
the independent equations in 32,032 sparse cases and checks
the interval rule through length seventeen. The
[path checker](weak_extension_check.py) tests the cancellation
and first-path coefficient used in (6).
