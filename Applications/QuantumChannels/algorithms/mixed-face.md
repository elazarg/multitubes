# Eight qubits that separate across every cut

What can go wrong between a nonnegative spectrum and a
common product preparation? Here is a graph-diagonal
example in which the only two qubits that may need to be
prepared together can be chosen to be either of two disjoint
pairs. Every cut admits a preparation. Yet no mixture of
products over the eight individual sites exists.

This example concerns correlated phase errors. It separates
two tests in the [zero-pattern approach](mixed-colours.md).
We first give conditions under which the rectangle test there
is necessary even if arbitrary local axes are allowed.

## A face on which Pauli products suffice

Keep the bipartite graph, its two colours $A,B$ and the
stabilizers $K_i$. Write $W_S=(-1)^{|S|}K_S$ throughout this
section, also for strings outside the zero pattern. This
convention agrees with the earlier one on every even selection
$S$, meaning that $S$ and its odd neighbourhood $\partial S$
are disjoint. A label has plus signs precisely on its indicated
sites. Thus $W_S$ has value $(-1)^{|x\cap S|}$ at label $x$.

Call a selection mixed if it meets both colours. Consider
graph-diagonal positive operators with zero eigenvalue at
every label contained in a single colour, including the empty
label. Call this the mixed face. For any array of mixed
coefficients $r$ the unique completion to these zeros is
$$
 B(r)=\sum_{\varnothing\ne X\subseteq A,\ \varnothing\ne Y\subseteq B}
       r_{X\cup Y}(I-W_X)(I-W_Y).                              \tag{1}
$$
Indeed these terms vanish at the prescribed labels and
have the required mixed coefficients. Any difference would
have spectrum of the form $u(x)+v(y)$ vanishing on both
axes, hence zero. For the zero replica, subtracting the
one-colour columns gives exactly (1), with spectrum $d$
from the [squared spectral inequality](spectral-difference.md).
Positivity of this remainder therefore holds at every order.

**Theorem.** Suppose every mixed even selection $T$ satisfies
$$
                   |V-(T\cup\partial T)|\le2.                 \tag{2}
$$
For an operator on the mixed face supported on even
stabilizer selections, full separability is equivalent to
the mixed rectangle criterion. Whenever it is fully
separable, local $X$ and $Z$ axes suffice.

**Proof.** Every retained string has only $X,Z$ and identity
letters, so the operator is unchanged by any partial transpose.
Given a product preparation, average it under all individual
transposes. This replaces each local state by its real part,
which can be split into real pure states. Consider one of
the resulting pure products.
The projector onto labels with minus signs throughout $B$
is $\prod_{j\in B}(I-K_j)/2^{|B|}$. It kills the product
since the whole positive mixture has zero expectation there.
Measure $Z$ on $A$ and $X$ on $B$. In bits with one meaning
minus, the forbidden outcome is the system
$$
                  b_j+\sum_{i\sim j}a_i=1\pmod2
                  \qquad(j\in B).
$$
Each measured bit is fixed or both outcomes have positive
probability. All combinations of the latter outcomes occur
because the state is a product. Thus the equations are
inconsistent after substituting the fixed bits. Over the
binary field a nonempty sum of equations cancels every
free bit and gives a contradiction. Its set $Y\subseteq B$
satisfies $W_Y=-1$ on the product. Every site of $Y$ is
fixed in $X$ and every site of $\partial Y$ in $Z$.

Exchanging colours gives $\varnothing\ne X\subseteq A$
with $W_X=-1$ in the same way. A qubit cannot be fixed in
both bases. Hence $T=X\cup Y$ is even, with all sites of
$T\cup\partial T$ fixed on Pauli axes. At most two remain.

We can match every stabilizer expectation by Pauli products
while leaving the fixed sites unchanged. Ignore strings with
a wrong axis there, as they have zero expectation throughout.
The surviving strings commute on the remaining sites since
they commute globally and at each fixed site. If they
commute site by site, dephase in those bases. Otherwise
there must be two remaining qubits, with two strings
anticommuting at both. Up to signs the only nonidentity
restrictions commuting with these two are the two strings
and their product. They pair three distinct axes on one
site with three distinct axes on the other. For the
corresponding Bloch coordinates $u_i,v_i$,
$\sum_i|u_i v_i|\le1$ by Cauchy--Schwarz. Give the product
eigenstates for pair $i$ weight $|u_i v_i|$ and the
appropriate relative sign, and use the maximally mixed
product for the balance. This matches all the expectations.

The replacement can use just $X,Z$. Any pair involving
a $Y$ has zero weight on a real product, and in the
commuting case a site with only $Y$ letters can be made
maximally mixed.

Averaging Pauli products over stabilizers retains precisely
the desired coefficients. A product using only $X,Z$
retains the two kernels for the sets of transverse sites
in the two colours. On these kernels the signs are characters,
both nontrivial because $W_X=W_Y=-1$ at the fixed sites.
Thus the columns are the ones in the mixed criterion.
The converse follows by lifting the rectangles.

## The eight-site array

Number the sites from zero, encoding sets with bit $i$
of value $2^i$. The left side consists of sites $0,1,2,3$.
In order the neighbourhood masks of the right sites are
$3,7,13,14$. Use the following array, zero elsewhere.
The two rows marked $F$ define a linear functional.
$$
\begin{array}{c|rrrrrrrr}
 S&235&220&219&215&204&166&129&101\\ \hline
 r_S&0&-1&1&0&2&2&2&2\\
 F_S&1&1&0&1&0&0&0&0\\[2pt]
 S&66&59&56&51&40&28&24&20\\ \hline
 r_S&2&-1&-1&2&2&-1&3&2\\
 F_S&0&1&1&0&0&1&1&0
\end{array}
$$

**Example.** The operator $B(r)/4096$ is a state of rank
206. It is separable across every bipartition and fails
full separability. It has a product preparation with only
sites $0,1$ grouped and another with only $6,7$ grouped.

Here are details of the proof and the small finite checks.
The sixteen sets in the table are exactly the mixed even
selections and each satisfies (2). The identity coefficient
is $\sum r_S=16$. Every string present in (1) has even
selection, so every partial transpose fixes the operator.
For the spectrum use four times the sum of $r_{X\cup Y}$
over pairs meeting the two label sets oddly. All 256
values are nonnegative, with 50 zeros.

On a compatible rectangle the functional $F$ is nonnegative.
To see how restrictive the rectangles are, take the two
full kernels for each mask of transverse sites. The sets
of mixed coordinates in their products are empty,
singletons, or one of the six triples
$$
 \begin{array}{ccc}
 (24,40,56)&(51,56,59)&(59,219,235)\\
 (215,219,220)&(28,204,220)&(20,24,28).
 \end{array}
$$
This list uses only the 256 masks and is verified below.
A singleton contributes a positive unit vector. On each
triple the signs are two pluses and a minus, since the
two spaces have dimensions one and two and both characters
are nontrivial. Each triple contains exactly two ones
of $F$, so every such evaluation is zero or two.
Averaging extensions handles subspaces.
But $\sum F_S r_S=-1$, proving failure of full separability
by the theorem.

For a partition into parties we can use larger binary
spaces $P,Q$ on the left and right. We need only that
for every $X\in P,Y\in Q$ and each party $D$,
$$
 |D\cap X\cap\partial Y|+|D\cap Y\cap\partial X|
                 \quad\text{is even}.                          \tag{3}
$$
This counts local anticommutations in that party. Thus the
two sets of generators commute within each party and can be
diagonalized there. For nontrivial characters $\alpha,\beta$
the product
$$
 \left(\sum_{X\in P}\alpha(X)W_X\right)
 \left(\sum_{Y\in Q}\beta(Y)W_Y\right)
$$
is positive and separable over the parties. It belongs to
the mixed face. Use every left subspace $P$ and the largest
right space $Q$ satisfying (3). The integer check below
verifies positive sums of these columns for both choices
of the grouped pair. This covers every cut except those
separating both pairs. It verifies individual preparations
for those remaining 32 cuts as well.

## Why the example matters for the zero pattern

The mixed entries have the required signs
$(-1)^{|S|}r_S\ge0$ and pass every conditioning inequality
$m_S(x)\ge0$ with $S$ mixed and even. We can also meet the
tests involving one-colour terms without changing the
mixed array. Add
$$
 64\sum_{D\in\{A,B\}}\sum_{\varnothing\ne S\subseteq D}
                  \prod_{i\in S}(I+K_i)
$$
to $B(r)$, summing over nonempty subsets of either side.
The resulting operator, before normalization, passes every
even conditioning test and the spectral superadditivity
test for all disjoint labels. Its stabilizer coefficients
in the $K$ basis are nonnegative. Subtracting its prescribed
one-colour terms still gives precisely the entangled $B(r)$.
We make no entanglement claim for the enlarged operator.

Every graph-diagonal state can be prepared by correlated
$Z$ errors. The rank-206 example cannot come from independent
ones. Independence gives a product distribution on graph
labels whose support size is a power of two. The actual
zero replica on this very graph has a product preparation,
as the [degree bound](degree-growth.md) below shows.
Thus even exact cut preparations and the signs of the
mixed entries leave out information used by independent
noise.

## Formalization

Written proof with exact computational checks, without Lean
formalization. Run `python3 -B mixed_face_check.py` with
assertions enabled. The [checker](mixed_face_check.py)
uses SciPy to propose the party decompositions. It then
checks character multiplication and local commutation and
reconstructs all 256 coefficients with integers after
clearing denominators. The spectrum, functional and
conditioning tests use integers throughout.
