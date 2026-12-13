# How much common scaling removes a counting obstruction?

In a max-network with two Boolean ports, an external tester
can count equilibria after gluing on another network. Multiplying
all counts by a common integer changes the observation. Suppose
instead that the tester can only compare **ratios** between
experiments. Which tables can then be realized? And if the
absolute counts are restored, which scales work?

These are follow-ups to the
[exact abstraction](counting-abstraction.md)
and [divisibility obstruction](two-port-completion.md)
in Multitubes. The results below concern the case of a positive
number of simultaneous deficits. They are written proofs with
[executable checks](two_port_scaling.py).

## Conventions and inputs from Multitubes

Each vertex takes the maximum of a floor and nondecreasing
functions of individual predecessors, on a finite chain.
At a Boolean port record status 0 for off, 1 for on but needing
outside support, 2 for on with internal support. The $3\times3$
histogram $H$ counts admissible extensions. The closed counts
are linear in $H$ and determine it by integer linear combinations
of experiments. Thus observing them up to one common positive
factor is equivalent to observing $H$ up to that factor.

Use the coordinates

$$
 H=TKT^\mathsf{T},\qquad
 T=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix},\qquad
 K=\begin{pmatrix}r&f&i\\g&m&k\\j&h&s\end{pmatrix}.
$$

Assume integer entries and $m=H_{11}>0$, with zero-based
indices. Simultaneous deficits force both port marks to be
acyclic and incomparable. In the order description deleting
both marks leaves each blocked, free or supplied. These are
the three categories counted by $K$. A free mark gives two
reinsertions, off and deficient.

Here are the parts of the linked completion theorem we use.
The central order $C$ has $m$ upsets. Over each upset $z$,
there are families $F_z,G_z$ of nonempty omissions from
exclusive successors of the first and second marks and
$P_z,Q_z$ of nonempty additions to their exclusive predecessors.
Their total sizes are $f,g,h,k$, respectively. As $z$ grows,
the omission sets shrink by inclusion and the addition sets
grow. Using the same letters for their sizes, we have

$$
 r\ge\sum_z F_zG_z,\qquad s\ge\sum_z P_zQ_z .
$$

The mixed entry $i$ counts compatible pairs in $F_z\times Q_z$
summed over $z$, and $j$ does the same for $G_z\times P_z$.
Compatibility of two particular choices is independent of $z$.
A predecessor forcing an omitted successor forbids the pair.
With no shared successors or predecessors the diagonal bounds
are equalities. Diagonal slack can be supplied independently
by a fresh chain below or above the entire construction.

## MN1 · Exact characterization up to scaling

Some positive integer multiple of $K$ is realizable if and
only if $K$ is entrywise nonnegative and

$$
\boxed{rm\ge fg,\quad sm\ge hk,\quad mi\le fk,\quad mj\le gh.}
$$

Necessity can be read off before introducing the central order.
Deletion gives nonnegative cells, and the four adjacent minors of
$H$ are $rm-fg,fk-mi,gh-mj,sm-hk$. Their nonnegativity follows
from the [status inequalities](two-port-multiplicity.md). Division by
a common positive factor preserves all these tests.

**A sufficient multiplier is $m$ itself.** Use the
[pinned matrix construction](two-port-multiplicity.md#constructing-every-pinned-matrix)
twice. Build independent pieces with terminal readings $(X,Y)$ and
$(U,V)$ and these respective counts, with the first bit indexing rows.

$$
 A=\begin{pmatrix}f&i\\m&k\end{pmatrix},\qquad
 B=\begin{pmatrix}g&j\\m&h\end{pmatrix}.
$$

If $i>0$, both diagonal entries of $A$ are positive and its
determinant is nonnegative. The pinned construction uses zero floors
and identity loops at every vertex. External wires can therefore
filter the assignments by terminal value without creating any new
ones. If $i=0$, use a single looped chain with $f+m+k$ states.
Read $00,10,11$ on consecutive intervals of lengths $f,m,k$.
Requiring $X=1$ imposes level at least $f$, and $Y$ is the threshold
at $f+m$. This convention works even for $k=0$, when a separate
terminal $Y$ could never realize its required all-on count.
Treat $B$ in the same way.

Connect two fresh unlooped ports by
$p\to X,\ Y\to q,\ q\to U,\ V\to p$. The permitted pinned
displays now obey $V\le p\le X$ and $Y\le q\le U$. The intervals
$[0,0],[0,1],[1,1]$ mean blocked, free and supplied. Inconsistent
intervals contribute nothing. Each category pair fixes all four
terminal readings. For instance blocked $p$ and supplied $q$ require
$01$ in $A$ and $10$ in $B$. The resulting counts are

$$
 K_*=\begin{pmatrix}fg&fm&im\\gm&m^2&mk\\jm&mh&hk\end{pmatrix}.
$$

Add $mr-fg$ blocked/blocked states by a fresh looped chain on
$0,\ldots,mr-fg$, forced to its top by any positive old vertex,
including the ports. Its extra levels occur only at the all-zero
state, which exists in both pieces. Dually add $ms-hk$ positive
levels of another looped chain, each forcing every older vertex to
its top. These supply both ports. The final table is $mK$. $\square$

### Reducing the bound and finding the minimum

Let $a=\gcd(f,i,m,k)$ and $b=\gcd(g,j,m,h)$. Build the pieces
for $A/a,B/b$ and multiply their counts by a disconnected chain
of $ab/\gcd(m,ab)$ states. The product table becomes $tK_*/m$ where

$$
 t=\frac{m}{\gcd(m,ab)}.
$$

The corrections to reach $tK$ are nonnegative integers because both
tables are integral. This gives an exact construction whenever $m\mid ab$.
In general the bound can exceed the minimum. For instance MN3 below
gives minimum two when $m=4,j=1$, while the bound is four. On the other
hand $m$ is sharp for every squarefree $m\ge2$ by MN3 with $j=1$.

In [the solver](two_port_completion.py), `realize_scaled_counts` gives
the reduced bound and a witness. `realize_minimum_scale` uses MN3 where
applicable and otherwise tests every smaller positive integer in order
by [exact completion](two-port-completion.md). This is finite but can be
expensive. It assumes no divisibility relation between the minimum and
the bound. Both take the nine counts in [response order](two-port-multiplicity.md).

At $m=0$ the exact boundary tests already decide feasibility up to scaling.
A missing mixed display uses the homogeneous comparable-port criterion.
With both mixed displays present the minor test gives $H_{01}H_{10}=0$.
If $H_{10}=0$, then $H_{20}>0$ and $H_{12}H_{20}\le H_{10}H_{22}=0$.
The deficient row vanishes. The other case is its transpose. Apply
the [binary and ternary construction](two-port-binary.md) at scale one.

## MN2 · When monotone functions have zero covariance

Give the upsets of any finite order the uniform measure.
A function depends on a connected component of the undirected
comparability graph if some change confined to it affects the
function. For two increasing real functions,

$$
\operatorname{Cov}(F,G)\ge0,\qquad
\operatorname{Cov}(F,G)=0
\iff \text{their sets of relevant components are disjoint}.
$$

Here is a proof to make explicit the equality case used below.
Induct on the number of points, the empty order being trivial.
Condition on membership of a point $a$. Each conditional
measure is uniform on upsets of a smaller order with the
forced coordinates inserted. For an increasing $F$, its
conditional mean rises weakly as $a$ changes from 0 to 1.
To see this, in the zero slice condition on all strict
successors being present. This increasing event can only
raise the mean by induction. Toggle $a$ to one. This is a
bijection onto the one slice conditioned on all strict
predecessors being absent, and $F$ cannot decrease. Removing
that decreasing condition can only raise the mean, again by
induction. All conditioning events are nonempty. If $a$ is
pivotal on even one allowed toggle, the middle step is strict.

The covariance decomposition conditional on $a$ now proves
association. If $F$ depends on a component it has a pivotal
toggle there since the upset graph is connected by single
toggles within each component. Thus it has positive covariance
with some membership bit in that component. Positivity
propagates to every comparable bit by conditioning on the
first bit. The conditional covariance is nonnegative by
induction, and the covariance of conditional means is positive
because comparable nonconstant bits have strictly positive
covariance. Iterate along paths. Two functions depending on
the same component consequently both have strictly increasing
conditional means at one bit. Conditioning there proves strict
positivity. Disjoint components are independent. $\square$

The same equality criterion holds for two decreasing functions
by negation. In the application, equality of cardinalities for
nested families implies equality of the families themselves.

## MN3 · The exact multiplier in the divisibility family

Consider the [Multitubes family](two-port-completion.md#an-exact-family)

$$
K=\begin{pmatrix}r&1&0\\mr&m&1\\j&ms&s\end{pmatrix},
\qquad m\ge2,\quad r,s\ge1,\quad 0\le j\le mrs.
$$

For every positive integer $t$,

$$
\boxed{\quad tK\ \text{is realizable}\quad\Longleftrightarrow\quad m\mid jt^2.\quad}
$$

Equivalently put $n=m/\gcd(m,j)$. The successful multipliers
are precisely the multiples of
$\prod_{\ell\ \mathrm{prime}}\ell^{\lceil v_\ell(n)/2\rceil}$.
With $m=4,j=1$ the smallest multiplier is 2. With $m$ prime
and $j=1$ it is $m$.

### Why two powers of t are necessary

In a realization of $tK$ the center has $tm$ states. The
four mean sizes in order $F,G,P,Q$ are $1/m,r,s,1/m$.
Both diagonal bounds are tight by association. Thus $F$ and
$G$ depend on disjoint central components, as do $P$ and $Q$.

The product of the state counts of the components relevant
to $F$ is divisible by $m$, since the mean of this integer
function is $1/m$. The complementary product therefore divides
$t$. In particular the product $u$ for the components relevant
to $G$ divides $t$. Similarly the product $v$ for $P$ divides
$t$. Entire families $G_z,P_z$ depend only on those respective
components, by inclusion along toggles.

The number of compatible pairs at $z$ depends only on the union
of these two sets of components. Its mean $j/m$ has denominator
dividing the state count of the union, which divides $uv$ even
if some components overlap. Consequently $m\mid jt^2$.

### Constructing the network

Assume $n\mid t^2$. Set $u=\gcd(n,t)$ and $v=n/u$.
Both divide $t$. Use three independent central chains $A,B,C$
of $u,v,tm/n$ **states**, respectively. Attach four exclusive
chains as follows.

| Family | Nonempty changes when enabled | Enabling condition |
|---|---:|---|
| $F$ | $t/u$ | $B,C$ both bottom |
| $G$ | $ru$ | $A$ bottom |
| $P$ | $sv$ | $B$ top |
| $Q$ | $t/v$ | $A,C$ both top |

An omission chain is forced to its top when any controlling
chain is positive. A positive addition chain forces all its
controlling chains to their tops. The port wires force their
own successor chains when on and receive supply from their
own positive predecessor chains. All hidden chains have
identity loops. These wires realize the indicated conditions,
also for one-state controls.

Forbid every $F,Q$ pair by forcing the $F$ chain to its top
when $Q$ is positive. Permit exactly $jn/m$ pairs in the
$ru$ by $sv$ rectangle of $G,P$ choices. This is an integer
between zero and the area. Fill successive rows with as many
permitted omissions as possible. These row lengths are
nonincreasing, so an increasing lower bound on the $G$ chain
from the $P$ chain implements them.

There are $tm/n$ central states permitting this rectangle,
giving $tj$ mixed choices. The means of the four families
are as required. The two same-direction products have the
products of the means by independence of their controls.
Thus all nine counts are exact. $\square$

### Scope and checks

The construction treats scaling as permission to redesign
the hidden network. Replicating an existing network by adding
a disconnected chain cannot synthesize a missing scale.
The result does not classify prescribed scales for arbitrary
tables outside this family.

[two_port_scaling.py](two_port_scaling.py) builds the chain networks and solves
their equations directly to recover $H$ and then $K$. It
also checks the covariance
criterion on small orders. [The integration check](two_port_scaling_check.py)
uses the pinned synthesizer and replays the Bellman equations
at all requests.

## Formalization

[CountingScale](../../../Maths/Multitubes/CountingScale.lean) proves
the arithmetic of MN1. In namespace `Maths.CountingScale`,
`interval_category`, `intervalCount_eq` and `interval_table` identify
the three intervals and count pairs of finite assignments.
`adjacent_tests` and `corrected_table` verify the four minor tests
and the corrections giving $mK$ and $mH$. The network interpretation,
gcd reduction, covariance argument and exact family formula use
written proofs. The revised MN1 construction is due to Codex.

## Checks

```sh
python3 -B Applications/Networks/algorithms/two_port_scaling.py
python3 -B Applications/Networks/algorithms/two_port_scaling_check.py
```
