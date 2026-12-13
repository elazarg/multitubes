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

Necessity follows from the preceding formulas and positive
association on uniform upsets, proved below. The two mixed
bounds use opposite monotonicities.

For sufficiency take $L=1+\max(f+k,g+h)$. We construct two
independent central blocks with $mL^2$ states each. In the
first put two increasing Boolean variables $X,Y$ with
multiplicities, in order $00,01,10,11$,

$$
(fL-i,\ i,\ mL^2-(f+k)L+i,\ kL-i).
$$

The entries are nonnegative, and their two-by-two determinant
is $L^2(fk-mi)\ge0$. When $f,k>0$ both diagonal entries
are positive. The
[pinned matrix construction](two-port-multiplicity.md#constructing-every-pinned-matrix)
therefore supplies a finite central order with those gate
counts. Its auxiliary vertices are all identity-looped.
If $f=0$ or $k=0$ then $i=0$. Use a chain of $mL^2$ states
with $X=0$ on the first $fL$ and $Y=1$ on the last $kL$.
Omit unused groups entirely.

Attach a chain of $L$ exclusive successors of the first
mark, forced present when $X=1$, and $L$ exclusive predecessors
of the second mark whose presence forces $Y=1$. A chain
of $L$ points has $L$ nonempty changes. At a fixed central
state this gives $F=L[ X=0 ]$, $Q=L[ Y=1 ]$ with all
simultaneously available pairs compatible. Indeed the only
possible intervening central obstruction would force $X=1$
when $Y=1$, in which case no such pair is available.
Hence their respective means and product mean are
$f/m,k/m,i/m$.

Repeat independently with $(g,h,j)$ and the exchanged marks.
As in the completion theorem, combining the two blocks creates
no new mixed constraints. The two diagonal product means are
$fg/m^2$ and $hk/m^2$. The center has $m^2L^4$ states.
Thus for multiplier $t=mL^4$ all seven entries other than
$r,s$ have the target values, and the diagonal deficits are the nonnegative
integers $t(r-fg/m)$ and $t(s-hk/m)$. Add the two slack
chains. $\square$

This suffices for ratios. It can greatly overestimate the
smallest multiplier.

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
also checks the two-block arithmetic and the covariance
criterion on small orders. [The integration check](two_port_scaling_check.py)
uses the pinned synthesizer and replays the Bellman equations
at all requests.

## Formalization

These scaling and equality results are written proofs. They
use the network interpretation in [Result 28](../../../RESULTS.md#result-28).
The multiplier formula and its covariance argument have not
been formalized in Lean.

## Checks

```sh
python3 -B Applications/Networks/algorithms/two_port_scaling.py
python3 -B Applications/Networks/algorithms/two_port_scaling_check.py
```
