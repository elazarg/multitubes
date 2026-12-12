# How many equilibria can feedback sustain?

Consider a finite graph. At a Max vertex the new value is the maximum of a fixed floor and
the incoming edge values. At a Min vertex it is the minimum of a fixed upper value and the
incoming edge values. Each edge map on $[0,\infty]$ is nondecreasing and satisfies
$f(rt)\le r f(t)$ for every finite $r\ge1$. This includes constants and nonnegative Möbius
maps. No continuity assumption is needed.

Let $S$ be **any** set meeting every directed cycle and put $k=|S|$.

* Either there are at most $3^k$ equilibria or some vertex in $S$ takes every value in a
  nontrivial positive finite interval among equilibria.
* Among equilibria finite at every vertex the same alternative holds with $2^k$.
* When the full equilibrium set is finite, label the feedback vertices zero, positive finite
  or infinite, in that order. One equilibrium lies below another exactly when the labels
  compare coordinatewise. Several different positive values at the same vertex can have the
  same label. The comparison uses the entire record.

Thus the infinite case has the cardinality of the continuum. A feedback set need not have
minimum size for any of these statements.

## Proof

Let $B$ denote the simultaneous update. The scaling inequality passes to $B$ because it
passes to maxima, minima and constants. If equilibria $x,y$ satisfy $x_i\le r y_i$ on $S$,
they do everywhere. In topological order on the remaining vertices, each incoming argument
already satisfies the comparison, so monotonicity and scaling give it at the next vertex.

Suppose the labels of $x$ lie below those of $y$ on $S$, but $x\nleq y$. Some feedback vertex
has $x_i>y_i$ by the preceding comparison with $r=1$. At each such vertex,
$0<y_i<x_i<\infty$. Choose one maximizing $R=x_i/y_i$. Then $x\le R y$ everywhere.

Choose any $z\in[y_i,x_i]$. Put $a=x_i/z$, $b=z/y_i$ and observe that $ab=R$. Hence

$$
L=x/a\le b y=U,\qquad L\le B(L),\qquad B(U)\le U.
$$

Indeed $x=B(aL)\le aB(L)$ and $B(by)\le bB(y)=by$. Monotonicity makes the complete
interval $[L,U]$ invariant. Tarski gives an equilibrium $w$ there. At vertex $i$ both ends
equal $z$, and wherever $y$ is finite so is $w$.

This proves the order assertion for a finite equilibrium set. If more than $3^k$ equilibria
exist, two share a record. Order them so that the first fails to lie below the second, and
apply the argument. For finite-valued equilibria drop the infinite label. In particular,
two distinct strictly positive finite equilibria already imply a continuum.

## Sharpness

At each of $k$ independent vertices take two loops, zero floor and the update
$B(t)=\max(2t/(1+t),t/2)$, with the first term equal to $2$ at infinity. Below $1$ the
first term strictly raises positive inputs. Above $1$ both terms lower every finite input.
The scalar equilibria are exactly $0,1,\infty$, giving $3^k$ in all and $2^k$ everywhere
finite. Each loop forces its own vertex into any feedback set.

## Application to endorsement networks

In the [odds chart](../../WebOfTrust/algorithms/trust-states.md#the-odds-chart), the labels
mean disbelief, intermediate belief and certainty. A finite set of self-consistent states
is therefore distinguished by these three reports at feedback agents. The theorem also
allows agents choosing the least persuasive input subject to a ceiling. It concerns
self-consistency and makes no stability claim.

## Related work

[Aracena, Richard and Salinas](https://arxiv.org/abs/1602.03109) study the Boolean feedback
bound. [Akian, Gaubert, Lemmens and Nussbaum](https://arxiv.org/abs/math/0410084) discuss
nonexpansiveness of order-preserving subhomogeneous maps in Thompson's part metric. Here
a one-sided comparison on a feedback set produces an interval at a specified coordinate.

## Formalization

[EquilibriumCount](../../../Maths/Networks/EquilibriumCount.lean) proves the multiplicative
comparison (`Maths.Transport.le_mul_of_feedback`), interval construction
(`Maths.Transport.exists_minMaxBellman_eq_between_ratios`), order test
(`Maths.Transport.le_iff_feedback_of_finite`) and the two alternatives
(`Maths.Transport.equilibriumCount` and `Maths.Transport.finiteEquilibriumCount`).
The interval is stated as every intermediate value being attained. The cardinality
interpretation uses the ordinary cardinality of a real interval and a finite product.
[EquilibriumExamples](../../../Maths/Networks/EquilibriumExamples.lean) proves the two
counts for independent loops, including continuity and subhomogeneity of the maps.
