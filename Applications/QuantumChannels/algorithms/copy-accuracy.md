# Controlling full separability by the binary rank

Fix the rank $r$ over $\mathbb F_2$ of the adjacency matrix
between the colours. At a prescribed relative accuracy, **one
finite graph** suffices to test the full-separability conjecture
over all sizes and all independent noise levels of rank at most $r$.
This includes simultaneous repetitions on both sides.

Take the dot product graph $D_r$ with a copy of the nonzero binary
$r$-vectors on each side and an edge for dot product one.
Use $k$ independent copies of every vertex, joining adjacent
classes completely. Give each class its own rate, equal within
the class. The graph has $2k(2^r-1)$ sites.

For a class with individual coherences $t_i=\tanh h_i$ let
$L=\sum_i h_i$ be its total angle and $u=\tanh L$ its effective
coherence. The colour test depends only on the effective
coherences by [parity summation](twin-interpolation.md).
A class may be designated even if another class has the same
neighbourhood. Work first with $0<t_i<1$, dropping isolates.

**Theorem.** Suppose every passing state on this finite graph
with equal rates within classes is fully separable. On every
passing graph of rank at most $r$ full separability then holds
after replacing the rates in each class by *any* rates with
new total angle $L'$ satisfying
$$
 \cosh L'\le \frac{\cosh L}{\cosh(L/k)}.                         \tag{1}
$$
In particular it suffices to multiply all effective coherences by
$\sqrt{1-1/k^2}$, or all individual coherences by $1-1/k$.
These estimates have no dependence on rank, graph size or noise.

For example, $k=8$ loses less than $0.8$ percent of the effective
coherence, even if both colours have arbitrarily many sites per
class. A failure surviving that loss forces a passing entangled
example with just eight copies per type. At rank three and below
a [separate argument](dot-extension.md) removes the loss entirely.

## Sharpening the grid estimate

Use the [copy interpolation theorem](twin-interpolation.md).
For one register we have an endpoint preparation $\mu$ on
$(p,R)$ and write
$$
 g_s=a^{(1+s/L)/2} b^{(1-s/L)/2},\qquad
 F(s)=\int g_s R\,d\mu,\qquad A(s)=e^{sT}E .
$$
Here $a,b$ are the two diagonal entries of the pure qubit $p$
in the $X$ basis. At endpoints use $a,b$ themselves. If the
$k$ equal copies are separable then $A\ge_{\rm sep} F$ on the
grid $-L+2jL/k$ for $0\le j\le k$.

**Lemma.** Throughout the interval,
$$
                    A(s)\ge_{\rm sep} F(s)/\cosh(L/k).         \tag{2}
$$
The factor is optimal for interpolation of scalar data using
only the grid inequalities and these functional forms.

Indeed put $d=2L/k$ and let $q$ be the fraction through one
cell, $0<q<1$. The two grid values of $A$ combine with
coefficients $\sinh((1-q)d)/\sinh d$ and $\sinh(qd)/\sinh d$.
Replace them by the corresponding $F$ in separable order.
Write $f(x)=\sinh(x)/x$ with $f(0)=1$. The weighted arithmetic
mean inequality applied on each product gives a lower bound
of $g_s$ times
$$
 \frac{f((1-q)d)^{1-q}f(qd)^q}{f(d)}
 \ge\frac{f(((1-q)^2+q^2)d)}{f(d)}
 \ge\frac{f(d/2)}{f(d)}=\frac1{\cosh(d/2)} .
$$
Here $f$ is increasing and log convex on the positive half-line
since $(\log f)''=x^{-2}-(\sinh x)^{-2}\ge0$.
The bound holds also for $ab=0$. For scalar sharpness take
$A(s)=\cosh(s-s_0)$ with $s_0$ the midpoint of a grid cell.
Take $F$ constant $\cosh(d/2)$ on the open interval using
$a=b=1/2$, supplementing with poles $ab=0$ to match the two
endpoints. This only establishes sharpness of the interpolation
step. There is no claim of a physical gap.

The same diagonal correction as in the [trace bound](twin-interpolation.md)
now costs $1-1/\cosh(L/k)$. Since $1-1/\cosh x\le x^2/2$
by integrating $\tanh x/\cosh x\le x$, this improves the bound
with $m$ untouched left sites from $m/(3e^2 k^2)$ to
$m/(4e^2 k^2)$.

## Returning to independent noise

Here we can avoid correlated dephasing altogether. For a desired
split of total $0<L'\le L$ put
$$
 c=\cosh L'/\cosh L,\qquad b_*=\sinh L'/\sinh L\le c .
$$
On a term with $ab>0$ and upper off-diagonal
$\sqrt{ab}\,e^{i\phi}$, take the new logical qubit with
unnormalized diagonals $c g_{L'},c g_{-L'}$ and upper entry
$$
                \sqrt{ab}\,(c\cos\phi+i b_*\sin\phi).
$$
This is positive since $g_{L'}g_{-L'}=ab$.
Resolve it into pure terms keeping both diagonals fixed, by
expressing a point of a disk as an average on its boundary.
If $ab=0$ and $L'<L$, omit the term.

The geometric interpolation of the new diagonals at every
$s\in[-L',L']$ is exactly $c g_s$. By (1) and (2) the sum is
bounded by $A(s)$ in separable order. The new upper entries
integrate to $B(L')$ since the Hermitian and skew-Hermitian
parts of $B(L)$ scale by $c,b_*$ respectively. Fill the two
endpoint deficits on the corresponding poles. They have no
effect on the interior inequalities. After absorbing traces
into the weights this is a preparation passing the full interval
test at $L'$. The phase construction gives every required split.
Total angle zero follows by dephasing. No operation changes a
rate outside the register.

At equality in (1),
$$
 \frac{\tanh^2 L'}{\tanh^2 L}
 =1-\frac{\sinh^2(L/k)}{\sinh^2 L}\ge1-\frac1{k^2}.
$$
Also $L' \ge (1-1/k)L$ by the hyperbolic addition law.
Multiplying each $t_i$ by $1-1/k$ gives at most this total
angle by convexity of $\operatorname{arctanh}$.

## One finite test and a computable worst case

Factor the binary matrix as $XY^{\mathsf T}$ with $r$ columns
in each factor, padding by zeros if necessary. Each row label
is a vertex of $D_r$. Duplicate labels give the desired classes.
The equal-copy test at the effective coherences of these classes
passes. Unused labels can be set to zero coherence and deleted
by measuring in the computational basis and correcting the
local signs. They can also be restored with independent random
computational bits. Apply the one-register argument in succession,
first on one colour and then on the other. After every step the
state is again an independently dephased graph state. This proves
the theorem. If an original rate is zero it can first be deleted.
A unit rate forces its neighbours to zero by the edge test.

For a more precise formulation let $c_r$ be the largest
$z\in[0,1]$ for which the following implication holds. On $D_r$
take any passing vector of effective coherences $u$. Every
expansion with effective coherences $zu$ must be fully separable.
Let $c_{r,k}$ use just $k$ equal copies per class in the conclusion.
Both feasible sets are closed initial intervals by local dephasing
and continuity. For arbitrary splits one can keep their angle
proportions fixed when increasing the total, then dephase back.
Unit effective rates only occur next to zero effective rates and
can be omitted. Then
$$
        \sqrt{1-k^{-2}}\,c_{r,k}\ \le\ c_r\ \le\ c_{r,k}.       \tag{3}
$$
Indeed start from the equal-copy guarantee at $c_{r,k}u$ and
apply (1). The opposite bound is restriction. Thus $c_r$ is
computable to absolute error $\varepsilon$ with one finite
real algebraic optimization at $k=O(\varepsilon^{-1/2})$.
All the finite constraints are polynomial after clearing the
positive denominator in
$\tanh(k\operatorname{arctanh}t)=((1+t)^k-(1-t)^k)/((1+t)^k+(1-t)^k)$.
Use the principal minors for positivity and a bounded number of
pure products by finite-dimensional convexity. No efficiency
claim for quantifier elimination is intended.

The unrestricted conjecture is $c_r=1$ for every $r$. Even
for a fixed $r$, an approximation converging to one does not
certify equality at any finite step. Rank matters here. Without
a restriction on rank or size, the class of graphs with no
repeated neighbourhoods already contains every graph without
isolates as an induced subgraph after adding a private leaf
to each vertex. Setting those leaves to zero coherence shows
why the midpoint reduction needs a structural parameter.

## Formalization

Written proof without Lean verification. The [numerical checks](copy_accuracy_check.py)
test the interpolation estimates, the modified qubit factors and
two-sided class replacements against the full matrices.
