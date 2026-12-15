# Can a distant graph change the threshold at the end of a path?

Consider a fixed finite connected bipartite graph $D$ rooted at $v$.
Attach a path with $n$ interior sites from $v$ to a new probe qubit.
Use a common coherence $t$ everywhere except at the probe, where we
ask for the largest coherence giving full separability. Denote it by
$s_n$ and write $p_n$ for the corresponding colour-PPT threshold.
The state is the graph state with independent phase errors.

**Theorem.** The unrestricted colour conjecture is equivalent to
the following assertion about a single pendant path. For every
$0<t<1/16$ and every fixed rooted $D$, suppose that

* setting the probe coherence to zero gives a fully separable state
  for all sufficiently large $n$, and
* at some fixed common coherence $t'>t$ on **all** qubits, the colour
  test passes for all sufficiently large $n$.

Then $\liminf_n s_n\ge 1/2$. It suffices to require this for all
sufficiently small $t$.

In fact under the conjecture both thresholds tend to the same number
$b>3/4$. If the conjecture fails, there are examples at arbitrarily
small fixed $t$ where $s_n=a$ **for every length** and $p_n\to b$,
where
$$
 a,b=\frac{1-t\mp\sqrt{1-6t+t^2}}2 .
$$
Thus the limiting additive discrepancy could be arbitrarily close
to one. All the nontrivial cycles are confined to the fixed graph
at the far end. Cutting the path at its middle makes the probe's
full-separability threshold tend to $b$.

**Consequence at one temperature.** If the conjecture fails, for
arbitrarily small fixed $t>0$ there is a single rooted graph such
that, for every sufficiently large $n$, giving the probe two new
leaves and setting *every* coherence to $t$ has the following effects.

1. The graph passes the colour test even at a fixed higher coherence
   $t'>t$ independent of $n$.
2. Full separability fails at $t$, but holds on every proper induced
   subgraph at the same coherence. In particular every proper reduced
   density operator is fully separable.
3. The trace distance to full separability is exponentially small in $n$.

The degree is bounded independently of length. The discrepancy in the
first theorem concerns a threshold. The third conclusion explains why
a small additive error on states need not detect this effect.

The [witness bound](probe-witness.md) makes the measurement
cost quantitative on these chains. It also applies unconditionally
to explicit entangled trees at common coherence.

## An equivalent continuity question

On any bipartite graph with a probe, let $s(x)$ be its threshold
for full separability when every other coherence is $x$. Require
only that zero probe coherence is feasible. Write $p(x)$ for the
colour threshold. Fix $0<t<t'<1$, and consider all graphs passing
at common coherence $t'$ on which $s(t)$ is defined.

**Equivalence.** The conjecture holds if and only if, for every
such $t,t'$, the functions $s$ are equicontinuous from the left
at $t$. In fact the conjecture implies the graph-independent bound
$$
     0\le s(x)-s(t)\le (t-x)\frac{\log(1/t')}{t'-t}
                    \qquad (0\le x\le t).                     \tag{1}
$$
If it fails, on the fixed graph with growing paths above,
$s_n(t-\lambda^{n/2})-s_n(t)\to b-a$ for a fixed
$0<\lambda<1$. The two states at any common probe setting
then have trace distance at most $(|D|+n)\lambda^{n/2}/2$
by telescoping the one-qubit inputs before the graph gates.

To prove the forward direction use $s=p$. On the probe component
$-\log p(x)$ is the logarithm of a sign ratio on the deletion,
with nonnegative power series by the [signed logarithm](signed-log.md).
The deletion passes strictly at $t'$ by connectivity. The function
is therefore increasing and convex, with value at most $\log(1/t')$
there. Comparing secant slopes and using that $u\mapsto e^{-u}$
is 1-Lipschitz on nonnegative arguments gives (1). Isolated probes
have constant threshold one. The reverse direction follows from
the fixed point calculation below.

## Two fixed points

Write $r(x)=(1+x)/(1-x)$ and $d(x)=1/r(x)$. The
[one-qubit join theorem](marked-capacity.md) replaces the entire
rooted graph, keeping its root, by a single qubit with coherence
$z=t/c$, where $c$ is the full-separability threshold on $D$ at
the root with all other coherences $t$. For colour PPT use the
colour threshold $p$ in place of $c$, by factoring the signed sums.
The zero-probe hypothesis allows deletion down to $D$, so $p\ge c\ge t$.
A positive path neighbour forces $z<1$. Deletion here can be performed
by computational measurement and local sign corrections.

By [leaf elimination](forest-dephasing.md), with $g(x)=t r(x)$, the
probe threshold is exactly
$$
                  d(g^n(z)).
$$
This formula applies while the preceding messages are less than one.
If a message reaches one, no further positive neighbour is possible.
The two fixed points of $g$ are $a<b$, with $ab=t$, $d(a)=b$,
$d(b)=a$. In this range $b>3/4$. An initial value above $b$
cannot persist for arbitrarily long paths, since its iterates
increase with no possible limit below the pole. A value below $b$
converges to $a$, as seen directly from
$$
 \frac{g(x)-a}{b-g(x)}
   =\lambda\frac{x-a}{b-x},\qquad
          \lambda=\frac{1-b}{1-a}<1.                        \tag{2}
$$
Only the initial value $b$ gives the small threshold $a$ forever.

For colour PPT reduce $t'$ if necessary to keep it below $1/16$.
The initial colour message at $t'$ is at most $b(t')$. At $t$ it
is strictly smaller than $b(t)$, since increasing the other
coherences cannot increase the allowed root coherence, and $b$
decreases. Thus $p_n\to b$. The conjecture would give $s_n=p_n$.

## Tuning just one finite graph

Suppose the conjecture fails. Take a smallest counterexample and
choose a root. As in [threshold amplification](marked-capacity.md#the-size-of-a-possible-counterexample),
at fixed positive coherences off the root there are full and colour
thresholds $0<c_0<p_0$ there. Fix $m$ strictly between them. The
input with root coherence $m$ is entangled and strictly passing.

For any sufficiently small $u>0$ give every site coherence $u$ and
attach leaves at each site $i$ until the effective value
$u r(u)^{k_i}$ is the largest such value at most the desired
coherence (including $m$ at the root). As $u\downarrow0$ the
relative error goes to zero. Hence for sufficiently small $u$
the decorated graph $D$ is still entangled at uniform $u$.
It passes strictly even with root coherence $u/b(u)$, since
after eliminating the leaves the root then tends to $m$.
The graph with the root deleted is interior to the fully
separable cone at $u$. Indeed it passes strictly and is separable
also after a small common increase, by eliminating the surviving
leaves and applying minimality to the original deletion. Dephasing
back gives a positive identity component. The isolated leaves from
the root cause no difficulty.

Keep this finite graph fixed. Vary the common coherence $x$ from
zero to $u$, using $x/b(x)$ at the root instead. The input starts
in the interior of the fully separable cone and ends outside.
It passes strictly throughout by monotonicity. Let $t\in(0,u)$
be the last fully separable value, which exists by closedness.
At $t$ the full threshold at the root is **exactly** $t/b(t)$.
Indeed zero root coherence gives an interior state, by conditioning
on the root and using the interior deletion state in each block.
Each block dominates a positive multiple of identity in the
separable order. If any larger root coherence were feasible,
interpolation would make the current state interior too.

Thus at common $t$ the full message is $b(t)$ and the colour
message is strictly smaller. This strict inequality persists at
some $t'>t$ by strict positivity at root value $t/b(t)$ and
continuity. The two fixed points prove the claimed limits and the
uniform colour margin, since $t'<b(t')$. This also proves the
converse without assuming any rate of convergence for $s_n$.

For the continuity assertion, decrease all nonprobe coherences
to $x_n=t-\lambda^{n/2}>0$ for large $n$. The new initial full
message is at most $b x_n/t$ by monotonicity of the root threshold.
Even iterating the old map $g$ from this upper bound gives a
limit of $a$ after $n$ steps, since the initial ratio on the right
of (2) is $O(\lambda^{-n/2})$. Hence $\liminf s_n(x_n)\ge b$.
For the other direction (1) applies unconditionally to $p_n$,
so $s_n(x_n)\le p_n(x_n)\to b$.

## A minimal failure of arbitrary length

Pass to a smallest induced subgraph of $D$ retaining the root
and the same full threshold $t/b$ there. It is connected because
irrelevant components are separable. Deleting any nonroot site
strictly raises the threshold by minimality and monotonicity.
The colour margin persists by deletion.

Two extra leaves give effective probe coherence $e=t r(t)^2$.
We have
$$
           t r(t)<a<e<b .
$$
Indeed $t<a=t r(a)$ and $r(t)^2=r(2t/(1+t^2))$ with
$2t/(1+t^2)>t/b=a$. The last bound follows from $t<1/16$.
The full chain therefore fails. At $t'$ the colour threshold
tends to $b(t')>e(t')$, so the extended chain passes for all
sufficiently large lengths.

Deleting either leaf leaves a feasible probe. Deleting a nonroot
site of the fixed graph lowers the initial message below $b$,
so the probe is feasible for all sufficiently large $n$.
There are only finitely many such deletions. Cutting at any
path site or deleting the root leaves an ordinary path on the
probe side, starting from message zero before the first update.
All its messages are at most $a$. The other part is separable by
the zero-probe calculation. Deleting the probe itself leaves
isolated leaves and that same separable prefix. This handles
every single deletion, hence every proper induced graph. Tracing
out deleted sites only mixes local sign corrections on that graph.

Finally solve $g^n(y_n)=d(e)\in(a,b)$. Equation (2) gives
$b-y_n=O(\lambda^n)$. Reducing just the root coherence from $t$
to $t y_n/b$ gives a fully separable state. The trace distance
is exactly $t(b-y_n)/(2b)$ between these two inputs, since before
the common graph gates they differ on just one qubit.

## Formalization

Written proof without Lean verification. The implication from a
counterexample is conditional. The [exact check](remote_threshold_check.py)
uses rational fixed points to test 5,280 path thresholds.
It supplies no example of a graph with distinct full and colour
thresholds.
