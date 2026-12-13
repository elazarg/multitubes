# Which port tests determine a nonlinear network?

Consider a network of monotone maps between complete lattices. A piece of the network
has fixed internal lower data and named ports shared with the rest. We want to remove the
internal vertices while preserving the **least solution** on the surrounding vertices,
even when a signal can enter and leave the piece repeatedly.

For finitely many ports on complete chains, one experiment at a time suffices. At each
port impose a lower bound, leave all other requests at bottom, and record the resulting
least values at every port. These responses are themselves the edge maps of a replacement
network on the ports. This works with discontinuous maps and infinite internal graphs.

If internal vertices may carry arbitrary complete lattices, even a single hidden vertex
can make simultaneous requests indispensable. The difference already appears at Boolean
ports. A summary for $m$ Boolean ports on chains takes $O(m^2)$ bits. With a hidden
product lattice it can require exponentially many bits in $m$.

## What the surrounding system observes

Write $L(b)$ for the least lax majorant of the data $b$. This is the least family
$x\ge b$ satisfying $T_e(x_u)\le x_v$ for every edge $e:u\to v$. Equivalently it is
the least fixed point of the Bellman map adjoining the lower data to the incoming joins.
For ports $p\in P$ marked at vertices $i(p)$, define the **boundary closure**
$$
 C(z)_q=L\left(b\vee\bigvee_{p\in P}e_{i(p)}z_p\right)_{i(q)}.
$$
Here $e_v a$ has value $a$ at $v$ and bottom elsewhere. Port names may repeat a vertex.
The closure is extensive and monotone. Its answer already extends to a lax section
above $b$, and every such extension dominates the answer to its own port request.
Thus it is idempotent, and $C(z)=z$ exactly when $z$ extends.

Let the surrounding variables range over a complete lattice $X$. Write $r:X\to A$
for reading the port tuple, where $A$ is the product of the port lattices. Suppose
$w:A\to X$ satisfies $w(a)\le y$ exactly when $a\le r(y)$. For coordinate attachments,
$w$ joins requests sharing a coordinate and leaves other coordinates at bottom.
Let $f:X\to X$ be any monotone surrounding constraint, with floors included.

**Elimination.** The least surrounding solution after gluing is
$$
 \operatorname{lfp}\big(y\mapsto f(y)\vee w(C(r(y)))\big).
$$
Indeed, the pre-fixed points are precisely those $y$ with $f(y)\le y$ and
$C(r(y))\le r(y)$. The latter says the values at the shared ports extend to the
piece. At the least such $y$, taking the internal least lax majorant in the definition
of $C$ gives a joint solution below every feasible pair by monotonicity.

**Interchangeability.** Two pieces preserve the least surrounding solution for all
such systems exactly when their boundary closures agree. For necessity take $X=A$,
both attachment maps the identity and $f$ constant at $z$. The least solution is
$C(z)$. Even a scalar readout suffices by choosing the coordinate where the answers
differ. This observation concerns least solutions. For instance an identity loop
and a constant bottom loop have identical closures at a single port with bottom
floor, yet different sets of Bellman fixed points on any nontrivial chain.

For the corresponding problem of preserving **all** port equilibria,
[the equilibrium summary](boundary-equilibria.md) adds the unforced port tuples
and gives a minimum realization on finite chains.

## Single-port experiments

Write $R_{pq}(a)=C(e_p a)_q$. The internal floors stay in place in each experiment.
If $P$ is finite and every edge preserves binary joins, then
$$
 C(z)_q=\bigvee_{p\in P} R_{pq}(z_p). \tag{1}
$$
Take the join of the least lax majorants from the individual experiments, including
$L(b)$ for the empty family. This join satisfies all edge inequalities by preservation
of binary joins, and dominates every request. Minimality in one direction and
monotonicity in the other give equality. The baseline $L(b)$ is already present in
every single-port answer. On complete chains monotonicity suffices for binary joins.

With preservation of nonempty suprema, (1) holds also for infinite $P$. In this case
the [raised majorant formula](../../../Maths/Multitubes/RaisedMajorants.lean) yields
$$
 R_{pq}(a)=L(b)_{i(q)}\vee
   \bigvee_{\gamma:i(p)\leadsto i(q)} T_\gamma(a).
$$
The baseline is essential. A hidden vertex with a constant edge into an output
can force a positive value without changing any walk between ports. Conversely a
baseline can mask differences between walk maps. For example a top floor at an output
masks any additional incoming map if the output has no outgoing edges.

**Representation.** Given any closure satisfying (1), put one edge $p\to q$ with map
$R_{pq}$ for each ordered pair, loops included. Use bottom lower data. A tuple $z$
satisfies the edge inequalities exactly when $C(z)\le z$, by (1). The replacement
therefore has the same closure. On finitely many complete chain ports, (1) is both
necessary and sufficient for a realization using only the port vertices.

The finite-port condition matters for discontinuous maps. Take countably many copies
of $[0,1]$ feeding a hidden chain by identity edges. Its edge to an output reports one
only at one. Requests $1-1/j$ for $j\ge1$ jointly produce one, although each request
alone produces zero. Even with a single input port the walk formula can fail if
parallel edges into the hidden chain multiply the input by $1-1/j$. At input one,
all finite walks to the output give zero while its least value is one.

## What a single hidden vertex can express

For **any** closure $C$ on the port product $A$, give a hidden vertex the lattice $A$.
Use edges $p\to *$ with maps $a\mapsto e_p a$, and edges $*\to q$ with maps
$u\mapsto C(u)_q$. A port tuple $z$ with hidden value $u$ must satisfy
$z\le u$ and $C(u)\le z$. This is possible exactly when $C(z)=z$, by taking $u=z$.
Thus every closure occurs. The vertex count here permits an arbitrarily large
hidden lattice and arbitrary monotone edge descriptions.

**Boolean ports.** On $n$ input bits and one output bit, choose any family of
$k$-element subsets of the inputs. Preserve the inputs and raise the output if all
members of any chosen subset are present. This is a closure. Requests with fewer
than $k$ inputs reveal nothing, while requesting exactly one $k$-set with output
false reads its membership bit. All $2^{\binom nk}$ choices are distinguishable.
Taking $k=\lfloor n/2\rfloor$ forces at least $\binom nk\ge 2^n/(n+1)$ bits in
any fixed-width exact summary. The inequality follows by averaging the binomial
coefficients. The claim measures space in the number of visible ports.

In contrast, with $m$ Boolean ports and chain fibers throughout, two output bits
per ordered pair encode the whole response by (1). Splitting the ports into two
groups of sizes $\lfloor m/2\rfloor,\lceil m/2\rceil$ and independently choosing
identity edges from the first to the second gives $\lfloor m^2/4\rfloor$ independent
bits. A single true source with all other requests false reads its outgoing edges.
Thus the worst-case width on chains is $\Theta(m^2)$.

## Formalization

[Result 24](../../../RESULTS.md#result-24) uses the following Lean results.

* [BoundaryClosure](../../../Maths/Multitubes/BoundaryClosure.lean) proves extendibility
  and elimination in `Maths.Transport.isClosed_boundaryClosure_iff` and
  `Maths.Transport.isLeast_boundaryFeedback`. The constant test and characterization
  are `Maths.boundaryFeedback_const` and `Maths.boundaryFeedback_eq_iff`.
* [BoundaryDecomposition](../../../Maths/Multitubes/BoundaryDecomposition.lean) handles
  arbitrary families of seeds. [BoundaryResponse](../../../Maths/Multitubes/BoundaryResponse.lean)
  proves `Maths.Transport.boundaryClosure_eq_iSup_of_chain`,
  `Maths.Transport.boundaryClosure_eq_iSup`,
  `Maths.Transport.boundaryClosure_single_eq_walks` and
  `Maths.boundaryFeedback_eq_iff_single`.
* [BoundaryPresentation](../../../Maths/Multitubes/BoundaryPresentation.lean) proves
  `Maths.exists_boundaryClosure_eq_iff_eq_iSup`.
  [BoundaryRealization](../../../Maths/Multitubes/BoundaryRealization.lean) proves
  `Maths.Transport.boundaryClosure_boundaryRealizationTransport`.
* [BoundaryInformation](../../../Maths/Multitubes/BoundaryInformation.lean) proves
  `Maths.BoundaryInformation.layerClosure_of_card_lt` and
  `Maths.BoundaryInformation.choose_le_of_encoding` for input propositions and
  a single output proposition. The averaging step, the quadratic width estimate,
  the discontinuity examples and the implementation have written arguments only.

Run the [differential checker](boundary_closure_check.py) from the repository root.

```sh
python3 -B Applications/Networks/algorithms/boundary_closure_check.py
```

It tests 5,976 requests on 1,000 finite-chain pieces and compares the full and
reduced systems in 3,000 contexts. It independently enumerates pre-fixed points in
2,648 small cases. Targeted checks include repeated feedback, a hidden constant and
a hidden merge on a powerset lattice.

## Related work

Closure semantics, composition and hiding appear in
[Saraswat, Rinard and Panangaden](https://www-cs-students.stanford.edu/~vgupta/publications/ccsemantics-popl91-abstract.html).
The distributive case is related to the graph representation of dataflow functions
in [Reps, Horwitz and Sagiv](https://doi.org/10.1145/199448.199462).
[Alekseev](https://www.mathnet.ru/php/archive.phtml?jrnid=dm&option_lang=eng&paperid=915&wshow=paper)
studies the asymptotic number of closure operations on finite sets. The results here
connect these questions through a graph realization test and explicit port experiments.
No priority claim is made.
