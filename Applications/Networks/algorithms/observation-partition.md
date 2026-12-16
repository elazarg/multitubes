# Which ports belong together?

Take a finite max-network on finite chains. Expose $k$ ports and count
extensions at each display, requesting exactly the displayed values.
Can we replace the whole network by independent pieces on disjoint
groups of ports, preserving **every** closed equilibrium count under
feedback?

There is a unique finest partition of the ports that works. It can
be found in linear time from the threshold graph. If the network
is hidden, $O(k\log(k+1))$ exact scalar counts suffice. In contrast,
even adaptive uniform sampling of visible equilibria can require
exponentially many trials. These statements concern three different
ways of accessing the same system.

## The common partition theorem

Add an identity loop at each port. An equilibrium of this augmented
network with port display $z$ is exactly an extension counted at
request $z$. In each such equilibrium retain in turn

1. the port displays,
2. each display and its deficit flag, or
3. each display and the original supply at that port, before adding
   the loop.

Each choice gives a count tensor, with one axis per port. A partition
is independent if after division by the total the tensor is the product
of its marginals on the blocks.

**Theorem.** All three tensors have the same finest independent
partition. Every independent partition is a coarsening of it. There
are actual max-networks on the finest blocks whose disjoint union
reproduces all three tensors exactly, including their absolute scale.
A portless factor can be assigned to any block. With no ports the
answer is just a scalar.

Consequently a partition works for the original scalar feedback
experiments exactly when it is independent for the first tensor.
Indeed, [full abstraction](counting-abstraction.md) says that the
second tensor is necessary and sufficient for all those experiments,
and summing out deficit flags gives the first. In particular any
split of the normalized pinned table of an actual network lifts to a
split preserving all counts. The normalization cannot tell us which
piece should carry an unobserved scalar factor.

### Proof and construction from the graph

Use [threshold expansion](boundary-multiplicity.md#counting-at-the-request-equal-to-the-display).
Raise all floors to the original least fixed point. This preserves
every augmented equilibrium since each is a majorant of the original
Bellman map. It also preserves original supplies on these equilibria
by monotonicity. Discard all forced threshold bits. The added loops
make every remaining port threshold cyclic. The augmented equilibria
are in bijection with upsets of the order of optional cyclic strongly
connected components, ordered by reachability.

Retain precisely the optional bits reachable from a directed cycle
that can themselves reach a directed cycle, allowing paths of length
zero at either end. Take weak components in this retained graph.
Two cyclic components lie in the same weak component exactly when
they lie in the same connected component of the comparability graph
of the order. Indeed a path between cyclic components survives, and
each retained arc lies on such a path. All retained bits of any one
vertex are in a single component, by the descending threshold arcs.

For each component take the original vertices with a retained bit
there and the original edges between them, using the raised floors.
Keep each port forced to its top separately with that floor. Discard
the remaining vertices. No optional cycle is lost, no cycle is created,
and reachability between cyclic components is unchanged. Hence the
order is the disjoint union of the factor orders and upsets are chosen
independently. There is exactly one extension through all the discarded
acyclic bits by propagation.

To see why the supply also survives, consider any original signal
reaching a port threshold above the raised floor. In an augmented
equilibrium the active source threshold is reached from an active
cycle. The signal ends at a cyclic port bit, so the entire witnessing
path is retained in that port's component. Conversely each retained
signal persists in the original network. At and below the raised
floor the original supply was already guaranteed. This proves exact
factorization of the richest tensor.

For fineness it suffices to record only the events $A_i$ that port
$i$ is at its top. Nonconstant events of this form are membership
bits for cyclic components. Under the uniform law on upsets they
are strictly positively correlated precisely within the same connected
component, by the [two-mark determinant proof](pinned-scales.md#reading-connectivity-from-counts).
Two top events in the same component therefore cannot be separated by
any independent partition. A forced port gives a constant singleton.
This proves the theorem.

[The implementation](observation_partition.py) computes reachability,
strong components and weak components in linear time and space in
the expanded graph and input tables. An edge's least threshold
triggers are found by a single monotone sweep. It returns factors
with their original vertex indices, including components with no ports.

## Finding the partition with a count oracle

Let $C(S)$ be the total equilibrium count after adding the identity
loops and raising the floors of the ports in $S$ to their tops. This
counts a conjunction, since every looped port already permits its
display without external help. Every such conjunction is possible.

For $i\notin S$, the test

$$
 C(\varnothing) C(S\cup\{i\}) > C(\{i\}) C(S)
$$

is true exactly when $S$ contains a port in the same nonconstant
block as $i$. This follows directly from the product decomposition
when $S$ contains at most one representative per block. In general,
if $j$ in $S$ is correlated with $i$, conditioning on $A_j$ strictly
increases the probability of $A_i$. Conditioning further on the
other top events cannot decrease it. Each conditioning just forces
an upper set, and the remaining uniform upset law is associated.

Process ports in any order. A constant port has
$C(\{i\})=C(\varnothing)$ and is put aside. Maintain a representative
for each other block. Test the whole list against the next port.
A negative answer starts a block. A positive answer permits binary
search for the unique matching representative. Caching counts gives
at most $1+k(3+2\lceil\log_2 k\rceil)$ calls for $k\ge1$. This is
a query bound. Computing an individual count can be
[#P-complete](boundary-multiplicity.md).

## Why samples can be much more expensive

Take $k\ge2$ Boolean ports with identity loops and $k$ independent
hidden looped bits. There are $M=2^k$ extensions per display. In the
second network add a looped bit whose presence forces every old bit
on. This adds exactly one extension at the all-on display. The first
partition is discrete. In the second, all ports are together. For
example every two-port marginal gains one count only at $11$, making
its determinant positive.

Allow an observer to glue on **any** context each round and sample
an independent uniformly chosen equilibrium of the composite, seeing
the ports and even all context variables. The observer cannot see the
private variables of the tested network. If the context has $W$ valid
assignments with looped ports, of which $w$ have all ports on,
the original system gives $MW$ joint equilibria. The other gives
$MW+w$. Its visible law is a mixture of the old law and an extra
component of weight $w/(MW+w)\le1/(M+1)$. This holds uniformly over
contexts since the old port loops already supply every display.

Couple two adaptive experiments while their histories agree. After
$N$ samples their transcript laws have total variation distance at
most $N/(M+1)$. To recover the partition with probability at least
$2/3$ on both inputs requires distance at least $1/3$, hence
$N\ge(M+1)/3$. Both networks have linear size. [Sharp bounds in terms of the
total count](observation-sampling.md) distinguish observers given
that total from observers given only an upper bound. No hypothesis about
physical measurement noise is needed.

## Dependence on the observation model

On two exposed Boolean vertices compare the synchronous maps
$(x,y)\mapsto(y,x)$ and $(x,y)\mapsto(x\lor y,x\lor y)$. Both have
just the pinned displays $00,11$, one extension each without deficits.
Their scalar feedback counts and their finest partitions agree.
Starting at $11$, replace just the input from the first vertex to the
second by a fair independent bit. The next display is $11$ with
probability one half for the swap and one for the second map. Thus
even exact knowledge of the equilibrium abstraction leaves some
interventional questions undecided.

Pinned counts also leave phases undetermined. For counts $(1,1,1,4)$,
the amplitudes $(1,1,1,\pm2)/\sqrt7$ give the same display probabilities.
After halving each qubit's off-diagonal entries, only the negative sign
leaves an entangled state. See [the two-port calculation](https://github.com/elazarg/quantum/blob/main/algorithms/forest-dephasing.md).

## Prior work

[Fallat et al., Theorem 5.5](https://arxiv.org/pdf/1510.01290#page=17)
give the independent block decomposition of multivariate totally
positive distributions. Pinned display laws are such distributions.
The extra conclusions here are the lift to actual network factors
preserving supplies and feedback counts, the use of top events alone,
and the comparison of access models. No uniqueness of a hidden graph
or scalar allocation is asserted.

## Formalization

In [CountingIndependence](../../../Maths/Multitubes/CountingIndependence.lean),
`Maths.CountingAssociation.positive_inf_of_mem` proves propagation of
strict association to a possible conjunction under conditional
association. `Maths.CountingAssociation.exists_positive_of_positive_inf`
proves the converse using association with unions and inclusion–exclusion.
The graph decomposition, query algorithm and sampling lower bound
are written proofs by Codex.

## Checks

```sh
python3 -B Applications/Networks/algorithms/observation_partition_check.py
```

The check enumerates equilibria on small networks with mixed chain
sizes. It compares the partition with every bipartition of all three
tensors, checks the number of scalar queries and reconstructs exact
display-and-supply counts from the returned network factors.
