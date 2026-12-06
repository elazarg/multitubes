# New edges into a vertex under a cap

A worst-case equilibrium of a max-coupled network, such as the covariance bound of coupled Kalman filters or the stock of linked Beverton–Holt populations, meets a cap at one vertex. Several new connections into another vertex are proposed: a new data link, a new feedback path, a retuned transfer. Which of them keep the cap, and which sets of them keep it together?

One backward relaxation and one solve answer every candidate at once. Each candidate then costs one evaluation of its map, and every set of candidates that pass individually also passes jointly, with one shared witness. The criterion is proved in Lean. It extends the affine [feedback margins](../../SwitchedHybridControl/algorithms/README.md) to nonlinear maps, and for affine maps with nonnegative shifts it removes that note's restriction on the candidate gain. The criterion and its proof are by Codex.

## Model

The network has vertices $V$ and edges $u\to t$ with maps $T_e:[0,\infty]\to[0,\infty]$ that are nondecreasing, continuous and subhomogeneous, $T_e(\lambda y)\le\lambda T_e(y)$ for $\lambda\ge1$. Nonnegative Möbius maps $y\mapsto(ay+b)/(cy+d)$ with $ad\ge bc$, their clamps, and concave maps with $T_e(0)\ge0$ all qualify. The floors $\ell\ge0$ are positive at the entry vertex $v$. The least fixed point $x^*$ of $x_t=\max(\ell_t,\max_e T_e(x_u))$ meets a cap, $x^*\le c$ coordinatewise. A single cap $x^*_w\le\xi$ is the case $c_w=\xi$ and $c=\infty$ elsewhere.

A candidate is an edge $u\to v$ with a nondecreasing subhomogeneous map $F$, for instance $F(t)=gt+b$ with $g,b\ge0$ or a nonnegative Möbius map. It keeps the cap when the network with the edge added still has its least fixed point below $c$, that is, when some lax section between $\ell$ and $c$ also satisfies $F(y_u)\le y_v$.

## The criterion

Let the **entry bound** $U$ be the largest value at $v$ of a lax section between $\ell$ and $c$. Equivalently, it is the largest floor at $v$ that keeps the least fixed point below the cap. Let the **entry witness** $z$ be the least fixed point after raising the floor at $v$ to $U$.

**Theorem.** $z$ is a lax section below the cap with $z_v=U$. A set of candidates $u_i\to v$ with maps $F_i$ keeps the cap exactly when $F_i(z_{u_i})\le U$ for every $i$, and then $z$ witnesses all of them.

*Proof.* The pointwise supremum of all lax sections between $\ell$ and $c$ is again one, because continuous nondecreasing maps commute with suprema of nonempty sets. It takes the value $U$ at $v$ and lies above the raised floors, so $z$ lies below it, hence below the cap, with $z_v=U$. If every $F_i(z_{u_i})\le U=z_v$, then $z$ satisfies every candidate inequality. Conversely, let $y$ be a lax section between $\ell$ and $c$ with $F(y_u)\le y_v$. Then $0<\ell_v\le y_v\le U$. If $U=\infty$ there is nothing to show. Otherwise put $\lambda=U/y_v\ge1$. Subhomogeneity makes $\lambda y$ a lax section, it lies above the floors, and $\lambda y_v=U$, so $z\le\lambda y$. Hence
$$
F(z_u)\le F(\lambda y_u)\le\lambda F(y_u)\le\lambda y_v=U.
$$
The necessity uses only subhomogeneity, of the edge maps and of $F$, and the positive floor at $v$.

## Algorithm

1. **Entry bound.** Start from $c$ and replace each bound by the residual of each outgoing edge, $y_u\leftarrow\min(y_u,\sup\{s:T_e(s)\le y_t\})$, until nothing changes. This is the backward relaxation of the decision oracle of the [strongly polynomial note](strongly-polynomial-networks.md). It stabilizes within $n$ rounds because $x^*$ meets the cap, and $U$ is its value at $v$. Residuals of nonnegative Möbius maps send rationals to rationals, so a rational cap gives a rational or infinite $U$.
2. **Entry witness.** Solve the network once with the floor at $v$ raised to $U$, by the strongly polynomial solver.
3. **Candidates.** Accept $u\to v$ with map $F$ exactly when $F(z_u)\le U$.

The cost is $O(nm)$ residual evaluations, one strongly polynomial solve, and one evaluation per candidate. When $U=\infty$, every candidate passes.

## Example

Take floors $1$ at $v$ and $u$, one edge $v\to u$ with map $t\mapsto t/2+1$, and the cap $x^*_v\le10$. Then $U=10$ and $z=(z_v,z_u)=(10,6)$. An affine feedback edge $u\to v$ with $F(t)=gt+b$ keeps the cap exactly when $6g+b\le10$, and a Möbius one, $F(t)=(at+b)/(ct+d)$, exactly when $6a+b\le10(6c+d)$. The region is a half-plane in $(g,b)$ with no bound on $g$ other than that.

## Where it stops

- **Candidates into different vertices interact.** The entry witness serves one entry vertex. The [feedback-margin note](../../SwitchedHybridControl/algorithms/README.md) gives two arcs into different vertices that are each admissible and jointly not.
- **Maps that are not subhomogeneous.** An affine map with a negative shift is not subhomogeneous, and the scaling fails. The feedback-margin note normalizes its radii to such maps, and its margin theorem shows the same test exact exactly for the candidate gains $\gamma$ with $\gamma p_u\le1$, where $p_u$ is the left slope at the entry bound of the selected path to the tail.
- **A zero floor at the entry vertex.** The scaling needs $y_v>0$.

## Run the example and the check

```sh
python3 edge_retuning.py
python3 edge_retuning_check.py --quick   # about 6 s
python3 edge_retuning_check.py           # about 25 s
```

[`edge_retuning_check.py`](edge_retuning_check.py) draws networks of nonnegative Möbius maps with up to four vertices and positive floors, a rational cap at or above the least fixed point at a random vertex, and an entry vertex that reaches it. It checks that the entry witness is a lax section with $z_v=U$ below the cap. For random candidate edges, a third of them affine and exactly on the boundary $F(z_u)=U$, it compares the test with the exact solver run on the network with the edge added, and it checks that every set of passing candidates keeps the cap jointly. One run printed:

```text
600 networks (109 with an infinite entry bound), 2400 candidate edges (323 on the boundary F(z_u) = U): the test agrees with the exact solver on 2400; 536 sets of passing edges keep the cap jointly (22.0 s).
All checks passed.
```

## Formalization

**Status** of the retuning item of [result 15](../../../RESULTS.md#result-15) of the results list. **[Lean](../../../RESULTS.md#status-tags)** for the theorem, in [`EdgeRetuning`](../../../Maths/Networks/EdgeRetuning.lean): the supremum of the lax sections between the floors and the cap is one (`Maths.Transport.sSup_mem_cappedLaxMajorants`); the entry bound is the largest floor that keeps the cap (`Maths.Transport.le_entryBound_iff`); the entry witness is a lax section below the cap with the entry bound at the entry vertex (`Maths.Transport.entryWitness_mem_cappedLaxMajorants`, `Maths.Transport.entryWitness_apply_self`); necessity by scaling, from subhomogeneity alone (`Maths.Transport.le_entryBound_of_mem`); and the criterion for any family of candidates (`Maths.Transport.exists_cappedLaxMajorant_iff`). **proof + check** for computing the entry bound by backward relaxation; the decision oracle it comes from is formalized as `Maths.Transport.leastLaxMajorant_le_iff_of_isSubhomogeneous`.

The same witness also tests monotone functions of the whole vertex family that are subhomogeneous
under a common scaling of all inputs. Every candidate must enter the same target. Positivity of
the least solution there suffices, so the prescribed floor may be zero.
`Maths.Transport.exists_cappedLaxMajorant_familyTests_iff` proves this criterion.
For changes to floors, every vertex can be retuned at once: the admissible increases are exactly
those bounded coordinatewise by the entry bounds (`Maths.Transport.le_entryBounds_iff`).
