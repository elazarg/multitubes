# What is the cheapest word that tells two weighted automata apart?

Two weighted automata over $\mathbb Q$ are equivalent when they assign the same weight to every word. Give each letter a nonnegative rational cost. The algorithm below decides equivalence and, for inequivalent automata, returns a word of minimum total cost on which the weights differ, together with both weights. With $n$ states in total and alphabet $\Sigma$, it uses $O(|\Sigma|n^3)$ field operations and a heap of at most $1+|\Sigma|n$ entries. With unit costs the word is a shortest distinguishing word.

The computation is a special case of a cost filtration for an arbitrary linear transport on a finite directed multigraph. For every vertex and every cost threshold it returns a basis of the span of the vectors transported along walks of at most that cost, so it also finds the cheapest walk whose transported vector is detected by a given functional. Fibers may have different dimensions and edge maps may be singular. The subspaces of a fiber form a complete lattice, and the image of a linear map preserves suprema, so the span of all walk vectors is the path closure of the subspace transport. The cost-graded closure and the generator criterion behind the acceptance rule are the Lean results linked here, stated for natural-number weights; multiplying rational costs by a common denominator reduces to that case. [Path closure](../../../Maths/Multitubes/Closure.lean#L342) · [Weight-filtered closure and generator criterion](../../../Maths/Multitubes/FilteredClosure.lean)

## Model

A linear transport assigns the fiber $\mathbb Q^{d_v}$ to each vertex $v$ of a finite directed multigraph, and a $d_v\times d_u$ matrix $A_e$ and a cost $c_e\ge 0$ to each edge $e:u\to v$. The walk map of a walk $w=e_1\cdots e_k$ is $A_w=A_{e_k}\cdots A_{e_1}$, applied chronologically, and its cost is $c(w)=c_{e_1}+\cdots+c_{e_k}$. A seed is a triple $(s,x,c_x)$ of a vertex, a vector in its fiber and a cost $c_x\ge0$. A *walk vector* is $A_wx$ for a walk $w$ starting at the vertex of a seed, with cost $c_x+c(w)$. For each vertex $v$ and threshold $c$ let
$$
V_v(c)=\operatorname{span}\{A_wx : w \text{ a walk from } s \text{ to } v,\ c_x+c(w)\le c\}.
$$
These subspaces increase with $c$. Their union is the span of all walk vectors at $v$, which is the path closure of the seed subspaces under the edge maps $U\mapsto A_eU$.

A *target* is a vertex $t$ with a functional $f_t$. A *witness* is a walk vector $y$ at a target with $f_t(y)\ne0$. The cheapest witness problem asks for the minimum cost of a witness and for a walk attaining it.

## Algorithm

Keep a priority queue of candidates $(c,y,v)$, each recording the accepted entry and edge it came from. Initially it holds the seeds. Repeatedly pop a candidate of least cost. If $y$ lies in the span of the vectors already accepted at $v$, discard it. Otherwise accept it, and push $(c+c_e, A_ey, \text{target of } e)$ for every edge $e$ leaving $v$. Membership is tested against an incrementally maintained reduced row echelon basis at each vertex, while the accepted vector itself is stored unreduced. The stored vector is therefore exactly the walk vector of the walk obtained by following the recorded predecessors back to a seed.

The acceptance costs at a vertex are its barcode: $\dim V_v(c)$ is the number of accepted vectors at $v$ of cost at most $c$. For the cheapest witness, scan the accepted vectors in acceptance order and return the first one at a target $t$ with $f_t(y)\ne0$, with its walk. If none exists, every walk vector at every target is annihilated by its functional.

## Correctness

Edge costs are nonnegative, so every push has cost at least that of the pop that produced it, and the popped costs are nondecreasing. Each accepted vector is a walk vector of the recorded cost, which gives $\operatorname{span}\{\text{accepted at } v \text{ of cost}\le c\}\subseteq V_v(c)$.

For the reverse inclusion, show by induction on the length of $w$ that every walk vector $A_wx$ at $v$ of cost $c$ lies in the span of the vectors accepted at $v$ with cost at most $c$. A seed is pushed with its own cost. When it is popped it is either accepted, or it lies in the span of vectors accepted earlier, all of no larger cost. For a walk $we$ with $e:u\to v$, the induction hypothesis writes $A_wx=\sum_i\lambda_iy_i$ with $y_i$ accepted at $u$ and $c(y_i)\le c_x+c(w)$. Each $A_ey_i$ was pushed with cost $c(y_i)+c_e\le c_x+c(we)$. By the same argument it lies in the span of vectors accepted at $v$ of no larger cost, and so does $A_eA_wx=\sum_i\lambda_iA_ey_i$. Linearity of the edge maps is used exactly here: a discarded candidate needs no further pushes, because its images are combinations of images that were pushed. Zero costs and zero-cost closed walks are allowed. Ties among equal costs can be broken arbitrarily.

This is the generator criterion for the subspace transport. Accepted generators lie below the filtered closure at their cost, and the image of each accepted generator along an edge lies below the join of the generators of cost at most its own cost plus the edge cost. Under these two conditions the joins of the accepted generators equal the filtered closure at every bound.

The witness rule follows. A functional is nonzero on a subspace exactly when it is nonzero on some vector of a spanning set. So $f_t$ is nonzero somewhere on $V_t(c)$ iff some accepted vector at $t$ of cost at most $c$ has $f_t(y)\ne0$. The first such accepted vector in acceptance order has the least cost among them, and it is itself a witness. Any witness of cost $c$ lies in $V_t(c)$, so no witness is cheaper. The criterion concerns individual walk vectors. A functional that is nonzero on a sum of walk vectors is nonzero on one of the summands, so whether a witness of cost at most $c$ exists depends only on $V_t(c)$.

The predecessors of accepted entries are accepted entries popped earlier, so the walk of an accepted vector passes through distinct accepted entries. Its length is at most the total number of accepted vectors minus one, hence at most $\sum_vd_v-1$. This holds for the cheapest witness at any costs.

## Complexity

Each acceptance at $v$ raises the dimension of the accepted span there, so at most $d_v$ vectors are accepted at $v$. Only accepted vectors push, so there are at most $\#\text{seeds}+\sum_e d_{\mathrm{source}(e)}$ pushes. A push costs one matrix-vector product, $O(d_ud_v)$ operations. A pop costs one reduction against at most $d_v$ echelon rows, $O(d_v^2)$, and an acceptance adds an $O(d_v^2)$ back-substitution. With $m$ edges and maximum dimension $d$ the total is $O(md^3)$ field operations, plus $O(md\log(md))$ heap comparisons of exact rational costs. The witness scan pairs each accepted vector with one functional, $O(\sum_vd_v^2)$, and listing the walk takes time linear in its length. These are arithmetic counts with exact zero tests; the sizes of the rational entries grow with walk length and affect timings.

## Distinguishing two weighted automata

A weighted automaton over $\mathbb Q$ with $n$ states has an initial row vector $\alpha$, a final column vector $\eta$ and a matrix $M_\sigma$ for each letter. The weight of $w=\sigma_1\cdots\sigma_k$ is $\alpha M_{\sigma_1}\cdots M_{\sigma_k}\eta$. For two automata form the single-vertex transport with fiber $\mathbb Q^{n_1+n_2}$, one loop per letter carrying the transpose of $M^1_\sigma\oplus M^2_\sigma$ and the letter's cost, the seed $(\alpha_1,\alpha_2)^{\mathsf T}$ at cost zero, and the functional $(\eta_1,-\eta_2)$. Walks are words, the walk vector of $w$ is the column form of $(\alpha_1M^1_w,\alpha_2M^2_w)$, and its value is
$$
\alpha_1M^1_w\eta_1-\alpha_2M^2_w\eta_2 .
$$
The automata are equivalent iff the functional vanishes on the span of the walk vectors, and otherwise the cheapest witness is a cheapest distinguishing word. Its length is at most $n_1+n_2-1$ at any letter costs. Equivalence of two states $p,q$ of one automaton is the case of equal automata with $\alpha_1=e_p$ and $\alpha_2=e_q$.

On a single vertex a word is a walk, and the weight of a word is the value of its one walk vector, so the existential criterion above is exactly what the question asks. On a multigraph the walk vectors answer questions about edge sequences, such as which switching sequence of a switched linear system with control modes first excites a monitored direction. They do not answer questions about words read by a nondeterministic automaton with control states, whose weight sums the values of all walks carrying the word: those sums may cancel even when individual walks are detected. For that question, place the whole state space $\mathbb Q^{\sum_vd_v}$ on one vertex, with block letter matrices collecting the edges labelled by each letter, and apply the automaton construction.

## Example

The left automaton has states $0,1,2$, $\alpha=e_0$, $\eta=e_2$, letter $a$ sending $0\to1\to2$ and letter $b$ sending $0\to2$, each with weight one. It gives weight $1$ to $aa$ and $b$ and weight $0$ to every other word. The right automaton has the same $\alpha,\eta$ and the same $b$ transition with weight $2$, while $a$ sends $0\to0$ and $0\to1$ with weight $1/2$ each and $1\to2$ with weight one. Its weights are $2^{-k-1}$ on $a^{k}aa$ and $2^{1-k}$ on $a^kb$. With costs $a=1$ and $b=3$ the accepted vectors are $\varepsilon$, $a$, $aa$, $b$, $aaa$ at costs $0,1,2,3,3$, with values $0,0,1/2,-1,-1/4$. The cheapest distinguishing word is $aa$, of cost $2$, where the weights are $1$ and $1/2$. With unit costs the shortest one is $b$, where they are $1$ and $2$.

```console
$ python3 cheapest_witness.py
{"equivalent": false, "filtration": ["0", "1", "2", "3", "3"], "cost": "2", "word": ["a", "a"], "left": "1", "right": "1/2"}
```

For a transport with control states, take two vertices with fibers $\mathbb Q^2$ and $\mathbb Q$. A loop at vertex $0$ applies the nilpotent shift $\begin{psmallmatrix}0&1\\0&0\end{psmallmatrix}$ at cost $1$. Two parallel edges to vertex $1$ read the first coordinate at cost $0$ and the second at cost $5$. From the seed $(0,1)$ at vertex $0$, the functional $1$ at vertex $1$ is first detected through the loop and the free edge, at cost $1$; the direct cost-$0$ edge gives the zero vector, which is never accepted.

```console
$ python3 cheapest_witness.py --input graph.json
{"filtration": [["0", "1"], ["1"]], "witness": {"cost": "1", "vertex": 1, "seed": 0, "edges": [0, 1], "vector": ["1"], "value": "1"}}
```

## Cheapest detected walk through each edge

Which edges can occur in a detected walk, and what is the minimum cost for each? The same edge
may occur several times. A walk through an edge certifies that it can participate in detection.
Other walks may still detect the target after that edge is removed.

Run the cost filtration from the seeds. Run it a second time on the reversed graph, starting
at every target with its functional at cost zero and transporting covectors by transposed
matrices. For an edge $e:u\to v$, consider an accepted prefix vector $p$ at $u$ and an accepted
suffix covector $q$ at $v$. Among the pairs with $q(A_e p)\ne 0$, choose one minimizing
$\operatorname{cost}(p)+c_e+\operatorname{cost}(q)$. Its two predecessor chains and the marked
edge give the walk.

To see optimality, cut any detected walk at the required occurrence. Its prefix vector is a
linear combination of accepted prefixes each costing at most that prefix. Its suffix covector
is a linear combination of accepted suffixes each costing at most that suffix. Bilinearity
expands the detected scalar as a sum. Since it is nonzero, some pair in the expansion has
nonzero pairing and gives a walk of at most the original cost. Conversely every nonzero pair
reconstructs a detected walk. This also proves the test for absence on graphs with zero-cost
cycles.

Once the two filtrations are available, an edge uses at most $r_u$ matrix–vector products and
$r_u s_v$ scalar pairings, where $r_u$ is the accepted forward rank and $s_v$ is the accepted
backward rank. For total fiber dimension $D$, the returned walk has at most $2D-1$ edges. Each
predecessor chain has at most $D-1$, and the output includes the marked edge between the chains.

Set `"through_edges": true` on a graph request. Output entry $i$ is either `null` or a witness
with its seed, terminal vertex, cost, value, edge sequence and the zero-based `marked_position`
of edge $i$. Parallel edges retain their input indices.

## Relation to existing algorithms

Schützenberger's theory of weighted automata over a field already contains the reduction of equivalence to the span of the forward vectors $\alpha M_w$. Tzeng gave an explicit polynomial-time equivalence algorithm for probabilistic automata, and cubic-time worklist versions compute a basis of the forward space, each basis vector labelled by a word, and test the final vector against it. Kiefer's notes present that worklist and the resulting bound $n_1+n_2-1$ on the length of a distinguishing word. With a first-in first-out queue and the independence test made on insertion, the accepted words appear in order of length, which is the unit-cost case of the procedure above. Cortes, Mohri and Rastogi test equivalence of probabilistic automata through Schützenberger's standardization in the same setting. Kiefer, Murawski, Ouaknine, Wachter and Worrell give a randomized parallel equivalence test that also outputs a counterexample word. Fomin, Lokshtanov, Panolan and Saurabh compute weighted representative families in linear matroids, another pruning of vector families that keeps minimum-weight members; the acceptance rule here keeps a basis that is of minimum cost at every threshold. [Schützenberger (1961)](https://doi.org/10.1016/S0019-9958(61)80020-X) · [Tzeng (1992)](https://doi.org/10.1137/0221017) · [Kiefer, §2](https://arxiv.org/abs/2009.01217) · [Cortes, Mohri and Rastogi](https://cs.nyu.edu/~mohri/pub/lpnorm.pdf) · [Kiefer et al.](https://arxiv.org/abs/1112.4644) · [Fomin et al., Theorem 3.7](https://sites.cs.ucsb.edu/~daniello/papers/efficientRepSetJ.pdf)

We do not know of a reference for minimum-cost distinguishing words under arbitrary nonnegative letter costs, nor for the cost filtration of a general linear transport with heterogeneous fibers, singular edge maps and per-vertex barcodes. The ingredients are standard: Dijkstra's order on nonnegative costs, the forward-space basis, and greedy minimum-weight bases. The quantum report-sensitivity algorithm uses the same filtered bases on a time-unrolled graph. [Report sensitivity](../../QuantumChannels/algorithms/README.md)

## Run and verify

```sh
python3 cheapest_witness.py
python3 cheapest_witness.py --input pair.json
python3 cheapest_witness_check.py
python3 cheapest_witness_check.py --bench
```

An automaton pair gives `alphabet`, `costs` for each letter, and `left` and `right` automata, each with `initial`, `final` and per-letter square `letters` matrices acting on row vectors. A graph instance gives `dims`, `edges` with `source`, `target`, a `matrix` with `dims[target]` rows and `dims[source]` columns, and a `cost`, then `seeds` with `vertex`, `vector` and optional `cost`, and optional `targets` with `vertex` and `functional`. Edges are numbered by position, and `"bases": true` also lists every accepted vector with its seed and walk. Use integers or strings such as `"1/2"`; floating-point numbers are rejected. The automaton output reports `equivalent`, the barcode of the difference transport, and for an inequivalent pair the cost, the word and both weights. The graph example above, saved as `graph.json`, is

```json
{
  "dims": [2, 1],
  "edges": [
    {"source": 0, "target": 0, "matrix": [[0, 1], [0, 0]], "cost": 1},
    {"source": 0, "target": 1, "matrix": [[1, 0]], "cost": 0},
    {"source": 0, "target": 1, "matrix": [[0, 1]], "cost": 5}
  ],
  "seeds": [{"vertex": 0, "vector": [0, 1], "cost": 0}],
  "targets": [{"vertex": 1, "functional": [1]}]
}
```

The independent checker uses its own matrix products and Gaussian elimination. On 400 seeded transports with up to four vertices, fibers of dimension up to three, parallel edges, loops, and zero, rank-one or full random matrices, it enumerates every walk of cost at most $6$, or $3$ with half-integer costs. It compares 10,917 ranks of $V_v(c)$ on the half-integer grid, and 308 cheapest witness costs. On 200 transports with zero-cost edges it computes each $V_v(c)$ for $c\le 8$ by closing each level under the zero-cost edges until it stabilizes, and compares 4,527 ranks, 152 witness costs and 48 instances without a witness against the span of all walk vectors. Each returned walk is replayed from the input: composability, cost, vector, nonzero value and the length bound. On 300 automaton pairs with up to three letters and three states it decides equivalence against the reachable span of an independently built difference transport. The 100 pairs constructed as equivalent apply a random change of basis and add a redundant state with zero final weight. For the 162 distinguished pairs it recomputes both weights of the word directly and compares the cost with exhaustive word enumeration, or with the level iteration when letters may cost zero. Running the solver in queue order instead of cost order fails all three groups. The benchmark distinguishes a shift-register automaton from its zero-output copy, where $b$ costs half as much as $a$ and the only distinguishing words have length $2^k-1$; at $64$ states it returns the all-$b$ word among $2^{31}$ words of that length in about half a second. [Solver](cheapest_witness.py) · [Checks and benchmark](cheapest_witness_check.py)

## Formalization

**Status** of [result 9](../../../RESULTS.md#result-9) of the results list. **[Lean](../../../RESULTS.md#status-tags)** for the correctness criterion and for the graded closure computed by the greedy, with at most $d$ acceptances per vertex; the declarations are below. **proof + check** for the algorithm and its operation count. The checker of the section above, with its own linear algebra, compares the results with exhaustive enumeration of every walk up to a cost bound on 400 seeded transports with up to four vertices and fibers of dimension up to three, and with the level iteration on 200 transports with zero-cost edges. On 300 automaton pairs, 100 of them built to be equivalent and 162 distinguished, it decides equivalence independently and compares the cheapest cost with exhaustive word enumeration, or with the level iteration when letters may cost zero.

The correctness criterion is formalized: a witness of weight at most `c` exists exactly when the filtered closure at weight `c` leaves the kernel of the functional, and the cheapest witness weight is the least such `c` ([`isLeast_witnessWeight_iff`, `exists_witness_iff_exists_generator`](../../../Maths/Multitubes/CheapestWitness.lean)). Seeds with entry weights are covered by the weighted filtered closure ([`isLeast_weightedWitnessWeight_iff`](../../../Maths/Multitubes/WeightedSeeds.lean)). The invariant of the greedy is the generator criterion: accepted generators that are sound, and whose images along each edge lie below the join of the generators of cost at most their own cost plus the edge cost, join to the filtered closure at every bound, and the number of acceptances at a vertex is at most the dimension of its fiber ([`Maths.Transport.generatorJoin_eq_filteredClosure`, `Maths.Transport.acceptances_le_finrank`](../../../Maths/Multitubes/FilteredClosure.lean)). The algorithm itself, its witness scan and its operation count are not formalized.

The per-edge extension has a bilinear proof above and an independent exact check. For each
queried edge the checker doubles the graph to remember whether the walk has used it. It computes
the reachable spans on that graph, checks minimum cost by level iteration, and replays each
returned walk. Across 200 seeded graphs it found 320 witnesses and ruled out 360 edge queries.
The Lean declarations above supply the one-sided filtration criterion.
