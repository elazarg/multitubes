# Kay's questions on graph states

**Fixed-cut question settled here.** The [commuting controls proof](cut-preparation.md)
works on every graph at every cut, with arbitrary independent noise.
For two colours the remaining question is whether the different cut
preparations can always be replaced by one mixture over individual qubits.

**Literature check, 13 December 2026.** I found a tree theorem and several
nearby results, but no general proof or counterexample for either
separability conjecture in the thermal model. The
[threshold reduction](threshold-hardness.md) is a separate argument
developed here for the computational question.

[Kay's list](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php)
fixes a graph state with independent phase flips of common probability.
Equivalently, with $K_i=X_i\prod_{j\sim i} Z_j$, the state is
$2^{-n}\prod_i(I+tK_i)$ at a common retained coherence $0\le t\le1$.
This product restriction matters even when the state is diagonal in
the graph basis.

1. **Colour classes.** Suppose a proper colouring is fixed and the
   state is a mixture of products over its colour classes. Must it be
   a mixture of products over individual qubits? The partition stays
   fixed across the mixture. For three or more classes, resolving
   every two-colour instance would still leave a question.
2. **One cut.** On a bipartite graph, does positivity under partial
   transpose (PPT) across a given cut imply separability across that
   same cut? Delete all gates internal to either side. These are local
   unitaries for this partition, commute with dephasing and preserve
   both tests. The remaining graph is bipartite with this cut as its
   colour partition. This deletion need not preserve full separability.
3. **Computation.** How difficult is it to find the temperature at
   which entanglement disappears? One must specify the graph family,
   the notion of entanglement and the precision of the answer.

For two colours the claims compose. Apply question 2 to the colour
cut, then question 1 to its two classes. Conversely, a proof that
colour PPT implies full separability on every bipartite graph would
settle question 1 for two colours, since separability across the
colour cut implies PPT there. Applying that proof to the crossing
graph would settle question 2 for every cut.

## What is already known

* Kay's [*Arboreal Bound Entanglement*, Sections II–III](https://arxiv.org/pdf/1008.2316#page=4)
  appeared as [*Bound entanglement in tree graphs*](https://doi.org/10.1088/1751-8113/43/49/495301).
  It establishes the extremal role of the colour cut on bipartite
  graphs and gives a separable decomposition on trees up to the PPT
  boundary. This also settles question 2 whenever the crossing graph
  is a forest. [Appendix C](https://arxiv.org/pdf/1008.2316#page=12)
  reports coefficient checks for even rings through 120 sites. The
  [conclusion](https://arxiv.org/pdf/1008.2316#page=9) uses the shorter
  term “$k$-separable”. The fixed colouring above follows Kay's more
  explicit online formulation.
  Section II A relates a signed sum to the Ising model. Hardness of
  evaluating a polynomial alone would leave the cost of locating its
  first positive zero undecided.
* [Gühne, Jungnitsch, Moroder and Weinstein, Eq. (30)](https://arxiv.org/pdf/1107.4863#page=8)
  give a four-site cluster-diagonal state that is PPT and entangled
  across $AD|BC$. Its six occupied graph-basis vectors rule out the
  thermal model. Independent phase errors have product support and
  hence rank a power of two, even at site-dependent probabilities.
  Similarly the [GHZ-diagonal examples discussed by Gühne](https://arxiv.org/abs/1009.3782)
  allow correlated graph-basis weights. An arbitrary graph-diagonal
  counterexample would need an additional argument placing it on the
  thermal curve.
* In [Cavalcanti et al.](https://arxiv.org/abs/0909.5609) different
  cuts can lose entanglement at different noise levels. Entanglement
  across one cut can coexist with separability across another without
  contradicting either claim. [Optimal purification protocols](https://arxiv.org/abs/quant-ph/0606177)
  address distillation, a different threshold.
* [Kiani, Theorem 1.1](https://arxiv.org/abs/2609.30149) obtains a sharp
  universal high-temperature guarantee for Pauli Hamiltonians with
  bounded coefficients and bounded term-overlap degree. Sharpness
  over this class leaves room for a particular graph to stay separable
  longer. There is also a polynomial distinction. In
  [Remark 3.3](https://arxiv.org/pdf/2609.30149#page=9) the sign counts
  connected components on the overlap graph, which for these $K_i$
  is the square of the original graph. Kay's colour-transpose sign
  counts vertices plus induced edges on the original graph. For all
  four vertices of a square these signs are respectively minus and plus.

## What this project adds

**The common temperature restriction can be removed for both
separability conjectures across all graphs.** Replace a vertex by
many copies in its own colour and join adjacent groups completely.
At inverse temperature $s$ a group of $m$ copies has effective
coherence $\tanh(ms)$ in its most coherent conditional state.
Approximating each desired coherence from below gives
[the equivalences and the single-graph reduction at each cut rank](cut-ppt.md#one-graph-per-rank-even-for-the-thermal-conjecture).
The graph size and degree can grow in this argument.
An [alternative reduction](marked-capacity.md) to one temperature
attaches a single tree at each vertex and preserves every cycle.
For a fixed lower bound on the input coherences the same sufficiently
small common coherence works at every accuracy.

The [ring proof](ring-dephasing.md) handles arbitrary even lengths.
[Parallel paths](theta-dephasing.md), [complete bipartite graphs](complete-bipartite.md),
[blocks of cycle rank at most three](squarefree-rank3.md),
[three terminals including all subgraphs of $K_{3,n}$](squarefree-bundles.md),
[all subgraphs of $K_{4,n}$](squarefree-four.md),
[arbitrary pairs on five terminals](squarefree-pairs.md),
[all subgraphs of $K_{5,n}$](squarefree-flow.md)
and [all bipartite blocks through twelve vertices](squarefree.md) give
further cases, including nonuniform noise. For question 2 the [unrestricted theorem](cut-preparation.md)
also gives local stability under arbitrary perturbations when the
crossing graph is connected on all sites and the threshold has positive
levels. For full separability the [local result](local-separability.md)
still needs additional hypotheses.

The [complexity arguments](threshold-hardness.md) use high precision.
One works at diameter three, the other at maximum degree three.
Both prove the two thresholds agree on every graph queried,
independently of the conjectures.

The search followed both titles of Kay's article through citation
indices (OpenAlex, INSPIRE and OpenCitations) and checked related work
under thermal and noisy graph states, cluster states, PPT, graph-diagonal
separability, bound entanglement and partition-function zeros. Citation
coverage and terminology vary. Absence from this search establishes
no priority claim.
