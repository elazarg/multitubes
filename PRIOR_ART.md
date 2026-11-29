# Prior art: generalized gain graphs

A survey of work that generalizes Zaslavsky's group-valued gain graphs along the directions
Multitubes takes, and of the applications those generalizations serve. Status markers:

- **[verified]**: the entry matches the primary source. Statements are the source's; they are
  not independently proved here, and a source's own error is flagged where found.
- **[lead]**: located but not checked against the source; a pointer, not a claim.
- **[open]**: not found in the literature searched; absence is not evidence of nonexistence.

## Summary

Each feature of the library has close precedent, but no verified source combines them:

- monoid- or function-valued labels on a functor from the free path category of a quiver, with
  vertex-dependent fibers;
- exact, lax, oplax, and relational edges in one constraint system;
- holonomy-based existence criteria for sections that specialize uniformly to the additive,
  multiplicative, max-plus, and Loynes cases.

This combination is an *inference from absence* in the sources checked, not an established
novelty result. See [Gaps](#gaps-and-open-questions).

For the core library the contribution to claim is therefore *unification*, not new
specializations (the results built on it are a separate matter, listed in
[RESULTS.md](RESULTS.md) and in the ledger of candidate new results below):

> The individual specializations are classical: balance of gain graphs, difference constraints
> and TVPI systems, generalized networks, max-plus spectra, and constraint networks; the
> fixed-point view of lax sections goes back to abstract interpretation. Multitubes places them
> in one framework: transports on a quiver with vertex-dependent fibers; exact, lax, oplax, and
> mixed constraints; and holonomy criteria for each regime, together with the counterexamples
> marking where cyclewise criteria fail. The construction itself has antecedents: Riess (2022)
> defines order-preserving transport on the free category of a graph, with vertex-dependent
> lattices and an ordered holonomy monoid, in the service of one theorem about lattice-valued
> sheaves; Seigal–Harrington–Nanda compute section spaces of linear quiver representations. No
> source surveyed here supplies this collection of solvability results within one framework.

*Scope of the claim.* The definitions are not new, and neither is admitting exact, lax, and
oplax edges side by side (as relations, any constraint network does). The contribution is the
general framework and the theorems proved across regimes, each with the hypotheses it uses,
in machine-checked form.

Expected objections: category theory (sections as limits, lax sections as lax cones of a
functor from the free category, folklore as definitions); abstract interpretation (per-point
lattices, monotone transfer maps, invariants as pre-fixed points); path algebras (Carré,
Gondran–Minoux) as an earlier one-algebra-for-all-path-problems attempt. Path algebras mostly
compute summaries, but in nonlinear small-gain theory (Karafyllis–Jiang, Rüffer) a finite path
closure directly constructs solutions of inequalities, so the line between summaries and
solvability is not sharp. One concrete payoff of unification: the "every cycle passes, no solution
exists" obstruction appears independently as Montanari's K₄, Shostak's Fig. 1, Cohen–Megiddo's
path-plus-cycle certificates, and `MaxAffine/Farkas` here, and no prior source relates them.

## By feature

### Non-involutive directed labels

- **[verified]** M. Evans, *Group graphs* (arXiv:2505.22802, 2025, preprint). Generalizes signed
  networks to labels in an arbitrary group with Zaslavsky-style balance, and drops the gain-graph
  convention that reversing an edge inverts its label: edges need not be reciprocated, and labels
  of reciprocated edges need not be inverses. Monoids, status, and weak balance appear only as
  discussed extensions. Closest recent move toward non-involutive quiver labelling; still
  group-valued.

### Vertex-dependent fibers (sheaves)

- **[verified]** J. Hansen, R. Ghrist, *Toward a spectral theory of cellular sheaves*
  (J. Appl. Comput. Topol. 2019; arXiv:1808.01513). Global sections equal H⁰ = ker δ⁰ = ker L₀.
  The Singer–Wu graph connection Laplacian "is simply the sheaf Laplacian of an O(n)-vector
  bundle over a graph".
- **[verified, full text]** R. Ghrist, H. Riess, *Cellular sheaves of lattices and the Tarski
  Laplacian* (Homology Homotopy Appl. 24(1), 2022; arXiv:2007.04099). Lattice-valued stalks,
  Galois-connection restriction maps; the Tarski Laplacian L is order-preserving. Global sections
  are Fix(id ∧ L) (Thm 3.1), equivalently the post-fixed points {x : x ≤ Lx} (Cor. 3.1), *not*
  Fix(L) in general. Applications: consensus, distributed optimization.
  - Direct link to the library: if each restriction r has upper adjoint r*, then
    r_v(x_v) = r_w(x_w) iff x_v ≤ r_v* r_w(x_w) and x_w ≤ r_w* r_v(x_v). So exact sheaf sections
    are *oplax sections of the bidirected transport* with maps r* r, on the original vertex set,
    and L aggregates these upper bounds by meets.
- **[verified, full text]** H. Riess, *Lattice Theory in Multi-Agent Systems* (PhD dissertation,
  University of Pennsylvania, 2022; arXiv:2304.02568), §7.2. The most direct antecedent found for
  the library's framework. For a lattice-valued sheaf on an (undirected) graph it defines
  parallel transport P_F : Free(G) → Pos, a functor from the free category whose one-step maps
  compose a restriction with an adjoint (Def. 7.3); calls F *flat* when parallel paths transport
  alike; defines the holonomy at i as the *ordered monoid* of closed-path transports
  (Def. 7.4); proves that a section is compatible with transport along every path (Lemma 7.1),
  and that the one-step inequalities in both directions characterize sections (Lemma 7.2). Remark
  7.1 notes the argument fails for longer paths. Theorem 7.1 (Tarski–Hodge): sections are the
  post-fixed points of the Tarski Laplacian. So vertex-dependent fibers, non-invertible transport,
  a free-category functor, a holonomy monoid, and order-theoretic section conditions already
  occur together.
  - *How the construction is used.* Transport is introduced to prove the Tarski–Hodge theorem,
    whose proof uses Lemmas 7.1–7.2 and nothing else from §7.2; holonomy is defined, with the
    remark that further geometric constructions "wait at the door", and then not used. The
    setting: undirected graphs, transports of the form r* ∘ r for Galois-connected restrictions,
    and no closed-walk existence criterion.
  - *Which hypotheses do work.* Lemma 7.1 is walk propagation of a one-sided section and holds
    for any monotone transport (`Maths.Transport.IsLaxSection.walkMap_le`,
    `Maths.Transport.IsOplaxSection.le_walkMap`); the adjunction is not needed. Lemma 7.2 and
    the Tarski–Hodge theorem use the adjunction essentially: it is what converts the exact
    sheaf equalities into transport inequalities.
- **[verified, full text]** A. Seigal, H. A. Harrington, V. Nanda, *Principal components along
  quiver representations* (Found. Comput. Math., online 2022; arXiv:2104.10666). Sections
  x_{t(e)} = A_e x_{s(e)} of a linear quiver representation with arbitrary, non-invertible
  matrices. The introduction names the two constraints on sections: directed cycles force a
  fixed-point space of an endomorphism, and multiple incoming edges force an equalizer. Theorem A
  computes the section space by reducing to a rooted tree. A closer reference than category
  folklore for the library's exact sections and parallel-walk compatibility; the problem differs
  in that homogeneous linear systems always have the zero section, so the question is the section
  space, not existence.
- **[verified]** M. Robinson, *Assignments to sheaves of pseudometric spaces* (Compositionality
  2020; arXiv:1805.08927). Consistency radius: a continuous metric measure of how far an
  assignment is from a section, zero on sections, bounding distance to the nearest section under
  Lipschitz restrictions. Metric, not order-theoretic, relaxation.

*Structural difference.* A cellular sheaf puts two maps on each edge, from each endpoint stalk
into an edge stalk; the library puts one map Tₑ : F s → F t between vertex fibers. The library's
exact sections correspond to the sheaf case where one restriction is the identity. A broader
claim that sheaves are simply the linear special case of the library's setting fails on exactly
this point. The difference disappears if the graph is subdivided into its
incidence quiver, with edge stalks as vertices (the `CellularSheaves` application does this),
or through the adjunction above. Sheaf solvability is characterized by kernels or Tarski
post-fixed points, not by closed-walk holonomy.

### Holonomy, connections, synchronization

- **[verified]** A. Singer, H.-T. Wu, *Vector diffusion maps and the connection Laplacian*
  (CPAM 2012). Edges carry O_ij ∈ O(d) with O_ji = O_ijᵀ; path transformations are ordered
  products (eq. 3.11), compared to parallel transport; consistency O_ij = O_iᵀ O_j. Other groups
  "are not treated here". Applications: cryo-EM, manifold learning.
- **[verified]** A. Bandeira, A. Singer, D. Spielman, *A Cheeger inequality for the graph
  connection Laplacian* (SIMAX 2013; arXiv:1204.3873). Spectral bound on O(d) synchronization
  frustration.
- **[verified]** C. Lange, S. Liu, N. Peyerimhoff, O. Post, *Frustration index and Cheeger
  inequalities for discrete and continuous magnetic Laplacians* (Calc. Var. PDE 2015;
  arXiv:1502.06299). Cheeger constant mixing frustration index and expansion; cyclic signatures,
  discrete U(1) magnetic Laplacians; links Harary balance to gauge invariance.
- **[lead]** T. Gao, J. Brodzki, S. Mukherjee, *The geometry of synchronization problems and
  learning group actions* (Discrete Comput. Geom. 2021). Synchronization as flat-bundle holonomy.

All of the above assume invertible gains and one group at every vertex: prior art for the
library's switching, balance, and frustration results in the group case only.

### Multiplicative gains, switching, duality

- **[verified]** Generalized networks (networks with gains): positive-real multiplicative gain
  graphs. Path/cycle gains are products; a cycle of gain > 1 is flow-generating. Glover–Klingman
  relabeling γ_μ(v,w) = γ(v,w) μ(v)/μ(w) is gain-graph switching, and the labels are LP dual
  variables; with no residual flow-generating cycle, canonical labels come from one
  shortest-path run on costs −log γ. Verified via K. Wayne, L. Fleischer, *Faster approximation
  algorithms for generalized flow* (gain-scaling paper). Cite the originals:
  W. S. Jewell (Oper. Res. 1962), K. Onaga (1966/67), K. Truemper (Networks 1977),
  F. Glover, D. Klingman.

### Additive weights, difference constraints, potentials

- **[verified]** R. Dechter, I. Meiri, J. Pearl, *Temporal constraint networks* (AIJ 1991),
  Theorem 3.1: an STP is consistent iff its distance graph has no negative cycle; shortest-path
  distances give the latest and earliest schedules. Also R. Shostak (JACM 1981), Y. Liao,
  C. K. Wong (1983), C. Leiserson, J. Saxe (retiming, 1991); ultimately Bellman–Ford.
  Applications: temporal reasoning, scheduling, timing analysis.

### Max-plus spectra and recurrences

- **[verified, cite the monographs]** For irreducible A, the unique eigenvalue is the maximum
  cycle mean; in general every finite eigenvalue is a cycle mean and the largest is the maximum
  cycle mean. If no circuit is positive, x = A*b solves x = Ax ⊕ b, uniquely if all circuits are
  negative (sufficient, not necessary). F. Baccelli, G. Cohen, G. J. Olsder, J.-P. Quadrat,
  *Synchronization and Linearity* (1992), Thms 3.17, 3.23; R. A. Cuninghame-Green,
  *Minimax Algebra* (1979); P. Butkovič, *Max-linear Systems* (2010); R. M. Karp (1978).
- **[lead]** A Springer *Queueing Systems* paper (doi:10.1007/s11134-006-7730-5) on max-plus
  recurrences, fetched but not verified.
- **[verified]** For a definite matrix the eigencone is generated by the Kleene-star columns of
  the critical indices, one per strongly connected component of the critical graph, and
  x = Ax ⊕ b is solvable iff A*b converges, which is then its least solution
  (Butkovič–Schneider–Sergeev, [arXiv:0807.0921](https://arxiv.org/abs/0807.0921),
  [arXiv:1110.4564](https://arxiv.org/abs/1110.4564)). `Multitubes/HolonomyGeneration` extends
  the generation statement to monotone edge maps on totally ordered fibers: every Bellman fixed
  point is the least lax majorant of its values on tight closed walks, which are holonomy fixed
  points.
- **[verified]** Howard policy iteration for max-plus spectral problems costs O(E) per
  iteration, and its authors conjecture an iteration count polynomial in E (Cochet-Terrasson,
  Cohen, Gaubert, Mc Gettrick, Quadrat, [notes](https://jpquadrat.github.io/Howard-Nantes.pdf)).
  Quadratic lower bounds: Hansen–Zwick (ISAAC 2010, abstract verified) and Asadi–Chatterjee–de
  Raaij (UAI 2025, [arXiv:2506.12254](https://arxiv.org/abs/2506.12254); Thm 3.2 reproduced
  exactly).
- **[lead]** Zhong–Ye, *Policy Iteration Is Not Polynomial for Deterministic Markov Decision
  Processes* ([arXiv:2609.40147](https://arxiv.org/abs/2609.40147), preprint, v3 November 2026):
  Howard's lexicographic rule needs at least 6·2^d − 6 iterations on strongly connected
  deterministic average-reward MDPs with 44d states and at most 4 actions per state, refuting
  Hansen's conjecture of at most one iteration per edge; the same for deterministic discounted
  MDPs. Proofs not verified here; the construction was reproduced exactly (the cycle schedule of
  their Lemma 5.2 for d ≤ 9; 13, 27, 51, 99, 195, 387, 771, 1542 iterations for d = 1..8, and
  1542 > 1144 edges at d = 8). The two-case rule of the Howard–Nantes notes is covered on their
  family only for one choice in the gain step. A gated variant forces every admissible run of it
  to 6·2^d + 3 iterations for every d ≥ 2 (the two-case lower bound of the
  [note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md), a proof by Codex,
  formalized in Lean, checked step by step for d ≤ 8 and by count for d ≤ 10), which refutes the authors'
  conjecture that the iteration count is polynomial in the number of arcs. On the same gated
  family the lexicographic rule also takes 6·2^d + 3 iterations (the lexicographic lower bound
  of the note, formalized in Lean), and a discount of O(d) bits with a gadget for the all-floor
  start makes the library's strategy iteration exponential (the strategy-iteration lower bound,
  a written proof, checked); both proofs are by Codex and use none of Zhong–Ye's lemmas.
  Policy iteration is strongly polynomial for stochastic mean-payoff games with bounded
  first-return times (Akian–Gaubert, [arXiv:1310.4953](https://arxiv.org/abs/1310.4953));
  Friedmann proved exponential lower bounds for switch-all and switch-best rules on parity and
  related games ([thesis](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf)).
- **[lead]** OpenAI, *Strongly polynomial linear programming* (preprint, November 24, 2026,
  [README](https://github.com/openai/math/blob/main/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md)), with the companion
  *Superpolynomial graph diameter of simple polytopes*, which disproves the polynomial Hirsch
  conjecture (both reported in [Kalai's blog](https://gilkalai.wordpress.com/2026/11/28/the-polynomial-hirsch-conjecture-is-false-and-other-big-news-on-linear-programming)).
  Read here: abstracts, introductions, and the statements of Theorems 1, 8 and 11; proofs not
  verified. Theorem 1 claims a deterministic strongly polynomial algorithm for linear programming
  with real coefficients, with intermediate bit lengths polynomial on rational data (the README
  reports a Lean formalization of the rational case). Theorem 11 claims exact values and optimal
  positional policies for turn-based discounted and (priority) mean-payoff games: strongly
  polynomial on deterministic arenas even with arbitrary real rewards and discount factors, and
  polynomial in the bit size with rational transition probabilities; mean-payoff, parity and
  simple stochastic games would then be in polynomial time. Theorem 8 approximates the fixed point
  of a max-norm contraction of rate 1 − 2^−b, given by an evaluation oracle, to within 2^−k in bit
  time polynomial in n, b, k. Consequences for the library, all conditional on these theorems:
  two-player networks of affine maps with slopes below 1 are deterministic discounted games
  (floors and ceilings are stopping moves), so their fixed points are strongly polynomial, and so
  are those with a contractive gauge on all edges, after rescaling; finiteness of two-player
  networks of positive affine maps becomes polynomial (Result A2 rounds logarithms, so not
  strongly); germs of every order of two-player equilibria become strongly polynomial once the
  equilibrium is known, since each order's system is a deterministic discounted game after the
  gauge rescaling (the converse of Proposition H); least fixed points of two-player networks of
  Möbius maps, and of affine maps with any gains, become strongly polynomial through Theorem 11
  by a written proof with three steps argued too briefly (ledger below); and least fixed points
  of monotone affine systems with several variables per right-hand side, being linear programs,
  become strongly polynomial. Unaffected: the one-player nonlinear families (Möbius, clamped,
  piecewise Möbius, concave piecewise linear), whose least fixed points are not optima of convex
  programs in the natural variables (N5 of the strongly polynomial note); the exact-arithmetic
  results; and the lower bounds for Howard's rules, which concern those rules, not the problems.
- **[verified]** Least solutions of systems built from maxima of monotone concave maps are
  computed exactly by max-strategy improvement (Gawlitza–Seidl), with implicit SMT-driven
  strategies in Gawlitza–Monniaux ([arXiv:1101.2812](https://arxiv.org/abs/1101.2812)); for
  monotone affine right-hand sides one LP per strongly connected component suffices (Adjé,
  Gaubert, Goubault, [survey](https://www.lix.polytechnique.fr/Labo/Eric.Goubault/papers/abs.int.meets.convex.opt.pdf)),
  and the authors state that no uniform polynomial-time algorithm is known.

### Two-variable-per-inequality (TVPI) systems: affine edge maps

- **[verified]** Monotone TVPI feasible sets are closed under componentwise max and min
  (Veinott), with top and bottom solutions computed by Hochbaum–Naor, whose O(mn² log m)
  feasibility test is Fourier–Motzkin elimination with piecewise-linear envelopes
  ([SICOMP 1994](https://hochbaum.ieor.berkeley.edu/html/pub/HNaorSICOMP94.pdf)). Optimization
  over TVPI and generalized flow is strongly polynomial by Dadush–Koh–Natura–Olver–Végh
  (STOC 2024; full version [arXiv:2610.26073](https://arxiv.org/abs/2610.26073)).

- **[verified]** V. R. Pratt (1977), as reported in R. Shostak, *Deciding linear inequalities by
  computing loop residues* (JACM 28(4), 1981): feasibility of x ≤ y + c over ℝ and ℤ is decided
  by examining loops. This is the translation-holonomy (no negative cycle) case.
- **[verified, full text]** R. Shostak, JACM 28(4):769–779, 1981. Undirected multigraph, one
  vertex per variable plus a zero variable v₀, one edge per inequality ax + by ≤ c. A path is
  *admissible* if consecutive coefficients on each shared variable have opposite signs (§2), so
  the composable walks carry a direction the graph does not. Residues compose by an associative
  operation on triples, (a,b,c) * (a′,b′,c′) = (kaa′, −kbb′, k(ca′ − c′b)) with k = a′/|a′|:
  a monoid of affine bounds. A loop is *infeasible* if a_P + b_P = 0 and c_P < 0 (§3).
  - Raw-graph loops are not enough: Fig. 1 is an unsatisfiable system whose graph "has no
    infeasible loops, simple or otherwise" (§3).
  - Main theorem: form a *closure* G′ by adding, for each simple admissible loop, an edge
    labelled with its residue; then S is unsatisfiable iff G′ has an infeasible simple loop.
  - For difference constraints (Pratt's "separation theory") the graph is its own closure, so
    the theorem reduces to "no simple loop with negative constant sum" (§4).
  - Holonomy-style invariances: infeasibility is preserved by cyclic permutation of a
    permutable loop (Lemma 6) and by reversal (Cor. 5).
  - The *discriminant* c_P/(a_P + b_P) is the fixed point of the loop's composed affine bound
    (§7); the proof constructs a solution. §5: strict inequalities; §6: arbitrary systems by
    iterating closure (an elimination procedure).
- **[verified, full text]** B. Aspvall, Y. Shiloach, *A polynomial time algorithm for solving
  systems of linear inequalities with two variables per inequality* (SICOMP 9(4), 1980). Same
  graph and residue operation; "the residue imposes a direction on P even though the graph is
  undirected". Makes the fixed-point reading explicit (§2.1): pushing a guess g around a loop
  gives μg + (1 − μ)h with μ = −a_P/b_P and h = c_P/(a_P + b_P), the loop's "hidden
  inequality". Loops are classified by μ (Table 1): flipping (μ < 0, antitone), converging
  (0 < μ < 1), diverging (μ > 1); μ = 1 is the slope-one case where the test reduces to the sign
  of c_P. Loops of length ≤ n suffice (Lemma 8), and the closure can be replaced by the tightest
  single-variable bounds found by binary search (Thms 3–5). This is the closest found precedent
  for "solvability via the fixed points of closed-walk holonomies", for affine maps on ℝ, with
  the caveat that it holds only after closure.
- **[verified, full text]** E. Cohen, N. Megiddo, *New algorithms for generalized network flows*
  (Math. Programming 64, 1994). Not the TVPI paper. Positive multipliers aₑ on arcs; bidirected
  case via negative multipliers (§4). The LP dual of uncapacitated generalized transshipment is
  πᵢ − aₑπⱼ ≤ cₑ, a monotone TVPI system (a lax-section condition), solved by one call to their
  TVPI algorithm (SICOMP 1994, unread). A dual bound corresponds to a "generalized augmenting
  path": a flow-generating cycle plus a path (Adler–Cosares). No cycle feasibility theorem.
- **[verified, full text]** E. Cohen, N. Megiddo, *Improved algorithms for linear
  inequalities with two variables per inequality* (SICOMP 23(6), 1994; preliminary version
  STOC 1991, pp. 145–155). The closest TVPI precedent for the library's directed,
  transport-style view. Numbers below follow the STOC abstract; journal-only results are
  listed after them.
  - Def. 2.1: each variable gets an upper-bound and a lower-bound vertex; each inequality gives
    an edge e labelled with an affine fₑ and a reverse edge labelled with fₑ⁻¹. This doubled
    graph is a genuine directed graph with affine edge maps, the signed-literal structure that
    Shostak's admissibility encodes implicitly.
  - Def. 2.6: path maps f_p are compositions of edge maps; increasing iff both ends are on the
    same side. Def. 2.7: a cycle at v closes at v or at its mirror v⁻¹ and yields the bound
    x ≤ f_c(x), i.e. a constraint at the fixed point of the cycle's holonomy.
  - Prop. 2.3: x is a solution iff it lies in the single-variable intervals and is *invariant
    under pushes*: a lax section as a fixed point of edge-wise propagation.
  - Prop. 2.9 (Shostak): on a feasible system, [x_min, x_max] is the projection of the solution
    set. 2n push phases suffice (Alg. 2.15); certificates for monotone systems are a path plus a
    cycle (§4.2).
  - Prop. 4.1: solutions of monotone systems form a lattice under ∨, ∧ (a semilattice under a
    pre-Leontief sign condition, after Cottle–Veinott).
  - §5.1: the dual of uncapacitated generalized transshipment, πᵢ − aᵢⱼπⱼ ≤ cᵢⱼ, is monotone;
    its maximal or minimal feasible point is optimal (Adler–Cosares).
  - Journal version, Def. 2.3: *closed* cycles (v to v, increasing f_c) and *open* cycles
    (v to v⁻¹, decreasing f_c, a one-sided bound). Prop. 2.17 treats a closed cycle by the sign
    of f_c(y) − y, which changes sign at most once: if it is a constant of the wrong sign
    (the slope-one case) the system is infeasible; otherwise the cycle's bound is the half-line
    cut at its unique fixed point y*. The cleanest statement found of "a cycle constrains by
    the fixed point of its holonomy" for affine maps.
  - Journal Prop. 2.10 (Shostak): feasible iff every interval [x_min, x_max] built from simple
    cycles and simple paths is nonempty. Certificates of infeasibility are a simple path to w
    plus a disjoint simple cycle at w (§2.5), "closed" or "open".
  - Journal Cor. 2.11 and Prop. 2.12: TVPI polyhedra are exactly those with a Helly number 2
    for bounds (a box misses P iff two of its bounds already do); a conflict between two added
    bounds is certified by a single simple path. Polyhedral lattices are exactly solution sets
    of monotone systems (§7, after Veinott); pre-Leontief systems give ∨-semilattices
    (Cottle–Veinott).
- **[verified, secondary]** On a feasible TVPI system, chains and cycles of length ≤ d give each
  variable's exact range, but not the joint feasible set (Fukuda–Szedlák, arXiv:1610.02820).
- **[verified]** D. Hochbaum, J. Naor, *Simple and fast algorithms for linear and integer programs
  with two variables per inequality* (SICOMP 23(6), 1994). Integer feasibility of monotone
  systems a xᵢ − b xⱼ ≤ c (a, b > 0) by descending iteration with non-invertible floor maps
  xᵢ ← ⌊(c + b xⱼ)/a⌋, from the top of the fractional lattice; the feasible set is a distributive
  lattice (Thm 3.1). In library terms, a greatest lax section reached by Kleene iteration, with no
  cycle test. Closest precedent for non-invertible monotone edge maps with lax constraints.

### Relation-labelled edges: constraint networks

- **[verified]** U. Montanari, *Networks of constraints* (Inform. Sci. 7, 1974). Directed graph,
  finite domain Xᵢ per vertex, arbitrary binary relation Rᵢⱼ per arc, composition along walks
  (Boolean matrix product) and intersection for conjunction; no invertibility (converse is
  transpose). A pair is legal iff every walk allows it; path consistency reduces all walks to
  length 2. All-walk consistency is *necessary but not sufficient* for solvability: the
  3-coloring of K₄ is path-consistent and unsolvable. The precise counterpart, and limit, of a
  holonomy criterion for relational sections.
  - **[verified, full text] Section 5, lattice-valued domains.** Each Xᵢ is a complete
    lattice. A total relation is *monotone* iff it has the form s ≤ fᵢⱼ(r) with fᵢⱼ preserving
    binary inf (Thm 5.4); dually r ≥ gᵢⱼ(s) with gᵢⱼ preserving sup. Monotone relations are
    closed under intersection and composition (Thm 5.5): a lax-constraint calculus on
    per-vertex lattices. Shortest paths, x_j ≤ x_i + tᵢⱼ, are the stated special case, and
    the closure algorithm is likened to Warshall–Floyd.
  - Thm 5.7: if the off-diagonal relations are monotone and the loop relations after one
    closure iteration are the identity ("all pairs (x_i,r, x_i,r) must be allowed by all
    circuits"), then the network is star-distributive, decomposable, and its symmetrization
    is minimal. A *circuit-contains-the-diagonal* hypothesis, i.e. every circuit's composed
    relation is reflexive at its base, used as a *sufficient* condition. It is not stated as
    an iff and not as a solvability criterion; in the shortest-path case it amounts to "no
    negative cycle", though the paper does not say so. The earliest found use of a
    closed-walk hypothesis for lax constraints on lattices.
- **[verified, full text]** P. Ladkin, R. Maddux, *On binary constraint problems*
  (JACM 41(3), 1994). One universe shared by all variables (no per-vertex domains); a complete
  digraph with one edge per ordered pair, i.e. an n×n matrix over a relation algebra with
  diagonal ≤ 1′. Path consistency is M ≤ M², equivalently composition along every *open* path
  bounds the direct edge; no cycle or closed-walk criterion appears. Results: path consistency
  terminates within d·n² iterations over a finite algebra with d atoms (Thm 6.2); an order-4
  matrix with infinite relations on which no iterative local algorithm terminates (Thm 6.4);
  Θ(n²) lower bound via the "Hard Algebra" (Thm 7.1); proto-solutions of closed interval-algebra
  matrices are NP-complete (Cor. 5.12). Solvability is relative to a representation: a basic
  containment-algebra matrix solvable in one representation and not another (Thm 5.9). Closure
  is necessary but not sufficient (citing Allen 1983).
- **[verified]** P. van Beek (AAAI 1992), P. van Beek, R. Dechter (JACM 42, 1995): row-convex
  relations closed under composition, intersection, transpose make path consistency compute the
  minimal, globally consistent network; proof by a Helly-type lemma, not a cycle argument.
- **[verified]** R. Dechter, *From local to global consistency* (AIJ 55, 1992): strong
  (|D|(r−1)+1)-consistency implies global consistency; refined by tightness in van Beek–Dechter.

None characterizes global solvability by closed-walk holonomy; the tractable cases come from
local consistency plus structural (convexity, topology, domain-size) hypotheses.

### Monoid labels on control-flow graphs: algebraic program analysis

- **[verified]** R. E. Tarjan, *Fast algorithms for solving path problems* (JACM 28(3), 1981):
  single-source path expressions, a regular expression for all s→v paths.
- **[verified]** A. Farzan, Z. Kincaid, *Compositional recurrence analysis* line
  (arXiv:1310.3481): path expressions interpreted in a *pre-Kleene algebra* (join-semilattice
  for choice, monoid for sequencing, an iteration operator weaker than Kleene star). Edge labels
  are non-invertible monoid elements; loops are *summarized* by the iteration operator, not
  tested. No solvability condition: the path problem always has an answer.
- **[lead]** P. Cousot, R. Cousot (abstract interpretation; inductive invariants as pre-fixed
  points in mathlib's convention, which are lax sections of the transfer-function transport); G. Kildall (dataflow);
  B. Carré, *Graphs and Networks* (1979); M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*
  (2008); M. Mohri, *Semiring frameworks and algorithms for shortest-distance problems*
  (J. Autom. Lang. Comb. 2002); Z. Kincaid et al., POPL 2019. All fetched, not verified.

### Monoid-labelled digraphs: feedback and motifs

- **[verified, abstract]** J. C. Baez, A. Chaudhuri, *Motifs and emergent feedback in labeled
  graphs* (arXiv:2506.23375, v3 March 2026; preprint). Directed graphs with edges labelled in
  an arbitrary monoid, generalizing the signed graphs of causal-loop diagrams and systems
  biology; path labels are products, and feedback loops carry monoid-valued polarities. Three
  kinds of morphism (refinement, simplification, motif finding) organized into symmetric
  monoidal double categories of open graphs; feedback studied through graph homology with
  coefficients in a commutative monoid, with a Mayer–Vietoris variant for feedback that emerges
  when open graphs are composed. The closest recent categorical treatment of non-invertible
  monoid labels on digraphs. No sections and no solvability criterion: the invariant detects
  feedback loops, not fixed points of holonomies. A further claim (with coefficients in ℕ the
  first homology is generated by simple directed cycles) comes from an external summary and is
  unchecked.

### Constraint propagation and categorical abstract interpretation

- **[verified, full text]** K. R. Apt, *The essence of constraint propagation* (Theoret.
  Comput. Sci. 221, 1999, 179–210; arXiv:cs/9811024). Chaotic iteration of monotone, inflationary
  functions on products of partial orders, each function touching selected coordinates.
  Theorem 11: every terminating run of the generic worklist algorithm computes the least common
  fixed point, and every run terminates under the finite chain property. With the update
  (Uₑx)_{t(e)} = x_{t(e)} ∨ Tₑ(x_{s(e)}), other coordinates unchanged, the common fixed points
  are exactly the lax sections: a direct reference for `Worklist`. Suggested by an external
  review.
- **[verified, abstract and §1]** S. Katsumata, X. Rival, J. Dubut, *A categorical framework for
  program semantics and semantic abstraction* (MFPS XXXIX, Electron. Notes Theor. Inform.
  Comput. Sci. 3, 2023; arXiv:2309.08822). Interpretations are oplax functors into Pos, with
  object-dependent domains; abstraction relations are lax natural transformations; Theorem 4.2:
  interpretations are closed under induction along a family of Galois connections. A categorical
  antecedent for the library's lax morphisms (`Multitubes/Morphism`); it does not formulate
  invariants as sections or give closed-walk criteria.

### Partial (non-invertible) maps: synchronization of partial matchings

- **[lead]** F. Bernard, J. Thunberg, J. Goncalves, C. Theobalt, *Synchronisation of partial
  multi-matchings via non-negative factorisations* (Pattern Recognition 2019;
  arXiv:1803.06320). With partial permutations, compositions around a cycle may vanish, so cycle
  consistency must be redefined; it is shown equivalent to a factorization W = UUᵀ through a
  "universe". Closest found precedent for cycle consistency with non-invertible edge maps.
  Background: D. Pachauri, R. Kondor, V. Singh (NeurIPS 2013, permutation synchronization);
  Q. Huang, L. Guibas (SGP 2013, consistent shape maps).

### Signed-graph balance in dynamics

- **[verified, full text]** D. Angeli, E. Sontag, *Monotone control systems* (IEEE TAC 48(10),
  2003). Monotonicity with respect to an orthant is a sign condition on the Jacobian
  (Cor. III.3), proved by the change of variables z = Px with P = diag(±1), credited to Smith:
  exactly a ±1 switching, not named as such. The graph criterion ("there should not be any
  negative (nonoriented) loops") is one unproved sentence deferred to their *Multi-stability*
  paper; Harary and Zaslavsky are not cited. Per-subsystem state spaces with their own cones.
  Small-gain theorem (Thm 3): equilibria of a negative-feedback loop correspond one-to-one with
  fixed points of the composed I/O characteristic k_w ∘ k_y, and the loop is globally attractive
  if that composite map's iteration is: a holonomy-fixed-point statement for monotone maps on a
  two-vertex cycle.
- **[verified, full text]** D. Angeli, E. Sontag, *Multi-stability in monotone input/output
  systems* (Systems Control Lett. 51, 2004). Signed digraph on states, inputs, outputs from
  partial-derivative signs (self-loops ignored; defined only when each sign is constant).
  Prop. 4.1: orthant-monotone iff no negative cycle, cycles "not necessarily directed". Not
  proved here: cited to Kunze & Siegel, and no switching is constructed. Theorem 3: under
  unitary positive feedback, equilibria correspond one-to-one with fixed points of the I/O
  characteristic k_Y; fixed points with k_Y′ < 1 are stable, those with k_Y′ > 1 unstable, and
  almost all trajectories converge to stable ones (via Hirsch's generic convergence).
- **[lead]** H. Kunze, D. Siegel, *A graph theoretical approach to monotonicity with respect to
  initial conditions* (Part I, early 1990s; venue unconfirmed) and *... II* (Nonlinear Anal. 35,
  1999, 1–20); also *A graph theoretic approach to strong monotonicity with respect to
  polyhedral cones* (Positivity 6, 2002, 95–113), and Kunze's Waterloo thesis (1997). Primary
  source for the signed-graph monotonicity criterion that Angeli–Sontag cite.
- **[lead]** R. Iacob, C. Altafini (2009, Linköping): distance to monotonicity equals the minimal number of negative fundamental cycles (a frustration index).
  B. DasGupta, G. Enciso, E. Sontag, Y. Zhang (BioSystems 2007): approximation for maximal
  sign-consistent subgraphs. Applications: systems biology, multistability.

### Nonlinear small-gain theory: function-valued cycles and finite closure

- **[verified, full text]** I. Karafyllis, Z.-P. Jiang, *A vector small-gain theorem for general
  non-linear control systems* (IMA J. Math. Control Inform. 28, 2011, 309–344; arXiv:0904.0755),
  §2. Max-preserving maps Γᵢ(x) = maxⱼ γᵢⱼ(xⱼ) on ℝⁿ₊ with nondecreasing, zero-preserving edge maps
  γᵢⱼ, which need not be invertible (Prop. 2.6). Prop. 2.7: global asymptotic stability of
  x ↦ Γ(x) is equivalent to every simple-cycle composite γ_{i₁i₂} ∘ ⋯ ∘ γ_{i_r i₁}(s) < s for
  s > 0, and to Γ(x) ≥ x ⇒ x = 0. The finite closure Q(b) = b ∨ Γ(b) ∨ ⋯ ∨ Γ^{n−1}(b) satisfies
  Q(b) ≥ b and Γ(Q(b)) ≤ Q(b) (Remark 2.8), and every x ≤ b ∨ Γ(x) satisfies x ≤ Q(b)
  (Prop. 2.9). In library terms Q(b) is the least lax section above the floors b, built by a
  path closure over walks of length < n: function-valued edge maps, a cyclewise criterion, and a
  constructive lax solution. Restrictions: one common scalar fiber, continuity, γ(0) = 0, and
  strict contraction on cycles.
- **[verified, full text]** B. S. Rüffer, *Nonlinear left and right eigenvectors for
  max-preserving maps* (arXiv:1609.06217, 2016). Max-preserving maps on ℝⁿ₊ form a
  (∘, max)-semiring (Lemma 1); the zero map is absorbing only among zero-preserving maps, since
  A ∘ 0 is the constant A(0). Theorem 1 (from Rüffer's earlier work), for continuous A with
  A(0) = 0: Aᵏx → 0 iff Ax ≱ x for x ≠ 0 iff every cycle composite is a contraction iff every
  minimal cycle is. Each of these implies that x ≤ Ax ⊕ b has a unique maximal solution for
  every b. *Error in the source:* Theorem 1 also lists that last property as equivalent, and the
  converse is false. For n = 1 and A(t) = min(t, 1), the solutions of x ≤ max(A(x), b) form
  [0, max(1, b)], so a unique maximal solution exists for every b, yet Aᵏ(1) = 1. Lemma 2: the closure A* = ⊕ₖ Aᵏ satisfies
  A* = id ⊕ AA* and reduces to ⊕_{k<n} Aᵏ (Remark 1), proved by reading entries as composites
  of edge functions along paths and discarding contracting cycles. Here path closure *solves*
  inequalities, qualifying this survey's separation of path summaries from solvability.
 

### Group gains: other recent Zaslavsky-school work

- **[lead]** M. Gottstein, T. Zaslavsky, *The Rhodes semilattice of a biased graph*
  (arXiv:2309.02700): Rhodes semilattices of a group reinterpreted via gain graphs and extended to
  biased graphs; v2 adds groupoids. Group gains.
- **[verified, full text]** P. Potočnik, M. Toledo, *Generalised voltage graphs* (European
  J. Combin. 94, 2021, 103313). Undirected dart graphs with semi-edges; voltages ζ in a *group*
  G plus a subgroup weight ω on vertices and darts, so the fibre over v is the coset space
  G/ω(v): vertex-dependent, but always homogeneous G-sets. Walk voltages are *subsets* of G
  (eq. 6.1, Lemma 30). Closed-walk voltages characterize connectivity of the cover (Thm 33),
  not existence of sections; reconstruction of any graph from a group of automorphisms
  (Thms 4, 14) generalizes Gross–Tucker, coset and bicoset graphs. Tangential to the library.
- **[verified, abstract]** D. Forge, T. Zaslavsky, *Lattice points in orthotopes and a huge
  polynomial Tutte invariant of weighted gain graphs* (J. Combin. Theory Ser. B 118, 2016,
  186–227; arXiv:1306.6132). A *weighted gain graph* is a gain graph whose lattice-ordered gain
  group acts on an abelian weight semigroup carrying a weight at each vertex. The prototype
  (from an external summary, not checked against the paper) is ℤ acting by translation on
  (ℤ, max). Results: dichromatic and forest-expansion Tutte invariants, list colorings, and
  counts of lattice points in orthotopes avoiding affinographic hyperplanes. The Zaslavsky-school
  treatment of vertex data acted on by gains, closest to the library's vertex-dependent fibers
  among gain-graph work; but gains stay invertible, and the aim is enumerative, not existence of
  sections.

### Set-valued quiver representations, queues

- **[lead]** arXiv:2608.16636 (2026): set-valued quiver representations (functors into finite
  sets) and "eventual constancy" along long paths, compared with nilpotent linear
  representations. Closest found treatment of the library's function-labelled transport as a
  quiver representation in **Set**.
- **[lead]** R. M. Loynes, *The stability of a queue with non-independent inter-arrival and
  service times* (Proc. Cambridge Philos. Soc. 58, 1962) and *Stationary waiting-time
  distributions for single-server queues* (Ann. Math. Statist. 33(4), 1962): the Lindley–Loynes
  equation under stationarity and ergodicity only. Cite for the library's Loynes reflection.
  Network calculus: J.-Y. Le Boudec, P. Thiran, *Network Calculus* (2001); C.-S. Chang,
  *Performance Guarantees in Communication Networks* (2000); R. Cruz (IEEE Trans. Inf. Theory
  1991). Not verified.

## Gaps and open questions

**[open]** No prior art found for:

- section-solvability or holonomy criteria for labels in monoids, semigroups, or categories.
  Monoid-labelled digraphs themselves exist (Baez–Chaudhuri generalize signed digraphs to
  arbitrary monoid labels), so the gap is the section theory, not the labelling; whether such
  graphs are called labelled graphs or gain graphs does not bear on it;
- a theorem "a section exists iff every closed-walk holonomy fixes a point" for non-invertible
  labels;
- *theorems* that exploit mixed exact/lax edges beyond STPs with equalities. Admitting them is
  not new: as relations (T a = b, T a ≤ b, b ≤ T a) all three coexist in any constraint network;
- abstract interpretation framed as sections of a transport (only leads above).

*Note on the holonomy criterion.* Even for invertible labels, fixed points of directed
closed-walk holonomies need not give a section: two parallel arrows b → v on ℤ labelled x ↦ x
and x ↦ x + 1 have only trivial directed closed walks, yet a section needs x_v = x_b = x_b + 1.
The criterion needs return walks (strong connectivity) or reverse traversal by inverses, and one
common point fixed by all holonomies at the base, not a separate point for each. For
non-invertible maps even that fails in general: two walks p, q from b
to v can send x to different points that a non-injective return map r sends back to x.
Montanari's K₄ example is the relational analogue. Any prior theorem should be checked for which
side of these lines it sits on.

Open questions:

0. *Algorithmic open problems the library's certificates bear on.*
   - A strongly polynomial algorithm for least fixed points of monotone affine systems with
     several variables per right-hand side (beyond TVPI, Leontief with two nonzeros per column,
     and fixed-discount MDPs) was open; it follows from the strongly polynomial linear
     programming lead above, if that holds. For nonlinear *unary* constraints the parametric
     method extends: max-coupled networks of monotone, continuous, subhomogeneous maps
     (nonnegative Möbius maps, clamped edges) have strongly polynomial least fixed points, and
     the residual oracle behind it exists exactly when every constraint is join-preserving, so
     the method stops at unary constraints (see the ledger below).
   - Polynomiality of Howard's iteration count: claimed negative for the lexicographic rule
     (Zhong–Ye 2026, a preprint lead above, reproduced computationally), and negative for it on
     the gated family by the lexicographic lower bound of the Howard note; negative for the two-case rule of the
     Howard–Nantes notes by the two-case lower bound (formalized in Lean), even with positive integer
     weights and even for halving the optimality gap. The library's own Möbius strategy
     iteration is exponential from its all-floor start: 6·2^d + 4
     improvements on discounted affine and on strictly concave Riccati networks with 209d
     vertices, and 6·2^d + 5 outer evaluations of the nested two-player solver under (K)
     (the strategy-iteration lower bound of the
     [Howard note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md), written
     proofs by Codex, checked by running the solvers for d ≤ 5, not formalized; no reliance on
     Zhong–Ye).
   - Polynomial-time mean-payoff, parity, and simple stochastic games were open and are claimed
     by the strongly polynomial linear programming lead above. Finiteness of two-player
     networks of positive affine maps is polynomial-time equivalent to mean-payoff games, so it
     becomes polynomial if that claim holds. Two-player networks of Möbius maps, and affine
     ones whose closed walks may have gain products of at least one, are polynomial in the bit
     model conditionally on Theorem 8 of the same preprint
     ([recovery note](Applications/RiccatiFiltering/algorithms/minmax-recovery.md)). Their
     strong polynomiality is claimed given any polynomial-time algorithm for integer
     mean-payoff games, so conditionally on Theorem 11 of the same preprint, and is equivalent
     to such an algorithm
     ([strong polynomiality note](Applications/RiccatiFiltering/algorithms/minmax-strong-polynomiality.md)):
     a written proof, checked computationally, with three steps argued too briefly (see the
     ledger below).
   - No reference was found for minimum-cost (letter-weighted) distinguishing words of weighted
     automata, or for uniqueness of fixed points in max-coupled networks of concave maps; both
     are treated as unreferenced, not as new.

1. Has anyone proved a holonomy criterion for monoid, semigroup, or groupoid gains, and with what
   extra hypothesis (injectivity, ordering, a closure step as in Shostak)?
2. At the level of constraints, Ghrist–Riess sections are oplax sections of the bidirected
   transport r* r (see the sheaf entry), and the Tarski Laplacian is the meet aggregation of
   those bounds. Do the library's theorems specialize to theirs under their hypotheses? Same question for Hochbaum–Naor's descending iteration.
3. Is there prior work proving *theorems* about mixed exact and inequality edge constraints,
   beyond STPs with equalities or generalized flows? (Representing them together is not new.)
4. How far does Zaslavsky's dynamic bibliography (EJC DS8) cover non-group gains?
5. Kunze–Siegel, the primary source of the signed-graph monotonicity criterion, is a lead only.
6. *Shostak's Fig. 1 and the library.* Fig. 1 does not contradict any library theorem. Translated into lax
   form (negate every variable), it needs an edge of slope −2 and an upper bound on one
   vertex, so it falls outside every cyclewise iff in the library: those assume unit slopes
   (`exists_isLaxSection_iff_forall_cycle_exists_prefixed`), nonnegative slopes with a gauge
   (`MaxAffine/GaugeHolonomy`), or all slopes below one with floors only. The library already
   proves the same phenomenon independently: `MaxAffine/Farkas` exhibits two loops at one
   vertex (x ↦ 10 and x ↦ 2x) where every closed walk has a pre-fixed point but no lax section
   exists, and replaces the cyclewise test with a Farkas certificate; `Closure` notes that one
   common pre-fixed witness at a root suffices where per-walk witnesses do not. This is the
   Shostak / Cohen–Megiddo path-plus-cycle certificate phenomenon. Shostak's closure is an alternative *cyclewise* complete
   test (after adding residue edges) to the library's linear one.

## Candidate new results

A ledger of results that a literature search did not find stated elsewhere. "Unreferenced"
means only that: each entry names the closest known result, the extra generality claimed, and
how the claim is checked. An entry leaves the ledger when a reference turns up (record it under
the matching feature above) or when the claim fails.

| Claim | Closest known | Extra generality | Checked by |
| --- | --- | --- | --- |
| Every Bellman fixed point on chain fibers is the least lax majorant of the lower data plus its values on tight closed walks; fixed points are closed under joins; uniqueness when every nonempty cycle composite has its fixed points below its pre-fixed points (`Maths.Transport.leastLaxMajorant_sup_tightCycleSeed`, `Maths.Transport.eq_leastLaxMajorant_of_bellman_eq_of_holonomy`) | Critical-column generation of max-plus eigenspaces (Cuninghame-Green, Butkovič); join-closure for monotone affine systems | Arbitrary monotone edge maps on arbitrary linear orders; finitely many edges, any vertex set | Lean |
| The weight-filtered path closure satisfies a graded Bellman equation and is computed by a Dijkstra-ordered greedy that accepts at most height-many generators per vertex (`Maths.Transport.generatorJoin_eq_filteredClosure`, `Maths.Transport.acceptances_le_finrank`) | Knuth's superior-function Dijkstra; Tzeng's basis BFS for automaton equivalence (unit weights) | Join-preserving maps on finite-height lattices with nonnegative integer weights | Lean |
| Minimum-cost distinguishing word for weighted automata with letter costs, and the cheapest walk with a nonzero result in any linear graph | Tzeng (unit cost); shortest counterexamples in model checking | Letter-weighted, all vertices at once, `O(m d³)` field operations | Lean for the correctness criterion (`Maths.Transport.isLeast_witnessWeight_iff`, `Maths.Transport.exists_witness_iff_exists_generator`); exhaustive check (`Applications/CoalgebraicRefinement/algorithms`) |
| Running composites of concave nondecreasing self-maps of `[0, ∞)` cross at most once; upper-clamped affine maps form a 3-parameter composition-closed family (`Maths.ConcaveCrossing`) | Uniqueness of fixed points of concave maps (Krause) and standard interference functions (Yates) | Window queries (peak, first breach) for stocked Beverton–Holt and spill-only storage logs | Lean (scalar facts and the window queries' monotone predicates, `Maths.ConcaveWindow.IsConcaveRun.antitoneOn_peakTime`, `Maths.ConcaveWindow.restartSet_trichotomy`); exhaustive check (`Applications/RiccatiFiltering/algorithms/concave-windows.md`) |
| Max-coupled networks of nonnegative Möbius maps: exact fixed point and a uniqueness decision, including the tangent case `h(0) = 0` | Gawlitza–Seidl max-strategy improvement (the algorithm specializes it); Krause/Yates (single map) | Uniqueness for max-coupled concave networks | Lean for uniqueness (`Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`, `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_pos`, and on cycle matrix products `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_mobius`); strategy iteration correctness and termination (`Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`); the exact decision when some holonomy has `h(0) = 0`, by proof in the note and a numerical check on 750 networks (`Applications/RiccatiFiltering/algorithms/max-coupled-networks.md`) |
| Budgeted shared-cause scenario selection is exact for any nondecreasing stage maps under max-merges (caps included); the backward ruling-out pass extends to max-affine maps with nonnegative slopes by envelopes of lines; min-merges and negative slopes break it | Budgeted robust longest paths (Minoux; Bendotti–Chrétienne–Fouilhoux–Pass-Lanneau, additive and independent); Cohen–Gaubert–Quadrat algebra of concave piecewise-linear maps (no scenario optimization) | Shared causes with retention, forgetting and saturation | Lean for the envelope algebra and the max exchange (`Maths.LineEnvelope.IsEnvelope.comp`, `Maths.LineEnvelope.sup'_product_eq_sup'_apply_sup'`, `Maths.LineEnvelope.not_isEnvelope_min`); exhaustive check with counterexamples (`Applications/DiscreteEventSystems/algorithms/max-affine-calendars.md`) |
| One-sided k-th order germs of a max-closure in a parameter are computed by Dijkstra or Bellman–Ford over Taylor jets ordered lexicographically on the right and alternately on the left, for monotone edge maps when finitely many walks attain the closure on a one-sided neighbourhood; non-improvement at the parameter value alone is not enough | Knuth's superior functions; Karp–Orlin parametric shortest paths (linear weights); Danskin and Nesterov lexicographic derivatives (first order); Taylor-mode automatic differentiation | Arbitrary order, nonlinear monotone maps, cycles | Lean for the finite-maximum germ, the lexicographic and alternating comparisons, and monotonicity of jet transport at every order (`Maths.hasRightGerm_of_eventually_eq_sup'`, `Maths.HasLeftGerm.eventually_lt`, `Maths.HasRightGerm.toLex_le_comp`, `Maths.HasRightGerm.comp_contDiffAt`, `Maths.monotone_jetComp`) and at graph level (`Maths.hasRightGerm_closureValue_of_stable`); round bounds of the passes by proof in the note; exhaustive check with eight counterexamples (`Applications/SwitchedHybridControl/algorithms/parametric-germs.md`) |
| Every fixed point of a max-coupled network of increasing Möbius maps on intervals is the least fixed point joined with at most n join-prime generators of three kinds (top, activation of a zero-preserving cycle with gain above 1, rays along identity holonomies); finite distributive lattice otherwise; vertexwise Möbius conjugation reduces convex maps on bounded intervals to nonnegative Möbius maps; exact counting is #P-hard | Akian–Gaubert fixed-point sets of convex nonexpansive (homogeneous) maps; max-plus eigenspace generation by critical columns (Butkovič) | Non-homogeneous Möbius maps; full enumeration including values at the top | Lean for the change of coordinates and the cycle fixed points (`Maths.ConcaveCrossing.isNonnegMobius_conj_intervalChart`, `Maths.ConcaveCrossing.IsNonnegMobius.fixedPoints_eq_of_upperRight_eq_zero`), Theorem A, the three generator kinds, the `2n` bound and the downset isomorphism (`Maths.Transport.IsConcaveOnFinite.trichotomy_of_isTightAt`, `Maths.Transport.IsConcaveOnFinite.finite_tightRaisedMajorants`, `Maths.Transport.fixedPointsOrderIsoLowerSet`, `Maths.Transport.IsConcaveOnFinite.infinite_fixedPoints_of_walkLabel`); the explicit ray start by proof in the note; exhaustive policy-and-root checker on 2,790 networks with mutation tests (`Applications/RiccatiFiltering/algorithms/mobius-fixed-levels.md`) |
| Min-max networks on chains: every fixed point is generated by tight cycles relative to the opponent's tight strategy (not through the full operator), and fixed points are not closed under joins or meets; with concave edges, finite post-fixed points lie below pre-fixed points when every cycle composite has `h(0) > 0` or `h(y) < y` for `y > 0` (sharp cycle by cycle; the max-only hypothesis fails), giving a unique finite fixed point, a saddle point, and an exact two-level strategy iteration for Möbius maps | Yates (uniqueness when every map is positive at 0, since standard interference functions are closed under min and max); Gawlitza–Seidl strategy improvement; Adjé–Gaubert–Goubault locally minimal fixed points; Akian–Gaubert–Nussbaum uniqueness for nonexpansive maps | Cyclewise hypothesis allowing `h(0) = 0`; generation for two players | Lean for generation relative to the minimizer, the comparison, uniqueness under the cyclewise hypothesis, and the counterexample to the max-only hypothesis (`Maths.Transport.leastLaxMajorant_strategyLower_sup_tightCycleSeed`, `Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq`, `Maths.Transport.exists_minMaxBellman_two_fixedPoints`) the solver's outer ascent and inner descent, the saddle point and dual generation (`Maths.Transport.IsConcaveOnFinite.maxStrategyMinMaxIterate_eq_lfp`, `Maths.Transport.IsConcaveOnFinite.minStrategyDescentValue_eq_lfp`, `Maths.Transport.IsConcaveOnFinite.lfp_strategyPairBellmanOrderHom_saddlePoint`), and the failure of generation through the full operator with a vertex of each player (`Maths.Transport.exists_minMaxBellman_eq_ne_lfp_two_players`); exact checks on about 34,000 networks (`Applications/RiccatiFiltering/algorithms/min-max-networks.md`) |
| Lasso formula: a finite Bellman fixed point of a concave network whose simple-cycle holonomies are positive at 0 is the greatest lasso value (a floor or a simple cycle's fixed point, carried along a walk visiting distinct vertices); hence the one-sided germs of such equilibria in a parameter are computed order by order by max-affine (right) or alternating min/max-affine (left) systems on the subgraph tight through the previous order, uniquely solvable because tight cycles contract | Directional derivatives of nonsmooth implicit functions (Scholtes; Stechlinski–Khan–Barton, SIAM J. Optim. 2018) for first order; Danskin; Krause/Yates uniqueness | Higher-order one-sided germs; regularity from tight-cycle contraction instead of an assumption; combinatorial computation | Lean for the lasso formula (`Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues`, `Maths.Transport.exists_lasso_of_bellman_eq`; contracting cycles `Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues_of_forall_lt`); germs of every order in Lean as the max-only case (`Maths.exists_hasRightGerm_higherOrder_of_walkProd_lt_one`, `Maths.exists_lfp_bellman_eq_branch`); checked to second order against exact solves (`Applications/RiccatiFiltering/algorithms/equilibrium-sensitivity.md`) |
| Selection: among the finite fixed points of a max-coupled network of concave nondecreasing maps (Möbius, √, saturating exponentials, logarithms, Hill, piecewise linear) without identity holonomies, only the greatest can be stable, and it is stable iff its zero set contains no closed walk of gain > 1 (gain exactly 1: asymptotically but not exponentially stable; exponential stability for gains < 1 needs maps Hölder at 0); all others are unstable; the finite fixed points form a distributive lattice of at most 2^{\|Z(x*)\|} points, the greatest is computed from seeded raised majorants without enumeration, and it attracts every orbit positive on its support. With top values (bounded coordinates) the stable state is the least fixed point joined with all activation generators, possibly at the top | Concave and sub-homogeneous monotone systems (Smith, Hirsch, Krause: uniqueness and attractivity of positive equilibria, limit-set trichotomy) | Max-coupled networks with zero patterns; exact criterion | Lean for the general comparison core and the multiplier equality case (`Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_eqOn_id`, `Maths.Transport.IsConcaveOnFinite.isGreatest_of_eqOn_id`, `Maths.ConcaveCrossing.deriv_eq_one_iff_eqOn_id`), the Möbius case (`Maths.Transport.IsConcaveOnFinite.isGreatest_of_zeroSet`), global attraction, instability and asymptotic stability (`Maths.Transport.IsConcaveOnFinite.tendsto_bellman_iterate`, `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_le`, `Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_bellman`), the generator bound (`Maths.Transport.IsConcaveOnFinite.finite_and_natCard_le`), linearization with exponential stability, exponential stability from the zero set and the gain-one class (`Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one`, `Maths.Transport.IsConcaveOnFinite.isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one`, `Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_and_not_isExponentiallyStable_bellman`), and with top values the selection of the activated fixed point (`Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`); the decay rate of the gain-one class and the stability of top values by proof in the notes, checked against independent policy enumeration and simulation (27,000 scratch networks; the repository checker runs 5,000) (`Applications/RiccatiFiltering/algorithms/concave-selection.md`, `Applications/RiccatiFiltering/algorithms/stable-equilibrium.md`); top values in `Applications/WebOfTrust/algorithms/trust-states.md` |
| Strongly polynomial least fixed points of max-coupled networks of monotone, continuous, subhomogeneous maps (nonnegative Möbius maps, clamped edges): a residual oracle (backward Bellman–Ford from (v, ξ), n rounds) decides x*_v ≤ ξ after a positivity reduction, and Megiddo's parametric search over it gives O(n³(n+m)²) operations on p + q√r; the mirror for greatest fixed points of min-coupled networks; the oracle exists iff every constraint is join-preserving | Megiddo, Cohen–Megiddo, Hochbaum–Naor (TVPI, linear); Oldham (generalized shortest paths); Végh (concave gains, approximation only; strongly polynomial concave gains named open by Olver–Végh) | Nonlinear (Möbius, subhomogeneous) unary constraints with irrational optima | Lean for the mathematics the algorithm rests on — the threshold property, the decision theorem of the backward relaxation, the positivity reduction, single-lasso generation with thresholds and the representation of Möbius values (`Maths.Subhomogeneous.IsSubhomogeneous.lt_apply_iff_lt_threshold`, `Maths.Transport.leastLaxMajorant_le_iff_of_isSubhomogeneous`, `Maths.Transport.isGreatest_thresholdSeed`, `Maths.Transport.exists_lasso_of_isNonnegMobius`); the operation count and bit sizes by proof in the note; exact agreement with policy iteration on 1,605 networks and mutation tests (`Applications/RiccatiFiltering/algorithms/strongly-polynomial-networks.md`) |
| Mean-payoff games have a polynomial-size encoding into two-player networks of positive affine maps (gains 1 + εw' with a tie shift), and conversely; so finiteness there is polynomial-time equivalent to mean-payoff games, and smoothing gains λ^w changes nothing (the finiteness set is independent of λ; the λ → 1⁺ germ encodes −1/value) | Zwick–Paterson reductions; Akian–Gaubert–Guterman (tropical LP); Allamigeon–Benchimol–Gaubert–Joswig (Hahn-series simplex) | Exact encoding with O(log nW)-bit gains into the library's min-max operators | Lean, with the positional value in place of the game value (no determinacy needed): Lemma P, the tied encoding with its bit sizes, the converse, the untied counterexample, and independence of λ (`Maths.Transport.affineMinMaxValue_eq_iInf_iSup`, `Maths.Transport.affineMinMaxValue_encodingSlope_lt_top_iff`, `Maths.Transport.affineMinMaxValue_lt_top_iff_logWeight`, `Maths.Transport.affineMinMaxValue_zpow_lt_top_iff`), and the gated game deciding one vertex by finiteness at every vertex (`Maths.EdgeGraph.forall_positionalValue_gated_lt_zero_iff`, `Maths.Transport.forall_affineMinMaxValue_gated_lt_top_iff`); brute force over strategy pairs on 6,000 games (`Applications/RiccatiFiltering/algorithms/min-max-networks.md`) |
| Howard's two-case rule makes at most 2N − 2 steps without creating a policy cycle; on strongly connected graphs the maximum gain rises within 2N − 1 steps, so iterations < (2N − 1)·(number of distinct simple-cycle means); O(N^{d+1}) for d distinct weight values; exponential families need Ω(N / log N) distinct weights; Howard on deterministic discounted MDPs is exactly the library's `Maths.Transport.maxStrategyIterate` on affine maps, so its strategy-count bound cannot become polynomial; Howard's lexicographic rule takes exactly 6·2^d + 3 improvements on the gated family, every switch forced (the lexicographic lower bound); the library's Möbius strategy iteration from its all-floor start takes exactly 6·2^d + 4 improvements on discounted affine networks with 209d vertices, zero floors, slopes in (0, 1) and positive shifts, and on strictly concave Riccati networks of the same size, and the nested two-player solver 6·2^d + 5 outer evaluations under (K) (the strategy-iteration lower bound) | Zhong–Ye 2026 (N − 1 bound for the lexicographic rule, and exponential lexicographic and discounted runs on their family from their start, preprint); Hansen–Miltersen–Zwick, Post–Ye (discounted, strongly polynomial for fixed discount); Friedmann (switch-all strategy improvement on parity games, not known to transfer) | Structural bounds for the two-case rule; a gated family forcing every admissible run of it to 6·2^d + 3 iterations for all d ≥ 2, refuting the CCGMQ conjecture, also with positive integer weights (2^Ω(√L) in the input length) and for halving the optimality gap; the cycle-creation bound gives at most N·(N(m_c − 1) + 1) iterations for both rules; for the library's solvers, a perturbation keeping a whole lexicographic run with unique maximizers, one discount of O(d) bits for all its policies, an installation gadget for the all-floor start, nested evaluation, and an exact Riccati embedding | Lean for the two-case rule on every admissible run, with the number of cycle means reached by positional strategies in place of the number of simple-cycle means: steps without creation, the bounds for strongly connected and for all graphs, few weights, normalization, and the discounted bridge (`Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`, `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`, `Maths.HowardIteration.IsRun.lt_card_mul_ncard`, `Maths.HowardIteration.IsRun.lt_card_sq_mul_pow`, `Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`, `Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`); the structural bounds for the lexicographic rule by proof in the note; the lexicographic lower bound for every d ≥ 2 (`Maths.HowardGated.length_eq_of_isLexRun`, `Maths.HowardGated.isStrictLexMax_of_isLexRun`); the two-case lower bound and its two corollaries for every d ≥ 2 (`Maths.HowardGated.length_eq_of_isRun`, `Maths.HowardGated.mean_lt_half_of_isRun`, `Maths.HowardGated.length_eq_of_isRun_intWeight`), from a proof by Codex whose every intermediate claim is also checked exactly along the runs for d ≤ 8 (`howard_gated_proof_check.py`); the strategy-iteration lower bound by a written proof (Codex), every claim of the proof of the lexicographic lower bound and the perturbation also checked exactly for d ≤ 7, and the library's solvers run on the networks for d ≤ 5 (`howard_strategy_iteration_check.py`); exact reproduction of the Zhong–Ye, gated and Asadi–Chatterjee–de Raaij families (`Applications/DiscreteEventSystems/algorithms/howard-iterations.md`) |
| Max-coupled networks of concave piecewise-linear maps (and of minima of Möbius maps, and piecewise-Möbius maps with rational breakpoints) have strongly polynomial least fixed points, rational for PL; the line within two-player affine networks: single-input minimizing vertices (inside their component) stay strongly polynomial, a second input makes finiteness mean-payoff-hard (equivalent on positive data), separated by join preservation of the floor-to-solution map; monomials (doubly exponential values), transcendental and degree-2 rational families fall outside | Megiddo / Hochbaum–Naor (affine); Su–Wagner (integer intervals, one piece plus a constant cap); Gawlitza–Seidl (strategy iteration, exponential) | Exact rational minima of several affine pieces; the exact complexity line | Lean for the separation (`Maths.Transport.lfp_bellmanOrderHom_sup`, `Maths.Transport.exists_lfp_minMaxBellmanOrderHom_sup_ne`); proofs and exact checks on 2,600 networks (`Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md`) |
| In logarithmic coordinates the operator of a two-player network of nonnegative Möbius maps (affine maps with any gains included) is sup-norm nonexpansive, and a point with residual ε is within (1 + 2κ)nε of the least fixed point, with κ = 2^O(nL), whenever no closed walk has identity holonomy; (K) is not needed (Proposition R, a quantitative two-player uniqueness theorem). The least fixed point is recovered exactly from such a point by one max-only solve, and a finite candidate is certified by substitution; conditionally on Theorem 8 of the 2026 strongly polynomial LP preprint, this computes the least fixed point in polynomial time in the bit model (not strongly) | Thompson-metric nonexpansiveness of order-preserving subhomogeneous maps (Crandall–Tartar, Gunawardena–Keane, Nussbaum, Lemmens–Nussbaum); local uniqueness via semidifferentials (Akian–Gaubert–Nussbaum 2016); separation bounds for value iteration (Allamigeon–Gaubert–Katz–Skomra); query complexity of contraction fixed points (Chen–Li–Yannakakis 2024); strategy iteration with no polynomial bound (Gawlitza–Seidl) | A global quantitative residual-to-distance bound for two-player nonlinear networks, exact recovery and a substitution certificate; polynomial time for two-player Möbius networks and affine networks with gains, conditional on an unverified preprint | Lean for exact recovery from a tight strategy, two-player positivity, the certificate with simple cycles, and the quantitative comparison with the first row of the cycle table (`Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`, `Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`, `Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman`); proofs (Lemma D on capping is a sketch) and exact checks against brute force on 2,500+ networks with mutants (`Applications/RiccatiFiltering/algorithms/minmax-recovery.md`) |
| Given any polynomial bit-time algorithm for integer mean-payoff games, the least fixed point of a two-player network of nonnegative Möbius maps (affine maps with any gains included), zero and infinite values included, is computable in strongly polynomial time, with no cycle condition; affine finiteness uses only products, quotients and comparisons of the gains, through an ellipsoid search over hidden logarithmic rewards that calls the mean-payoff solver on small integer proxies; conversely, strongly polynomial affine finiteness, even with all offsets 1, gives such an algorithm. Conditional on Theorem 11 of the 2026 strongly polynomial LP preprint | Clipped policy-guarantee halving for discounted and mean-payoff games (Section 9.3 of the same preprint, a lead); Megiddo's parametric search and the one-player strongly polynomial solver (this ledger); rounding logarithmic gains to integer weights (Result A2 of the min-max note: polynomial, not strongly); the rounded central-cut ellipsoid method (Grötschel–Lovász–Schrijver) | Multiplicative and Möbius data with gain products of at least 1, where no contracting gauge exists; finiteness through the multiplicative group alone; an equivalence with mean-payoff games | A written proof by Codex, with its lemmas in Lean (`Maths.LinearProgramming.exists_log_scale_cover`, `Maths.Transport.abs_sub_le_of_clippedTranslation_eq`, `Maths.LogMobius.one_sub_slope_le_exp_one_mul_loss`, `Maths.AffineCycleSum.exists_half_mul_le_abs_cycleSum`, `Maths.MobiusCycleProduct.det_prod_le`) but not their assembly or the operation counts, and no literature search beyond its sources; an independent verification on paper and in exact or 200-digit computations found no counterexample, found the finiteness criterion and the converse correct, and found three steps argued too briefly (one-player solves over towers of square roots over Q(t) with terminals in different quadratic fields, the parametric simulation through the ellipsoid method with an external mean-payoff oracle, the size accounting through nested corrections); the polynomial bound on rounds rests on a scale-cover argument that computation at fixed size cannot test. The checker reruns the large-log-error estimates, the clipped translation game, the limit t → 0⁺, the cycle-sign oracle and the converse against brute force, with seven mutants (`Applications/RiccatiFiltering/algorithms/minmax-strong-polynomiality.md`) |
| On a cycle of `k` edges carrying concave degree-2 rational maps `y ↦ ay + b − c/(y + d)`, the least fixed point can have algebraic degree exactly `2^k` for every `k`, already with two fixed maps of one-digit coefficients (`y(y + 5)/(2y + 1)` and `(y² + 4y + 2)/(5(y + 1))`): the fixed-point polynomial reduces modulo 5 to `2(y + 1)^(2^k) − y^(2^k)`, irreducible because `T^(2^j) − 2` is; with indeterminate coefficients the fixed-point polynomial is irreducible of degree `2^k` | Irreducibility of iterates and of dynatomic polynomials of one map (Odoni 1985; Bousch 1992; Morton 1996); Capelli's criterion for binomials; no search done for this row | Composites of different maps, every `k`, an explicit family with constant-size data, and the generic statement | Lean for the explicit family, whose positive fixed point has algebraic degree exactly `2^k` for every `k`, and for irreducibility of the fixed-point polynomial with indeterminate coefficients (`Maths.QuadraticFixedPointDegree.natDegree_minpoly_fixedPoint`, `Maths.QuadraticFixedPointDegree.irreducible_genericFixedPointPoly`); proof (Proposition Q′ of `Applications/RiccatiFiltering/algorithms/piecewise-linear-networks.md`); exact checks for `k ≤ 7` in that note's checker and for `k ≤ 8` independently |
| One-sided germs of two-player (min-max) Möbius equilibria to any order under (C) (tight cycles contract), by contracting min-max-affine systems with an odd-order swap on the left; a local implicit function theorem; first-order germs are mean-payoff-hard | Mills; Rosenberg–Sorin; Attia–Oliu-Barton–Saona; Akian–Gaubert–Nussbaum; Gaubert–Katz–Sergeev (first order, general form); Federgruen, Veinott (refinement in the discount) | Higher orders in a data parameter; hypothesis (C) and its counterexamples | Lean for every order on both sides with unique solvability, a local implicit function theorem, and the identification of the least fixed point with the local branch (`Maths.existsUnique_hasRightGerm_of_realMinMax_eq`, `Maths.exists_realMinMax_branch_of_walkProd_lt_one`, `Maths.exists_hasRightGerm_higherOrder_of_walkProd_lt_one`, `Maths.exists_lfp_minMaxBellman_eq_branch`), germs of every order of the least fixed point (`Maths.exists_lfp_minMaxBellman_higherOrderGerm`), the representation by tight strategy pairs with its saddle point and lexicographic min-max germs (`Maths.eventually_exists_strategyPair_saddlePoint`, `Maths.eventually_eq_ciInf_ciSup_strategyPair`, `Maths.exists_hasRightGerm_eq_lexMinMax`, `Maths.exists_hasLeftGerm_eq_lexMinMax`), and discounted games as first-order systems, also of the least fixed point (`Maths.hasRightGerm_discountedGameMap`, `Maths.hasRightGerm_lfp_discountedGameTransport`); the rounding from mean-payoff games by proof in the note; exact two-player solves on 3,858 vertices, six mutants (`Applications/RiccatiFiltering/algorithms/minmax-sensitivity.md`) |
| Worst filter covariance under a budget of shared outage causes (each cause removes several scans, possibly on several routes), with exact rule-out/require tables in G + 1 forced sweeps; the envelope backward pass does not extend to concave labels | Zhang–Cheng–Shi–Chen (TAC 2015) and Qin–Li–Shi–Yu (TAC 2018): one jammed slot at a time, consecutive blocks optimal | Shared causes, checkpoint maxima | Exact enumeration on 700 instances (`Applications/RiccatiFiltering/algorithms/outage-budgets.md`) |
| Running composites of monotone 1-Lipschitz maps (two-sided clamps with every slope at most one, not concave in general) cross at most once against any additive profile, so window queries take the starting level as their variable | Concave single crossing (this ledger); reflection maps | Two-sided clamps, retention 1 included | Lean (`Maths.TransferSummary.ClampedAffineSummary.lt_apply_add_of_le`, `Maths.NonexpansiveCrossing.IsNonexpansiveRun.antitone_peakTime`); exact window replay (`Applications/ObstacleProblems/algorithms/storage-windows.md`) |
| Exact real interval analysis without widening for unary affine or Möbius updates with constant guards: guard-liveness rounds, the clamped mirror for lower bounds, strongly polynomial | Su–Wagner (integers, sums, cubic); Gawlitza et al. 2009 and Leroux–Sutre 2007 (integers); Gawlitza–Seidl TOPLAS 2011 and Costan et al. 2005 (reals, strategy iteration, exponential); the same-side affine case is monotone TVPI | Cross-side guards and Möbius updates over the reals | Proofs in the note; exact substitution, lasso brute force, integer saturation on 150 programs (`Applications/ProgramSemantics/algorithms/exact-intervals.md`) |
| Self-consistent belief states of endorsement networks under most-persuasive-chain aggregation: all states as downsets of generators (#P-hard to count), the stable state including certainty, and one-sided germs in error rates | Theodorakopoulos–Baras (MTNS 2006: many eigenvectors in (max,×) trust, assumed away); Richardson–Agrawal–Domingos (path algebra); Carbone–Nielsen–Sassone (least fixed point); Jøsang (cycles removed) | Full lattice, selection with certainty, sensitivity | Lean for the normal form in odds, the support of certainty in the least state and the activation generators, instability from unsupported certainty, and the selection of the activated state among all states with its relation to the greatest finite state (`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`, `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant`, `Maths.Transport.not_isLyapunovStable_bellman_of_isUnsupportedTop`, `Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`, `Maths.Transport.isGreatest_activatedFixedPoint_iff`); the stability of certain agents by proof in the note; exhaustive enumeration and simulation on 1,827 networks (`Applications/WebOfTrust/algorithms/trust-states.md`) |
| Switched systems: the exact least invariant radius with worst-case executions (seeds include saturated, zero-gain and unbounded cases; neutral walks handled per component), its germs in a parameter under contraction (sharp cycle by cycle), and static design against adversarial switching with a trap certificate | Shostak loop residues; Megiddo / Hochbaum–Naor / Cohen–Megiddo (least solutions); Karp–Orlin | Certificates with saturation, contracting germs, design games | Lean for the certificate and its completeness, tight worst-case executions without reset seeds, unbounded radii from amplifying cycles, and the contraction verdict as an equivalence (`Maths.Transport.eq_leastLaxMajorant_iff_hasWorstCaseExecution`, `Maths.Transport.exists_tight_worstCaseExecution`, `Maths.Transport.exists_amplifying_of_upperClamped`, `Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one'`); the germs, the design game and the algorithms by proof in the notes; brute-force lasso and design enumeration (`Applications/SwitchedHybridControl/algorithms/least-radius.md`, `Applications/SwitchedHybridControl/algorithms/radius-germs.md`, `Applications/SwitchedHybridControl/algorithms/design-switching.md`) |

## Formalization roadmap

What the prior art suggests adding, sorted by effort.

### In the library

- **Rotation invariance of holonomy** (Shostak, Lemma 6): `Maths.Transport.holonomy_append_rotate`,
  with fixed and, for monotone maps, pre-fixed versions. Holds for arbitrary edge maps, not only
  affine ones.
- **Lattice of lax sections** (Cohen–Megiddo, Prop. 4.1; Veinott): `IsLaxSection.inf` for
  monotone maps, `IsLaxSection.sup` for join-subadditive maps, `sup_of_linearOrder` on chains.
- **Composition of lax constraints** (Montanari, Thm 5.5, first half):
  `RelationTransport.mem_walkRelation_concat_ofSectionFor_le_iff`.
- **Path consistency without a section** (Montanari's tetrahedron):
  `Maths/Multitubes/RelationalCycles.lean`, the relational twin of `MaxAffine/Farkas`.
- **Citations** across the library for the classical specializations (Pratt, Shostak,
  Aspvall–Shiloach, Cohen–Megiddo, Hochbaum–Naor, Dechter–Meiri–Pearl, Montanari, Ladkin–Maddux,
  Jewell, Truemper, Tarski, Cousot–Cousot, Kildall, Ghrist–Riess, Karp, Bellman, Tarjan,
  Ford–Fulkerson, Euler, Hierholzer, Mac Lane, Gross, Harary, Farkas, Motzkin, Gale–Kuhn–Tucker,
  Helly, Schrijver).

### Moderate

- **Shostak's closure theorem.** A system is unsatisfiable iff its closure, with a residue edge per
  simple closed walk, has an infeasible simple closed walk. This is a *complete cyclewise* test, an
  alternative to the linear test of `MaxAffine/Farkas`. Needs edges of both slope signs (antitone
  maps) and simple-cycle enumeration; Section 7 of the paper is the proof to follow.
- **Projection theorem and Helly number two** (Cohen–Megiddo, Props 2.10 and 2.12). On a feasible
  two-variable system the per-variable intervals from simple paths and closed walks are the exact
  projections, and a box misses the polyhedron iff two of its bounds do. Sharpens
  `MaxAffine/Sparse` (Helly, `|V| + 1`) for bound queries.
- **Montanari's Theorem 5.7.** Monotone relations on complete lattices whose closed-walk relations
  contain the diagonal give a decomposable, minimal network. Should connect to the rooted closure
  of `Closure` and to `Mixed/Closure`.
- **Greatest lax sections by descending iteration** (Hochbaum–Naor). The dual of `Worklist`, with
  integer floors as non-invertible monotone maps.
- **Sections on a directed cycle graph** (Angeli–Sontag, Thm 3 in the two-vertex case). For
  arbitrary edge maps, sections correspond to fixed points of the holonomy at one vertex. Needs a
  cycle-graph construction.
- **Tarski Laplacian** (Ghrist–Riess; Riess, Thm 7.1). Lattice-valued sheaves with
  Galois-connection restrictions, whose sections are the post-fixed points of the Tarski
  Laplacian, i.e. Fix(id ∧ L). The `CellularSheaves` application already embeds sheaves on graphs
  into transport; by adjunction the sections are the oplax sections of the bidirected transport
  r* r, and L should be its `incomingInf`, giving Thm 3.1 from
  `Maths.Transport.isOplaxSection_iff_le_incomingInf`.
- **Least and greatest schedules** (Dechter–Meiri–Pearl, Thm 3.1). Check that both extremal
  potentials are stated, the greatest one through the reversed graph.

### Hard or out of scope

- **Spectral frustration**: Cheeger inequalities for connection and magnetic Laplacians
  (Bandeira–Singer–Spielman; Lange–Liu–Peyerimhoff–Post). Needs spectral theory of matrices
  over `O(d)` or `U(1)`.
- **Cycle consistency for partial maps** (Bernard et al.): consistency as a factorization through a
  universe. Relates to exact transport beyond groups, `Multitubes/Exact`.
- **Signed-graph monotonicity of ODEs** (Kunze–Siegel; Angeli–Sontag): the graph criterion is
  balance over `ℤˣ`, which the library has, but the dynamical side is outside its scope.
- **Consistency radius** (Robinson): a metric relaxation of sections; the library's quantitative
  residuals are the order-theoretic counterpart.
