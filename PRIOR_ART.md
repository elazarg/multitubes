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
- **[verified]** T. Gao, J. Brodzki, S. Mukherjee, *The geometry of synchronization problems and
  learning group actions* (Discrete Comput. Geom. 65, 2021, 150–211;
  [arXiv:1610.09051](https://arxiv.org/abs/1610.09051)). Synchronization as flat-bundle holonomy;
  Cor. 2.7 (2.1 on arXiv): on a connected undirected graph, an edge potential with ρ_ji = ρ_ij⁻¹ is
  synchronizable iff its holonomy is trivial (the group case of switching).
- **[verified, full text]** P. C. Kainen, *Graph cycles and diagram commutativity*, Diagrammes
  67–68 (2012) 177–237, Thm 11.2: a diagram in a groupoid commutes iff it commutes around the
  cycles of the underlying graph. Inverses assumed throughout; no monoid version.
- **[verified]** Z. Zhang, Z. Liang, L. Wu, X. Zhou, Q. Huang, *Path-invariant map networks*
  (CVPR 2019; [arXiv:1812.11647](https://arxiv.org/abs/1812.11647)), Defs. 1–3: a simple
  directed graph with a domain per vertex, a map per edge and an identity loop at every vertex;
  path invariance asks parallel paths to compose equally, which with the loops includes
  flatness. Subject: path-invariance bases and their computation; no sections or criteria.

All of the above except Zhang et al. assume invertible gains (a group or groupoid): prior art
for the library's switching, balance, and frustration results in the group case only. A search
of monoid-, semigroup- and category-labelled graphs (2026-12-05) found no balance theorem without
inverses; the inverse-monoid synchronization of Arrigoni, Maset and Fusiello (ICIAP 2017) is
algorithmic and proves none.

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
  points, and it is rebuilt from them in as many Bellman rounds as there are edges.
- **[verified, full text]** The backward trace of tight edges until a vertex repeats, and
  the resulting formula by simple paths from the vertices where the solution is a cycle
  composite's fixed point, are in M. Pozza, A. Siconolfi, *Discounted Hamilton–Jacobi equations
  on networks and asymptotic analysis*, Indiana Univ. Math. J. 70 (2021) 1103–1129, Prop. 7.4,
  with the λ-Aubry set of Def. 7.1 (journal version read; same numbering in
  [arXiv:1809.03872](https://arxiv.org/abs/1809.03872)), for the min-equation `U(x) = min ρ(U(o(e)), e)` on a finite graph with every edge
  reversible, maps continuous and nondecreasing with `α ↦ ρ(α, e) − α` strictly decreasing,
  hence one fixed point per cycle and a unique solution. `Multitubes/HolonomyGeneration` has
  the same form for every solution, with lower data, arbitrary monotone maps of chains and no
  continuity, plus the comparison with every lax section above the seed.
- **[verified, full text]** P. Serafini, *Dynamic programming and minimum risk paths*, Eur. J.
  Oper. Res. 175 (2006) 224–237, §2: for nondecreasing arc functions on ℝ with one source of
  given value, the examples before Thm 9 show Bellman solutions other than the optimal path
  values arising from cycles whose composite has fixed points (an identity composite with a
  continuum of solutions; `V²/4 + V/4 + 1/2`, fixing 1 and 2, with three solutions); Thm 9
  proves that every solution is given by the optimal path values when every cycle composite
  satisfies `F_C(V) > V` for all `V` in the minimum problem (`F_C(V) < V` in the maximum
  problem), by following minimizing arcs backwards. Having no fixed point is not enough for
  existence: the loop `V ↦ V + 1` in the maximum problem leaves `x = max(0, x + 1)` without a
  real solution. In `Multitubes/HolonomyGeneration` terms the uniqueness is
  `isLeast_tightCycleLower` when no closed walk is tight, so the seed is the lower data.
- **[verified, full text]** All solutions of x = Ax ⊕ b, max-plus: N. K. Krivulin, *Solution of
  generalized linear vector equations in idempotent algebra*, Vestnik St. Petersburg Univ. Math.
  39 (2006) 16–26 (archived author copy), Lemma 7 (general solution = minimal partial solution ⊕
  general solution of x = Ax) and Thms 1–2 (x = A⁺b ⊕ A*v, A* the critical columns of the Kleene
  star). Butkovič–Schneider–Sergeev 2012 (above), Thm 3.2(a) over semirings, credit Krivulin with
  the first complete description. V. Dhingra, S. Gaubert, *How to solve large scale deterministic
  games with mean payoff by policy iteration*, VALUETOOLS 2006 (author preprint), Prop. 2: for
  χ(A) = 0 and Au ≤ u there is a unique eigenvector v with v_C = u_C on the critical nodes, and
  v_N = A*_NN A_NC u_C, the least extension: `Multitubes/HolonomyGeneration` for translations.
- **[verified, full text]** M. Akian, S. Gaubert, *Spectral theorem for convex monotone
  homogeneous maps, and ergodic control*, Nonlinear Anal. 52 (2003) 637–679
  ([arXiv:math/0110108](https://arxiv.org/abs/math/0110108)): for convex, monotone, additively
  homogeneous maps of ℝⁿ with an eigenvector, an eigenvector is determined by its values on the
  critical graph (union of final graphs of the matrices of ∂f(v)), and restriction there is an
  isomorphism onto a convex inf-subsemilattice (Thms 1.1, 3.4); Lemma 3.3: for f(z) ≤ z,
  lim fᵏ(z) is an eigenvector agreeing with z on the critical classes, the order dual of the
  least lax section above the seed. Covers multivariate convex maps (not maxima of unary maps);
  needs convexity, homogeneity and continuity.
- **[verified, full text]** A. Adjé, S. Gaubert, E. Goubault, J. Math. Anal. Appl. 410 (2014)
  227–240 ([arXiv:0806.1160](https://arxiv.org/abs/0806.1160)), Thm 3.2: for order-preserving
  sup-norm nonexpansive maps of ℝᵈ a locally minimal fixed point is the smallest one; for min-max
  maps, minimality is a spectral test on the semidifferential. M. Akian, S. Gaubert,
  R. Nussbaum, Trans. Amer. Math. Soc. 368 (2016) 1271–1320
  ([arXiv:1201.1536](https://arxiv.org/abs/1201.1536)), Thm 6.1: a fixed point of a nonexpansive
  map, semidifferentiable there, is unique when the semidifferential fixes only 0. Local tests
  under nonexpansiveness; `Multitubes/HolonomyGeneration`'s uniqueness is a global test on the
  cycles with neither, and the two do not imply each other.
- **[verified, full text]** A. Siconolfi, A. Sorrentino, *Global results for eikonal
  Hamilton–Jacobi equations on networks*, Anal. PDE 11 (2018) 171–211
  ([arXiv:1612.01152](https://arxiv.org/abs/1612.01152)), Thm 6.21: the critical discrete
  equation u(x) = min_e (u(t(e)) + σ_c(−e)) has solutions determined by their trace on the
  projected Aubry set (vertices on cycles of weight 0), v(x) = min_y (g(y) + S_c(y, x)): the
  translation, order-dual case of `Multitubes/HolonomyGeneration`, beside Pozza–Siconolfi's
  discounted (unique) case.
- **[verified, full text]** D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed. (Athena
  Scientific, 2022), §3.1.1: for T J = min{b, a + J}, a = 0 makes the fixed points the interval
  (−∞, b]; Prop. 3.5.12 (minimax shortest path, T of the max form): J* is the unique fixed point
  when every irregular policy has a cycle of positive length. Also *Regular policies in abstract
  dynamic programming*, SIAM J. Optim. 27 (2017) 1694–1727. Zero-length cycles as the source of
  multiple Bellman solutions, and cycle conditions for uniqueness, for additive and minimax maps.
- **[verified, full text]** R. H. Möhring, M. Skutella, F. Stork, *Scheduling with AND/OR
  precedence constraints*, SIAM J. Comput. 33 (2004) 393–415, Lemma 7.5 (journal version read;
  Lemma 8 of TU Berlin Report 689/2000): the earliest schedule S ≥ 0 with
  S_j ≥ max(S_w + d_wj) and S_w ≥ min(S_j + d_jw), integer lags, is polynomially equivalent to
  mean-payoff games: the translation case of the two-player equivalence of the
  [min-max note](Applications/Networks/algorithms/min-max-networks.md). M. Akian, S. Gaubert,
  A. Guterman, *Tropical polyhedra are equivalent to mean payoff games*, Internat. J. Algebra
  Comput. 22 (2012) 1250001 ([arXiv:0912.2462](https://arxiv.org/abs/0912.2462), Cor. 3.7).
  Bezem–Nieuwenhuis–Rodríguez-Carbonell (LPAR 2008, Thm 6) relate the max-atom problem to
  two-sided max-plus systems only; Atserias–Maneva (Inf. Comput. 2011) give one direction.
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
  their Lemma 5.2 for d ≤ 8; 13, 27, 51, 99, 195, 387, 771, 1542 iterations for d = 1..8, and
  1542 > 1144 edges at d = 8). The two-case rule of the Howard–Nantes notes is covered on their
  family only for one choice in the gain step. A gated variant forces every admissible run of it
  to 6·2^d + 3 iterations for every d ≥ 2 (the two-case lower bound of the
  [note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md)), which refutes the
  authors' conjecture that the iteration count is polynomial in the number of arcs. On the same
  gated family the lexicographic rule also takes 6·2^d + 3 iterations (the lexicographic lower
  bound of the note), and a discount of O(d) bits with a gadget for the all-floor start makes the
  library's strategy iteration exponential (the strategy-iteration lower bound); none of these
  uses Zhong–Ye's lemmas, and [result 7](RESULTS.md#result-7) records their status.
  Policy iteration is strongly polynomial for stochastic mean-payoff games with bounded
  first-return times (Akian–Gaubert, [arXiv:1310.4953](https://arxiv.org/abs/1310.4953));
  Friedmann proved exponential lower bounds for switch-all and switch-best rules on parity and
  related games ([thesis](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf)).
- **[lead]** OpenAI, *Strongly polynomial linear programming* (preprint, November 24, 2026,
  [README](https://github.com/openai/math/blob/main/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md)), with the companion
  November 2026 preprint *Superpolynomial graph diameter of simple polytopes*, which disproves
  the polynomial Hirsch conjecture (both reported in [Kalai's blog](https://gilkalai.wordpress.com/2026/11/28/the-polynomial-hirsch-conjecture-is-false-and-other-big-news-on-linear-programming)).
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
  networks of positive affine maps becomes polynomial (the converse of
  [result 4](RESULTS.md#result-4), Result A2 of the min-max note, rounds logarithms, so not
  strongly); germs of every order of two-player equilibria become strongly polynomial once the
  equilibrium is known, since each order's system is a deterministic discounted game after the
  gauge rescaling (the converse of Proposition H of the min-max sensitivity note,
  [result 13](RESULTS.md#result-13)); least fixed points of two-player networks of Möbius maps,
  and of affine maps with any gains, become polynomial in the bit model through Theorem 8, by
  exact recovery from an approximate fixed point ([result 5](RESULTS.md#result-5)), and strongly
  polynomial through Theorem 11 ([result 6](RESULTS.md#result-6)); and least fixed points of
  monotone affine systems with several variables per right-hand side, being linear programs,
  become strongly polynomial.
  Unaffected: the one-player nonlinear families (Möbius, clamped, piecewise Möbius, concave
  piecewise linear), whose least fixed points are not optima of convex programs in the natural
  variables (counterexample N5 of the strongly polynomial note; [results 2](RESULTS.md#result-2)
  and [3](RESULTS.md#result-3)); the exact-arithmetic
  results; and the lower bounds for Howard's rules, which concern those rules, not the problems.
- **[verified]** Least solutions of systems built from maxima of monotone concave maps are
  computed exactly by max-strategy improvement (Gawlitza–Seidl), with implicit SMT-driven
  strategies in Gawlitza–Monniaux ([arXiv:1101.2812](https://arxiv.org/abs/1101.2812)); for
  monotone affine right-hand sides one LP per strongly connected component suffices (Adjé,
  Gaubert, Goubault, [survey](https://www.lix.polytechnique.fr/Labo/Eric.Goubault/papers/abs.int.meets.convex.opt.pdf)),
  and the authors state that no uniform polynomial-time algorithm is known.
- **[verified, full text]** T. M. Gawlitza, H. Seidl, *Numerical invariants through convex
  relaxation and max-strategy iteration*, Form. Methods Syst. Des. 44 (2014) 101–148
  ([arXiv:1204.1147](https://arxiv.org/abs/1204.1147), numbered differently). Journal §4.1 runs
  max-strategy improvement on arbitrary monotone equations over complete chains, with no
  continuity assumed; Lemma 12 (arXiv Lemma 14): the result is the least solution whenever the
  loop terminates; Theorem 1: at most |X|·|Σ| improvements for ∨-morcave systems in standard
  form. Nothing on solutions other than the least, on cycles determining a solution, or on round
  bounds for plain iteration. The tight edges of a solution give a max-strategy whose equations
  it satisfies; `Multitubes/HolonomyGeneration` describes every solution through one.

### Two-variable-per-inequality (TVPI) systems: affine edge maps

- **[verified]** Monotone TVPI feasible sets are closed under componentwise max and min
  (Veinott, *Representation of general and polyhedral subsemilattices and sublattices of product
  spaces*, Linear Algebra Appl. 114/115 (1989) 681–704, Thm 14, read in full: the polyhedral
  sublattices of ℝⁿ are exactly {s : As ≤ b} with each row of A having at most two nonzero
  entries, of opposite sign), with top and bottom solutions computed by Hochbaum–Naor, whose O(mn² log m)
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
- **Boolean binary constraints.** Each forbidden pair is a 2-CNF clause. The two implication
  paths in the Aspvall–Plass–Tarjan inconsistency criterion project to two closed walks at
  one input vertex, excluding its two values separately. Classical propositional compactness
  also yields finite certificates for infinite instances by restricting to a finite
  inconsistent subformula. The Lean proof works directly with walk implications and a
  linear extension of their ordered classes. The contribution here is the formal
  certificate in the original edge relations. The finite decision criterion, its
  compactness consequence and Montanari’s three-color obstruction have classical explanations.
  [Aspvall, Plass and Tarjan](https://doi.org/10.1016/0020-0190%2879%2990002-4) ·
  [Propositional compactness](https://lara.epfl.ch/w/sav08/compactness_theorem) ·
  [Lean proof](Maths/Multitubes/BooleanConstraints.lean) ·
  [Sharp two-walk example](Applications/THEORY_DICTIONARY.md#walks-in-logic-and-type-theory).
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
- **[verified, full text]** P. David, *Using pivot consistency to decompose and solve
  functional CSPs* (J. Artificial Intelligence Res. 2, 1995, 447–474;
  [arXiv:cs/9505101](https://arxiv.org/abs/cs/9505101)), Thm 1: if a finite functional CSP is
  pivot consistent for a root set R reaching every variable along functional arcs, every
  consistent instantiation of R extends to a solution without backtracking. A local sufficient
  condition for all root values at once;
  `Maths.Transport.existsUnique_isRootedSection_iff_pointwise_path_independence` is an iff for
  one value at one root.
- **[verified, full text]** P. Van Hentenryck, Y. Deville, C.-M. Teng, *A generic arc-consistency
  algorithm and its specializations* (AIJ 57, 1992, 291–321): Def. 15 (monotonic constraints:
  C(v, w) ⇒ C(v′, w′) for v′ ≤ v, w′ ≥ w, the shape T(x_u) ≤ x_v); Thm 35: for finite systems
  of aX = bY + c, aX ≤ bY + c, aX ≥ bY + c with nonnegative coefficients, arc consistency
  decides, and the least values of the reduced domains form a solution.
- **[verified, full text]** P. G. Jeavons, M. C. Cooper, *Tractable constraints on ordered
  domains* (AIJ 79, 1995, 327–339). Prop. 3.4: binary monotonic constraints (Def. 3.2, the shape
  x_v ≤ T(x_u)) are max- and min-closed, and max- and min-closed binary constraints are row
  convex. Thm 4.2, "a generalization of Theorem 35 from [AC-5]": a pairwise consistent network of
  max-closed constraints has an empty constraint or a solution, the maximal allowed values;
  "Equivalent results clearly also hold for min-closed constraints". The three edge constraints
  with a monotone map on chains are max- and min-closed, so on finite chains this decides mixed
  sections and yields the least one: the finite case of
  `Maths.Transport.leastMixedMajorant_eq_leastLaxMajorant`.
- **[verified, full text]** Y. Deville, O. Barette, P. Van Hentenryck, *Constraint satisfaction
  over connected row-convex constraints* (AIJ 109, 1999, 243–271): staircase ((α, β)-monotone)
  constraints, which include T(x_u) ≤ x_v and x_v ≤ T(x_u) for monotone T, and their
  intersections are connected row convex, and path consistency yields a minimal decomposable
  network (Thm 18). Finite domains only.

None characterizes global solvability by closed-walk holonomy; the tractable cases come from
local consistency plus structural (convexity, topology, domain-size) hypotheses. All of them are
finite-domain; over chains without a top, such as ℝ, propagation need not stop, which is where
`Maths.Transport.exists_isLaxSection_iff_loopResidue_components` applies.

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

- **[verified, full text]** J. Hughes, J. Launchbury, *Reversing abstract interpretations*
  (Sci. Comput. Programming 22, 1994, 307–326; ESOP '92). Def. 7: f^r is a safe reversal of f
  if y ⊑ f x ⇒ f^r y ⊑ x; there is a best one; §3.3 "Reversible analyses are Galois
  connections": the functions reversible with no loss of information are the components of
  Galois connections. The one-edge step of
  `Maths.Transport.isMixedSection_iff_laxification_of_galoisConnection`; no mixed systems on
  graphs.
- **[verified, full text]** J. Leroux, G. Sutre, *Accelerated data-flow analysis* (SAS 2007,
  LNCS 4634, 184–199; [arXiv:0812.2011](https://arxiv.org/abs/0812.2011)). §3.1:
  *bounded-increasing* maps of the extended integers, strictly increasing between their extreme
  values (min and max excluded, Example 3.1); SolveBI alternates |C|+1 rounds of round-robin
  iteration with an exact solution (CyclicSolve) of a cycle of the graph of last updates, and
  Prop. 3.4 returns the least solution above any starting valuation; Thm 4.1: interval
  constraints with full multiplication in O((|X|+|C|)³). The closest algorithmic relative of the
  round bound of `Multitubes/HolonomyGeneration`, for the least solution only.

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

### Rewriting, graph quotients and the inertia groupoid

Kraus and von Raumer derive coherence from well-foundedness and local confluence diagrams.
The rooted path-independence theorem here assumes agreement on all parallel rooted walks
and characterizes extension of one value. A local test for a given class of directed edge
maps would require a proof that its chosen diagrams imply that agreement.
[Rewriting coherence theorem](https://arxiv.org/abs/2107.01594) ·
[Rooted criterion](Maths/Multitubes/Exact.lean).

The HoTT graph-quotient eliminator gives the section interpretation for families with
equivalence-valued edge transport. Willerton describes the inertia groupoid as functors
from the integer groupoid in the finite setting. The equivalence by evaluation at the
generator is classical and its proof uses no finiteness. The Lean result realizes it with
mathlib actions and identity-functor algebras. The higher-dimensional circle example uses
the separate HoTT formalization.
[Coq-HoTT graph quotients](https://hott.github.io/Coq-HoTT/coqdoc-html/HoTT.Colimits.GraphQuotient.html) ·
[Willerton, §1.3](https://doi.org/10.2140/agt.2008.8.1419) ·
[Inertia in Lean](Maths/CategoryTheory/Inertia.lean) ·
[Circle in Coq-HoTT](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Spaces/Circle.v).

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
     the method stops at unary constraints ([results 2](RESULTS.md#result-2) and
     [3](RESULTS.md#result-3)).
   - Polynomiality of Howard's iteration count: claimed negative for the lexicographic rule
     (Zhong–Ye 2026, a preprint lead above, reproduced computationally), and negative for it on
     the gated family by the lexicographic lower bound of the Howard note; negative for the
     two-case rule of the Howard–Nantes notes by the two-case lower bound, even with positive
     integer weights and even for halving the optimality gap. The library's own Möbius strategy
     iteration is exponential from its all-floor start: 6·2^d + 4
     improvements on discounted affine and on strictly concave Riccati networks with 209d
     vertices, and 6·2^d + 5 outer evaluations of the nested two-player solver under (K)
     (the strategy-iteration lower bound of the
     [Howard note](Applications/DiscreteEventSystems/algorithms/howard-iterations.md); no
     reliance on Zhong–Ye). [Result 7](RESULTS.md#result-7) records the status of all three.
   - Polynomial-time mean-payoff, parity, and simple stochastic games were open and are claimed
     by the strongly polynomial linear programming lead above. Finiteness of two-player
     networks of positive affine maps is polynomial-time equivalent to mean-payoff games, so it
     becomes polynomial if that claim holds. Two-player networks of Möbius maps, and affine
     ones whose closed walks may have gain products of at least one, are polynomial in the bit
     model conditionally on Theorem 8 of the same preprint
     ([result 5](RESULTS.md#result-5)). Their strong polynomiality is claimed given any
     polynomial-time algorithm for integer mean-payoff games, so conditionally on Theorem 11 of
     the same preprint, and is equivalent to such an algorithm
     ([result 6](RESULTS.md#result-6)).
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

## Deterministic automaton quotients

The rooted word-pair criterion is factorization through an accessible automaton's right
congruence on words. The residual specialization uses the classical construction by right
languages. The shortest-access proof gives sharp witness lengths for a prescribed
representative. In the permutation case, the access-edge-return construction also has a
classical graph analogue in the maximal-tree generators of the fundamental group. The
automata dossier treats the bounds as consequences of these methods and gives explicit
extremal families. [Pin, §§2.3–2.4 and 4.1](https://www.irif.fr/~jep/PDF/Automata.pdf) ·
[Hatcher, §1.A](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=47) ·
[Result 18](RESULTS.md#result-18).

For reversible transport, the orbit of a point under closed walks is the classical monodromy
description of reachable lifts. The directed comparison uses injections in opposite directions
and Schröder–Bernstein. Fixed-length recovery uses Hartley's count of distinguishable states.
An injective return on each nonempty reachable fiber makes the root orbit a largest fiber.
[Hatcher, §1.3](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=39) ·
[Hartley (1928)](https://doi.org/10.1002/j.1538-7305.1928.tb01236.x) ·
[Result 18](RESULTS.md#result-18).

## External reachability under gluing

Master studies the algebraic path problem for open networks under gluing. For Boolean
reachability, a walk may traverse the same interface several times. Here the observation asks
only whether an external seed can return changed. Two total conversions suffice to test any
ordered pair of port records with that observation.
[Master (2021)](https://doi.org/10.4230/LIPIcs.CALCO.2021.20) · [Result 19](RESULTS.md#result-19).

## Candidate new results

A ledger of results that a literature search did not find stated elsewhere. "Unreferenced"
means only that: each entry names the closest known result and the extra generality claimed. Its
status is recorded in [RESULTS.md](RESULTS.md), which the Status column links to, and its Lean
declarations in the Formalization section of its note; for an entry that RESULTS.md does not cover, the column gives the
[legend's](RESULTS.md#status-tags) tags and links to the note. An entry leaves the ledger when a reference turns up (record it under
the matching feature above) or when the claim fails.

| Claim | Closest known | Extra generality | Status |
| --- | --- | --- | --- |
| Every Bellman fixed point on chain fibers is the least lax majorant of the lower data plus its values on tight closed walks; fixed points are closed under joins; uniqueness when the holonomy of every simple cycle has its fixed points below its pre-fixed points (`Maths.Transport.leastLaxMajorant_sup_tightCycleSeed`, `Maths.Transport.eq_leastLaxMajorant_of_bellman_eq_of_isSimpleCycle_holonomy`); without completeness, a lax section above the lower data whose values are attained is the least lax section above its tight-closed-walk lower data, and each value is their transport along a walk with at most as many edges as the graph has (`Maths.Transport.isLeast_tightCycleLower`, `Maths.Transport.isGreatest_walkMap_tightCycleLower`, `Maths.Transport.iterate_bellman_tightCycleLower`) | Critical-column generation of max-plus eigenspaces (Cuninghame-Green, Butkovič); join-closure for monotone affine systems; finite path closure under a cycle contraction condition (Rüffer); the same backward trace and simple-path formula for the unique solution of a discrete discounted equation with continuous maps (Pozza–Siconolfi, Prop. 7.4); spurious Bellman solutions from cycle-composite fixed points, and uniqueness when every cycle composite moves every value strictly away from the optimum (Serafini 2006, Thm 9) | Arbitrary monotone edge maps, with no continuity or contraction; preordered fibers for the general statement and linear orders for Bellman fixed points; finitely many edges, any vertex set | **Lean** ([`HolonomyGeneration`](Maths/Multitubes/HolonomyGeneration.lean)), with counterexamples to dropping finiteness, the total order, and completeness in the uniqueness statement ([`Examples`](Maths/Multitubes/Examples.lean)); not in RESULTS.md |
| The weight-filtered path closure satisfies a graded Bellman equation and is computed by a Dijkstra-ordered greedy that accepts at most height-many generators per vertex (`Maths.Transport.generatorJoin_eq_filteredClosure`, `Maths.Transport.acceptances_le_finrank`) | Knuth's superior-function Dijkstra; Tzeng's basis BFS for automaton equivalence (unit weights) | Join-preserving maps on finite-height lattices with nonnegative integer weights | **Lean** ([`FilteredClosure`](Maths/Multitubes/FilteredClosure.lean)); applied in [result 9](RESULTS.md#result-9) |
| Minimum-cost distinguishing word for weighted automata with letter costs, and the cheapest walk with a nonzero result in any linear graph | Tzeng (unit cost); shortest counterexamples in model checking | Letter-weighted, all vertices at once, `O(m d³)` field operations | [Result 9](RESULTS.md#result-9) |
| Minimum suppression cost for each report to change quantum detection by the deadline | Tzeng on span pruning, weighted representative families, Dai–Ying on quantum reachable subspaces | Kraus trajectories give witnesses for strict probability loss, with a different suppression context for each report. [Comparisons in the note](Applications/QuantumChannels/algorithms/README.md#relation-to-existing-algorithms) | [Result 16](RESULTS.md#result-16) |
| Running composites of concave nondecreasing self-maps of `[0, ∞)` cross at most once; upper-clamped affine maps form a 3-parameter composition-closed family (`Maths.ConcaveCrossing`) | Uniqueness of fixed points of concave maps (Krause) and standard interference functions (Yates) | Window queries (peak, first breach) for stocked Beverton–Holt and spill-only storage logs | [Result 15](RESULTS.md#result-15) |
| Max-coupled networks of nonnegative Möbius maps: exact fixed point and a uniqueness decision, including the tangent case `h(0) = 0` | Gawlitza–Seidl max-strategy improvement (the algorithm specializes it); Krause/Yates (single map) | Uniqueness for max-coupled concave networks | **Lean**, and **proof + check** for the tangent case: [max-coupled note](Applications/Networks/algorithms/max-coupled-networks.md); not in RESULTS.md |
| Budgeted shared-cause scenario selection is exact for any nondecreasing stage maps under max-merges (caps included); the backward ruling-out pass extends to max-affine maps with nonnegative slopes by envelopes of lines; min-merges and negative slopes break it | Budgeted robust longest paths (Minoux; Bendotti–Chrétienne–Fouilhoux–Pass-Lanneau, additive and independent); Cohen–Gaubert–Quadrat algebra of concave piecewise-linear maps (no scenario optimization) | Shared causes with retention, forgetting and saturation | [Result 15](RESULTS.md#result-15) |
| One-sided k-th order germs of a max-closure in a parameter are computed by Dijkstra or Bellman–Ford over Taylor jets ordered lexicographically on the right and alternately on the left, for monotone edge maps when finitely many walks attain the closure on a one-sided neighbourhood; non-improvement at the parameter value alone is not enough | Knuth's superior functions; Karp–Orlin parametric shortest paths (linear weights); Danskin and Nesterov lexicographic derivatives (first order); Taylor-mode automatic differentiation | Arbitrary order, nonlinear monotone maps, cycles | [Result 13](RESULTS.md#result-13) |
| Every fixed point of a max-coupled network of increasing Möbius maps on intervals is the least fixed point joined with at most 2n join-prime generators of three kinds (top, activation of a zero-preserving cycle with gain above 1, rays along identity holonomies); finite distributive lattice otherwise; vertexwise Möbius conjugation reduces convex maps on bounded intervals to nonnegative Möbius maps; exact counting is #P-hard | Akian–Gaubert fixed-point sets of convex nonexpansive (homogeneous) maps; max-plus eigenspace generation by critical columns (Butkovič) | Non-homogeneous Möbius maps; full enumeration including values at the top | [Result 11](RESULTS.md#result-11) |
| Min-max networks on chains: every fixed point is generated by tight cycles relative to the opponent's tight strategy (not through the full operator), and fixed points are not closed under joins or meets; with concave edges, finite post-fixed points lie below pre-fixed points when every cycle composite has `h(0) > 0` or `h(y) < y` for `y > 0` (sharp cycle by cycle; the max-only hypothesis fails), giving a unique finite fixed point, a saddle point, and an exact two-level strategy iteration for Möbius maps | Yates (uniqueness when every map is positive at 0, since standard interference functions are closed under min and max); Gawlitza–Seidl strategy improvement; Adjé–Gaubert–Goubault locally minimal fixed points; Akian–Gaubert–Nussbaum uniqueness for nonexpansive maps | Cyclewise hypothesis allowing `h(0) = 0`; generation for two players | **Lean**: the [min-max note](Applications/Networks/algorithms/min-max-networks.md#formalization), with `Maths.Transport.leastLaxMajorant_strategyLower_sup_tightCycleSeed`, `Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq`, `Maths.Transport.exists_minMaxBellman_two_fixedPoints`, `Maths.Transport.IsConcaveOnFinite.minStrategyDescentValue_eq_lfp` and `Maths.Transport.IsConcaveOnFinite.lfp_strategyPairBellmanOrderHom_saddlePoint`; exact checks in the same note; not in RESULTS.md |
| Lasso formula: a finite Bellman fixed point of a concave network whose simple-cycle holonomies are positive at 0 is the greatest lasso value (a floor or a simple cycle's fixed point, carried along a walk visiting distinct vertices); hence the one-sided germs of such equilibria in a parameter are computed order by order by max-affine (right) or alternating min/max-affine (left) systems on the subgraph tight through the previous order, uniquely solvable because tight cycles contract | Directional derivatives of nonsmooth implicit functions (Scholtes; Stechlinski–Khan–Barton, SIAM J. Optim. 2018) for first order; Danskin; Krause/Yates uniqueness | Higher-order one-sided germs; regularity from tight-cycle contraction instead of an assumption; combinatorial computation | Lasso formula **Lean**: the [equilibrium-sensitivity note](Applications/Networks/algorithms/equilibrium-sensitivity.md#formalization), and `Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues_of_forall_lt` for contracting cycles; germs: [result 13](RESULTS.md#result-13) |
| Selection: among the finite fixed points of a max-coupled network of concave nondecreasing maps (Möbius, √, saturating exponentials, logarithms, Hill, piecewise linear) without identity holonomies, only the greatest can be stable, and it is stable iff its zero set contains no closed walk of gain > 1 (gain exactly 1: asymptotically but not exponentially stable; exponential stability for gains < 1 needs maps Hölder at 0); all others are unstable; the finite fixed points form a distributive lattice of at most 2^{\|Z(x*)\|} points, the greatest is computed from seeded raised majorants without enumeration, and it attracts every orbit positive on its support. With top values (bounded coordinates) the stable state is the least fixed point joined with all activation generators, possibly at the top | Concave and sub-homogeneous monotone systems (Smith, Hirsch, Krause: uniqueness and attractivity of positive equilibria, limit-set trichotomy) | Max-coupled networks with zero patterns; exact criterion | [Result 10](RESULTS.md#result-10); top values: [result 12](RESULTS.md#result-12) |
| Strongly polynomial least fixed points of max-coupled networks of monotone, continuous, subhomogeneous maps (nonnegative Möbius maps, clamped edges): a residual oracle (backward Bellman–Ford from (v, ξ), n rounds) decides x*_v ≤ ξ after a positivity reduction, and Megiddo's parametric search over it gives O(n³(n+m)²) operations on p + q√r; the mirror for greatest fixed points of min-coupled networks; the oracle exists iff every constraint is join-preserving | Megiddo, Cohen–Megiddo, Hochbaum–Naor (TVPI, linear); Oldham (generalized shortest paths); Végh (concave gains, approximation only; strongly polynomial concave gains named open by Olver–Végh) | Nonlinear (Möbius, subhomogeneous) unary constraints with irrational optima | [Result 2](RESULTS.md#result-2) |
| Mean-payoff games have a polynomial-size encoding into two-player networks of positive affine maps (gains 1 + εw' with a tie shift), and conversely; so finiteness there is polynomial-time equivalent to mean-payoff games, and smoothing gains λ^w changes nothing (the finiteness set is independent of λ; the λ → 1⁺ germ encodes −1/value) | Zwick–Paterson reductions; Akian–Gaubert–Guterman (tropical LP); Allamigeon–Benchimol–Gaubert–Joswig (Hahn-series simplex) | Exact encoding with O(log nW)-bit gains into the library's min-max operators | [Result 4](RESULTS.md#result-4) |
| Howard's two-case rule makes at most 2N − 2 steps without creating a policy cycle; on strongly connected graphs the maximum gain rises within 2N − 1 steps, so iterations < (2N − 1)·(number of distinct simple-cycle means); O(N^{d+1}) for d distinct weight values; exponential families need Ω(N / log N) distinct weights; Howard on deterministic discounted MDPs is exactly the library's `Maths.Transport.maxStrategyIterate` on affine maps, so its strategy-count bound cannot become polynomial; Howard's lexicographic rule takes exactly 6·2^d + 3 improvements on the gated family, every switch forced (the lexicographic lower bound); the library's Möbius strategy iteration from its all-floor start takes exactly 6·2^d + 4 improvements on discounted affine networks with 209d vertices, zero floors, slopes in (0, 1) and positive shifts, and on strictly concave Riccati networks of the same size, and the nested two-player solver 6·2^d + 5 outer evaluations under (K) (the strategy-iteration lower bound) | Zhong–Ye 2026 (N − 1 bound for the lexicographic rule, and exponential lexicographic and discounted runs on their family from their start, preprint); Hansen–Miltersen–Zwick, Post–Ye (discounted, strongly polynomial for fixed discount); Friedmann (switch-all strategy improvement on parity games, not known to transfer) | Structural bounds for the two-case rule; a gated family forcing every admissible run of it to 6·2^d + 3 iterations for all d ≥ 2, refuting the CCGMQ conjecture, also with positive integer weights (2^Ω(√L) in the input length) and for halving the optimality gap; the cycle-creation bound gives at most N·(N(m_c − 1) + 1) iterations for both rules; for the library's solvers, a perturbation keeping a whole lexicographic run with unique maximizers, one discount of O(d) bits for all its policies, an installation gadget for the all-floor start, nested evaluation, and an exact Riccati embedding | [Result 7](RESULTS.md#result-7) |
| Max-coupled networks of concave piecewise-linear maps (and of minima of Möbius maps, and piecewise-Möbius maps with rational breakpoints) have strongly polynomial least fixed points, rational for PL; the line within two-player affine networks: single-input minimizing vertices (inside their component) stay strongly polynomial, a second input makes finiteness mean-payoff-hard (equivalent on positive data), separated by join preservation of the floor-to-solution map; monomials (doubly exponential values), transcendental and degree-2 rational families fall outside | Megiddo / Hochbaum–Naor (affine); Su–Wagner (integer intervals, one piece plus a constant cap); Gawlitza–Seidl (strategy iteration, exponential) | Exact rational minima of several affine pieces; the exact complexity line | [Result 3](RESULTS.md#result-3) |
| Exact recovery of two-player Möbius least fixed points from a clipped logarithmic residual, even with infinite values and identity cycles. Rational edge clamps are allowed. Sharp precision for direct ranking under arbitrary diagonal scaling. Quantitative comparison and a substitution certificate in the absence of identity cycles | Thompson-metric nonexpansiveness of order-preserving subhomogeneous maps (Crandall–Tartar, Gunawardena–Keane, Nussbaum, Lemmens–Nussbaum); local uniqueness via semidifferentials (Akian–Gaubert–Nussbaum 2016); separation bounds for value iteration (Allamigeon–Gaubert–Katz–Skomra); query complexity of contraction fixed points (Chen–Li–Yannakakis 2024); strategy iteration with no polynomial bound (Gawlitza–Seidl) | Comparison via a single threshold lasso, with one test for a short walk at a large argument and one for a scaled cycle. Separation of the original policy values makes approximate minimizing choices sufficient. Matching precision obstruction under every positive diagonal scaling on strongly connected affine graphs where all one-sided inequalities and a tight test row still permit every choice through exponentially many propagation rounds | [Result 5](RESULTS.md#result-5) |
| Given any polynomial bit-time algorithm for integer mean-payoff games, the least fixed point of a two-player network of nonnegative Möbius maps (affine maps with any gains included), zero and infinite values included, is computable in strongly polynomial time, with no cycle condition; affine finiteness uses only products, quotients and comparisons of the gains, through an ellipsoid search over hidden logarithmic rewards that calls the mean-payoff solver on small integer proxies; conversely, strongly polynomial affine finiteness, even with all offsets 1, gives such an algorithm. Conditional on Theorem 11 of the 2026 strongly polynomial LP preprint | Clipped policy-guarantee halving for discounted and mean-payoff games (Section 9.3 of the same preprint, a lead); Megiddo's parametric search and the one-player strongly polynomial solver ([result 2](RESULTS.md#result-2)); rounding logarithmic gains to integer weights (the converse of [result 4](RESULTS.md#result-4), Result A2 of the min-max note: polynomial, not strongly); the rounded central-cut ellipsoid method (Grötschel–Lovász–Schrijver) | Multiplicative and Möbius data with gain products of at least 1, where no contracting gauge exists; finiteness through the multiplicative group alone; an equivalence with mean-payoff games | [Result 6](RESULTS.md#result-6) |
| On a cycle of `k` edges carrying concave degree-2 rational maps `y ↦ ay + b − c/(y + d)`, the least fixed point can have algebraic degree exactly `2^k` for every `k`, already with two fixed maps of one-digit coefficients (`y(y + 5)/(2y + 1)` and `(y² + 4y + 2)/(5(y + 1))`): the fixed-point polynomial reduces modulo 5 to `2(y + 1)^(2^k) − y^(2^k)`, irreducible because `T^(2^j) − 2` is; with indeterminate coefficients the fixed-point polynomial is irreducible of degree `2^k` | Irreducibility of iterates and of dynatomic polynomials of one map (Odoni 1985; Bousch 1992; Morton 1996); Capelli's criterion for binomials; no search done for this row | Composites of different maps, every `k`, an explicit family with constant-size data, and the generic statement | [Result 1](RESULTS.md#result-1) |
| One-sided germs of two-player (min-max) Möbius equilibria to any order under (C) (tight cycles contract), by contracting min-max-affine systems with an odd-order swap on the left; a local implicit function theorem; first-order germs are mean-payoff-hard | Mills; Rosenberg–Sorin; Attia–Oliu-Barton–Saona; Akian–Gaubert–Nussbaum; Gaubert–Katz–Sergeev (first order, general form); Federgruen, Veinott (refinement in the discount) | Higher orders in a data parameter; hypothesis (C) and its counterexamples | [Result 13](RESULTS.md#result-13) |
| Worst filter covariance under a budget of shared outage causes (each cause removes several scans, possibly on several routes), with exact rule-out/require tables in G + 1 forced sweeps; the envelope backward pass does not extend to concave labels | Zhang–Cheng–Shi–Chen (TAC 2015) and Qin–Li–Shi–Yu (TAC 2018): one jammed slot at a time, consecutive blocks optimal | Shared causes, checkpoint maxima | [Result 15](RESULTS.md#result-15) |
| Running composites of monotone 1-Lipschitz maps (two-sided clamps with every slope at most one, not concave in general) cross at most once against any additive profile, so window queries take the starting level as their variable | Concave single crossing (this ledger); reflection maps | Two-sided clamps, retention 1 included | [Result 15](RESULTS.md#result-15) |
| Exact real interval analysis without widening for unary affine or Möbius updates with constant guards: guard-liveness rounds, lower bounds on a reciprocal sheet, decreasing updates as crossed edges of the doubled network, strongly polynomial | Su–Wagner (integers, sums, cubic); Gawlitza et al. 2009 and Leroux–Sutre 2007 (integers); Gawlitza–Seidl TOPLAS 2011 and Costan et al. 2005 (reals, strategy iteration, exponential); the same-side affine case is monotone TVPI | Cross-side guards and Möbius updates over the reals | [Result 8](RESULTS.md#result-8) |
| Self-consistent belief states of endorsement networks under most-persuasive-chain aggregation: all states as downsets of generators (#P-hard to count), the stable state including certainty, and one-sided germs in error rates | Theodorakopoulos–Baras (MTNS 2006: many eigenvectors in (max,×) trust, assumed away); Richardson–Agrawal–Domingos (path algebra); Carbone–Nielsen–Sassone (least fixed point); Jøsang (cycles removed) | Full lattice, selection with certainty, sensitivity | [Result 12](RESULTS.md#result-12) |
| Switched systems: the exact least invariant radius with worst-case executions (seeds include saturated, zero-gain and unbounded cases; neutral walks handled per component), its germs in a parameter under contraction (sharp cycle by cycle), and static design against adversarial switching with a trap certificate | Shostak loop residues; Megiddo / Hochbaum–Naor / Cohen–Megiddo (least solutions); Karp–Orlin | Certificates with saturation, contracting germs, design games | [Result 14](RESULTS.md#result-14) |
| Finite or continuum many equilibria on subhomogeneous min-max networks | [Aracena–Richard–Salinas](https://arxiv.org/abs/1602.03109) on Boolean feedback bounds and [Akian–Gaubert–Lemmens–Nussbaum](https://arxiv.org/abs/math/0410084) on Thompson's metric | An interval at a feedback vertex or an order embedding by zero and infinite coordinates, with sharp counts | [Result 20](RESULTS.md#result-20) |
| Sparse observation conflicts for max-equations | Cohen–Megiddo's Helly bound for boxes meeting a feasible TVPI system and max-plus generation by critical columns | A sharp bound by the packing number plus one for observations of equilibria on complete chains, with no continuity | [Result 21](RESULTS.md#result-21) |
| Periodic max-equations on finite chains | [Jarrah–Laubenbacher–Veliz-Cuba](https://arxiv.org/abs/0805.0275) on Boolean dynamics | Time expansion followed by the threshold classification gives an order isomorphism for the fixed points of each positive iterate | [Result 22](RESULTS.md#result-22) |
| Counting internal extensions at a fixed visible equilibrium | [Provan–Ball](https://doi.org/10.1137/0212053) on counting antichains, [Montoya–Mejía](https://doi.org/10.1016/j.entcs.2013.02.006) on Boolean fixed points and [Kabir et al.](https://doi.org/10.4230/LIPIcs.CP.2025.17) on prescribed phenotypes | The deficit histogram gives the dependence on all port floors by subset sums. The hardness mechanism is inherited from Boolean networks | [Result 26](RESULTS.md#result-26) |
| Two Boolean ports with prescribed extension counts | [Ahlswede–Daykin](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/30.pdf) on distributive lattices, [Raney](https://doi.org/10.1007/BF01355980) on matrix reduction, [Bulatov et al.](https://arxiv.org/pdf/1108.5288#page=16) on weighted Boolean expressibility and [Dyer–Goldberg–Jerrum](https://arxiv.org/pdf/0710.4272#page=7) on implication counting | Exact unweighted realization of integer pinned counts, classification with a unique mixed extension, and optimization over marked orders for the full response | [Result 27](RESULTS.md#result-27) |
| Full counts at two Boolean ports | [Bulatov et al.](https://arxiv.org/abs/1108.5288) on Boolean expressibility with arbitrary unary weights and [Ahlswede–Daykin](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/30.pdf) on lattice inequalities | With one unit per extension, compatibility at equality imposes divisibility by a variable count. This excludes any fixed Boolean combination of polynomial inequalities and fixed-modulus congruences | [Result 28](RESULTS.md#result-28) |
| Common scaling of two-port counts | [The pinned matrix construction](RESULTS.md#result-27) and [the unscaled family](RESULTS.md#result-28) | Two independent pinned matrices realize admissible ratios at a scale dividing the simultaneous-deficit count. The equality case of association determines which multipliers remove the divisibility obstruction | [Result 30](RESULTS.md#result-30) |
| Pinned tables at three or more Boolean ports | [Bulatov et al., §11](https://arxiv.org/pdf/1108.5288#page=29) give the weighted arity threshold and Fourier sign obstruction. [Fallat et al.](https://doi.org/10.1214/16-AOS1478) study independence in totally positive distributions | A pair of upsets gives exact Fourier support for finite networks. Removing common bounds forces an integral product, yielding minimum scales and variable divisibility. The three-port compiler emits a linear number of Boolean vertices and wires | [Result 31](RESULTS.md#result-31) |
| Independent port partition | [Fallat et al., Theorem 5.5](https://arxiv.org/pdf/1510.01290#page=17) on independent blocks of totally positive distributions | Lift to induced network factors preserving original supplies, scalar group queries and an adaptive sampling lower bound | [Result 32](RESULTS.md#result-32) |
| Cycles of pinned observations | The [four-functions inequality](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/30.pdf) gives the tree bound | A point insertion proof gives a bound depending on cycle rank for unit counts, attained for one cycle | [Result 33](RESULTS.md#result-33) |
| Separability after independent dephasing | [Horodecki et al.](https://arxiv.org/abs/quant-ph/9605038) on two-qubit separability, [Yu and Eberly](https://arxiv.org/abs/quant-ph/0305078) on dephasing, [Kay](https://arxiv.org/abs/1008.2316) on thermal tree graph states | Singular values give a cut-specific recursion for nonzero complex pair amplitudes, extremal phases and a coherence allocation proving separability. A [saddle-node delay](https://arxiv.org/abs/0807.1546) gives the shortest entangled path length | [Result 34](RESULTS.md#result-34) |
| Dephasing on rings and cacti | [Kay, Appendix C](https://arxiv.org/pdf/1008.2316#page=12) reports even-ring checks through 120 vertices. [Bucket elimination](https://ics.uci.edu/~dechter/publications/r76A.pdf) evaluates partition functions | A path bound proves all ring coefficient signs with site-dependent noise. One-qubit gluing multiplies capacities. Strictness permits a single-pass PPT test | [Result 35](RESULTS.md#result-35) |
| Exact scale two | [Egalitarian orientations](https://www.jgaa.info/index.php/jgaa/article/view/paper435) use improving path reversals | A four-state rounding argument reduces arbitrary network realizations to that orientation problem | [Result 36](RESULTS.md#result-36) |
| Uniform samples of visible equilibria | [Concentration and sequential testing](https://perso.ens-lyon.fr/aurelien.garivier/teaching/lectureNotes.pdf) and [independent partitions](RESULTS.md#result-32) | Small marginal denominators give a cubic estimator with matching lower bound under adaptive reweighting. Fixed totals separate into prime and composite cases | [Result 37](RESULTS.md#result-37) |
| Two squares sharing an edge | [Kay](https://arxiv.org/abs/1008.2316) on compatible stabilizers and [thermal graph-state questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php) | Six exceptional supports and three local inequalities give a full product decomposition up to the color threshold | [Result 38](RESULTS.md#result-38) |
| Exactness of the graph bound | Capacitated matching and [coprime bases](https://cr.yp.to/lineartime/dcba-20040404.pdf) | Equality forces disjoint private components. Their divisors give a matching criterion without factoring integers | [Result 39](RESULTS.md#result-39) |
| Joining at one qubit | [Positive block matrix criterion](https://arxiv.org/pdf/quant-ph/0506196#page=21), multiplicativity of the operator norm | Conditional blocks tensor, allowing a single capacity even for mixed interaction types. The same traversal handles integer matching budgets | [Result 40](RESULTS.md#result-40) |
| Many cycles sharing one edge | [Kay's compatible stabilizers and even rings](https://arxiv.org/pdf/1008.2316#page=12) | Splitting odd numbers of complete pages and comparing path ratios controls simultaneous corrections for an unbounded number of cycles | [Result 41](RESULTS.md#result-41) |
| Tripling | [Balanced orientations](https://www.jgaa.info/index.php/jgaa/article/view/paper435) and the [two-state reduction](RESULTS.md#result-36) | Association supplies a determinant condition that forces rounding of a three-by-three table to one endpoint | [Result 42](RESULTS.md#result-42) |
| Terminal profiles | [Bucket elimination](https://ics.uci.edu/~dechter/publications/r76A.pdf), Boolean characters, capacitated matching and supermodular optimization | Normalized sign ratios and integer deficits compose and are recoverable from feasible settings. Separate constructions force exponentially many independent subset choices | [Result 43](RESULTS.md#result-43) |
| Parallel paths | [Kay's thermal graph-state questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php) and [shared-edge cycles](RESULTS.md#result-41) | Simultaneous endpoint estimates and an even-subset sum handle longer overlaps. Signed prefix sums yield a product-state sampler | [Result 44](RESULTS.md#result-44) |
| Complete bipartite dephasing | [Kay](https://arxiv.org/abs/1008.2316) studies thermal trees including stars | A four-sector decomposition supplies full separability and linear sampling on arbitrary complete bipartite graphs | [Result 45](RESULTS.md#result-45) |
| Signed partition functions | [Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352) on repulsive gases and the local lemma | Deletion proves a connected expansion with negative real pair weights and identifies the PPT region with a zero-free region | [Result 46](RESULTS.md#result-46) |
| Sparse boundary experiments | [Fourier-sparse set functions](https://proceedings.mlr.press/v22/stobbe12/stobbe12.pdf) and Boolean interpolation | Parity support equals a union of binary row spaces. Nonnegative weights split without cancellation under extension and are recovered by small threshold probes | [Result 47](RESULTS.md#result-47) |
| Binary ranks and graph states | [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) on tree tensor representations | A second contraction sweep gives all prefix sums. Parity compression preserves PPT and separability across a fixed cut | [Result 48](RESULTS.md#result-48) |
| Noise-independent separability certificates | [Kay, Appendix C](https://arxiv.org/pdf/1008.2316#page=12) on compatible stabilizers and [thermal graph state questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php) | Reciprocal coefficients give a simplex inside the states PPT on all cuts. Its vertices admit integer product-basis certificates for parallel paths, complete bipartite graphs and blocks of order at most twelve | [Result 49](RESULTS.md#result-49) |
| Precision of coherence capacities | Rational reconstruction and the [exact parity algorithm](RESULTS.md#result-47) | Row-by-row rounding avoids cumulative errors. A shared hidden site suppresses the last observable difference uniformly over all probes | [Result 50](RESULTS.md#result-50) |
| Geometry near the separability threshold | [Chen and Đoković, Corollary 7](https://arxiv.org/pdf/1501.00745#page=6) characterize the dimension of a fixed hyperplane face | Twirling places the transposed threshold in the interior on its support. A product parametrization and root bound give an explicit radius for arbitrary perturbations | [Result 51](RESULTS.md#result-51) |
| Small phase errors | [Kay](https://arxiv.org/abs/1008.2316) studies robustness under perturbations of thermal graph states | The exact quadratic response separates by pair and includes weak new gates. The local equivalence turns this into a full-separability result | [Result 52](RESULTS.md#result-52) |
| Complexity of thermal thresholds | [Kay, Section II A](https://arxiv.org/pdf/1008.2316#page=4) relates a signed sum to Ising evaluation. [Kiani](https://arxiv.org/abs/2609.30149) gives a sharp guarantee over a class of Hamiltonians. [Literature review](Applications/QuantumChannels/algorithms/kay-questions.md) | Varying leaf counts or path lengths recovers counts from the first zero, including at maximum degree three. Full separability holds at each queried PPT threshold | [Result 53](RESULTS.md#result-53) |
| Fixed-slack membership | [Harvey, Srivastava and Vondrák](https://arxiv.org/abs/1608.02282) give subexponential approximate membership for the general Shearer region | Truncating log ratios gives a local sufficient condition at bounded degree and fixed slack. The uniform colour test also admits a star cutoff | [Result 54](RESULTS.md#result-54) |
| Tree neighbourhoods | [Kiani](https://arxiv.org/abs/2609.30149) compares connected terms to a tree by overlap degree | Directed bounds use graph adjacency. Averaging finite iterates gives a quadratic error estimate in inverse depth | [Result 55](RESULTS.md#result-55) |
| Overlapping neighbourhoods | [Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352) on the independence polynomial and [Whitney's broken circuits](https://arxiv.org/abs/2309.10928) | Compare a parity polynomial and a product preparation through a common independence polynomial | [Result 56](RESULTS.md#result-56) |
| One free coherence | [Kay, Appendix C](https://arxiv.org/pdf/1008.2316#page=12) on compatible stabilizers | A path determinant gives a positive part of the separability boundary on every bipartite graph | [Result 57](RESULTS.md#result-57) |
| Many shared neighbours | [Kay](https://arxiv.org/pdf/1008.2316) on compatible stabilizers and [Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352) on the independence polynomial | Bound ordered deletions by the weight of disjoint stars and use local parity to count possible corrections | [Result 58](RESULTS.md#result-58) |
| Finite graph covers | [Kay](https://arxiv.org/abs/1008.2316) on trees and [Kiani](https://arxiv.org/abs/2609.30149) on connected expansions | Embed walk balls in covers, compare the resulting threshold strictly with edge allocation and correct the product expansion on one cycle | [Result 59](RESULTS.md#result-59) |
| Fixed-cut separability | [Kay’s second question](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php) and [tree theorem](https://arxiv.org/abs/1008.2316) | A single compression of the partial transpose supplies the input for a product preparation at any cut rank | [Result 60](RESULTS.md#result-60) |
| Rank-width one | [Oum](https://www.sciencedirect.com/science/article/pii/S0095895605000389) on distance-hereditary graphs and [Kay](https://arxiv.org/abs/1008.2316) on thermal trees | Carry three pairs of separable operators through unions and complete bipartite joins | [Result 61](RESULTS.md#result-61) |
| Simultaneous substitution | [Kay](https://arxiv.org/abs/1008.2316) on trees and the [one-colour splitting argument](Applications/QuantumChannels/algorithms/squarefree-split.md) | A quadratic correction lets neighbouring sites carry separate marked graphs | [Result 62](RESULTS.md#result-62) |
| Six terminals | [Kay](https://arxiv.org/abs/1008.2316) on trees and the [five-terminal construction](Applications/QuantumChannels/algorithms/squarefree-flow.md) | Three nonnegative partition identities and a two-terminal estimate reduce arbitrary multiplicities to single representatives | [Result 63](RESULTS.md#result-63) |
| Neighbourhood inequality | [Simultaneous substitution](RESULTS.md#result-62) and [separability across cuts](RESULTS.md#result-60) | Tensor powers of a three-site witness separate the remainder even at a singular colour pass | [Result 64](RESULTS.md#result-64) |
| Substitution beyond the neighbourhood inequality | [The obstruction](RESULTS.md#result-64) and [the six-terminal estimate](RESULTS.md#result-63) | Retain singleton terms in the linear coefficient and combine them independently across branches | [Result 65](RESULTS.md#result-65) |
| A certificate with arbitrarily many terminals | [The simplex](RESULTS.md#result-49) and [the finite reduction](RESULTS.md#result-65) | Complementary Pauli weights handle pairs and three designated sites handle larger selections | [Result 66](RESULTS.md#result-66) |
| One missing dedicated site | [The complete pair construction](RESULTS.md#result-66) | Weighted acyclic orientations allocate coefficients for triples without triangles | [Result 67](RESULTS.md#result-67) |
| Six terminals with arbitrary pair multiplicities | [Joint substitution](RESULTS.md#result-65) and [one missing pair](RESULTS.md#result-67) | Induced certificates for every pair family and any one larger type | [Result 68](RESULTS.md#result-68) |
| A matching of missing pairs | [The orientation formula](RESULTS.md#result-67) | Complementary selections on four-cycles and recursive even cuts handle arbitrary extra sites | [Result 69](RESULTS.md#result-69) |
| Overlapping missing pairs | [Orientation formula](RESULTS.md#result-67) and [four-cycle cancellation](RESULTS.md#result-69) | The largest initial set reserves a full local operator before the remaining charges are made | [Result 70](RESULTS.md#result-70) |
| A triangle of missing pairs | [Initial sets](RESULTS.md#result-70) | Nested intersections with a clique allow simultaneous local preparations on overlapping subsets | [Result 71](RESULTS.md#result-71) |
| Shortening a path by two sites | [Three independent cycles](RESULTS.md#result-49) | Completing a parity sector with product states reduces arbitrary paths to deletion and an edge toggle | [Result 72](RESULTS.md#result-72) |
| One vertex meeting every cycle | [Path reduction](RESULTS.md#result-72) | A parity comparison permits two contacts with one shared, so a hub may sit above a forest or certain cacti | [Result 73](RESULTS.md#result-73) |
| Arbitrary incidence graphs | [Six terminals](RESULTS.md#result-68) and [transverse lift](RESULTS.md#result-73) | Simultaneous bounds for every split propagate through a degree-two neighbour | [Result 74](RESULTS.md#result-74) |
| Three sites of arbitrary degree | [Simultaneous splits](RESULTS.md#result-74) | A ratio inequality with one private contact lets the induction use the entire factor of two | [Result 75](RESULTS.md#result-75) |
| Deletion to an outerplanar graph | [Simultaneous splits](RESULTS.md#result-74) and [mask comparison](RESULTS.md#result-75) | Preserve the bound at a separate marked site while shortening a path | [Result 76](RESULTS.md#result-76) |
| Deleting gates and testing parity | [Squarefree simplex](RESULTS.md#result-49) and [phase response](RESULTS.md#result-52) | Compare arbitrary edge subsets and isolate an all-cuts PPT obstruction to a proposed Pauli preparation | [Result 77](RESULTS.md#result-77) |
| One variable phase at arbitrary strength | [Phase response](RESULTS.md#result-52) and [edge deletion](RESULTS.md#result-77) | Two determinants and three positive factors reduce all angles and cuts to one background label | [Result 78](RESULTS.md#result-78) |
| Copying a terminal of unbounded degree | [Joint substitution](Applications/QuantumChannels/algorithms/joint-substitution.md) and [incidence graphs](RESULTS.md#result-74) | Track the X and computational groups through a path reduction and pair two even selections | [Result 79](RESULTS.md#result-79) |
| A uniform separable part at the singular face | [Squarefree simplex](RESULTS.md#result-49) and [edge deletion](RESULTS.md#result-77) | Count alternating sets for the colour spectrum and restore edges from a spanning tree to compare all cuts | [Result 80](RESULTS.md#result-80) |
| Cut separability of the entire squarefree simplex | [Commuting controls](RESULTS.md#result-60) and [the full vertex](RESULTS.md#result-80) | Nonnegative mixed differences under deletion of controls give a preparation for correlated inputs | [Result 81](RESULTS.md#result-81) |
| Subtracting a control and going beyond Pauli products | [Mixed differences](RESULTS.md#result-81) and [Han and Kye](https://arxiv.org/abs/1608.01908) | Cover the lost contacts at a cut and exhibit a strict advantage for arbitrary axes on the four-cycle | [Result 82](RESULTS.md#result-82) |
| Resolving the degree-four Pauli obstruction | [Parity test](RESULTS.md#result-77) and [arbitrary product axes](RESULTS.md#result-82) | A single product orbit absorbs the full negative witness value while the remaining columns have zero pairing | [Result 83](RESULTS.md#result-83) |
| Exponentially many forbidden Pauli coefficients | [One tilted orbit](RESULTS.md#result-83) | Use cuts with opposite signs on isolated stabilizers to bound the required weight and number of product orbits | [Result 84](RESULTS.md#result-84) |
| An optimal product preparation on parallel paths | [Forbidden Pauli coefficients](RESULTS.md#result-84) | Balance the remaining signed coefficients by pairs and prove the diagonal inequalities on all sign words | [Result 85](RESULTS.md#result-85) |
| A fully PPT obstruction to the marked induction | [Odd-operator test](RESULTS.md#result-83) and [overlap equations](RESULTS.md#result-84) | The common zero constraints of several transposes force a correlation to vanish on every product, contradicted on eight qubits | [Result 86](RESULTS.md#result-86) |
| Choosing a mark with only two singular cuts | [Path shortening](RESULTS.md#result-72) and [shared branches](RESULTS.md#result-86) | Use [removable ears](https://doi.org/10.1080/09728600.2010.12088913) to restrict the induction to two-connected deletions | [Result 87](RESULTS.md#result-87) |
| Counting singular cuts without diagonalization | [Signed comparison](RESULTS.md#result-77) and [choice of mark](RESULTS.md#result-87) | Characterize equality at every mark and count all singular cuts by connected components | [Result 88](RESULTS.md#result-88) |
| Reducing at an oriented edge | [Counting singular cuts](RESULTS.md#result-88) and [path shortening](RESULTS.md#result-72) | Keep the diagonal at all but one contact and characterize when both orientations have an extra singular cut | [Result 89](RESULTS.md#result-89) |
| The sharp cost of splitting a marked vertex | [Simultaneous splits](RESULTS.md#result-74), [two masks](RESULTS.md#result-75) and [oriented edges](RESULTS.md#result-89) | Bound each exact intersection separately and attain the total on a star | [Result 90](RESULTS.md#result-90) |
| An unbounded gap in the diagonal comparison | [Shared branches](RESULTS.md#result-86) and [the sharp cost of splitting](RESULTS.md#result-90) | Compress stars into single contacts and recover any joined piece with its restricted weights exactly | [Result 91](RESULTS.md#result-91) |
| The exact cost of a simultaneous split | [Simultaneous split bounds](RESULTS.md#result-74) and linear programming duality | The paired Pauli columns and their dual constraints both factor under joining at the mark | [Result 92](RESULTS.md#result-92) |
| Entanglement with only two singular cuts | [The cut count](RESULTS.md#result-88) and [removal at a mark](RESULTS.md#result-91) | Connect the graph through chains with an exact series law and recover the initial operators in the limit | [Result 93](RESULTS.md#result-93) |
| The exact growth rate with two shared vertices | [Multiplicative prices](RESULTS.md#result-92) and [chain limits](RESULTS.md#result-93) | Separate two flip choices, bound the cost of lifting them by a constant from one branch, and compute the resulting rate | [Result 94](RESULTS.md#result-94) |
| Replacing an edge by a graph | [Path shortening](Applications/QuantumChannels/algorithms/path-reduction.md) and [two shared vertices](RESULTS.md#result-94) | Match endpoint bits on two graphs or match the diagonals of two preparations, allowing arbitrary attachments through six internal sites | [Result 95](RESULTS.md#result-95) |
| Growing a separable threshold inside an arbitrary graph | [Moving the kernel](Applications/QuantumChannels/algorithms/local-separability.md) and [first paths](RESULTS.md#result-57) | Project product states onto the coefficients selecting every new site, then control distant sites by path determinants | [Result 96](RESULTS.md#result-96) |
| Several components near their separability thresholds | [Connected extension](RESULTS.md#result-96), [shared neighbours](Applications/QuantumChannels/algorithms/overlap-frame.md) and [the uniform separable part](Applications/QuantumChannels/algorithms/uniform-reserve.md) | Rescale by the small eigenvalues and expand the limiting quotient on sets with no shared component | [Result 97](RESULTS.md#result-97) |
| A smallest failure stays away from zero coherence | [Several components](RESULTS.md#result-97) and [the two product projections](RESULTS.md#result-96) | Iterate at nested thresholds while retaining a full space of directions at the scale of each small eigenvalue | [Result 98](RESULTS.md#result-98) |
| One functional must detect every edge | [Nested thresholds](RESULTS.md#result-98) and [oriented edges](RESULTS.md#result-89) | A stationary functional gives squared distances and a factor of four on the preferred orientation | [Result 99](RESULTS.md#result-99) |
| Repeated edge splitting can produce entanglement | [Stationary edges](RESULTS.md#result-99) and [shared branches](RESULTS.md#result-86) | A product symmetry on a six-cycle with a chord rules out all axes after repeated splits | [Result 100](RESULTS.md#result-100) |
| Shortening paths using only independent noise | [Squarefree path rule](RESULTS.md#result-72) and [edge replacement](RESULTS.md#result-95) | Vary the endpoint coherences between summands and span the full hyperplane | [Result 101](RESULTS.md#result-101) |
| Five independent cycles | [Four independent cycles](RESULTS.md#result-72) and [three sites of arbitrary degree](RESULTS.md#result-75) | Reduce to a cubic multigraph with four junctions per colour and verify all 67 residual blocks | [Result 102](RESULTS.md#result-102) |
| Removing a degree-two site between nested neighbourhoods | [Two-site lift](RESULTS.md#result-72) and [independent path rule](RESULTS.md#result-101) | Bound sign reversals by interpolation and charge the diagonal at a physical threshold | [Result 103](RESULTS.md#result-103) |
| Using polynomial certificates at physical noise levels | [Nested neighbourhoods](RESULTS.md#result-103) and [stationary edges](RESULTS.md#result-99) | Average a sign-ratio bound over formal sites and copy only the necessary diagonal | [Result 104](RESULTS.md#result-104) |
| One representative for a pair | [Path reduction](RESULTS.md#result-72) and [copying one terminal](RESULTS.md#result-79) | Separate the two odd terms by their degrees in the contacts | [Result 105](RESULTS.md#result-105) |
| Substitution at a physical threshold | [The physical split](RESULTS.md#result-103) and [averaging](RESULTS.md#result-104) | Use an interior separable difference at a single noise setting to pay for the even part | [Result 106](RESULTS.md#result-106) |
| Keeping formal copies at a fixed noise level | [Pair doubling](RESULTS.md#result-105) and [coefficient averaging](RESULTS.md#result-104) | Separate the two contact parities using the triple-angle formulas | [Result 107](RESULTS.md#result-107) |
| A sixth terminal with no restriction on repetitions | [Physical substitution](RESULTS.md#result-106) and [formal copies](RESULTS.md#result-107) | Remove a common computational term before charging for the transverse axes | [Result 108](RESULTS.md#result-108) |
| Adding common neighbours to two of six terminals | [Averaging](RESULTS.md#result-104) and [physical comparison](RESULTS.md#result-108) | Track the computational terms when merging makes two private contacts identical | [Result 109](RESULTS.md#result-109) |
| Restoring repeated sites around an oriented edge | [Oriented operators](RESULTS.md#result-89) and [physical substitution](RESULTS.md#result-106) | Track three coefficients jointly and certify their matrix inequality by products of logarithmic coefficients | [Result 110](RESULTS.md#result-110) |
| Matching the flips at one end of an edge | [Oriented operators](RESULTS.md#result-89), [stationary edges](RESULTS.md#result-99) and [repeated sites](RESULTS.md#result-110) | Project the Pauli face onto one site’s flips and bound the cost of completing them on each support | [Result 111](RESULTS.md#result-111) |
| How much can one colour pay? | [Complete bipartite graphs](RESULTS.md#result-49), [the uniform part](RESULTS.md#result-80) and [matching flips](RESULTS.md#result-111) | Determine the simultaneous cost on one colour and exhibit competing demands on a six-cycle | [Result 112](RESULTS.md#result-112) |
| Three sign words at one temperature | [One-colour allocations](RESULTS.md#result-112) | Bound the size of a conflicting collection and prove a sharp conflict at a uniform thermal threshold | [Result 113](RESULTS.md#result-113) |
| Full-separability thresholds multiply at a shared qubit | [Joining](RESULTS.md#result-49), [removing pieces](RESULTS.md#result-91) and [the transverse price](RESULTS.md#result-92) | Remove a boundary factor by limiting separability witnesses and simulate nonuniform inputs without changing any cycle | [Result 114](RESULTS.md#result-114) |
| Recovering a thermal threshold from integer tables | [Squarefree operators](RESULTS.md#result-49) and [stationary edges](RESULTS.md#result-99) | Recover every threshold from integer class sizes and detect a failure of interiority by the first correction | [Result 115](RESULTS.md#result-115) |
| A finite simplex around each threshold | [Integer table limit](RESULTS.md#result-115) | Enclose any threshold by a minimal number of tables at one scale using Gaussian polynomial moments | [Result 116](RESULTS.md#result-116) |
| Two free endpoints and descent on an oriented edge | [First paths](RESULTS.md#result-57) and [matching flips](RESULTS.md#result-111) | Allow a full edge at arbitrary coherences and find a smaller negative mask by solving a binary Laplacian equation | [Result 117](RESULTS.md#result-117) |
| Pairing two copies of the spectrum | [Squarefree reduction](Applications/QuantumChannels/algorithms/squarefree.md) and binary Fourier inversion | Fix one transverse axis at each site by conditioning on a difference and determine the kernel by spanning tree exchange | [Result 118](RESULTS.md#result-118) |
| Sharp Bloch caps and a one-qubit reduction | [Nested joins](Applications/QuantumChannels/algorithms/rank-one.md) and [commuting controls](Applications/QuantumChannels/algorithms/cut-preparation.md) | Determine the exact input region for every expansion and replace a deleted qubit by one parity filter | [Result 119](RESULTS.md#result-119) |
| A lower bound for independent filters | [Bloch caps](RESULTS.md#result-119) | Compress a star to a boundary edge and force a group of linear size by its second moments | [Result 120](RESULTS.md#result-120) |
| Complete bipartite graphs minus a matching | [Biclique columns](Applications/QuantumChannels/algorithms/complete-bipartite.md) | Use even splits and a binary character sum to pay for overlapping columns | [Result 121](RESULTS.md#result-121) |
| A rank obstruction to adaptive auxiliary edges | [Commuting controls](Applications/QuantumChannels/algorithms/cut-preparation.md) and [independent filters](RESULTS.md#result-120) | Reweight joint moments and bias independent neighbourhood parities to force a negative minor | [Result 122](RESULTS.md#result-122) |
| Full separability on dense graphs of small discrepancy | [Triangular expansion](Applications/QuantumChannels/algorithms/free-edge.md) and [auxiliary edge obstruction](RESULTS.md#result-122) | Bound the cost of discarded selections using one parity per colour and signed edge discrepancy | [Result 123](RESULTS.md#result-123) |
| Exceptional sites in a random background | [Dense parity estimate](RESULTS.md#result-123) and [doubled triangle](Applications/QuantumChannels/algorithms/squarefree.md#a-limitation-at-arbitrarily-large-girth) | Average the signs at fixed parity and bound the total excess coherence by the two colour products | [Result 124](RESULTS.md#result-124) |
| Eliminating ordinary sites before the exceptions | [Overlap construction](Applications/QuantumChannels/algorithms/overlap-frame.md) and [exceptional sites](RESULTS.md#result-124) | Split the ordinary support without introducing new marks and bound inversion by the number of discarded sites | [Result 125](RESULTS.md#result-125) |
| Arbitrary exceptions on one colour | [Marked columns](RESULTS.md#result-125) | Estimate the inverse by summing over outputs retaining prescribed subsets of marks | [Result 126](RESULTS.md#result-126) |
| When neither colour works as the marked set | [Marked columns](RESULTS.md#result-125) | Two forced triangles obstruct each whole-colour cone separately. An independent set across colours succeeds. | [Result 127](RESULTS.md#result-127) |
| A coherence budget independent of the surrounding graph | [Connected extension](RESULTS.md#result-96) and [path estimates](Applications/QuantumChannels/algorithms/colour-overlap.md) | Three free axes give bounded lifts. Period two on path intervals bounds the depth of inversion. | [Result 128](RESULTS.md#result-128) |
| Matching both orientations with three tilted axes | [Han and Kye](https://arxiv.org/abs/1608.01908) on three-qubit GHZ diagonal states and the [component test](RESULTS.md#result-111) | Two small Gram matrices describe every triple. A binary Laplacian gives routes, and a second singular cut supplies the boundary moves. | [Result 129](RESULTS.md#result-129) |
| The exact price of closing a cycle | [Individual moves](RESULTS.md#result-129) and [edge prices](RESULTS.md#result-111) | Component products pay for the routes. The two alternating selections give the matching lower bound. | [Result 130](RESULTS.md#result-130) |
| Keeping the price when replacing other edges | [Five-table test](RESULTS.md#result-95) and [sign matrices](Applications/QuantumChannels/algorithms/edge-copy.md) | Contract strict comparisons between logarithm blocks to reduce the table to the sources, retaining the price on an edge. | [Result 131](RESULTS.md#result-131) |
| Replacing a two-edge path by a graph | [Edge replacement](RESULTS.md#result-95) and [strict comparisons](RESULTS.md#result-131) | Read the Pauli axis at an auxiliary site and require agreement only where two axes allow the same label. | [Result 132](RESULTS.md#result-132) |
| Forgetting the order at a boundary | [Strict comparisons](RESULTS.md#result-131) and [auxiliary sites](RESULTS.md#result-132) | The exterior factor is independent of the order of the positive layers. This allows different templates to compensate across orders. | [Result 133](RESULTS.md#result-133) |
| Which edges did the selection miss? | [Squarefree certificates](Applications/QuantumChannels/algorithms/squarefree.md) and [paired spectra](Applications/QuantumChannels/algorithms/replica.md) | Parity changes match every fixed set of missed edges with two generators per column. Even cycles separate this from simultaneous preparation. | [Result 134](RESULTS.md#result-134) |
| What a counterexample must reveal | [Matching one layer](RESULTS.md#result-134) | A parity calculation bounds the cost in each immediate successor. Restoring the trace gives a separable state with all the prescribed correlations. | [Result 135](RESULTS.md#result-135) |
| Any number of disjoint missed edges | [Immediate successors](RESULTS.md#result-135) | Two overlapping splits from a single binary Laplacian solve let each requested coefficient be supplied independently. | [Result 136](RESULTS.md#result-136) |
| When the missed edges share endpoints | [Disjoint missed edges](RESULTS.md#result-136) | Positive even cuts constrain the possible overlaps. A lower bound for inserting stars pays for simultaneous preparation. | [Result 137](RESULTS.md#result-137) |
| Long paths on an arbitrary bipartite graph | [Edge replacement](RESULTS.md#result-95) | A weighted three-edge contraction halves a shortcut weight. A sum on the cycle space bounds the error of triangular inversion. | [Result 138](RESULTS.md#result-138) |
| Keeping a spanning forest intact | [Long paths](RESULTS.md#result-138) | Separate sign ratios at the roots and a priority order bound the cost of repeated arrivals by the weights outside a maximum weight spanning forest. | [Result 139](RESULTS.md#result-139) |
| Changing the simplex on the original graph | [Weighted paths](RESULTS.md#result-138) | Reciprocal convolution gives nested simplices and an exact test on boosted deletions. Geometric interpolation supplies a sufficient condition at each vertex. | [Result 140](RESULTS.md#result-140) |
| When all the weights must return to one | [Nested simplices](RESULTS.md#result-140) | The leading terms of boosted deletions count shortest paths. Uniform leaf extensions force the unweighted operator as a limit of vertices in use. | [Result 141](RESULTS.md#result-141) |
| How many simplex vertices must be prepared together? | [Limiting weights](RESULTS.md#result-141) | Inversion on subsets forces all patterns of proper and full vertices. Testing a random half of the copies extends the reduction to arbitrary product axes. | [Result 142](RESULTS.md#result-142) |
| The optimal shortcut for a whole path | [Weighted path reduction](RESULTS.md#result-138) | One move per internal site meets a separate lower bound at every site of a unit-weight path. | [Result 143](RESULTS.md#result-143) |
| Keeping every edge of the core | [Whole paths](RESULTS.md#result-143) | Fix the internal noise rates and share the cost of the two parities across parallel paths. | [Result 144](RESULTS.md#result-144) |
| Comparing two attachments in every exterior | [Parallel paths at physical rates](RESULTS.md#result-144) | Inclusion of the terminal regions in isolation decides universal inclusion and bounds possible weight reductions. | [Result 145](RESULTS.md#result-145) |
| Why a product basis has to adapt | [Grouping simplex vertices](RESULTS.md#result-142) | Three physical inputs exclude a fixed saturated basis even with arbitrary axes. | [Result 146](RESULTS.md#result-146) |
| Two vertices that never meet | [Pairing spectra](RESULTS.md#result-118) | Even merges refine the replica label. A missing pair gives a positive recursion, and acyclic orientations cancel a positive part. | [Result 147](RESULTS.md#result-147) |
| Reconnecting paths after deleting a cycle vertex | [Partition classes](RESULTS.md#result-147) | A restriction on the two ends of a path handles competing cycles. Restoring negative parts reduces the set of edges to check. | [Result 148](RESULTS.md#result-148) |
| Two marked vertices and a hub of arbitrary degree | [Reconnecting paths](RESULTS.md#result-148) | Simultaneous deletion of forbidden paths preserves a comparison of two restricted series. Joining cycle preparations handles both ends of the path between marks. | [Result 149](RESULTS.md#result-149) |
| Four marks, two hubs and three families of paths | [Two sets of ends](RESULTS.md#result-149) | Auxiliary vertices turn a three-family comparison into a signed logarithm coefficient. The proof allows arbitrary restrictions on even families between each pair. | [Result 150](RESULTS.md#result-150) |
| A fourth index and three hubs | [Three families](RESULTS.md#result-150) | Contracting a fixed family proves a four-index inequality. The three-hub column reduces to nine commuting signs independent of the number or lengths of paths. | [Result 151](RESULTS.md#result-151) |
| Removing one-colour terms from the zero pattern | [Pairing spectra](RESULTS.md#result-118) | Conditioning on an even selection gives a positive mixture of smaller replicas. Two nontrivial characters leave the one-colour weights unchanged. | [Result 152](RESULTS.md#result-152) |
| Superadditivity of squared eigenvalue gains | [Mixed colours](RESULTS.md#result-152) | Deletion and contraction give a coefficientwise inequality, its exact squarefree support and a graph test for equality at a strict pass. | [Result 153](RESULTS.md#result-153) |
| Eight qubits that separate across every cut | [Squared spectral gains](RESULTS.md#result-153) | Two zero margins force two binary equations on fixed measurement outcomes. At most two remaining sites allow a reduction to Pauli axes. | [Result 154](RESULTS.md#result-154) |
| How restoring a vertex pays for a split | [Mixed face](RESULTS.md#result-154) | Contraction of an incident edge adds interactions among independent neighbours. The resulting growth estimates pay for mixed splits. | [Result 155](RESULTS.md#result-155) |
| Independent coins for singleton parts | [Degree growth](RESULTS.md#result-155) | Contracting onto ordered neighbours gives simultaneous deletion coefficients and sharp conditional singleton probabilities. | [Result 156](RESULTS.md#result-156) |
| Removing odd groups from a parity kernel | [Independent coins](RESULTS.md#result-156) | Taking a Fourier coefficient on a residual binary space preserves monotonicity under edge additions, giving simultaneous bounds on the eliminated entries. | [Result 157](RESULTS.md#result-157) |
| Sharing mixed coefficients on four terminals | [Row elimination](RESULTS.md#result-157) | The same transfer acts on all extensions of one character. Singleton terms of a given pair type pay only one parent at four terminals. | [Result 158](RESULTS.md#result-158) |
| A stabilizer retains its bias after distant measurements | [Degree growth](RESULTS.md#result-155) and [column size](RESULTS.md#result-134) | Comparing rooted partitions gives operator inequalities after removing neighbour selections. Conditional concentration forces large spaces in the same column. | [Result 159](RESULTS.md#result-159) |
| One sign stays biased, several can count solutions | [Conditioning on a selection](RESULTS.md#result-152) and [distant observations](RESULTS.md#result-159) | The connected partition expansion gives an exact support test. Three paths implement a constant-weight Boolean constraint in a forced column. | [Result 160](RESULTS.md#result-160) |
| Splitting one generator into two in the zero replica | [Incidence graphs](RESULTS.md#result-74) and [mixed colours](RESULTS.md#result-152) | Duplicating a bit and extending the opposite space by a parity bit lifts an entire mixed column. An enlarged diagonal cost preserves the character conditions. | [Result 161](RESULTS.md#result-161) |
| The cost of a common contact | [Last-sign identity](RESULTS.md#result-160) and [merge cost](RESULTS.md#result-161) | The conditional numerator recovers the actual charge on one colour. Averaging the two shifts and summing signed connected parts gives the exact worst full-diagonal factors. | [Result 162](RESULTS.md#result-162) |
| Changing one connected component at a time | [Replica expansion](Applications/QuantumChannels/algorithms/replica.md) and [cycle preparations](Applications/QuantumChannels/algorithms/reconnecting-paths.md) | The all-minus test at the worst independent signs is sufficient given preparations on the deletion. The resulting cycle freedom is sharp at degree three. | [Result 163](RESULTS.md#result-163) |
| One worst choice of signs for many components | [Single-site component test](RESULTS.md#result-163) and [sampling compatible sets](Applications/QuantumChannels/algorithms/colour-overlap.md) | Inclusion-exclusion with a fixed background yields the exact simultaneous test for independent intervals even when several free components can occur together. | [Result 164](RESULTS.md#result-164) |
| Packing even cuts before preparing the state | [Partition orientations](Applications/QuantumChannels/algorithms/partition-classes.md), [path contraction](Applications/QuantumChannels/algorithms/sharp-path.md) and [component test](RESULTS.md#result-164) | Grouping by the final negative pieces and randomly restoring disjoint unions removes the extra factor in the cycle sum. | [Result 165](RESULTS.md#result-165) |
| Two incompatible ways to split a seven-site selection | [Packing even cuts](RESULTS.md#result-165) and [partition classes](Applications/QuantumChannels/algorithms/partition-classes.md) | Two spectral tests force different splits of the same set even with a joint distribution over trees. A Pauli witness also obstructs their sum. | [Result 166](RESULTS.md#result-166) |
| Three ways to finish the split | [Incompatible splits](RESULTS.md#result-166) and [two-terminal replacement](Applications/QuantumChannels/algorithms/same-colour.md) | Pairing and tripling branches gives a preparation within the conflicting class for any number of stars and links. | [Result 167](RESULTS.md#result-167) |
| Two marked twins in an arbitrary graph | [Parallel stars](RESULTS.md#result-167) and [conditioning on a selected set](Applications/QuantumChannels/algorithms/mixed-colours.md) | Two marked twins can use an interior replica at odd degree. Splitting one connected part gives a sharp comparison for even sets on every graph. | [Result 168](RESULTS.md#result-168) |
| One merge for a whole set of sites | [Twin inequality](RESULTS.md#result-168) and [zero-replica merge](Applications/QuantumChannels/algorithms/mixed-incidence.md) | Inclusion-exclusion gives the signs needed for simultaneous comparison at a merged vertex. This proves the Pauli inequality for one exceptional right site. | [Result 169](RESULTS.md#result-169) |
| Every pattern on an incidence graph with one extra site | [Joint merge](RESULTS.md#result-169) and [ordinary incidence construction](Applications/QuantumChannels/algorithms/incidence-split.md) | The factor-one bound survives arbitrary marks. The two choices at a marked middle site use a different recursion from the unmarked merge. | [Result 170](RESULTS.md#result-170) |
| A sharp sign comparison for every pattern | [Joint merge](RESULTS.md#result-169) and [replica merge](RESULTS.md#result-170) | Unmarked denominators pay for marked transverse terms. A coefficient comparison gives the spectral bound for independent sets on arbitrary bipartite graphs. | [Result 171](RESULTS.md#result-171) |
| Charging a parity of sites | [Replica merge](RESULTS.md#result-170) and [sharp sign comparison](RESULTS.md#result-171) | A difference of squares controls active columns on forests. The unmarked twin reduction needs just this parity cost. | [Result 172](RESULTS.md#result-172) |
| One preparation for every root | [Replica merge](RESULTS.md#result-170) and [parity comparison](RESULTS.md#result-172) | Path orientations pay the whole-cycle correction at each root. The mixed scalar coefficient at a bridge pays for both endpoint comparisons. | [Result 173](RESULTS.md#result-173) |
| Preserving the cost at a shared vertex | [Common root comparison](RESULTS.md#result-173) | Rebuilding the unused diagonal makes the stronger shift bound pass through cut vertices. Projection keeps one preparation for several roots. | [Result 174](RESULTS.md#result-174) |
| One preparation for overlapping cycles | [Vertex joins](RESULTS.md#result-174) | Averaging signs at retained isolates coordinates cycles with shared edges. An exact scalar identity pays for both choices of shift colour. | [Result 175](RESULTS.md#result-175) |
| From a triangular expansion to all root comparisons | [Overlapping cycles](RESULTS.md#result-175) | The whole-colour calculation extends to complete bipartite graphs. Exact certificates handle every pattern on small blocks. | [Result 176](RESULTS.md#result-176) |
| Separating two sets of contacts | [Transfer theorem](RESULTS.md#result-176) | Excluding simultaneous contacts proves the required expansion on chain graphs and applies locally whenever the contact sets are completely joined and admit the parity covers. | [Result 177](RESULTS.md#result-177) |
| Removing tags across arbitrary paths | [Contact separation](RESULTS.md#result-177) | Removing one tag and expanding by exterior supports handles arbitrary paths. A negative restricted coefficient identifies the limit of a termwise comparison. | [Result 178](RESULTS.md#result-178) |
| Keeping just one colour whole | [Removing tags](RESULTS.md#result-178) | A binary tree of compatible columns restricts right tags to one survivor per component while keeping every opposite-colour charge within the bound. | [Result 179](RESULTS.md#result-179) |
| Splitting a root by its selected neighbours | [Replica merge](RESULTS.md#result-170) | An exact diagonal identity applies at arbitrary root degree. Single merges pay for every set when residual marks cannot occur. | [Result 180](RESULTS.md#result-180) |
| Positive grouped weights can still require entanglement | [Neighbour shares](RESULTS.md#result-180) | A sharp inequality on the kernel face detects entanglement of a joint operator for independent vertices of both colours on an eight-cycle. | [Result 181](RESULTS.md#result-181) |
| A single eigenvalue tests each restriction after splitting | [Grouped terms](RESULTS.md#result-181) | Tag removal converts one scalar test per union of pieces into product preparations. Two standard columns optimally repair the eight-cycle term for Pauli preparations. | [Result 182](RESULTS.md#result-182) |
| When two centres cancel at an old site | [Independent centre tests](RESULTS.md#result-182) | A sharp erasure bound permits joint parity checks on a pair of new centres over an interacting graph. | [Result 183](RESULTS.md#result-183) |
| Which first layers can be prepared separately? | [Alternating expansion](RESULTS.md#result-80) | The first right set yields product terms for disjoint neighbourhoods and a sharp obstruction to fixed partitions even at physical thresholds. | [Result 184](RESULTS.md#result-184) |
| How much of the first layer can we remove? | [First right sets](RESULTS.md#result-184) | Subdivided stars classify universal simplex weights. The sharp half remainder passes every partial transpose. | [Result 185](RESULTS.md#result-185) |
| Three exact thresholds on a tree | [Ha, Han and Kye on X-states](https://arxiv.org/abs/1803.00175), [first-layer projections](RESULTS.md#result-185) | A surviving singleton permits a uniform half for partial transposes. Nested products of phases separate the exact separable and Pauli thresholds. | [Result 186](RESULTS.md#result-186) |
| Three thresholds for isolating a thermal centre | [Three thresholds on a tree](RESULTS.md#result-186) and [finite Clark bases](https://facultystaff.richmond.edu/~wross/pdf/truncated-revised.pdf#page=3) | An order-independent phase law gives exact bounds for unequal branch coherences. The cut bound extends to every bipartite graph. | [Result 187](RESULTS.md#result-187) |
| When do Pauli axes suffice for a separable graph state? | [Isolating a thermal centre](RESULTS.md#result-187) and [Karp on PARTITION](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf#page=13) | A subset price gives coNP-completeness on fully separable correlated inputs. One fixed three-site correction suffices. | [Result 188](RESULTS.md#result-188) |
| Every bipartite graph through thirteen sites | [Squarefree certificates](RESULTS.md#result-49) | All six-by-seven graphs pass. A smallest failure needs at least fourteen sites. | [Result 189](RESULTS.md#result-189) |
| Keeping both ends of every edge in a matching separate | [Independent controls](RESULTS.md#result-60) | Two sign choices per edge suffice. A detecting witness must leave incident edges outside the joint party. | [Result 190](RESULTS.md#result-190) |
| When does the extension from an arbitrary slice work? | [Matching controls](RESULTS.md#result-190) | On a path the extension can be entangled while passing every partial transpose of its parties. | [Result 191](RESULTS.md#result-191) |
| Compressing a joint party and separating three arbitrary sites | [The extension obstruction](RESULTS.md#result-191) | A finite reduction keeps any three physical controls separate after colour transpose, even on a path. | [Result 192](RESULTS.md#result-192) |
| Compressing the joint party to one qubit per control | [Compression by neighbourhoods](RESULTS.md#result-192) | Each test uses one Bell pair per control. A polynomial condition handles arbitrary surroundings in the signed model. | [Result 193](RESULTS.md#result-193) |
| Four individual qubits and one joint party | [Bell compression](RESULTS.md#result-193) | Any four sites stay separate after colour transpose. An integer correction certifies the larger Bell tables. | [Result 194](RESULTS.md#result-194) |
| Which auxiliary neighbourhoods can convex mixing remove? | [Bell compression](RESULTS.md#result-193) | A sign test removes whole families of triples. Some signed tables still need quadratically many neighbourhoods at fixed control settings. | [Result 195](RESULTS.md#result-195) |
| One neighbourhood forces the entire Bell table | [Thermal exposure](RESULTS.md#result-115) | Four Bell entries force every nondegenerate summand to retain the control settings. A full character excludes degenerate terms. | [Result 196](RESULTS.md#result-196) |
| How many copies can detect a failure of full separability? | [Bloch caps](RESULTS.md#result-119) | Geometric interpolation gives a uniform quadratic error bound for replacing all neighbourhoods at once. | [Result 197](RESULTS.md#result-197) |
| Which local Bloch magnitudes can stay fixed? | [Independent filters](RESULTS.md#result-120) | An exact coupling criterion gives a sharp four-site cutoff on the right of a complete bipartite graph with two equally coherent left sites. | [Result 198](RESULTS.md#result-198) |
| Relative accuracy for full separability at fixed binary rank | [Copy interpolation](RESULTS.md#result-197) | An arithmetic-geometric mean bound permits independent noise on the copies with a uniform relative guarantee. | [Result 199](RESULTS.md#result-199) |
| Full separability at binary rank three and beyond | [Simultaneous substitution](RESULTS.md#result-62) | A two-sided substitution argument and extended dot product certificates include arbitrary changes to one edge. | [Result 200](RESULTS.md#result-200) |
| Simultaneous substitution with overlapping neighbourhoods | [Joint substitution](RESULTS.md#result-65) | Counting contacts twice in the signed logarithm pays for inserting large selections on either colour. | [Result 201](RESULTS.md#result-201) |
| Full separability through binary rank four | [Double contacts](RESULTS.md#result-201) | Symmetry reduces the thirty-site dot product calculation to integer sums over stabilizer orbits. | [Result 202](RESULTS.md#result-202) |
| After averaging, all interpolation remainders pass every partial transpose | [Copy interpolation](RESULTS.md#result-197) | After stabilizer averaging, two moments and a beta integral certify every split ratio on all cuts. | [Result 203](RESULTS.md#result-203) |
| A bad preparation of a good state | [Remainder bounds](RESULTS.md#result-203) | Four commuting Pauli words separate a bad remainder from all individual products despite cut separability. | [Result 204](RESULTS.md#result-204) |
| Copying a vertex of unbounded degree | [Double contacts](RESULTS.md#result-201) and [copy remainders](RESULTS.md#result-204) | Factorial moments at the physical rates remove the degree bound at one site and restrict the support of a violating witness. | [Result 205](RESULTS.md#result-205) |
| Repeated exceptional neighbourhoods | [Incidence reduction](RESULTS.md#result-74) and [three exceptional sites](RESULTS.md#result-75) | Restricting sign masks to a fixed binary space permits unbounded multiplicity. | [Result 206](RESULTS.md#result-206) |
| Copying both ends of an edge | [Terminal copies](RESULTS.md#result-79) and [restricted masks](RESULTS.md#result-206) | A bound for twins and one further neighbour permits copying the opposite terminal. A separate induction passes the two copying inequalities to a new parent. | [Result 207](RESULTS.md#result-207) |
| Counting distinct neighbourhoods | [Copying both ends of an edge](RESULTS.md#result-207) and [double contacts](RESULTS.md#result-201) | Odd selections need one representative. Even selections admit a separate bound and the resulting series reduces to a polynomial calculation on five labels. | [Result 208](RESULTS.md#result-208) |
| Binary rank three with correlated errors | [The rank-four calculation](RESULTS.md#result-202) and [five neighbour types](RESULTS.md#result-208) | Retaining two copies of each binary triple makes it possible to certify the whole squarefree simplex. | [Result 209](RESULTS.md#result-209) |
| Copying with six types or local rank four | [Five types](RESULTS.md#result-208) and [rank three with correlated errors](RESULTS.md#result-209) | Share the cost of repeated selections among their types. Affine planes lower the cost on eight labels and reduce the rank-four squarefree question to one doubled graph. | [Result 210](RESULTS.md#result-210) |
| Correlated errors after copying both ends of an edge | [Two-sided copying](RESULTS.md#result-207) and [the cost of even groups](RESULTS.md#result-210) | Keep the computational terms needed only on supports meeting an ordinary neighbour. A sign comparison on the remaining neighbours pays for the even copy count. | [Result 211](RESULTS.md#result-211) |
| Can a distant graph change a separability threshold? | [Shared-qubit thresholds](RESULTS.md#result-114) and the [path recursion](Applications/QuantumChannels/algorithms/forest-dephasing.md) | Tune the remote boundary to the repelling fixed point. A single temperature suffices for arbitrarily long induced-minimal failures. | [Result 212](RESULTS.md#result-212) |
| What five stabilizer generators can see | [Edge deletion](Applications/QuantumChannels/algorithms/odd-parity.md) and [thirteen-site certificates](RESULTS.md#result-189) | Intersect the graphic matroid with the linear matroid of local commutation tests. A separate sparse system keeps only requested conflicts. | [Result 213](RESULTS.md#result-213) |
| Full separability under repetition with several shared qubits | [One shared qubit](RESULTS.md#result-114) and [two-vertex Pauli prices](RESULTS.md#result-94) | Duality gives exact multiplication for each law. Adaptive choices along the copies meet all laws with a subexponential loss. | [Result 214](RESULTS.md#result-214) |
| Three sign changes allow thermal mixtures and four can fail | [Physical interpolation](RESULTS.md#result-103) and [threshold exposure](RESULTS.md#result-115) | The zero face forces untouched parameters to stay fixed, extending the four-leaf obstruction to arbitrary signed mixtures. | [Result 215](RESULTS.md#result-215) |
| Exponentially many local settings on a noisy tree | [Probe thresholds](RESULTS.md#result-212) and [two-setting witnesses near graph states](https://arxiv.org/abs/quant-ph/0405165) | A path fixes many coefficients of every detecting witness. A matrix of separated edge correlations forces high rank even for arbitrary local axes. | [Result 216](RESULTS.md#result-216) |
| Cancellation among the contacts of shared qubits | [The repeated-hub formula](RESULTS.md#result-214) and [sign comparisons](RESULTS.md#result-103) | Use opposite words for the exact lower bound. Odd logarithm terms occur at least three times when every contact mask depends on the others. | [Result 217](RESULTS.md#result-217) |
| Dominating sets count Pauli settings on forests | [Local measurement lower bound](RESULTS.md#result-216) | Local commutation makes the edges with nonzero determinant an even subgraph. A random tiling counts forced incompatible words. | [Result 218](RESULTS.md#result-218) |
| Arbitrary local bases on a noisy path | [Local measurement lower bound](RESULTS.md#result-216) and [Pauli settings](RESULTS.md#result-218) | Use traceless letters on alternate sites. Each setting has rank one there, while the first disagreement of two words forces a small matrix entry. | [Result 219](RESULTS.md#result-219) |
| A connected zero-sum test for shared qubits | [Cancellation of hub contacts](RESULTS.md#result-217) and [the signed logarithm](RESULTS.md#result-46) | Separate the even squarefree terms in the contact variables. Charge the zero sums at their first deletion. | [Result 220](RESULTS.md#result-220) |
| Testing exclusive contacts by components | [Connected zero sums](RESULTS.md#result-220) | Erase even contacts too. Count distinct hubs touched by each term in the logarithm, and isolate the loss from contacts exclusive to one hub. | [Result 221](RESULTS.md#result-221) |
| Leading constants for repeated backgrounds | [Repetition rates](RESULTS.md#result-214), [shared neighbours](RESULTS.md#result-56) and [exclusive contacts](RESULTS.md#result-221) | Join hubs meeting a common background component. Compare deletion ratios and sample compatible connected sets using the joint costs. | [Result 222](RESULTS.md#result-222) |
| Exactness after finitely many repetitions | [Leading constants](RESULTS.md#result-222), [edge replacement](RESULTS.md#result-95) and [growing thresholds](RESULTS.md#result-96) | Match branch tables and telescope the signed diagonal error inside a one-end separable face. | [Result 223](RESULTS.md#result-223) |
| A coherent common neighbour | [Splitting a site](RESULTS.md#result-103), [physical substitution](RESULTS.md#result-106) and [growing thresholds](RESULTS.md#result-96) | Prescribe the logical flip and let the diagonal vary. Absorb the change into the two separate one-end preparations. | [Result 224](RESULTS.md#result-224) |
| A nearly noiseless site of arbitrary degree | [A coherent common neighbour](RESULTS.md#result-224), [physical substitution](RESULTS.md#result-106) and [growing thresholds](RESULTS.md#result-96) | Use a clique for odd selections. For even selections of size at least four, restricting the phases of each pair in turn eliminates every dual frequency. | [Result 225](RESULTS.md#result-225) |
| Full equatorial correlations at zero fidelity | [Chen and Djoković](https://arxiv.org/abs/1501.00745), [Ha, Han and Kye](https://arxiv.org/abs/1803.00175), [Nisse and Sottile](https://arxiv.org/abs/1106.0096) and [the parity projection](RESULTS.md#result-225) | Use the phase limits of edges of the exponent polytope to force disjoint blocks. Spectator degrees decide when conditional obstructions define a single observable. | [Result 226](RESULTS.md#result-226) |
| A certified ball of correlations | [Full equatorial correlations](RESULTS.md#result-226) | Choose four independent directions by solving a two-site overlap. A third site supplies their opposite signs. Invert a four-by-four matrix per outside word. | [Result 227](RESULTS.md#result-227) |
| The sharp equatorial radius for graph states | [A certified ball](RESULTS.md#result-227) and the [three-qubit bound](Applications/QuantumChannels/algorithms/uniform-extension.md#three-free-qubits) | A subgroup average leaves two observables. Prepare the desired one on an edge in the rotated graph and cancel the other with the three-qubit construction. | [Result 228](RESULTS.md#result-228) |
| Zero fidelity and spanning-tree parity | [The sharp graph radius](RESULTS.md#result-228) and the matrix-tree theorem | Saturation forces a single local basis. Count its occupied words with the binary Laplacian. | [Result 229](RESULTS.md#result-229) |
| Full abstraction for the scalar equilibrium count | [Saraswat–Rinard–Panangaden](https://doi.org/10.1145/99583.99627) on closure semantics, [Aji–McEliece](https://doi.org/10.1109/18.825794) on elimination and [Freedman–Lovász–Schrijver](https://doi.org/10.1090/S0894-0347-06-00529-7) on connection matrices | Deficit intersection and an integral test basis realized by port floors and threshold loops | [Result 29](RESULTS.md#result-29) |
| Replacement preserving every visible equilibrium of monotone max-equations | [Butkovič–Schneider–Sergeev](https://arxiv.org/abs/1110.4564) on the least solution and eigenspace of semiring equations, [disjunctive Boolean networks](https://drops.dagstuhl.de/storage/01oasics/oasics-vol090-automata2021/OASIcs.AUTOMATA.2021.1/OASIcs.AUTOMATA.2021.1.pdf), [Czédli–Schmidt on products of chains](https://doi.org/10.1007/s10474-008-7199-2), [Gadouleau–Richard–Fanchon on acyclic elimination](https://arxiv.org/abs/1412.5310), [Dilworth's theorem](https://www.cs.columbia.edu/~cs4205/files/CM5.pdf#page=98) and [Lonc on bounded chain partitions](https://link.springer.com/chapter/10.1007/3-540-55121-2_9) | The least response and unforced port tuples determine all responses. Projected tight-cycle generators give a minimum hidden vertex count and a realizing graph | [Result 25](RESULTS.md#result-25) |
| Nonlinear transport under feedback | [Saraswat, Rinard and Panangaden](https://www-cs-students.stanford.edu/~vgupta/publications/ccsemantics-popl91-abstract.html) on closure semantics and hiding, [Reps, Horwitz and Sagiv](https://doi.org/10.1145/199448.199462) on distributive dataflow, [Alekseev](https://www.mathnet.ru/php/archive.phtml?jrnid=dm&option_lang=eng&paperid=915&wshow=paper) on counting closure operations | Graph presentation from single-port tests on complete chains, universal realization with one hidden product lattice and a separating family of simultaneous requests | [Result 24](RESULTS.md#result-24) |
| Weighted observations under gluing | [Master](https://arxiv.org/abs/2205.15306) on composing shortest paths | A context testing only cheapest changed returns recovers each port record distance, with a lower bound on summary size | [Result 23](RESULTS.md#result-23) |

## Formalization roadmap

What the prior art suggests adding, sorted by effort.

### In the library

- **Rotation invariance of holonomy** (Shostak, Lemma 6): `Maths.Transport.holonomy_append_rotate`,
  with fixed and, for monotone maps, pre-fixed versions. Holds for arbitrary edge maps, not only
  affine ones.
- **Lattice of lax sections** (Cohen–Megiddo, Prop. 4.1; Veinott): `IsLaxSection.inf` for
  monotone maps, `IsLaxSection.sup` for join-subadditive maps, `sup_of_linearOrder` on chains.
- **Simple loop residues for monotone maps.** On chain fibers and finitely many edges, choose an
  order-connected component of the common simple loop residue at each vertex. Separate endpoint
  witnesses for each vertex-simple path suffice for a single global lax section
  ([loop residues](Maths/Multitubes/LoopResidues.lean)). For nondecreasing convex scalar maps,
  each residue is itself an interval, so infeasibility has a single obstructing path after the
  local intersections ([convex case](Maths/Multitubes/ConvexLoopResidues.lean)). Shostak's augmented
  inequality graph for general signed affine constraints below uses a different construction.
- **Monotone piecewise-affine feasibility.** One rational bend per affine piece puts real
  lax-section existence under the strongly polynomial algorithm of Bodirsky and Mamino
  (Definition 3.1, Theorem 5.4). A breakpoint search can also construct a rational witness
  using ordinary monotone TVPI. [Bodirsky–Mamino](https://arxiv.org/pdf/1808.10068) ·
  [Result 17](RESULTS.md#result-17).
- **Feedback vertex sets and lattice-valued equations.** Gadouleau, Richard and Fanchon eliminate
  acyclic sets in finite dynamical systems. Here a support depends on the given solution. Each
  selected set of incoming edges needs to attain the vertex value only jointly with the lower
  data. Seeding a vertex on each supported cycle suffices for reconstruction by the original
  finite Bellman operator in at most one round per edge, for arbitrary join-semilattice fibers.
  [Feedback reduction](https://doi.org/10.1109/TIT.2016.2544344) ·
  [Joint support](Maths/Multitubes/JointSupport.lean).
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
