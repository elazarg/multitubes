# Results map

What the theory of transports on chains establishes, which algorithms rest on it, where each result
applies across the application packages, and where it stops. Novelty claims and their closest
known results are tracked in [PRIOR_ART.md](../PRIOR_ART.md) ("Candidate new results").

The status of each result is recorded in [RESULTS.md](../RESULTS.md), and its Lean declarations
in its note's Formalization section; a row that restates one of its results links to that result instead
of repeating its status. The tags used here, such as **Lean** and **lead**, are those of its
[legend](../RESULTS.md#status-tags).

## The complexity line

Least (or unique) fixed points of networks in which every vertex takes the maximum (or, for a
second player, the minimum) of maps of single predecessors.

| Class | Complexity | Where |
| --- | --- | --- |
| One player, unary edges, monotone continuous subhomogeneous maps (concave with `f(0) ≥ 0` included) | Strongly polynomial number of oracle operations (residual oracle + parametric search) | [result 2](../RESULTS.md#result-2); [strongly polynomial networks](Networks/algorithms/strongly-polynomial-networks.md) |
| — affine edges | Rational, strongly polynomial (monotone TVPI, known) | same, case `c = 0` |
| — nonnegative Möbius, clamped Möbius, minima of Möbius maps, piecewise Möbius with rational knots | Strongly polynomial on numbers `p + q√r`, `O(nL)` bits, no nested radicals | same; [result 3](../RESULTS.md#result-3), [families](Networks/algorithms/piecewise-linear-networks.md) |
| — unclamped nonnegative Möbius with a pole section and a second section | `O(n(n+m))` after an `O(m + n log n)` recognition: affine in projective charts, then two blocks of Bellman–Ford sweeps | [result 15](../RESULTS.md#result-15); [affine charts](Networks/algorithms/projective-charts.md) |
| — concave piecewise linear (spill, leak, several clamps) | Rational, strongly polynomial with explicit bit bounds | [result 3](../RESULTS.md#result-3); [families](Networks/algorithms/piecewise-linear-networks.md) |
| — monomials `c·y^p` | Doubly exponential values (`2^{2^L}`): not polynomial in the bit model | [result 3](../RESULTS.md#result-3); same |
| — logarithms, saturating exponentials | Transcendental fixed points: oracle model only | [result 3](../RESULTS.md#result-3); same |
| — concave rational maps of degree 2 | Algebraic degree exactly `2^k` on a cycle of `k` edges, for every `k`, already with two fixed maps; irreducible for generic coefficients: writing `x*` exactly takes `2^k + 1` coefficients | [result 1](../RESULTS.md#result-1); same; [`QuadraticFixedPointDegree`](../Maths/Recursion/QuadraticFixedPointDegree.lean) |
| Two players, minimizing vertices with one source inside their component | Strongly polynomial (single-input minima are concave piecewise-linear edges) | [result 3](../RESULTS.md#result-3); same |
| Two players, a minimizing vertex with two sources | [Finiteness and mean-payoff games](../RESULTS.md#result-4), [exact recovery with clamped edges, sharp precision after diagonal scaling and pruning by one-sided inequalities and a substitution certificate](../RESULTS.md#result-5), [strong polynomiality given integer mean-payoff games](../RESULTS.md#result-6) | [min-max networks](Networks/algorithms/min-max-networks.md) §4, [two-player recovery](Networks/algorithms/minmax-recovery.md), [strong polynomiality](Networks/algorithms/minmax-strong-polynomiality.md), modules [`MeanPayoffEncoding`](../Maths/Networks/MeanPayoffEncoding.lean), [`MeanPayoffGate`](../Maths/Networks/MeanPayoffGate.lean), [`MinMaxRecovery`](../Maths/Networks/MinMaxRecovery.lean), [`ClippedRecovery`](../Maths/Networks/ClippedRecovery.lean), [`MobiusPrecision`](../Maths/Networks/MobiusPrecision.lean) |
| Constraints with several inputs (sums, AND) | No residual oracle exists ([result 2](../RESULTS.md#result-2)). Affine right-hand sides are linear programs, strongly polynomial if the 2026 strongly polynomial LP claim holds (lead); nonlinear: open | strongly polynomial networks, obstruction P11 |
| Maps that are not subhomogeneous (negative shifts on expanding loops) | The oracle fails | same, counterexample N1 |
| Strategy (policy) iteration on these networks | Exponential worst case: the CCGMQ two-case rule on a gated family for every d ≥ 2 (the two-case lower bound, with its corollaries); Howard's lexicographic rule on the same family (the lexicographic lower bound; Zhong–Ye claim it on theirs, lead, reproduced); the library's Möbius solver from its all-floor start, `6·2^d + 4` improvements on discounted affine and on strictly concave Riccati networks with `209d` vertices and zero floors, and the nested two-player solver, `6·2^d + 5` outer evaluations under (K) (the strategy-iteration lower bound, with no reliance on Zhong–Ye); all three in [result 7](../RESULTS.md#result-7); the one-player problems are strongly polynomial, and the two-player ones are claimed so by other means (2026 LP and games preprint, lead) | [Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md) |
| First-order germs of two-player equilibria | Equivalent to deterministic discounted games (Proposition H of the min-max sensitivity note and the gauge rescaling); mean-payoff hard, and strongly polynomial given the equilibrium if the 2026 games claim holds (lead) | [result 13](../RESULTS.md#result-13); [min-max sensitivity](Networks/algorithms/minmax-sensitivity.md); [`MinMaxStrategyGerm`](../Maths/Networks/MinMaxStrategyGerm.lean) |

The separating fact: in a one-player network of unary monotone maps the map from floors to the
least fixed point preserves joins, and a binary minimum does not ([result 3](../RESULTS.md#result-3);
modules [`Multitubes/RaisedMajorants`](../Maths/Multitubes/RaisedMajorants.lean),
[`Networks/MinMaxBellman`](../Maths/Networks/MinMaxBellman.lean)).

## Theory layer

| Result | Content | Status |
| --- | --- | --- |
| Feedback and multiplicity | Sharp bounds for subhomogeneous min-max networks, including infinite values | [Result 20](../RESULTS.md#result-20) |
| Distributivity and diagnosis | A minimal conflict has at most one lower observation and at most one more observation than the cycle packing number | [Result 21](../RESULTS.md#result-21) |
| Periodic trajectories | Threshold components after time expansion, with partial readings | [Result 22](../RESULTS.md#result-22) |
| Counting extensions | Recovering counts under requests and feedback from deficit sets | [Result 26](../RESULTS.md#result-26) |
| Scalar counting contexts | An integer basis of tests using only floors and local loops | [Result 29](../RESULTS.md#result-29) |
| Two Boolean ports | Realizing pinned counts and minimizing hidden states for all requests | [Result 27](../RESULTS.md#result-27) |
| Full two-port counts | Divisibility obstruction, direct tests and synthesis from two partial orders | [Result 28](../RESULTS.md#result-28) |
| Two-port counts up to scaling | Four product tests with positive simultaneous deficit and the exact multiplier in the divisibility family | [Result 30](../RESULTS.md#result-30) |
| Pinned counts beyond two ports | Hidden independence, minimum scales for products away from the corners, Boolean synthesis and a strict Fourier test | [Result 31](../RESULTS.md#result-31) |
| Independent pieces | A common finest port partition for pinned displays and feedback counts | [Result 32](../RESULTS.md#result-32) |
| Cycles of pair observations | An unbounded jump in the multiplier required for exact realization | [Result 33](../RESULTS.md#result-33) |
| Quantum dephasing | Linear-time separability tests for forests of complex pair interactions across a cut | [Result 34](../RESULTS.md#result-34) |
| Dephasing with cycles | Full separability on even rings and cacti, partial-transpose test by elimination | [Result 35](../RESULTS.md#result-35) |
| Doubled pinned counts | Optimal threshold by graph orientation | [Result 36](../RESULTS.md#result-36) |
| Sampled port observations | Sharp sample costs with and without the total, including the prime case | [Result 37](../RESULTS.md#result-37) |
| Overlapping cycles | Full separability for two controlled-Z squares sharing an edge | [Result 38](../RESULTS.md#result-38) |
| Exact pinned counts | Matching decides attainment of the product bound at any scale | [Result 39](../RESULTS.md#result-39) |
| Composition at one vertex | Shared tree algorithm for integer factors and dephasing with mixed blocks | [Result 40](../RESULTS.md#result-40) |
| Rings sharing an edge | Full separability by a linear scan of the page interiors | [Result 41](../RESULTS.md#result-41) |
| Tripled pinned counts | Three-state rounding and optimal orientations | [Result 42](../RESULTS.md#result-42) |
| Terminal subsets | Recoverable summaries for partial transpose and integer allocations | [Result 43](../RESULTS.md#result-43) |
| Parallel paths | Exact dephasing test, nonmonotone thresholds under lengthening and linear sampling | [Result 44](../RESULTS.md#result-44) |
| Complete bipartite graphs | Full separability by four scalar products | [Result 45](../RESULTS.md#result-45) |
| Signed partition polynomials | Connected coefficients and convexity in noise exposures | [Result 46](../RESULTS.md#result-46) |
| Compressed terminal profiles | Binary row spaces, exact recovery from small experiments, bounded attachments | [Result 47](../RESULTS.md#result-47) |
| Partial transpose on dense graphs | Two passes over a rank decomposition and a test for a single cut | [Result 48](../RESULTS.md#result-48) |
| Graph-state separability | Squarefree operators and exhaustive certificates through twelve vertices per block | [Result 49](../RESULTS.md#result-49) |
| Imprecise boundary experiments | Rational reconstruction and indistinguishable terminal profiles | [Result 50](../RESULTS.md#result-50) |
| Full separability near a threshold | Moving the kernel of a partial transpose and finding the closest separable state | [Result 51](../RESULTS.md#result-51) |
| Phase errors in graph states | Positive quadratic threshold shifts and reverse differentiation | [Result 52](../RESULTS.md#result-52) |
| Thermal graph states | Counting independent sets from uniform separability and color PPT thresholds | [Result 53](../RESULTS.md#result-53) |
| Local tests of signed partition functions | Fixed-slack membership and additive approximation of the colour threshold | [Result 54](../RESULTS.md#result-54) |
| Long cycles | Simultaneous bounds on three entanglement thresholds from tree neighbourhoods | [Result 55](../RESULTS.md#result-55) |
| Shared neighbours | Relative threshold gap and a classical limit | [Result 56](../RESULTS.md#result-56) |
| One free site | Induced paths and exactness at low remaining coherences | [Result 57](../RESULTS.md#result-57) |
| Repeated overlaps | A weighted bound from disjoint stars | [Result 58](../RESULTS.md#result-58) |
| Finite covers | Directed inequalities and corrections on induced cycles | [Result 59](../RESULTS.md#result-59) |
| One bipartition | A preparation by independent qubits controlling commuting involutions | [Result 60](../RESULTS.md#result-60) |
| Bipartite distance-hereditary graphs | Full separability and sampling at rank-width one | [Result 61](../RESULTS.md#result-61) |
| Nested bipartite joins on a core | Full separability under simultaneous substitution | [Result 62](../RESULTS.md#result-62) |
| Six terminals | Reduction to a graph on 63 sites and a limit of the scalar estimate at seven | [Result 63](../RESULTS.md#result-63) |
| Limits of graph-state substitution | Separate cut decompositions and an obstruction to a common product mixture | [Result 64](../RESULTS.md#result-64) |
| Joint graph-state substitution | Degree seven, ten terminals and unbounded junctions in certified cores | [Result 65](../RESULTS.md#result-65) |
| Squarefree graph-state certificates | A dedicated neighbour for every pair, with unrestricted extra sites | [Result 66](../RESULTS.md#result-66) |
| Squarefree graph-state certificates | Counting orientations to allow one missing pair | [Result 67](../RESULTS.md#result-67) |
| Thermal graph states | Six terminals with pairs and one larger neighbourhood | [Result 68](../RESULTS.md#result-68) |
| Squarefree graph-state certificates | Four-cycles and a matching of missing pairs | [Result 69](../RESULTS.md#result-69) |
| Squarefree graph-state certificates | A reduction to components of triangle-free missing pairs | [Result 70](../RESULTS.md#result-70) |
| Squarefree graph-state certificates | Reserving local operators along a clique of designated pairs | [Result 71](../RESULTS.md#result-71) |
| Thermal graph states | Degree-two reduction and the colour test through cycle rank four | [Result 72](../RESULTS.md#result-72) |
| Thermal graph states | Full separability with one vertex meeting every cycle | [Result 73](../RESULTS.md#result-73) |
| Thermal graph states | Full separability for arbitrary incidence graphs and one extra site | [Result 74](../RESULTS.md#result-74) |
| Thermal graph states | Three sites of arbitrary degree on one side | [Result 75](../RESULTS.md#result-75) |
| Thermal graph states | One deletion to an outerplanar graph | [Result 76](../RESULTS.md#result-76) |
| Thermal graph states | Deleting gates and testing parity | [Result 77](../RESULTS.md#result-77) |
| Thermal graph states | One variable phase at arbitrary strength | [Result 78](../RESULTS.md#result-78) |
| Thermal graph states | Copying a terminal of unbounded degree | [Result 79](../RESULTS.md#result-79) |
| Thermal graph states | A uniform separable part at the singular face | [Result 80](../RESULTS.md#result-80) |
| Thermal graph states | Cut separability of the entire squarefree simplex | [Result 81](../RESULTS.md#result-81) |
| Thermal graph states | Subtracting a control and going beyond Pauli products | [Result 82](../RESULTS.md#result-82) |
| Thermal graph states | Resolving the degree-four Pauli obstruction | [Result 83](../RESULTS.md#result-83) |
| Thermal graph states | Exponentially many forbidden Pauli coefficients | [Result 84](../RESULTS.md#result-84) |
| Thermal graph states | An optimal product preparation on parallel paths | [Result 85](../RESULTS.md#result-85) |
| Thermal graph states | A fully PPT obstruction to the marked induction | [Result 86](../RESULTS.md#result-86) |
| Thermal graph states | Choosing a mark with only two singular cuts | [Result 87](../RESULTS.md#result-87) |
| Thermal graph states | Counting singular cuts without diagonalization | [Result 88](../RESULTS.md#result-88) |
| Thermal graph states | Reducing at an oriented edge | [Result 89](../RESULTS.md#result-89) |
| Thermal graph states | The sharp cost of splitting a marked vertex | [Result 90](../RESULTS.md#result-90) |
| Thermal graph states | An unbounded gap in the diagonal comparison | [Result 91](../RESULTS.md#result-91) |
| Thermal graph states | The exact cost of a simultaneous split | [Result 92](../RESULTS.md#result-92) |
| Thermal graph states | Entanglement with only two singular cuts | [Result 93](../RESULTS.md#result-93) |
| Thermal graph states | The exact growth rate with two shared vertices | [Result 94](../RESULTS.md#result-94) |
| Thermal graph states | Replacing an edge by a graph | [Result 95](../RESULTS.md#result-95) |
| Thermal graph states | Growing a separable threshold inside an arbitrary graph | [Result 96](../RESULTS.md#result-96) |
| Thermal graph states | Several components near their separability thresholds | [Result 97](../RESULTS.md#result-97) |
| Thermal graph states | A smallest failure stays away from zero coherence | [Result 98](../RESULTS.md#result-98) |
| Thermal graph states | One functional must detect every edge | [Result 99](../RESULTS.md#result-99) |
| Thermal graph states | Repeated edge splitting can produce entanglement | [Result 100](../RESULTS.md#result-100) |
| Thermal graph states | Shortening paths using only independent noise | [Result 101](../RESULTS.md#result-101) |
| Thermal graph states | Five independent cycles | [Result 102](../RESULTS.md#result-102) |
| Thermal graph states | Removing a degree-two site between nested neighbourhoods | [Result 103](../RESULTS.md#result-103) |
| Thermal graph states | Using polynomial certificates at physical noise levels | [Result 104](../RESULTS.md#result-104) |
| Thermal graph states | One representative for a pair | [Result 105](../RESULTS.md#result-105) |
| Thermal graph states | Substitution at a physical threshold | [Result 106](../RESULTS.md#result-106) |
| Thermal graph states | Keeping formal copies at a fixed noise level | [Result 107](../RESULTS.md#result-107) |
| Thermal graph states | A sixth terminal with no restriction on repetitions | [Result 108](../RESULTS.md#result-108) |
| Thermal graph states | Adding common neighbours to two of six terminals | [Result 109](../RESULTS.md#result-109) |
| Thermal graph states | Restoring repeated sites around an oriented edge | [Result 110](../RESULTS.md#result-110) |
| Thermal graph states | Matching the flips at one end of an edge | [Result 111](../RESULTS.md#result-111) |
| Thermal graph states | How much can one colour pay? | [Result 112](../RESULTS.md#result-112) |
| Thermal graph states | Three sign words at one temperature | [Result 113](../RESULTS.md#result-113) |
| Thermal graph states | Full-separability thresholds multiply at a shared qubit | [Result 114](../RESULTS.md#result-114) |
| Thermal graph states | Recovering a thermal threshold from integer tables | [Result 115](../RESULTS.md#result-115) |
| Thermal graph states | A finite simplex around each threshold | [Result 116](../RESULTS.md#result-116) |
| Thermal graph states | Two free endpoints and descent on an oriented edge | [Result 117](../RESULTS.md#result-117) |
| Thermal graph states | Pairing two copies of the spectrum | [Result 118](../RESULTS.md#result-118) |
| Thermal graph states | Sharp Bloch caps and a one-qubit reduction | [Result 119](../RESULTS.md#result-119) |
| Thermal graph states | A lower bound for independent filters | [Result 120](../RESULTS.md#result-120) |
| Thermal graph states | Complete bipartite graphs minus a matching | [Result 121](../RESULTS.md#result-121) |
| Thermal graph states | A rank obstruction to adaptive auxiliary edges | [Result 122](../RESULTS.md#result-122) |
| Thermal graph states | Full separability on dense graphs of small discrepancy | [Result 123](../RESULTS.md#result-123) |
| Thermal graph states | Exceptional sites in a random background | [Result 124](../RESULTS.md#result-124) |
| Thermal graph states | Eliminating ordinary sites before the exceptions | [Result 125](../RESULTS.md#result-125) |
| Thermal graph states | Arbitrary exceptions on one colour | [Result 126](../RESULTS.md#result-126) |
| Thermal graph states | When neither colour works as the marked set | [Result 127](../RESULTS.md#result-127) |
| Thermal graph states | A coherence budget independent of the surrounding graph | [Result 128](../RESULTS.md#result-128) |
| Thermal graph states | Matching both orientations with three tilted axes | [Result 129](../RESULTS.md#result-129) |
| Thermal graph states | The exact price of closing a cycle | [Result 130](../RESULTS.md#result-130) |
| Thermal graph states | Keeping the price when replacing other edges | [Result 131](../RESULTS.md#result-131) |
| Thermal graph states | Replacing a two-edge path by a graph | [Result 132](../RESULTS.md#result-132) |
| Thermal graph states | Forgetting the order at a boundary | [Result 133](../RESULTS.md#result-133) |
| Thermal graph states | Which edges did the selection miss? | [Result 134](../RESULTS.md#result-134) |
| Thermal graph states | What a counterexample must reveal | [Result 135](../RESULTS.md#result-135) |
| Thermal graph states | Any number of disjoint missed edges | [Result 136](../RESULTS.md#result-136) |
| Thermal graph states | When the missed edges share endpoints | [Result 137](../RESULTS.md#result-137) |
| Thermal graph states | Long paths on an arbitrary bipartite graph | [Result 138](../RESULTS.md#result-138) |
| Thermal graph states | Keeping a spanning forest intact | [Result 139](../RESULTS.md#result-139) |
| Thermal graph states | Changing the simplex on the original graph | [Result 140](../RESULTS.md#result-140) |
| Thermal graph states | When all the weights must return to one | [Result 141](../RESULTS.md#result-141) |
| Thermal graph states | How many simplex vertices must be prepared together? | [Result 142](../RESULTS.md#result-142) |
| Thermal graph states | The optimal shortcut for a whole path | [Result 143](../RESULTS.md#result-143) |
| Thermal graph states | Keeping every edge of the core | [Result 144](../RESULTS.md#result-144) |
| Thermal graph states | Comparing two attachments in every exterior | [Result 145](../RESULTS.md#result-145) |
| Thermal graph states | Why a product basis has to adapt | [Result 146](../RESULTS.md#result-146) |
| Thermal graph states | Two vertices that never meet | [Result 147](../RESULTS.md#result-147) |
| Thermal graph states | Reconnecting paths after deleting a cycle vertex | [Result 148](../RESULTS.md#result-148) |
| Thermal graph states | Two marked vertices and a hub of arbitrary degree | [Result 149](../RESULTS.md#result-149) |
| Thermal graph states | Four marks, two hubs and three families of paths | [Result 150](../RESULTS.md#result-150) |
| Thermal graph states | A fourth index and three hubs | [Result 151](../RESULTS.md#result-151) |
| Thermal graph states | Removing one-colour terms from the zero pattern | [Result 152](../RESULTS.md#result-152) |
| Thermal graph states | Superadditivity of squared eigenvalue gains | [Result 153](../RESULTS.md#result-153) |
| Thermal graph states | Eight qubits that separate across every cut | [Result 154](../RESULTS.md#result-154) |
| Thermal graph states | How restoring a vertex pays for a split | [Result 155](../RESULTS.md#result-155) |
| Thermal graph states | Independent coins for singleton parts | [Result 156](../RESULTS.md#result-156) |
| Thermal graph states | Removing odd groups from a parity kernel | [Result 157](../RESULTS.md#result-157) |
| Thermal graph states | Sharing mixed coefficients on four terminals | [Result 158](../RESULTS.md#result-158) |
| Thermal graph states | A stabilizer retains its bias after distant measurements | [Result 159](../RESULTS.md#result-159) |
| Thermal graph states | One sign stays biased, several can count solutions | [Result 160](../RESULTS.md#result-160) |
| Thermal graph states | Splitting one generator into two in the zero replica | [Result 161](../RESULTS.md#result-161) |
| Thermal graph states | The cost of a common contact | [Result 162](../RESULTS.md#result-162) |
| Thermal graph states | Changing one connected component at a time | [Result 163](../RESULTS.md#result-163) |
| Thermal graph states | One worst choice of signs for many components | [Result 164](../RESULTS.md#result-164) |
| Thermal graph states | Packing even cuts before preparing the state | [Result 165](../RESULTS.md#result-165) |
| Thermal graph states | Two incompatible ways to split a seven-site selection | [Result 166](../RESULTS.md#result-166) |
| Thermal graph states | Three ways to finish the split | [Result 167](../RESULTS.md#result-167) |
| Thermal graph states | Two marked twins in an arbitrary graph | [Result 168](../RESULTS.md#result-168) |
| Thermal graph states | One merge for a whole set of sites | [Result 169](../RESULTS.md#result-169) |
| Thermal graph states | Every pattern on an incidence graph with one extra site | [Result 170](../RESULTS.md#result-170) |
| Thermal graph states | A sharp sign comparison for every pattern | [Result 171](../RESULTS.md#result-171) |
| Thermal graph states | Charging a parity of sites | [Result 172](../RESULTS.md#result-172) |
| Thermal graph states | One preparation for every root | [Result 173](../RESULTS.md#result-173) |
| Thermal graph states | Preserving the cost at a shared vertex | [Result 174](../RESULTS.md#result-174) |
| Thermal graph states | One preparation for overlapping cycles | [Result 175](../RESULTS.md#result-175) |
| Thermal graph states | From a triangular expansion to all root comparisons | [Result 176](../RESULTS.md#result-176) |
| Thermal graph states | Separating two sets of contacts | [Result 177](../RESULTS.md#result-177) |
| Thermal graph states | Removing tags across arbitrary paths | [Result 178](../RESULTS.md#result-178) |
| Thermal graph states | Keeping just one colour whole | [Result 179](../RESULTS.md#result-179) |
| Thermal graph states | Splitting a root by its selected neighbours | [Result 180](../RESULTS.md#result-180) |
| Thermal graph states | Positive grouped weights can still require entanglement | [Result 181](../RESULTS.md#result-181) |
| Thermal graph states | A single eigenvalue tests each restriction after splitting | [Result 182](../RESULTS.md#result-182) |
| Thermal graph states | When two centres cancel at an old site | [Result 183](../RESULTS.md#result-183) |
| Thermal graph states | Which first layers can be prepared separately? | [Result 184](../RESULTS.md#result-184) |
| Thermal graph states | How much of the first layer can we remove? | [Result 185](../RESULTS.md#result-185) |
| Thermal graph states | Three exact thresholds on a tree | [Result 186](../RESULTS.md#result-186) |
| Thermal graph states | Three thresholds for isolating a thermal centre | [Result 187](../RESULTS.md#result-187) |
| Thermal graph states | When do Pauli axes suffice for a separable graph state? | [Result 188](../RESULTS.md#result-188) |
| Thermal graph states | Every bipartite graph through thirteen sites | [Result 189](../RESULTS.md#result-189) |
| Thermal graph states | Keeping both ends of every edge in a matching separate | [Result 190](../RESULTS.md#result-190) |
| Thermal graph states | When does the extension from an arbitrary slice work? | [Result 191](../RESULTS.md#result-191) |
| Thermal graph states | Compressing a joint party and separating three arbitrary sites | [Result 192](../RESULTS.md#result-192) |
| Thermal graph states | Compressing the joint party to one qubit per control | [Result 193](../RESULTS.md#result-193) |
| Thermal graph states | Four individual qubits and one joint party | [Result 194](../RESULTS.md#result-194) |
| Thermal graph states | Which auxiliary neighbourhoods can convex mixing remove? | [Result 195](../RESULTS.md#result-195) |
| Thermal graph states | One neighbourhood forces the entire Bell table | [Result 196](../RESULTS.md#result-196) |
| Thermal graph states | How many copies can detect a failure of full separability? | [Result 197](../RESULTS.md#result-197) |
| Thermal graph states | Which local Bloch magnitudes can stay fixed? | [Result 198](../RESULTS.md#result-198) |
| Thermal graph states | Relative accuracy for full separability at fixed binary rank | [Result 199](../RESULTS.md#result-199) |
| Thermal graph states | Full separability at binary rank three and beyond | [Result 200](../RESULTS.md#result-200) |
| Thermal graph states | Simultaneous substitution with overlapping neighbourhoods | [Result 201](../RESULTS.md#result-201) |
| Thermal graph states | Full separability through binary rank four | [Result 202](../RESULTS.md#result-202) |
| Thermal graph states | After averaging, all interpolation remainders pass every partial transpose | [Result 203](../RESULTS.md#result-203) |
| Thermal graph states | A bad preparation of a good state | [Result 204](../RESULTS.md#result-204) |
| Thermal graph states | Copying a vertex of unbounded degree | [Result 205](../RESULTS.md#result-205) |
| Thermal graph states | Incidence graphs with repeated exceptional neighbourhoods | [Result 206](../RESULTS.md#result-206) |
| Thermal graph states | Copying both ends of an edge | [Result 207](../RESULTS.md#result-207) |
| Thermal graph states | Five neighbour types suffice for copying | [Result 208](../RESULTS.md#result-208) |
| Thermal graph states | The squarefree simplex through binary rank three | [Result 209](../RESULTS.md#result-209) |
| Thermal graph states | Copying with six neighbour types or local rank four | [Result 210](../RESULTS.md#result-210) |
| Thermal graph states | Correlated errors after copying both ends of an edge | [Result 211](../RESULTS.md#result-211) |
| Thermal graph states | Can a distant graph change a separability threshold? | [Result 212](../RESULTS.md#result-212) |
| Thermal graph states | What five stabilizer generators can see | [Result 213](../RESULTS.md#result-213) |
| Thermal graph states | Full separability under repetition with several shared qubits | [Result 214](../RESULTS.md#result-214) |
| Thermal graph states | Three sign changes allow thermal mixtures and four can fail | [Result 215](../RESULTS.md#result-215) |
| Thermal graph states | Exponentially many local settings on a noisy tree | [Result 216](../RESULTS.md#result-216) |
| Thermal graph states | Cancellation among the contacts of shared qubits | [Result 217](../RESULTS.md#result-217) |
| Thermal graph states | Dominating sets count Pauli settings on forests | [Result 218](../RESULTS.md#result-218) |
| Thermal graph states | Arbitrary local bases on a noisy path | [Result 219](../RESULTS.md#result-219) |
| Thermal graph states | A connected zero-sum test for shared qubits | [Result 220](../RESULTS.md#result-220) |
| Thermal graph states | Testing exclusive contacts by components | [Result 221](../RESULTS.md#result-221) |
| Thermal graph states | Leading constants for repeated backgrounds | [Result 222](../RESULTS.md#result-222) |
| Thermal graph states | Exactness after finitely many repetitions | [Result 223](../RESULTS.md#result-223) |
| Thermal graph states | A coherent common neighbour | [Result 224](../RESULTS.md#result-224) |
| Thermal graph states | A nearly noiseless site of arbitrary degree | [Result 225](../RESULTS.md#result-225) |
| Quantum correlations | Full equatorial correlations at zero fidelity | [Result 226](../RESULTS.md#result-226) |
| Quantum correlations | A certified ball of correlations | [Result 227](../RESULTS.md#result-227) |
| Quantum correlations | The sharp equatorial radius for graph states | [Result 228](../RESULTS.md#result-228) |
| Quantum correlations | Zero fidelity and spanning-tree parity | [Result 229](../RESULTS.md#result-229) |
| Equilibrium summaries | Preserving all visible equilibria with the fewest hidden vertices | [Result 25](../RESULTS.md#result-25) |
| Nonlinear interfaces | Single-port tests, direct graph representations and the hidden product lattice | [Result 24](../RESULTS.md#result-24) |
| Weighted migration | Cheapest changed returns and summary size under gluing | [Result 23](../RESULTS.md#result-23) |
| Holonomy generation | Every fixed point on chain fibers is generated by lower data and its values on tight closed walks, and rebuilt from them in as many Bellman rounds as there are edges; the general statement needs neither completeness nor a total order; joins of fixed points are fixed points; uniqueness needs the holonomies of simple cycles only; finitely many edges, chains and, for uniqueness, completeness cannot be dropped | Lean ([`HolonomyGeneration`](../Maths/Multitubes/HolonomyGeneration.lean), [`Examples`](../Maths/Multitubes/Examples.lean)) |
| Feasibility on the real line | For continuous nondecreasing maps with explicit rational affine pieces, a breakpoint search finds a rational section selecting compatible residue components, or decides infeasibility | [result 17](../RESULTS.md#result-17), [breakpoint algorithm](Networks/algorithms/piecewise-affine-feasibility.md) |
| Filtered closure | Weight-filtered path closure, graded Bellman equation, generator criterion, acceptance bounds | Lean ([`FilteredClosure`](../Maths/Multitubes/FilteredClosure.lean), [`CheapestWitness`](../Maths/Multitubes/CheapestWitness.lean), [`WeightedSeeds`](../Maths/Multitubes/WeightedSeeds.lean)); applied in [result 9](../RESULTS.md#result-9) |
| Sparse certificate envelopes | [Exact tolerance curves for simultaneous affine changes](CellularSheaves/algorithms/tolerance-curve.md) ([result 15](../RESULTS.md#result-15)) |
| Single crossing | Running composites cross at most once: concave maps, and monotone 1-Lipschitz maps (two-sided clamps with slope at most one) | [result 15](../RESULTS.md#result-15) ([`ConcaveCrossing`](../Maths/Recursion/ConcaveCrossing.lean), [`ConcaveWindow`](../Maths/Recursion/ConcaveWindow.lean), [`NonexpansiveCrossing`](../Maths/Recursion/NonexpansiveCrossing.lean)) |
| Concave uniqueness | Finite fixed points of max-coupled and min-max concave networks are unique under cyclewise hypotheses; saddle point, dual generation | Lean ([`ConcaveBellman`](../Maths/Networks/ConcaveBellman.lean), [`MinMaxBellman`](../Maths/Networks/MinMaxBellman.lean), [`MinMaxDuality`](../Maths/Networks/MinMaxDuality.lean)) |
| Lasso formula | A finite fixed point is the greatest lasso value (a floor or a simple cycle's fixed point carried along a walk), under positivity at 0 or contraction on simple cycles | Lean ([`LassoFormula`](../Maths/Networks/LassoFormula.lean)) |
| Strategy iteration | Evaluation above the current iterate; monotone, bounded by the least fixed point, stops exactly there; terminates under uniqueness | Lean ([`StrategyIteration`](../Maths/Recursion/StrategyIteration.lean), [`MaxStrategyIteration`](../Maths/Networks/StrategyIteration/MaxStrategyIteration.lean)); structural bounds for Howard's two-case rule, Howard on discounted problems as strategy iteration, and the exponential runs from the all-floor start, one-player and nested: [result 7](../RESULTS.md#result-7) ([`HowardIteration`](../Maths/Networks/StrategyIteration/HowardIteration.lean), [`HowardBounds`](../Maths/Networks/StrategyIteration/HowardBounds.lean), [`DiscountedStrategyIteration`](../Maths/Networks/StrategyIteration/DiscountedStrategyIteration.lean), [Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md)) |
| Fixed-point lattice | Raised majorants are join-prime and generate; fixed points are order-isomorphic to downsets of generators | [result 11](../RESULTS.md#result-11) ([`MobiusFixedLevels`](../Maths/Networks/MobiusFixedLevels.lean), [`MobiusFixedLattice`](../Maths/Networks/MobiusFixedLattice.lean)) |
| Selection | A finite fixed point without activating closed walks in its zero set is the greatest finite fixed point; the multiplier at a positive concave fixed point is at most `1 − h(0)/p`, with equality `1` only for the identity | [result 10](../RESULTS.md#result-10), with stability, exponential stability and global attraction ([`ConcaveSelection`](../Maths/Networks/ConcaveSelection.lean), [`ConcaveMultiplier`](../Maths/Recursion/ConcaveMultiplier.lean), [`MobiusSelection`](../Maths/Networks/MobiusSelection.lean), [`ConcaveDynamics`](../Maths/Networks/ConcaveDynamics.lean), [`Linearization`](../Maths/Networks/Linearization.lean), [`ConcaveLinearization`](../Maths/Networks/ConcaveLinearization.lean)); with top values, selection of the activated fixed point and stability of top values: [result 12](../RESULTS.md#result-12) ([`MobiusTopValues`](../Maths/Networks/MobiusTopValues.lean), [`MobiusActivated`](../Maths/Networks/MobiusActivated.lean)) |
| One-sided germs | Lexicographic jets decide one-sided order; the germ of a finite maximum; chain rule to order `k`; graph-level germs | [result 13](../RESULTS.md#result-13), one-player part ([`OneSidedGerm`](../Maths/Recursion/OneSidedGerm.lean), [`GermComposition`](../Maths/Recursion/GermComposition.lean), [`ParametricGerm`](../Maths/Networks/ParametricGerm.lean)) |
| Germs of equilibria | Order-by-order contracting systems on tight options (max-only and two-player) | [result 13](../RESULTS.md#result-13), with the fields of the coefficients and the rounding from mean-payoff games ([`MinMaxGerm`](../Maths/Networks/MinMaxGerm.lean), [`MinMaxGermHigher`](../Maths/Networks/MinMaxGermHigher.lean), [`MinMaxLeastFixedPoint`](../Maths/Networks/MinMaxLeastFixedPoint.lean), [`MinMaxStrategyGerm`](../Maths/Networks/MinMaxStrategyGerm.lean)) |
| Strongly polynomial algorithm | Residual oracle and parametric search; families; the structural line | [result 2](../RESULTS.md#result-2); the families and the structural line: [result 3](../RESULTS.md#result-3) |

## Algorithms by result

| Result | Algorithms |
| --- | --- |
| Holonomy generation, lattice | [all fixed points of Möbius networks](Networks/algorithms/mobius-fixed-levels.md), [operating points at a level](AffineOperatingPoints/algorithms/counting-operating-points.md), [trust states](WebOfTrust/algorithms/trust-states.md), [least radius certificates](SwitchedHybridControl/algorithms/least-radius.md) |
| Concave uniqueness, strategy iteration | [max-coupled Möbius networks](Networks/algorithms/max-coupled-networks.md), [min-max networks](Networks/algorithms/min-max-networks.md), [design against switching](SwitchedHybridControl/algorithms/design-switching.md) |
| Strongly polynomial | [strongly polynomial networks](Networks/algorithms/strongly-polynomial-networks.md), [families](Networks/algorithms/piecewise-linear-networks.md), [exact intervals](ProgramSemantics/algorithms/exact-intervals.md), [least radius](SwitchedHybridControl/algorithms/least-radius.md), [multilayer optics](MultilayerOptics/algorithms/reflectance-bounds.md) |
| Selection | [stable equilibrium](Networks/algorithms/stable-equilibrium.md), [concave selection](Networks/algorithms/concave-selection.md), [trust states](WebOfTrust/algorithms/trust-states.md) |
| Germs | [parametric germs](SwitchedHybridControl/algorithms/parametric-germs.md), [equilibrium sensitivity](Networks/algorithms/equilibrium-sensitivity.md), [min-max sensitivity](Networks/algorithms/minmax-sensitivity.md), [radius germs](SwitchedHybridControl/algorithms/radius-germs.md), [trust states](WebOfTrust/algorithms/trust-states.md) |
| Partial observations | [Equilibria](Networks/algorithms/finite-observations.md) and [periodic trajectories](Networks/algorithms/periodic-observations.md) |
| Minimum network replacement | [Equilibrium summaries and the chain cover algorithm](Networks/algorithms/boundary-equilibria.md) |
| Port requests and feedback | [Nonlinear network replacement](Networks/algorithms/boundary-closure.md) |
| Weighted port observations | [Cheapest changed returns](DataMigration/algorithms/weighted-boundary.md) |
| Observable port reachability | [Result 19](../RESULTS.md#result-19) and [orbit algorithms](DataMigration/algorithms/boundary-orbits.md#computing-with-the-interface) |
| Rooted exact sections | [Crystallographic extinction from return phases](Crystallography/), [shortest conflicting automaton runs](Automata/algorithms/) and [fixed-length recovery from return orbits](Automata/README.md#how-much-hidden-state-can-closed-walks-reveal) ([result 18](../RESULTS.md#result-18)) |
| Least lax majorant between bounds | [Binary privacy promises](DifferentialPrivacy/algorithms/binary-privacy.md) |
| Additive residual and cycle mean | [Minimax interval tuning](MusicalTuning/algorithms/README.md) |
| Filtered closure | [cheapest distinguishing words](CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md), [quantum report sensitivity](../RESULTS.md#result-16), cheapest exciting switching sequence ([switched control](SwitchedHybridControl/algorithms/README.md)) |
| Single crossing | [concave windows](ObstacleProblems/algorithms/concave-windows.md), [storage windows](ObstacleProblems/algorithms/storage-windows.md), [scalar filter deadlines](RiccatiFiltering/algorithms/README.md) |
| Calendars and envelopes | [max-affine calendars](DiscreteEventSystems/algorithms/max-affine-calendars.md), [outage budgets](DiscreteEventSystems/algorithms/outage-budgets.md) |
| Lower bounds | [Howard iterations](DiscreteEventSystems/algorithms/howard-iterations.md), [mean-payoff encoding](Networks/algorithms/min-max-networks.md) |

## Algorithmic opportunities

- **Color directly from a rooted join tree.** Suppose every edge has at least two vertices and
  each child contains a vertex outside its parent. Running intersection makes that vertex fresh
  when the child is visited. Retain assigned colors, color all but one fresh vertex arbitrarily,
  and give the last one the opposite color of another vertex in the edge. This extends any
  nonmonochromatic root coloring in one traversal, linear in total incidences given the tree
  (plus isolated vertices). The extra hypothesis matters for succinct constraints. Adding the
  full vertex set as a central hyperedge to any simple graph with an edge gives a star join tree and
  preserves exactly its proper colorings. A triangle already defeats unconditional two-coloring.
  [Local coloring extension](../Maths/Graph/Hypergraph.lean) ·
  [Join-tree extension](../Maths/Multitubes/Hypergraph/JoinTree.lean)
- **Answer repeated floor changes under one cap.** The retuning solver computes a backward
  bound vector and returns one coordinate. Under its positive-floor and feasible-cap hypotheses,
  the full vector decides simultaneous floor increases by componentwise comparison. Keeping it
  would let multiple queries share one relaxation. Candidate edges into distinct targets can
  interact and require a separate test.
  [Entry bounds](../Maths/Networks/EdgeRetuning.lean) ·
  [Current solver](Networks/algorithms/edge_retuning.py)

## Transfer across the application packages

R1 generation and lattice · R2 lasso formula and germs · R3 selection · R4 strongly polynomial ·
R5 two players · R6 strategy-iteration lower bound · R7 filtered closure · R8 parametric germs ·
R9 single-crossing windows · R10 calendars. **A** applied (an algorithm uses it on the package's
maps, whether it lives in the package or in another dossier, as the [network algorithms](Networks/)
and the outage budgets do),
**T** transfers (applies, not yet implemented), **C** transfers with a caveat, **—** does not apply,
and **·** marks a transfer that has not been assessed.
The automata and crystallography dossiers apply rooted exact sections. Binary privacy uses
least majorants and musical tuning uses additive residuals.

| Package | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 |
|---|---|---|---|---|---|---|---|---|---|---|
| AffineOperatingPoints | A | C | — | C | — | — | — | C | — | — |
| Automata | — | — | — | — | — | — | — | — | — | — |
| CellularSheaves | — | — | — | — | — | — | — | C | — | — |
| CoalgebraicRefinement | — | — | — | — | — | — | A | — | — | — |
| ConicFinance | — | — | — | — | — | — | — | — | — | — |
| DataMigration | — | — | — | — | — | — | C | — | — | — |
| DiscreteEventSystems | A | C | — | C | C | A | — | T | C | A |
| FormalConceptAnalysis | — | — | — | — | — | — | C | — | — | — |
| GamesModelChecking | C | C | — | — | T | C | C | — | — | — |
| MathematicalMorphology | — | — | — | C | — | — | C | — | — | — |
| MonotoneCoDesign | C | C | — | C | C | — | C | C | — | — |
| MultilayerOptics | · | A | · | A | — | · | · | · | · | · |
| ObstacleProblems | — | C | — | C | C | — | — | C | A | C |
| PersistenceModules | — | — | — | — | — | — | T | — | — | — |
| ProgramSemantics | C | C | — | A | C | T | T | C | — | — |
| QuantitativeRelations | — | — | — | C | — | — | C | T | — | — |
| QuantumChannels | — | — | — | — | — | — | A | — | — | — |
| ResourceTheories | — | — | — | — | — | — | C | — | — | — |
| RiccatiFiltering | A | A | A | A | A | A | — | A | A | A |
| StochasticProcesses | — | — | — | — | — | C | T | — | — | — |
| SwitchedHybridControl | A | A | — | A | A | C | A | A | C | C |
| WebOfTrust | A | A | A | C | C | — | T | T | — | C |

Why a cell is **—**, in almost every case: fibers that are not chains (sets, vector spaces, the
Löwner order, relations); inputs that combine by sums (expectations, Minkowski sums, co-design
resource sums, reservoir inflows), which no residual oracle handles; maps that are not
subhomogeneous (negative shifts on expanding loops, withdrawal floors `max(0, x − d)`); or the
absence of a second player.

## Corrections found while transferring

- With top values (bounded coordinates) the stable state is the least fixed point joined with every
  activation generator, possibly at the top; it is the greatest finite fixed point only when no
  activation reaches the top ([trust states](WebOfTrust/algorithms/trust-states.md)).
- A closed walk of gain exactly one in the zero set is stable, with decay like `1/t`, not
  degenerate; exponential stability for gains below one needs maps Hölder at 0, and global
  attraction needs a positive start on every activation component
  ([concave selection](Networks/algorithms/concave-selection.md)).
- Germs of two-player equilibria need tight cycles to contract; the uniqueness hypothesis alone
  admits a degenerate cycle where the equilibrium is `|θ|`
  ([min-max sensitivity](Networks/algorithms/minmax-sensitivity.md)).
- Interval guards as edge clamps are sound but not exact; liveness rounds restore the least fixed
  point ([exact intervals](ProgramSemantics/algorithms/exact-intervals.md)).
- Single crossing for storage logs needs slope at most one, not concavity; additive cap profiles
  always work, ratio profiles need an extra condition
  ([storage windows](ObstacleProblems/algorithms/storage-windows.md)).
