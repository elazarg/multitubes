# Terminology

The canonical vocabulary of the library. Docstrings, comments, and the README use these terms
and avoid the ones marked *not*. When a domain or a classical source uses another name, a
docstring may mention it once as a gloss ("also called …") without adopting it. The `## Tags`
section of each module lists such names as search keywords, and the index at the end of this
file maps them to the canonical term and the module that develops it.

## Graphs and walks

| Term | Meaning | Not |
| --- | --- | --- |
| directed multigraph | An `EdgeGraph`: edges are objects with a `source` and a `target`, so parallel edges stay distinct. | digraph (mathlib's `Digraph` has no parallel edges), edge graph |
| vertex, edge | The objects of the graph. | node, arc, transition, state |
| source, target | The endpoints of an edge. | head, tail |
| `start`, `finish` | Binder names for the endpoints of a walk. | `source`, `target` as vertex binders |
| walk | A typed finite sequence of composable edges, `G.Walk start finish`. | route; path (see below) |
| path | Only in the fixed phrases *path category*, *path functor*, *path closure*, *path independence*, *path consistency*. Never a vertex-simple walk. | |
| closed walk | A walk whose endpoints agree. Its common endpoint is its *base*. | loop, circuit, cycle (in prose) |
| cycle | In prose, only in *simple cycle*, *cycle mean*, and named results such as the Kolmogorov cycle criterion. In identifiers (`HasTrivialCycleLabels`, `HasZeroCycleSums`, …) it means an arbitrary closed walk; see the implementation notes of `Maths/Graph/EdgeGraph.lean`. | |
| simple cycle | A closed walk with no proper closed subwalk, `IsSimpleCycle`. | simple circuit |
| loop | A one-edge closed walk. | a closed walk of any length |
| circuit | Only the matroid sense: a minimal dependent set, as in `IsPositiveCircuit`. | |
| trail | A walk with pairwise distinct edges. | |
| return walk | A walk back from the target of a walk, or of an edge, to its start. | return map |
| base, root | `base`: the base of a closed walk or a basepoint. A root is a base reaching every vertex (`RootReaches`). | |
| strongly connected | Every vertex reaches every other (`EdgeGraph.IsStronglyConnected`, matching mathlib's `Quiver.IsStronglyConnected`); `LinkedTo` is mutual reachability of two vertices. | recurrent |
| weakly connected | Connected after forgetting edge directions, as for circulation supports. | connected, when the weak sense is meant |

## Transports

| Term | Meaning | Not |
| --- | --- | --- |
| fiber | The type `Fiber v` carried by a vertex. *State space* may gloss it once. | fibre, carrier, value type |
| transport | The structure `Transport G Fiber`: an edge map for every edge, read as *a transport on `G`*, like an action. As a verb, *transports a point along a walk*. | path action, operator-labelled quiver |
| edge map | `T.edgeMap e : Fiber (source e) → Fiber (target e)`. | |
| walk map | `T.walkMap w`, the chronological composite of the edge maps along `w`. | walk transport, return map |
| holonomy | The walk map of a closed walk. With monoid labels it is the *cycle label*, and with additive data the *cycle sum*. Monodromy appears only for graphs of elements. | |
| operator-labelled transition graph | Informal name for a graph together with a transport. | |
| function-labelled, relation-labelled | Transports whose edges carry functions, or relations (`RelationTransport`, with `edgeRelation` and `walkRelation`). | map-labelled, operator-valued, relation-valued |
| family | A choice `x : ∀ v, Fiber v` of one value per vertex, before any condition is imposed; a *candidate* when it is tested against a condition. | section, for an arbitrary family |
| section | A family with `T.edgeMap e (x s) = x t` on every edge (`IsSection`). Unqualified, it always means exact. | |
| rooted section | A section with a prescribed value at a root (`IsRootedSection`, `rootedSection`). | section with base |
| flat | Trivial holonomy (`HasTrivialHolonomy`, `HasTrivialCycleLabels`, `IsFlatAt`). | integrable, consistent |
| balanced | The gain-graph name for flat, used only in the Zaslavsky files (Switching, Frustration, Symmetric). Elsewhere it keeps its own meaning: in-degree equals out-degree for circulations, and balanced certificates. | |
| label | Monoid-valued edge data `E → M`, with walk label `walkLabel`. | |
| weight | Additive edge data `E → A`. | `w`, cost, length |
| charge | Group-valued edge data whose walk sums measure circulation imbalance (Graph layer). | |
| gain | In the Zaslavsky files, a unit-valued label. In *gain flow* and *generalized flow*, the factor by which a branch scales the flow it carries, which is the slope of that branch. | gain for the slope of a label |
| potential | A vertex function that is an additive lax section (`IsPotential`), or an exact one when said (`basePotential`). A *unit potential* is a multiplicative exact one. | |
| gauge | A positive vertex scaling of slopes (`IsContractiveGauge`, `IsNonexpansiveGauge`). *Gauge transformation* in Switching is the standard name for a fiberwise isomorphism and is unrelated. | contraction gauge |

## Ordered and mixed constraints

| Term | Meaning | Not |
| --- | --- | --- |
| lax section | `T.edgeMap e (x s) ≤ x t` on every edge. Equivalently a pre-fixed point `incomingSup x ≤ x`; also a superharmonic family, a subeigenvector in max-plus, or an inductive invariant. | subsolution, supersolution, pre-invariant |
| oplax section | `x t ≤ T.edgeMap e (x s)` on every edge; a post-fixed point `x ≤ incomingInf x`. | supersolution, post-invariant |
| pre-fixed point, post-fixed point | `f a ≤ a` and `a ≤ f a`, as in mathlib. | sub-fixed point |
| mode | The per-edge choice `EdgeMode`: `lax`, `exact`, or `oplax`. A *mixed section* satisfies each edge's mode. | polarity |
| lower adjoint, upper adjoint | The two sides of a `GaloisConnection`, as in mathlib. Relative to a relation, `IsLowerAdjointFor` is the map that reverses an oplax constraint. | residual, left adjoint, right adjoint |
| backward transport, backward relaxation | The transport on the reverse graph whose edge maps are the upper adjoints of the edge maps (`Transport.backward`), and its rounds `U ↦ U ⊓ incomingInf U` started from a level at one vertex and `⊤` elsewhere (`backwardRelax`, `backwardRelaxation`); they decide whether the least lax majorant at that vertex lies below the level. | residual transport, residual relaxation |
| positivity-closed set | A set of vertices containing those with positive lower data or entered by an edge positive at `0`, and closed under edges not identically zero (`IsPositivityClosed`); the least one is the support of the least lax majorant, and the *induced transport* on it (`Transport.induce`, `inducedLower`) has the same least lax majorant there. | |
| laxification | The graph and transport that turn a mixed section into an all-lax one. | adjoint reversal, as a name for the construction |
| path closure | The join over all walks of transported lower data (`pathClosure`, `maxIncomingWeight`). | path envelope |
| least lax majorant | The least lax section above given lower data (`leastLaxMajorant`). | |
| Bellman operator | `lower ⊔ incomingSup` (`bellman`). | |
| tight edge | An edge whose edge map carries the source value of a family exactly to its target value (`IsTightAt`). A *tight closed walk* has only tight edges; its base is a tight cycle vertex (`IsTightCycleVertex`). | critical edge, outside the critical graph of a cycle mean |
| filtered closure | The join of transported lower data over walks of weight at most a bound (`filteredClosure`); its lax-section form uses the *graded transport* (`graded`). | cost closure |
| accepted generator | A weighted fiber element whose joins (`generatorJoin`) compute the filtered closure under the generator criterion. | |
| witness | A walk along which a seed vector of a subspace transport is carried outside the kernel of a functional (`exists_witness_iff_not_filteredClosure_le_ker`); its weight is the walk's total weight. The *subspace transport* of a linear transport has edge maps `Submodule.map`. | distinguishing walk (keep *distinguishing word* for automata) |
| weighted lower data, entry weight | Lower data graded by the weight at which it enters (`lower : ∀ v, ℕ → Fiber v`); the *weighted filtered closure* (`weightedFilteredClosure`) joins `lower start entry` over walks whose weight plus `entry` is at most the bound. *Weighted seeds* pair a seed vector with its entry weight (`seedSpans`), and a witness then weighs the entry weight plus the walk weight. | seed cost, initial distance (gloss only) |
| min-max Bellman operator | `lower ⊔ incomingSup` at maximizing vertices and `upper ⊓ incomingInf` at minimizing vertices (`minMaxBellman`); a deterministic min-max function. | |
| maximizing vertex, minimizing vertex | The two classes of the vertex partition `isMax` of a min-max Bellman operator. | Max node, Min node |
| upper data | The data met at minimizing vertices, dual to lower data. | ceiling, cap (cap stays the affine clamp) |
| option | The upper data or one incoming edge at a minimizing vertex (`minOptionValue`). | |
| strategy of the minimizer | A choice of option at every vertex (`MinStrategy`); it induces the *strategy operator* `strategyBellman`, the Bellman operator of the edge subgraph `strategyEdges` with lower data `strategyLower`. | policy |
| tight strategy | A strategy whose options attain the min-max operator at a family (`IsTightStrategy`). | optimal strategy, unless shown so |
| strategy of the maximizer | A choice of option (lower data or one incoming edge) at every vertex (`MaxStrategy`); it induces the strategy operator `maxStrategyBellman`, the Bellman operator of the edge subgraph `maxStrategyEdges` with lower data `maxStrategyLower`. A *tight* strategy of the maximizer attains the Bellman operator at a family (`IsTightMaxStrategy`). | policy, greedy policy |
| value of a strategy above a family | The least fixed point of a strategy operator above a family (`maxStrategyValue`; abstractly `StrategyIteration.lfpAbove`). | policy evaluation, policy value |
| strategy iteration | Alternating choice of a strategy tight at the current iterate with evaluation of that strategy above the current iterate (`StrategyIteration.iterate`, `maxStrategyIterate`, `maxStrategyMinMaxIterate`). | policy iteration (gloss only) |
| raised majorant | The least lax majorant of lower data raised at one vertex `b` to `p` (`leastLaxMajorant (lower ⊔ Function.update ⊥ b p)`): the least lax section with value at least `p` at `b`, a Bellman fixed point when `p` is a post-fixed point of a nonempty holonomy at `b`, and join-prime among pre-fixed points on chains. | generator (unqualified) |
| dormant closed walk | A closed walk whose holonomy fixes `0` (walk label with upper right entry `0`) and has a positive fixed point; a Bellman fixed point above the least one activates one where the least fixed point vanishes (`exists_dormant_of_lt`). | extinct cycle |
| tight raised majorants | The raised majorants `G_b(y b)` at tight cycle vertices of fixed points `y` with `y b` above the least fixed point (`tightRaisedMajorants`); exactly the join-irreducible fixed points. Of three kinds: a *top generator* `G_b(∞)`, an *activation generator* (the least fixed point positive at a vertex), and points of a *ray*, the strictly increasing family `p ↦ G_b(p)` of fixed points along a closed walk with scalar walk label. | generators (unqualified), saturation generator, continuum branch |
| lasso value | Lower data at the start of a walk visiting pairwise distinct vertices, transported along it, or a fixed point other than `⊤` of the holonomy of a simple cycle at the start of such a walk, transported along it (`lassoValues`). The *lasso formula*: a finite Bellman fixed point of a concave transport whose simple-cycle holonomies are positive at `0` is the greatest lasso value (`isGreatest_lassoValues`), and also when every simple-cycle holonomy is positive at `0` or contracting (`isGreatest_lassoValues_of_forall_lt`). | path value |
| activating closed walk | For a family `y` and a concave transport: a closed walk in the zero set of `y` whose real holonomy has a positive fixed point `p` and is not the identity on `[0, p]`; for Möbius labels, the matrix condition `P 0 1 = 0`, `P 1 0 > 0`, `P 0 0 > P 1 1`. A finite fixed point without one, and without identity holonomies on tight closed walks, is the greatest finite fixed point (`isGreatest_of_eqOn_id`, `isGreatest_of_zeroSet`). | growth cycle, invading cycle |
| activated fixed point | The least fixed point joined with every activation generator, finite or not; in bounded coordinates it is the stable state and may take top values (certainty). | |
| activation generator | The infimum of the Bellman pre-fixed points positive at a vertex (`activationGenerator`); when a closed walk there has a real holonomy rising above the identity, it is the least such pre-fixed point, a fixed point, and the raised majorant for every seed up to its value. | generator (unqualified), growth generator |
| slope at zero | For a map `f` of `[0, ∞)`, the supremum of `f s / s` over `s > 0` (`ConcaveCrossing.slopeAtZero`); for a concave map fixing `0`, its right slope at `0`. Slopes at zero at most `1` on the closed walks in the zero set of a finite fixed point give stability, above `1` instability. | gain (reserved), multiplier (the derivative at a positive fixed point) |
| Lyapunov stable, asymptotically stable | Every neighbourhood of the point contains one whose orbits stay in it (`IsLyapunovStable`); asymptotically stable adds convergence of the orbits from some neighbourhood (`IsAsymptoticallyStable`); unstable means not Lyapunov stable. | stable (unqualified) |
| neutral closed walk | A closed walk of affine edges with slope product `1` and offset `0`; tracing tight edges along it never reaches a seed. | |
| multiplier | The derivative of a holonomy, or of the map of a walk label, at a fixed point (`deriv_mobius_le`, `deriv_mobius_zero`); at a positive fixed point of a concave holonomy it is at most `1 - h 0 / p`, with equality `1` exactly when the holonomy is the identity below the fixed point (`deriv_eq_one_iff_eqOn_id`). | gain (reserved) |
| order dual of a transport | The same edge maps between the order duals of the fibers (`Transport.orderDual`); its min-max operator with the players exchanged is the min-max operator. | opposite transport, reversed transport |
| operator of a pair of strategies | The value of the maximizer's option at maximizing vertices and of the minimizer's at minimizing vertices (`strategyPairBellman`). A *saddle point* is a pair `σ*, τ*` with `lfp B_{σ,τ*} ≤ lfp B_{σ*,τ*} ≤ lfp B_{σ*,τ}` for all `σ, τ`. | joint policy operator; equilibrium |
| strategy descent | Alternating evaluation of the least fixed point of the operator of a pair with a choice of a minimizer's strategy tight there (`minStrategyDescent`). | policy iteration from above (gloss only) |
| positional strategy, play value, positional value | An edge out of every vertex of a game graph (`EdgeGraph.PositionalStrategy`), combined along the vertex partition (`PositionalStrategy.combine`); the sum along the play of products of slopes times shifts (`playValue`); the minimizer's best positional strategy against the maximizer's best response, measured by the mean weight of the simple cycle reached (`EdgeGraph.positionalValue`), equal to the value of the game only by positional determinacy. | policy, value of the game (unless determinacy is invoked) |
| sign encoding, tied encoding | Slopes whose product over every sequence of `1..n` edges is below one exactly when the weight sum is negative (`IsSignEncoding`); the slopes `1 + w′/(2nW′²)` with `w′ = (n + 1) w + 1` (`encodingSlope`). | gain encoding |
| option meet, single-source reduction | The meet of the upper data with the edge maps of all incoming edges, as a map of one value (`minOptionMap`); the max-only transport giving each edge into a minimizing vertex with a single source (`EdgeGraph.HasSingleSource`) the option meet of its target (`singleSourceReduction`). | |
| guard rounds | For a finite set of guards, a solver map and the guards live at a candidate, the rounds `S₀ = ∅`, `S_{k+1} = live (solve S_k)` (`LivenessRounds.rounds`). | widening |
| real min-max operator, first-order system, local branch | At a maximizing vertex the join, at a minimizing vertex the meet, of the real values transported in (`Transport.realMinMax`; constant options are edges whose maps ignore the state); its *first-order system* is the min-max affine system on the tight edges with edge maps `z ↦ F' e (z, 1)` (`firstOrderTransport`), whose solution is the right derivative (the left one with the players exchanged); the *local branch* is the locally unique family of fixed points through a fixed point (`exists_realMinMax_branch`). | linearized system (gloss only), equilibrium branch |
| tight through order `m`, order-`m` system | An edge whose jet transport carries the order-`m` jet at its source to the jet at its target (`jetTightEdges`); the *order-`m + 1` system* is the min-max affine system on these edges with slopes `∂ₓ F e` and shifts the top coefficients of the jet transports (`higherOrderTransport`), solved by the next germ coefficient, on the left with the players exchanged at odd orders. | higher-order linearized system (gloss only) |
| Kleene iterates | The iterates from `⊥` of a (min-max) Bellman operator; with edge maps continuous below the least fixed point their join is the least fixed point (`lfp_minMaxBellmanOrderHom_eq_iSup_iterate`). | value iteration (gloss only) |
| tight-closed-walk upper seed | The value of a family at bases of tight closed walks and `⊤` elsewhere (`tightCycleUpperSeed`), dual to the tight-closed-walk seed. | ceiling seed |
| relation | The parameter of a relation-parametric statement, which need not be an order. | comparison relation |

## Quantitative layers

| Term | Meaning | Not |
| --- | --- | --- |
| slope, shift, floor | The coefficients of a max-affine label `x ↦ max floor (shift + slope * x)`. Queueing names (retention, service) may gloss them in the reflection files. | gain, bias, offset, rate |
| cap | The upper clamp of an upper-clamped affine map `x ↦ min cap (shift + slope * x)`, dual to *floor*. | ceiling |
| concave on finite values | A transport with fibers `[0, ∞]` agreeing on finite values with a real transport whose edge maps are concave, nondecreasing self-maps of `[0, ∞)` (`IsConcaveOnFinite`); its *real holonomies* are the holonomies of that real transport. The *extension to `[0, ∞]`* of a real transport (`ennrealExtension`) sends `∞` to the limit at infinity. | |
| nonnegative Möbius map | `x ↦ (a x + b)/(c x + d)` with `a, b, c ≥ 0`, `d > 0` and `ad - bc ≥ 0` (`IsNonnegMobius`); also called linear-fractional. Riccati covariance updates and Beverton–Holt maps are examples. A *Möbius transport* (`ofMobius`) has such maps as edge maps; its walk maps are the maps of the walk labels, the ordered products of the edge matrices. | |
| subhomogeneous map, threshold | A map of `[0, ∞]` with `h (c * y) ≤ c * h y` for finite `c ≥ 1` (`Subhomogeneous.IsSubhomogeneous`), such as a concave map with `h 0 ≥ 0`; its *threshold* is the infimum of its positive pre-fixed points (`Subhomogeneous.threshold`): it raises inputs below the threshold and does not raise inputs above it. A *threshold seed* joins the lower data with the thresholds of simple cycles where the least lax majorant is positive (`thresholdSeed`). | sublinear (reserved), critical value |
| concave piecewise-linear map, piece, active piece | The pointwise minimum on `[0, ∞]` of the lines `y ↦ a * y + b` of a nonempty finite family of *pieces* `(a, b)` of nonnegative reals (`ConcavePiecewiseLinear.ofPieces`, `IsConcavePiecewiseLinear`); composite pieces (`compPieces`) represent composition; the *active piece* at a point is the attaining piece of least slope, then least shift (`activePiece`). | min-plus polynomial |
| monomial map | `y ↦ c * y ^ p` on `[0, ∞]` (`MonomialMap.monomialMap`); subhomogeneous for `p ≤ 1`, closed under composition, with least fixed points that can be doubly exponential (`lfp_blowUpLoop`). | power map (gloss only) |
| reversed matrix, reciprocal transport | The matrix `!![d, c; b, a]` of `!![a, b; c, d]` (`ConcaveCrossing.reverseMatrix`), whose Möbius map is the reciprocal conjugate; the transport with edge maps `z ↦ (T_e z⁻¹)⁻¹` (`Transport.reciprocal`), which exchanges incoming meets and joins and greatest and least fixed points. | mirror network, negation |
| envelope | The pointwise maximum of a nonempty finite family of lines `x ↦ c * x + d` with nonnegative slopes (`LineEnvelope.IsEnvelope`, `LineEnvelope.envelope`); lines are slope-shift pairs, and *composite lines* (`compLines`) represent composition. Not the path envelope rejected under path closure. | upper envelope (as a gloss only), tropical polynomial |
| interval chart | The increasing Möbius bijection `y ↦ (h * y + l) / (y + 1)` from `[0, ∞)` onto `[l, h)` (`intervalChart`); its inverse is the map of the adjugate. Conjugating by interval charts puts a nondecreasing Möbius map between intervals in *normal form*, a nonnegative Möbius matrix up to sign (`isNonnegMobius_conj_intervalChart`). | coordinate map, normalization |
| right germ, left germ | The coefficients `c` of a one-sided expansion `f θ = ∑ c_j (θ - θ₀)^j + o((θ - θ₀)^k)` (`HasRightGerm`, `HasLeftGerm`); the *jet* is the coefficient vector, compared lexicographically, and the *alternating jet* `(c₀, -c₁, c₂, …)` (`alternatingJet`) is the comparison key on the left. | Taylor germ; reversed order on the left |
| jet transport | The map on jets induced by an edge map: the right germ of `θ ↦ F (φ θ, θ)` as a function of the germ of `φ` (`jetComp` for maps polynomial in the state, `jetTransport` for `C^k` maps); `jetMul` and `jetInv` are the truncated product and reciprocal. | Taylor-mode step (gloss only) |
| parametric transport, walk value, walk jet | Edge maps `x ↦ F e (x, θ)` at a parameter value (`parametricTransport`); the walk map applied to a seed (`walkValue`) and the walk map of jet transports applied to a seed jet (`walkJet`). The real closure `closureValue` is the supremum of walk values over *seeded walks* (`SeededWalk`). | path value, path jet |
| running composite, peak time, first breach, restart set | `P t = f t ∘ ⋯ ∘ f 1 ∘ P 0` (`ConcaveWindow.IsConcaveRun`); the earliest time of largest replay over a window (`peakTime`), the first time the replay exceeds a level (`firstBreach`), and the initial values meeting every level (`restartSet`). | prefix map, earliest maximizer, safe initial set |
| monotone nonexpansive map | A map `G : ℝ → ℝ` that is nondecreasing with `y ↦ G y - y` nonincreasing (`IsMonotoneNonexpansive`), equivalently nondecreasing and 1-Lipschitz; it contains the two-sided clamps with slope in `[0, 1]`. | contraction (reserved for slope below 1) |
| single crossing | Later running composites lie strictly above earlier ones on an initial segment of the initial values (`IsSingleCrossing`); the peak time is then antitone. Concave runs and monotone nonexpansive runs have it. | crossing once (informal) |
| defect | The per-edge failure of an inequality: positive when violated, the negative of LP slack. | edge slack |
| residual | The per-row or per-branch failure, as in `WorstResidualAtMost`. | |
| slack | Only LP complementary slackness. | |
| relaxation level | The uniform level `lam` subtracted from every label (`relaxationLevels`, `IsCyclicRelaxationLevel`). The least one, when it exists, is a *relaxation threshold* (`cyclicRelaxationThreshold`). | slack |
| subeigenvector | `A ⊙ v ≤ lam + v`, following Butkovič. The set of such `lam` is a ray of *subeigenvalue levels*. | admissible eigenvalues |
| eigenvalue | A `lam` admitting an exact eigenvector. | |
| maximum cycle mean | The supremum of mean weights of nonempty closed walks; also the max-plus Perron root and the tropical spectral radius. | |
| critical | Only for the critical graph of a cycle mean (`IsCriticalEdge`, `IsCriticalVertex`). Other uses carry a qualifier: recession-critical rows, gauge-critical edges. | |
| Farkas certificate | A nonnegative combination certifying infeasibility. | incompatibility certificate, obstruction (as a name for the certificate) |
| theorem of the alternative | A statement that exactly one of a system and its certificate exists. | theorem of alternatives, strong duality |
| feasible | Said of an inequality system. Equations are *solvable*. | solvable, for inequalities |
| retention product | The product of retentions over a window (`retentionProd`, `pastRetentionProd`). | transport |

## Spelling

American spelling throughout (*fiber*, *-ize*, *-ization*), except *labelled* and *labelling*,
which the library has always used.

## Identifier conventions

`Cycle` in a declaration name means an arbitrary closed walk, as the implementation notes of
`Maths/Graph/EdgeGraph.lean` state; prose says *closed walk*. Simple cycles are
`IsSimpleCycle`.

## Index of classical and domain names

Names a reader may search for, with the canonical term used here and the module to start from.
Domain readings in the application packages are collected in
[`Applications/CONCEPTS.md`](Applications/CONCEPTS.md) and
[`Applications/THEORY_DICTIONARY.md`](Applications/THEORY_DICTIONARY.md).

| Name | Here | Start at |
| --- | --- | --- |
| 1-Lipschitz map, nonexpansive map, finite-buffer clamp | monotone nonexpansive map, single crossing | [`Recursion/NonexpansiveCrossing`](Maths/Recursion/NonexpansiveCrossing.lean), [`Recursion/ConcaveWindow`](Maths/Recursion/ConcaveWindow.lean) |
| abstract interpretation, soundness | lax morphism | [`Multitubes/Morphism`](Maths/Multitubes/Morphism.lean) |
| balance (gain graphs) | flat labelling | [`Graph/WalkLabel`](Maths/Graph/WalkLabel.lean), [`Multitubes/Switching`](Maths/Multitubes/Switching.lean) |
| Bellman equation, Bellman operator | Bellman operator | [`Multitubes/Closure`](Maths/Multitubes/Closure.lean), [`Mixed/Bellman`](Maths/Multitubes/Mixed/Bellman.lean) |
| Bellman-Ford criterion, difference constraints, feasible potential | potential | [`Additive/Potentials`](Maths/Multitubes/Additive/Potentials.lean) |
| Beverton–Holt map, linear-fractional map | nonnegative Möbius map | [`Recursion/ConcaveCrossing`](Maths/Recursion/ConcaveCrossing.lean) |
| Birkhoff representation, join-irreducible fixed points | tight raised majorants | [`Multitubes/MobiusFixedLattice`](Maths/Multitubes/MobiusFixedLattice.lean) |
| chaotic iteration, worklist | fair local relaxation | [`Multitubes/Worklist`](Maths/Multitubes/Worklist.lean) |
| circuit (of a graph), cycle | closed walk, simple cycle | [`Graph/EdgeGraph`](Maths/Graph/EdgeGraph.lean), [`Additive/Cycles`](Maths/Multitubes/Additive/Cycles.lean) |
| circulation, flow decomposition | circulation | [`Graph/Circulation`](Maths/Graph/Circulation.lean), [`Additive/CirculationDecomposition`](Maths/Multitubes/Additive/CirculationDecomposition.lean) |
| closure operator, Moore family, least fixed point | least lax majorant | [`Multitubes/Closure`](Maths/Multitubes/Closure.lean) |
| coboundary, tension, Kirchhoff voltage law | section of translation transport | [`Additive/Exact`](Maths/Multitubes/Additive/Exact.lean) |
| connection, parallel transport, holonomy, monodromy | transport, walk map, holonomy | [`Multitubes/Basic`](Maths/Multitubes/Basic.lean), [`Multitubes/ElementsGraph`](Maths/Multitubes/ElementsGraph.lean) |
| covering graph, derived graph, graph of elements | graph of elements | [`Multitubes/ElementsGraph`](Maths/Multitubes/ElementsGraph.lean) |
| critical columns, eigenspace generation | tight closed walk, holonomy fixed point | [`Multitubes/HolonomyGeneration`](Maths/Multitubes/HolonomyGeneration.lean) |
| critical graph, Kleene star, max-plus eigenvector | critical graph, eigenvector | [`Additive/CriticalGraph`](Maths/Multitubes/Additive/CriticalGraph.lean), [`Additive/Eigenvector`](Maths/Multitubes/Additive/Eigenvector.lean) |
| Dijkstra's algorithm, Knuth's generalization, greedy closure | filtered closure, accepted generator | [`Multitubes/FilteredClosure`](Maths/Multitubes/FilteredClosure.lean) |
| distinguishing word, automaton equivalence counterexample | witness, filtered closure | [`Multitubes/CheapestWitness`](Maths/Multitubes/CheapestWitness.lean) |
| echo chamber, circular endorsement, extinction and persistence states | activation generator, activated fixed point, activating closed walk | [`Multitubes/ConcaveSelection`](Maths/Multitubes/ConcaveSelection.lean) |
| Euler circuit, Hierholzer | Eulerian trail | [`Graph/EulerianTrail`](Maths/Graph/EulerianTrail.lean) |
| Farkas lemma, Fourier-Motzkin, infeasibility certificate | Farkas certificate, theorem of the alternative | [`LinearProgramming/FourierMotzkin`](Maths/LinearProgramming/FourierMotzkin.lean), [`FiniteInequality/Basic`](Maths/Multitubes/FiniteInequality/Basic.lean) |
| Faà di Bruno, chain rule for Taylor jets, Taylor mode | jet transport | [`Recursion/GermComposition`](Maths/Recursion/GermComposition.lean) |
| fixed-point lattice, all solutions of a Bellman equation | raised majorant, holonomy fixed point | [`Multitubes/MobiusFixedLevels`](Maths/Multitubes/MobiusFixedLevels.lean) |
| frustration index | frustration | [`Multitubes/Frustration`](Maths/Multitubes/Frustration.lean) |
| gain graph, voltage graph, switching | monoid labelling, switching | [`Multitubes/Switching`](Maths/Multitubes/Switching.lean), [`Multitubes/Symmetric`](Maths/Multitubes/Symmetric.lean) |
| Galois connection, residuation, residual | lower adjoint, laxification | [`Mixed/AdjointOrder`](Maths/Multitubes/Mixed/AdjointOrder.lean), [`Mixed/Adjoint`](Maths/Multitubes/Mixed/Adjoint.lean) |
| generalized flow, gain flow | Farkas certificate of a max-affine system | [`MaxAffine/Farkas`](Maths/Multitubes/MaxAffine/Farkas.lean) |
| harmonic, superharmonic, subharmonic | section, lax section, oplax section | [`Multitubes/Basic`](Maths/Multitubes/Basic.lean) |
| Helly's theorem, sparse certificate | sparse Farkas certificate | [`MaxAffine/Sparse`](Maths/Multitubes/MaxAffine/Sparse.lean), [`FiniteInequality/Sparse`](Maths/Multitubes/FiniteInequality/Sparse.lean) |
| higher-order sensitivity, Taylor coefficients of a fixed point | order-`m` system, tight through order `m` | [`Multitubes/MinMaxGermHigher`](Maths/Multitubes/MinMaxGermHigher.lean) |
| inductive invariant, pre-invariant, subsolution, supersolution | lax section, oplax section | [`Multitubes/Basic`](Maths/Multitubes/Basic.lean), [`Mixed/Basic`](Maths/Multitubes/Mixed/Basic.lean) |
| initial distances (Dijkstra), initial weights (weighted automaton) | weighted filtered closure | [`Multitubes/WeightedSeeds`](Maths/Multitubes/WeightedSeeds.lean) |
| interval analysis without widening, dead guards | guard rounds, reciprocal transport | [`Recursion/LivenessRounds`](Maths/Recursion/LivenessRounds.lean), [`Multitubes/ReciprocalConjugation`](Maths/Multitubes/ReciprocalConjugation.lean) |
| Karp's formula, maximum cycle mean, Perron root, tropical spectral radius | maximum cycle mean | [`Additive/CycleMean`](Maths/Multitubes/Additive/CycleMean.lean) |
| Kleene fixed-point theorem, continuity of least fixed points | Kleene iterates, local branch | [`Multitubes/MinMaxLeastFixedPoint`](Maths/Multitubes/MinMaxLeastFixedPoint.lean) |
| label-correcting algorithm on jets, Dijkstra on jets | walk jet | [`Multitubes/ParametricGerm`](Maths/Multitubes/ParametricGerm.lean) |
| lasso formula, standard interference equilibrium as a finite maximum | lasso value | [`Multitubes/LassoFormula`](Maths/Multitubes/LassoFormula.lean) |
| Lindley recursion, Loynes construction, Skorokhod reflection | reflection | [`Recursion/TransferSummary`](Maths/Recursion/TransferSummary.lean), [`Recursion/LoynesConstruction`](Maths/Recursion/LoynesConstruction.lean), [`Recursion/TwoSidedReflection`](Maths/Recursion/TwoSidedReflection.lean) |
| linear-fractional change of coordinates | interval chart | [`Recursion/MobiusConjugation`](Maths/Recursion/MobiusConjugation.lean) |
| linear programming duality, complementary slackness | standard-form duality | [`LinearProgramming/Duality`](Maths/LinearProgramming/Duality.lean) |
| local system, trivialization | trivial holonomy on a component | [`Multitubes/SCC`](Maths/Multitubes/SCC.lean) |
| Lyapunov stability, global attraction, monotone dynamical system, right derivative at 0 | Lyapunov stable, slope at zero, activation generator | [`Multitubes/ConcaveDynamics`](Maths/Multitubes/ConcaveDynamics.lean), [`Multitubes/ConcaveGenerators`](Maths/Multitubes/ConcaveGenerators.lean) |
| max-affine eigenvalue, spectrum | eigenvalue, relaxation level | [`MaxAffine/Spectrum`](Maths/Multitubes/MaxAffine/Spectrum.lean), [`MaxAffine/Eigenproblem`](Maths/Multitubes/MaxAffine/Eigenproblem.lean) |
| mean payoff | maximum cycle mean | [`Additive/CycleMean`](Maths/Multitubes/Additive/CycleMean.lean), [`MaxAffine/Sections`](Maths/Multitubes/MaxAffine/Sections.lean) |
| mean-payoff game (two-player), positional determinacy, Ehrenfeucht–Mycielski | positional value, sign encoding | [`Multitubes/MeanPayoffEncoding`](Maths/Multitubes/MeanPayoffEncoding.lean) |
| min-max function, Shapley operator (deterministic), strategy iteration | min-max Bellman operator, strategy of the minimizer | [`Multitubes/MinMaxBellman`](Maths/Multitubes/MinMaxBellman.lean) |
| multiplier of a fixed point, linear stability, selection of equilibria | multiplier, activating closed walk | [`Recursion/ConcaveMultiplier`](Maths/Recursion/ConcaveMultiplier.lean), [`Multitubes/ConcaveSelection`](Maths/Multitubes/ConcaveSelection.lean), [`Multitubes/MobiusSelection`](Maths/Multitubes/MobiusSelection.lean) |
| nonsmooth implicit function theorem, directional derivative of a fixed point, marginal value | first-order system, local branch | [`Multitubes/MinMaxGerm`](Maths/Multitubes/MinMaxGerm.lean) |
| order duality, saddle point, policy iteration from above | order dual of a transport, operator of a pair of strategies, strategy descent | [`Multitubes/MinMaxDuality`](Maths/Multitubes/MinMaxDuality.lean) |
| path consistency, constraint network | relation-labelled transport, closed-walk consistency | [`Multitubes/Relational`](Maths/Multitubes/Relational.lean), [`Multitubes/RelationalCycles`](Maths/Multitubes/RelationalCycles.lean) |
| path independence, integrability, flat connection | flat | [`Multitubes/Exact`](Maths/Multitubes/Exact.lean) |
| polarity | mode | [`Mixed/Basic`](Maths/Multitubes/Mixed/Basic.lean) |
| policy iteration, Howard's algorithm, max-strategy improvement | strategy iteration, value of a strategy above a family | [`Recursion/StrategyIteration`](Maths/Recursion/StrategyIteration.lean), [`Multitubes/MaxStrategyIteration`](Maths/Multitubes/MaxStrategyIteration.lean) |
| quiver representation, path category | transport, path category | [`Multitubes/Category`](Maths/Multitubes/Category.lean), [`Graph/PathCategory`](Maths/Graph/PathCategory.lean) |
| reduced cost, Johnson reweighting | defect | [`Additive/Potentials`](Maths/Multitubes/Additive/Potentials.lean) |
| residual, residuated map, decision oracle, positivity reduction | upper adjoint, backward relaxation, positivity-closed set | [`Recursion/Subhomogeneous`](Maths/Recursion/Subhomogeneous.lean), [`Multitubes/BackwardRelaxation`](Maths/Multitubes/BackwardRelaxation.lean), [`Multitubes/SubhomogeneousNetwork`](Maths/Multitubes/SubhomogeneousNetwork.lean) |
| shortest path, longest path | path closure | [`Additive/Potentials`](Maths/Multitubes/Additive/Potentials.lean), [`Additive/Budget`](Maths/Multitubes/Additive/Budget.lean) |
| sensitivity analysis, directional derivative of a maximum, Danskin's theorem | right germ, alternating jet | [`Recursion/OneSidedGerm`](Maths/Recursion/OneSidedGerm.lean) |
| single crossing | running composites of concave maps, single crossing | [`Recursion/ConcaveCrossing`](Maths/Recursion/ConcaveCrossing.lean), [`Recursion/ConcaveWindow`](Maths/Recursion/ConcaveWindow.lean) |
| single-successor Min vertex | single-source reduction | [`Multitubes/SingleSourceReduction`](Maths/Multitubes/SingleSourceReduction.lean) |
| standard interference function, concave Perron–Frobenius, max-coupled network | uniqueness of Bellman fixed points, concave on finite values | [`Multitubes/HolonomyGeneration`](Maths/Multitubes/HolonomyGeneration.lean), [`Multitubes/ConcaveBellman`](Maths/Multitubes/ConcaveBellman.lean), [`Recursion/ConcaveCrossing`](Maths/Recursion/ConcaveCrossing.lean) |
| storage with spill and leak, minimum of affine maps | concave piecewise-linear map | [`Recursion/ConcavePiecewiseLinear`](Maths/Recursion/ConcavePiecewiseLinear.lean) |
| strongly connected component, condensation | strongly connected component | [`Graph/Condensation`](Maths/Graph/Condensation.lean) |
| subeigenvector, subinvariant vector | subeigenvector | [`Additive/Potentials`](Maths/Multitubes/Additive/Potentials.lean) |
| TVPI system, loop residue, two variables per inequality | lax section of max-affine transport | [`MaxAffine/Sections`](Maths/Multitubes/MaxAffine/Sections.lean), [`MaxAffine/Farkas`](Maths/Multitubes/MaxAffine/Farkas.lean) |
| transition system, nondeterministic transition | transport, relation-labelled transport | [`Multitubes/Basic`](Maths/Multitubes/Basic.lean), [`Multitubes/Relational`](Maths/Multitubes/Relational.lean) |
| upper envelope of lines, convex piecewise-linear map | envelope | [`Recursion/LineEnvelope`](Maths/Recursion/LineEnvelope.lean) |
| window peak query, prefix composites | running composite, peak time | [`Recursion/ConcaveWindow`](Maths/Recursion/ConcaveWindow.lean) |
