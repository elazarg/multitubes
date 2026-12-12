# Applications

This directory records domain perspectives for Multitubes. Each subdirectory describes the
interpretation a domain can give to its walk maps and constraints; domain-specific
developments may live in a separate project.

The [concept dictionary](CONCEPTS.md) maps abstract constructions to domain terminology,
with formal theorem anchors, transport directions, and qualifications for prospective mappings.

The [results map](RESULTS_MAP.md) states which theorems and algorithms apply in which package,
with their status, and the complexity line where the methods stop.

The [algorithm survey](ALGORITHM_SURVEY.md) compares what existing solvers precompute, what
information they keep at boundaries, and which workloads could test a small-graph cache.

## Specializations and applications

A **specialization** adds reusable mathematical structure, such as additive weights, complete
lattices, adjoints, or max-affine maps. Its statements are independent of any particular field
and belong in the library.

An **application** supplies domain semantics and domain-specific mathematics. It may use the
library's specializations and can live in an independent Lake package under its dossier or in a
separate client project. Max-affine transport is a specialization, not an application: queueing,
stopping, and control are domains that can use it.

## Network algorithms

[Networks](Networks/) holds the algorithms for networks themselves, the computational side of
`Maths/Networks`: exact least fixed points, all equilibria, stability and sensitivity, for one and
two players. Several dossiers below build on them.

## Domains

A dossier with neither a Lean package nor algorithm notes records a perspective only: how the
domain would read the library's constructions, with the mapping in [CONCEPTS.md](CONCEPTS.md).

| Dossier | Central interpretation | Contents |
| --- | --- | --- |
| [Multilayer optics](MultilayerOptics/) | Supremum reflectance of stacks subject to layer-order rules | Lean package; 1 algorithm note |
| [Crystallography](Crystallography/) | Extinction of diffraction amplitudes by a symmetry return phase | Lean package |
| [Differential privacy](DifferentialPrivacy/) | Feasibility of interval promises for binary releases on neighboring datasets | Lean package; 1 algorithm note |
| [Musical tuning](MusicalTuning/) | Smallest worst interval error on a graph of requested frequency ratios | Lean package; 1 algorithm note |
| [Switched and hybrid control](SwitchedHybridControl/) | Lyapunov certificates, affine error radii, and gauge contraction | Lean package; 5 algorithm notes |
| [Max-affine operating points](AffineOperatingPoints/) | Exact common offsets for networks of monotone affine responses | 8 algorithm notes |
| [Riccati equations and filtering](RiccatiFiltering/) | Covariance transport in the Löwner order | Lean package; 1 algorithm note |
| [Program semantics](ProgramSemantics/) | Invariants, predicate transformers, and finite reachability | Lean package; 2 algorithm notes |
| [Mathematical morphology](MathematicalMorphology/) | Adjoint morphology on image lattices | Lean package; 1 algorithm note |
| [Monotone co-design](MonotoneCoDesign/) | Relational functionality and resource feasibility | Lean package |
| [Cellular sheaves](CellularSheaves/) | Compatible assignments across heterogeneous stalks | Lean package; 1 algorithm note |
| [Stochastic processes](StochasticProcesses/) | Expectation pullback, finite hitting, and barrier bounds | Lean package |
| [Resource theories](ResourceTheories/) | Monotones on networks of free conversions | perspective only |
| [Quantum channels](QuantumChannels/) | Faithful channel sections, sequential instruments, and minimum-cost detector reports | Lean package; 1 algorithm note |
| [Data migration](DataMigration/) | Route consistency and adjoint migration | 3 algorithm notes |
| [Formal concept analysis](FormalConceptAnalysis/) | Transport among concept lattices | perspective only |
| [Conic finance](ConicFinance/) | Solvency orders and attainable portfolio increments | Lean package |
| [Automata](Automata/) | Transition-closed representatives of a deterministic quotient and copies of its minimal automaton | Lean package and shortest-conflict search |
| [Coalgebraic refinement](CoalgebraicRefinement/) | Simulations transported by relation liftings | Lean package; 1 algorithm note |
| [Games and model checking](GamesModelChecking/) | Alternating fixed points and limits of local sections | Lean package |
| [Obstacle problems](ObstacleProblems/) | Contact and continuation for two-sided recurrences | Lean package; 5 algorithm notes |
| [Persistence modules](PersistenceModules/) | Compatible elements in noninvertible diagrams | 1 algorithm note |
| [Discrete-event systems](DiscreteEventSystems/) | Max-plus timed synchronization and cycle time | Lean package; 6 algorithm notes |
| [Quantitative relations](QuantitativeRelations/) | Additive path budgets and pseudometric error bounds | Lean package |
| [Web of trust](WebOfTrust/) | Provenance-aware endorsement and evidence closure | Lean package; 2 algorithm notes |

## Executable application algorithms

These notes connect Lean results with derived algorithms, their hypotheses and Python examples.
The algorithms and complexity proofs are documented in the linked application dossiers.

| Application | Computation |
| --- | --- |
| [Automaton quotients](Automata/algorithms/) | Return a rooted section or two conflicting words of minimum possible maximum length. |
| [Multilayer optics](MultilayerOptics/algorithms/reflectance-bounds.md) | Compute the exact supremum reflectance of allowed finite stacks, with a layer sequence explaining the bound. |
| [Binary privacy](DifferentialPrivacy/algorithms/binary-privacy.md) | Construct the least feasible binary mechanism or return a chain of neighbors whose privacy requirements violate a cap. |
| [Musical tuning](MusicalTuning/algorithms/README.md) | Compute a minimax tuning with rational arithmetic and return a simple cycle of intervals forcing its worst error. |
| [Rooted linear quivers](PersistenceModules/algorithms/README.md) | Compute section dimensions after every single arrow deletion, including failures that cut off a subtree. |
| [Battery storage](ObstacleProblems/algorithms/README.md) | Compute the full solar-rating curves for grid imports and spill on a finite or contractive periodic trace. |
| [Switched error bounds](SwitchedHybridControl/algorithms/README.md) | Compute jointly attainable offset margins for new transitions entering the same mode. |
| [Parametric germs](SwitchedHybridControl/algorithms/parametric-germs.md) | Compute one-sided Taylor coefficients, to any order, of a worst-case reachable value in a design parameter through nonlinear monotone stages, in one shortest-path pass. |
| [Least error radius](SwitchedHybridControl/algorithms/least-radius.md) | Compute the exact least invariant error radius of every mode, with a worst-case switching execution attaining it and a contraction verdict. |
| [Radius sensitivity](SwitchedHybridControl/algorithms/radius-germs.md) | Compute one-sided Taylor coefficients of the least error radius in a parameter, including contracting switching cycles where the worst case is only a limit. |
| [Design against switching](SwitchedHybridControl/algorithms/design-switching.md) | Choose one static design law per mode against adversarial switching: the optimal design, the worst switching and the equilibrium radii, or a certificate that every design leaves a radius unbounded. |
| [Single storage interventions](ObstacleProblems/algorithms/pulse-response.md) | Compute the changes in shortage, spill and terminal charge from one signed injection at a chosen time, through any deadline. |
| [Storage windows](ObstacleProblems/algorithms/storage-windows.md) | On any window of a storage log with spill and withdrawal clamps and retention at most one, find the first reserve or headroom breach and the safe starting levels. |
| [Routes under interval uncertainty](ProgramSemantics/algorithms/README.md) | Find one sequence of actions guaranteed to take every possible initial state and outcome into a target band. |
| [Exact intervals](ProgramSemantics/algorithms/exact-intervals.md) | Compute exact interval bounds over the reals for loops with unary affine or Möbius updates and constant guards, without widening. |
| [Quantum measurement reports](QuantumChannels/algorithms/README.md) | For each report, find the cheapest set of other reports whose suppression makes that report affect detection by the deadline. |
| [Inverse binary dilation](MathematicalMorphology/algorithms/README.md) | After any contiguous outage on a scan line, find the cheapest seed mask that still produces the observed pixels. |
| [Scalar filter deadlines](RiccatiFiltering/algorithms/README.md) | On any window of a fixed observation log, find the peak relative covariance, the first cap violation, and the largest safe starting covariance. |
| [Outage budgets](DiscreteEventSystems/algorithms/outage-budgets.md) | Compute the worst filter covariance at checkpoints under a budget of shared outage causes, each removing several scans, with the effect of ruling out or requiring each cause. |
| [Trust states](WebOfTrust/algorithms/trust-states.md) | List every self-consistent belief state of an endorsement network, find the stable one (possibly with certainty), and compute how beliefs respond to an introducer's error rate. |
| [Correlated production delays](DiscreteEventSystems/algorithms/README.md) | Compute worst deadline lateness under a budget of shared delay causes, including the effect of ruling out or requiring each cause. |
| [Retention and forgetting delays](DiscreteEventSystems/algorithms/max-affine-calendars.md) | Extend the shared-cause stress test to stages that retain a fraction of the backlog or saturate, with the effect of ruling out or requiring each cause. |
| [Max-affine operating points](AffineOperatingPoints/) | Test an offset with certificates, compute all offsets for a strongly connected network, or synthesize a network for a prescribed set of intervals. |
| [Feedback connection repair](AffineOperatingPoints/algorithms/connection-retuning.md) | At a missing operating level, find every intercept of each candidate connection that restores an operating point in an expansive network. |
| [Operating points from partial readings](AffineOperatingPoints/algorithms/counting-operating-points.md) | Represent all readings at a fixed level by a partial order and find the greatest operating point within reported measurement ranges. |
| [Parametric tolerance curves](CellularSheaves/algorithms/tolerance-curve.md) | Find the exact breakpoints and sparse row certificates for simultaneous affine changes to rational inequality offsets. |
| [Individual calibration replacements](CellularSheaves/algorithms/calibration-replacement.md) | Compute the best uniform fit after any one comparison changes, and find all replacement offsets that meet a given tolerance. |
| [Port record reachability](DataMigration/algorithms/boundary-orbits.md) | Summarize which records can travel between ports and be observed in external round trips. |
| [Port record distances](DataMigration/algorithms/weighted-boundary.md) | Compute cheapest changed returns from reusable summaries with nonnegative integer costs. |
| [Migration round trips](DataMigration/algorithms/round-trip-audit.md) | Classify every record by round-trip stability and compute the largest domain of unambiguous registry readback. |
| [Zero-drift schedules](DiscreteEventSystems/algorithms/periodic-buffers.md) | Realize a connected circulation in compressed form and find every restart phase safe under shared calibration uncertainty. |
| [Howard iteration counts](DiscreteEventSystems/algorithms/howard-iterations.md) | Reproduce exponential families for Howard's policy iteration on cycle-time problems and bound its iterations by cycle creations. |
| [Cheapest distinguishing words](CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md) | Decide whether two weighted automata over the rationals are equivalent, and find a minimum-cost word they weigh differently under arbitrary nonnegative letter costs. |
| [Population and reservoir windows](ObstacleProblems/algorithms/concave-windows.md) | On any window of a stocked Beverton–Holt or spill-only storage log, find the peak relative to a cap profile, the first breach, and every starting level that meets all caps. |
| [Equilibrium observations](Networks/algorithms/finite-observations.md) | Return the greatest finite-chain solution meeting partial observations or an inclusion-minimal conflict. |
| [Periodic observations](Networks/algorithms/periodic-observations.md) | Recover the greatest trajectory repeating after a prescribed number of rounds, or exhibit conflicting readings. |
| [Max-coupled Möbius networks](Networks/algorithms/max-coupled-networks.md) | Compute the exact least fixed point when each vertex takes the worst of its incoming Riccati or Beverton–Holt predictions, and decide whether it is the only finite fixed point. |
| [All operating points of Möbius networks](Networks/algorithms/mobius-fixed-levels.md) | List every fixed point of a max-coupled network of increasing Möbius maps on bounded or unbounded intervals, as joins of finitely many generators, including saturated and dormant states and continua. |
| [Min-max Möbius networks](Networks/algorithms/min-max-networks.md) | Compute the unique finite equilibrium when some vertices take the worst and others the best of their incoming Riccati or Beverton–Holt predictions, or prove none exists. |
| [Equilibrium sensitivity](Networks/algorithms/equilibrium-sensitivity.md) | Compute exact one-sided derivatives, to any order, of a worst-case Riccati or interference equilibrium in a parameter, and where it is not differentiable. |
| [The stable equilibrium](Networks/algorithms/stable-equilibrium.md) | Among all operating points of a max-coupled Möbius network, find the only one that can be stable, and classify every other one. |
| [Stable equilibrium of concave networks](Networks/algorithms/concave-selection.md) | For max-coupled networks of arbitrary concave maps (√, exponential, log, Hill, Möbius, piecewise linear), find the only operating point that can be stable, without enumeration, and classify it by its zero set. |
| [Strongly polynomial worst-case equilibria](Networks/algorithms/strongly-polynomial-networks.md) | Compute the exact least fixed point of a max-coupled Möbius or clamped network with a number of operations polynomial in its size alone. |
| [Piecewise-linear networks](Networks/algorithms/piecewise-linear-networks.md) | Compute exact rational least fixed points of max-coupled networks of concave piecewise-linear maps (spill, leak, several clamps) in strongly polynomial time, and locate the line where a second minimizing input makes the problem mean-payoff hard. |
| [Two-player recovery](Networks/algorithms/minmax-recovery.md) | Certify a two-player Riccati or interference equilibrium by substitution, and recover it exactly from any sufficiently accurate approximation; with a claimed polynomial fixed-point solver, compute it in polynomial time. |
| [Two-player strong polynomiality](Networks/algorithms/minmax-strong-polynomiality.md) | Given a polynomial-time mean-payoff game solver, compute a two-player Riccati or interference equilibrium exactly, infinite values included, with a number of operations polynomial in the network's size alone (a written proof, checked computationally; its lemmas are in Lean). |
| [Min-max sensitivity](Networks/algorithms/minmax-sensitivity.md) | Compute exact one-sided derivatives, to any order, of a two-player Riccati or interference equilibrium in a parameter. |
| [New edges under a cap](Networks/algorithms/edge-retuning.md) | Decide which new edges into one vertex keep a cap on the least fixed point, all candidates at once with one shared witness, for monotone subhomogeneous maps such as Möbius maps. |
| [Least fixed points from closed-walk thresholds](Networks/algorithms/lasso-selection.md) | Compute the least fixed point of a clamped Möbius network forwards, from the largest closed-walk threshold at each vertex, with a certificate attaining each positive value. |
| [Affine charts for Möbius networks](Networks/algorithms/projective-charts.md) | Recognize Möbius networks that are affine in projective coordinates, and solve them in two blocks of Bellman–Ford sweeps when a second section exists. |

## Compiled capstones

Several dossiers contain standalone Lake packages with checked end-to-end examples:

- [Crystallography](Crystallography/) characterizes nonzero compatible amplitudes on a reflection
  orbit by its return phases. A finite sum over screw-related pairs of sites vanishes on every
  odd axial reflection in the unique-axis-b setting of space group P2₁.
- [Program semantics](ProgramSemantics/) computes finite-state reachability by bounded
  saturation and proves agreement with typed-walk execution and least path closure. It assumes
  finite control locations, edges, and a common finite state space for exact saturation. A finite
  abstraction can also analyze infinite concrete states: a lax morphism carries the computed
  abstract closure to a concrete all-walk guarantee. The parity analyzer verifies natural-number
  executions with addition by two and reset to zero. Octagon constraints over a field are
  decided by closed walks of a doubled literal graph, with a checked integer counterexample.
- [Stochastic processes](StochasticProcesses/) defines finite-horizon target hitting, identifies
  it with the endpoint event for the kernel stopped on the target, and proves superharmonic
  barrier bounds. Its eventual value is the supremum of finite horizons; no probability measure
  on infinite trajectories is constructed.
- [Discrete-event systems](DiscreteEventSystems/) implements a max-plus timed network, proves
  linear growth from an eigen-schedule, bounds timing offsets, and constructs an optimal phase
  from a maximizing cycle. Finite global reachability and a nonempty cycle give existence; the
  returned bottleneck certifies optimality against every feasible cycle-time bound. This is a
  mathematical construction, and the throughput result uses floorless unit-slope labels.
- [Cellular sheaves](CellularSheaves/) models approximate affine sensor agreement as signed
  inequalities, checks rational assignments and inconsistency certificates, and proves that a
  least nonnegative uniform tolerance is attained. A three-sensor inconsistent triangle has
  exactly optimal tolerance one third, certified by a reading and normalized dual weights.
  At any attained optimum with at least one comparison, a normalized balanced certificate can
  be chosen on worst signed comparisons, with support bounded by the signed-row rank plus one.
- [Switched and hybrid control](SwitchedHybridControl/) propagates affine error radii along
  executions. A gauge with rate below one gives geometric excess decay even with an amplifying
  edge;
  bounded bias changes have an explicit radius margin, and strict contraction of every nonempty
  cycle gives radius existence. On finite graphs, the contractive gauge criterion only needs
  closed walks of length at most the number of modes. The least-radius construction gives an
  exact upper-budget criterion, and rational witness checks certify radii or infeasibility.

- [Web of trust](WebOfTrust/) applies finite covering sweeps to a monotone conjunctive evidence
  rule that does not preserve unions. Two reverse-ordered sweeps reach a fixed sound assignment,
  and the generic sweep stopping theorem proves it lies below every sound assignment containing
  the seeds. Separately, the core worklist theory proves fair-schedule convergence under product
  ACC and convergence of repeated covering sweeps.
