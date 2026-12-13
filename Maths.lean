/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

-- Groupoids
public import Maths.CategoryTheory.Inertia

-- Label algebra
public import Maths.Algebra.JoinSemidirect

-- Graph and walk combinatorics
public import Maths.Graph.EdgeGraph
public import Maths.Graph.BoundaryReachability
public import Maths.Graph.BoundaryCost
public import Maths.Graph.BoundaryDistance
public import Maths.Graph.SymmetricWalk
public import Maths.Graph.Hypergraph
public import Maths.Graph.Hypergraph.JoinTree
public import Maths.Graph.SimplePaths
public import Maths.Graph.CyclePacking
public import Maths.Graph.WalkLabel
public import Maths.Graph.Condensation
public import Maths.Graph.ForcedActivation
public import Maths.Graph.SafeActivation
public import Maths.Graph.TimeExpansion
public import Maths.Graph.PathCategory
public import Maths.Graph.FlatPathFunctor
public import Maths.Graph.FixedPointRotation
public import Maths.Graph.BaseInvariants
public import Maths.Graph.Quiver
public import Maths.Graph.Morphism
public import Maths.Graph.Circulation
public import Maths.Graph.EulerianTrail
public import Maths.Graph.InfiniteWalk
public import Maths.Graph.ZeroChargeLasso
public import Maths.Graph.PositionalStrategy

-- Scalar recursions
public import Maths.Recursion.TransferSummary
public import Maths.Recursion.Feedback
public import Maths.Recursion.RealPrefixedSets
public import Maths.Recursion.AffineFixedPoint
public import Maths.Recursion.LoynesConstruction
public import Maths.Recursion.TwoSidedReflection
public import Maths.Recursion.ClampedAffineFixedPoint
public import Maths.Recursion.InverseCoordinate
public import Maths.Recursion.CyclicMaxAffine
public import Maths.Recursion.ConcaveCrossing
public import Maths.Recursion.ConcaveMultiplier
public import Maths.Recursion.LineEnvelope
public import Maths.Recursion.MobiusConjugation
public import Maths.Recursion.OneSidedGerm
public import Maths.Recursion.GermComposition
public import Maths.Recursion.StrategyIteration
public import Maths.Recursion.ParametricSearch
public import Maths.Recursion.ConcaveWindow
public import Maths.Recursion.NonexpansiveCrossing
public import Maths.Recursion.Subhomogeneous
public import Maths.Recursion.ClippedComparison
public import Maths.Recursion.MobiusCycleComparison
public import Maths.Recursion.RecoveryPowers
public import Maths.Recursion.RecoveryBudget
public import Maths.Recursion.ConcavePiecewiseLinear
public import Maths.Recursion.MonomialMap
public import Maths.Recursion.LivenessRounds
public import Maths.Recursion.UpperClampedLine
public import Maths.Recursion.MobiusField
public import Maths.Recursion.QuadRootBounds
public import Maths.Recursion.QuadRootSeparation
public import Maths.Recursion.UnitIntervalChart
public import Maths.Recursion.QuadraticFixedPointDegree
public import Maths.Recursion.AffineCycleSum
public import Maths.Recursion.LogMobius
public import Maths.Recursion.MobiusCycleProduct

-- Linear programming: Fourier-Motzkin elimination and standard-form duality
public import Maths.LinearProgramming.FourierMotzkin
public import Maths.LinearProgramming.Feasibility
public import Maths.LinearProgramming.CertificateCheck
public import Maths.LinearProgramming.StandardForm
public import Maths.LinearProgramming.Duality
public import Maths.LinearProgramming.NormalizedFarkas
public import Maths.LinearProgramming.ScaleCover
public import Maths.LinearProgramming.SignedSumBins

-- Linear programming: finite inequality certificates
public import Maths.LinearProgramming.FiniteInequality.Arithmetic
public import Maths.LinearProgramming.FiniteInequality.Basic
public import Maths.LinearProgramming.FiniteInequality.CertificateCheck
public import Maths.LinearProgramming.FiniteInequality.Parametric
public import Maths.LinearProgramming.FiniteInequality.Quantitative
public import Maths.LinearProgramming.FiniteInequality.Sparse
public import Maths.LinearProgramming.FiniteInequality.OptimalCertificate
public import Maths.LinearProgramming.FiniteInequality.CertificateEnvelope

-- Transport: the structural theory
public import Maths.Multitubes.Basic
public import Maths.Multitubes.Mixed.Basic
public import Maths.Multitubes.Mixed.Walk
public import Maths.Multitubes.Mixed.Adjoint
public import Maths.Multitubes.Mixed.Order
public import Maths.Multitubes.Mixed.AdjointOrder
public import Maths.Multitubes.Mixed.Bellman
public import Maths.Multitubes.Category
public import Maths.Multitubes.Closure
public import Maths.Multitubes.FiniteBellman
public import Maths.Multitubes.BoundedHolonomy
public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.RaisedMajorants
public import Maths.Multitubes.FixedPointDistributivity
public import Maths.Multitubes.GeneratorAttainment
public import Maths.Multitubes.ObservationBounds
public import Maths.Multitubes.ObservationHelly
public import Maths.Multitubes.ObservationExamples
public import Maths.Multitubes.PrescribedCycles
public import Maths.Multitubes.JointSupport
public import Maths.Multitubes.SimpleCycleSeeds
public import Maths.Multitubes.LoopResidues
public import Maths.Multitubes.ConvexLoopResidues
public import Maths.Multitubes.BackwardRelaxation
public import Maths.Multitubes.Worklist
public import Maths.Multitubes.FilteredClosure
public import Maths.Multitubes.CheapestWitness
public import Maths.Multitubes.WeightedSeeds
public import Maths.Multitubes.Morphism
public import Maths.Multitubes.Relational
public import Maths.Multitubes.RelationalSymmetry
public import Maths.Multitubes.BooleanConstraints
public import Maths.Multitubes.RelationElimination
public import Maths.Multitubes.VertexElimination
public import Maths.Multitubes.PiecewiseAffineFeasibility
public import Maths.Multitubes.AffineBends
public import Maths.Multitubes.FeasibilityCaps
public import Maths.Multitubes.RelationalClosure
public import Maths.Multitubes.RelationalCycles
public import Maths.Multitubes.Mixed.Closure
public import Maths.Multitubes.Exact
public import Maths.Multitubes.SCC
public import Maths.Multitubes.NormalForms
public import Maths.Multitubes.PotentialRigidity
public import Maths.Multitubes.Switching
public import Maths.Multitubes.Symmetric
public import Maths.Multitubes.Frustration
public import Maths.Multitubes.ElementsGraph
public import Maths.Multitubes.ThresholdGraph
public import Maths.Multitubes.ThresholdObservations
public import Maths.Multitubes.PeriodicBellman
public import Maths.Multitubes.BoundaryStability
public import Maths.Multitubes.BoundaryCostStability
public import Maths.Multitubes.ChangedReturnCost
public import Maths.Multitubes.BoundaryEncoding
public import Maths.Multitubes.BoundaryClosure
public import Maths.Multitubes.BoundaryDecomposition
public import Maths.Multitubes.BoundaryResponse
public import Maths.Multitubes.BoundaryPresentation
public import Maths.Multitubes.BoundaryRealization
public import Maths.Multitubes.BoundaryInformation
public import Maths.Multitubes.RaisedEquilibria
public import Maths.Multitubes.BoundaryEquilibria
public import Maths.Multitubes.BoundaryMultiplicity
public import Maths.Multitubes.CountingBasis
public import Maths.Multitubes.CountingContexts
public import Maths.Multitubes.CountingGluing
public import Maths.Multitubes.CountingIndependence
public import Maths.Multitubes.CountingRounding
public import Maths.Multitubes.CountingScale
public import Maths.Multitubes.TwoPortCounts
public import Maths.Multitubes.TwoPortReduction
public import Maths.Multitubes.ComparableCounts
public import Maths.Multitubes.TwoPortDivisibility
public import Maths.Multitubes.EquilibriumInformation
public import Maths.Multitubes.ForcedEquilibria
public import Maths.Multitubes.PortGenerators
public import Maths.Multitubes.HiddenGenerators
public import Maths.Multitubes.EquilibriumPresentation
public import Maths.Multitubes.OptionalChains
public import Maths.Multitubes.BoundarySynthesis

-- Hypergraph constraints and multi-input transport
public import Maths.Multitubes.HypergraphConstraints
public import Maths.Multitubes.Hypergraph.JoinTree
public import Maths.Multitubes.Hypergraph.Directed
public import Maths.Multitubes.Hypergraph.Reduction
public import Maths.Multitubes.Hypergraph.Derivation
public import Maths.Multitubes.Hypergraph.Backward

-- Transport: additive specialization and max-plus spectra
public import Maths.Multitubes.Additive.Budget
public import Maths.Multitubes.Additive.CycleCoefficient
public import Maths.Multitubes.Additive.SignedCycles
public import Maths.Multitubes.Additive.DirectedCirculation
public import Maths.Multitubes.Additive.CirculationDecomposition
public import Maths.Multitubes.Additive.RotationSet
public import Maths.Multitubes.Additive.Condensation
public import Maths.Multitubes.Additive.CriticalGraph
public import Maths.Multitubes.Additive.CycleMean
public import Maths.Multitubes.Additive.Cycles
public import Maths.Multitubes.Additive.Eigenvector
public import Maths.Multitubes.Additive.Exact
public import Maths.Multitubes.Additive.Mixed
public import Maths.Multitubes.Additive.MixedQuantitative
public import Maths.Multitubes.Additive.Potentials
public import Maths.Multitubes.Additive.Quantitative
public import Maths.Multitubes.Additive.ShortCycles

-- Transport: examples and counterexamples for the structural theory
public import Maths.Multitubes.Examples

-- Transport: max-affine specialization
public import Maths.Multitubes.MaxAffine.Additive
public import Maths.Multitubes.MaxAffine.ReachableLowerBounds
public import Maths.Multitubes.MaxAffine.Arithmetic
public import Maths.Multitubes.MaxAffine.Basic
public import Maths.Multitubes.MaxAffine.Contraction
public import Maths.Multitubes.MaxAffine.ContractiveGauge
public import Maths.Multitubes.MaxAffine.CycleRelaxation
public import Maths.Multitubes.MaxAffine.Duality
public import Maths.Multitubes.MaxAffine.Eigenproblem
public import Maths.Multitubes.MaxAffine.Farkas
public import Maths.Multitubes.MaxAffine.FixedPoint
public import Maths.Multitubes.MaxAffine.GaugeFeasibility
public import Maths.Multitubes.MaxAffine.GaugeHolonomy
public import Maths.Multitubes.MaxAffine.JoinSemidirect
public import Maths.Multitubes.MaxAffine.LeastEigenvalue
public import Maths.Multitubes.MaxAffine.Paths
public import Maths.Multitubes.MaxAffine.PolicySpectrum
public import Maths.Multitubes.MaxAffine.RadiusFixedPoint
public import Maths.Multitubes.MaxAffine.ReducibleExamples
public import Maths.Multitubes.MaxAffine.Relaxation
public import Maths.Multitubes.MaxAffine.Scalar
public import Maths.Multitubes.MaxAffine.Sections
public import Maths.Multitubes.MaxAffine.Slopes
public import Maths.Multitubes.MaxAffine.Sparse
public import Maths.Multitubes.MaxAffine.Spectrum
public import Maths.Multitubes.MaxAffine.ContractionVerdict

-- Networks: Bellman operators of one and two players
public import Maths.Networks.ConcaveBellman
public import Maths.Networks.MinMaxBellman
public import Maths.Networks.MobiusFixedLevels
public import Maths.Networks.MinMaxDuality
public import Maths.Networks.MobiusFixedLattice
public import Maths.Networks.ParametricGerm
public import Maths.Networks.LassoFormula
public import Maths.Networks.MobiusSelection
public import Maths.Networks.ConcaveSelection
public import Maths.Networks.SubhomogeneousNetwork
public import Maths.Networks.ClampedMobius
public import Maths.Networks.ClampedMobiusHeight
public import Maths.Networks.ClampedMobiusResidual
public import Maths.Networks.ClampedWalk
public import Maths.Networks.MinMaxMobiusHeight
public import Maths.Networks.MinSubhomogeneousNetwork
public import Maths.Networks.ClosedWalkThreshold
public import Maths.Networks.EdgeRetuning
public import Maths.Networks.ConcaveDynamics
public import Maths.Networks.ConcaveGenerators
public import Maths.Networks.MinMaxGerm
public import Maths.Networks.MinMaxGermHigher
public import Maths.Networks.MinMaxLeastFixedPoint
public import Maths.Networks.SingleSourceReduction
public import Maths.Networks.ReciprocalConjugation
public import Maths.Networks.MeanPayoffEncoding
public import Maths.Networks.MeanPayoffGate
public import Maths.Networks.MinMaxMixedGeneration
public import Maths.Networks.AffineMobiusConjugation
public import Maths.Networks.WorstCaseExecution
public import Maths.Networks.MobiusTightField
public import Maths.Networks.MobiusTopValues
public import Maths.Networks.MobiusActivated
public import Maths.Networks.Linearization
public import Maths.Networks.ConcaveLinearization
public import Maths.Networks.MinMaxStrategyGerm
public import Maths.Networks.MinMaxGermExamples
public import Maths.Networks.MobiusTightCycle
public import Maths.Networks.MinMaxRecovery
public import Maths.Networks.EquilibriumCount
public import Maths.Networks.ClippedUpper
public import Maths.Networks.ClippedRecovery
public import Maths.Networks.MobiusRecovery
public import Maths.Networks.MobiusTailComparison
public import Maths.Networks.MobiusPrecision
public import Maths.Networks.ScalingPrecision
public import Maths.Networks.EquilibriumExamples
public import Maths.Networks.MinMaxClippedCorrection

-- Networks: strategy iteration and Howard's algorithm
public import Maths.Networks.StrategyIteration.MaxStrategyIteration
public import Maths.Networks.StrategyIteration.MaxStrategyHowardRule
public import Maths.Networks.StrategyIteration.DiscountedStrategyIteration
public import Maths.Networks.StrategyIteration.DiscountedValue
public import Maths.Networks.StrategyIteration.DiscountedSubdivision
public import Maths.Networks.StrategyIteration.HowardIteration
public import Maths.Networks.StrategyIteration.HowardLexicographic
public import Maths.Networks.StrategyIteration.HowardBounds
public import Maths.Networks.StrategyIteration.HowardDiscount
public import Maths.Networks.StrategyIteration.HowardForced
public import Maths.Networks.StrategyIteration.HowardDominated
public import Maths.Networks.StrategyIteration.HowardPendant
public import Maths.Networks.StrategyIteration.HowardGated
public import Maths.Networks.StrategyIteration.HowardGatedBase
public import Maths.Networks.StrategyIteration.HowardGatedPassage
public import Maths.Networks.StrategyIteration.HowardGatedSteps
public import Maths.Networks.StrategyIteration.HowardGatedRings
public import Maths.Networks.StrategyIteration.HowardGatedOpen
public import Maths.Networks.StrategyIteration.HowardGatedClose
public import Maths.Networks.StrategyIteration.HowardGatedLex
public import Maths.Networks.StrategyIteration.HowardGatedTail
public import Maths.Networks.StrategyIteration.HowardGatedFinal
public import Maths.Networks.StrategyIteration.HowardGatedLexFinal
public import Maths.Networks.StrategyIteration.HowardGatedLexTail
public import Maths.Networks.StrategyIteration.HowardGatedLexRun
public import Maths.Networks.StrategyIteration.HowardPerturbation
public import Maths.Networks.StrategyIteration.HowardExplicit
public import Maths.Networks.StrategyIteration.HowardGatedPerturbation
public import Maths.Networks.StrategyIteration.HowardGatedStrategyIteration
public import Maths.Networks.StrategyIteration.HowardGatedRun
public import Maths.Networks.StrategyIteration.HowardGatedConsequences
public import Maths.Networks.StrategyIteration.HowardGatedMatrix
public import Maths.Networks.StrategyIteration.HowardGatedPadded

/-!
# Maths

This umbrella imports the whole library.  Six groups sit under it.  The first four depend on
mathlib alone and on nothing else here; `Maths.Multitubes` consumes them, and `Maths.Networks`
builds on all five.

`Maths.Graph` is the combinatorics of directed multigraphs with edge identities: typed walks,
monoid labels and sums of walks, strongly connected components, flow conservation for walk edge
multiplicities, Eulerian trails, infinite walks, zero-charge lassos, and positional strategies
with their plays.  `Maths.Recursion` is the scalar theory of affine and max-affine transfer
summaries: their monoid completion, fixed points, the Loynes and two-sided reflections, and the
cyclic and inverse-coordinate estimates.  `Maths.LinearProgramming` is the theorem of the
alternative by Fourier-Motzkin elimination together with standard-form linear programming --
feasibility, optimality, extreme-point sparsity, and duality -- and the normalized certificates
of finite inequality systems.  `Maths.Algebra` carries the join-semidirect label algebra.

`Maths.Multitubes` is the theory the other four serve: operator-labelled transition
graphs, their walks, holonomy, exact, lax, oplax, and mixed-polarity sections, with categorical and
strongly connected normal forms, complete-lattice closure, the generation of Bellman fixed
points by holonomy fixed points, backward relaxation of upper bounds, gain-graph switching and
balance, additive cycle and circulation duality with its max-plus spectral theory, and max-affine
transport.

`Maths.Networks` is the theory of Bellman operators of transports on chains for particular
classes of edge maps, with one player taking maxima and possibly a second taking minima:
uniqueness, selection and stability of fixed points for concave, Möbius and subhomogeneous edge
maps, one-sided germs of fixed points, mean-payoff games, and strategy iteration with the lower
bounds for Howard's algorithm.

Import `Maths.Multitubes.Basic` when only the structural walk semantics -- the
computational graph, walks, holonomy, and sections -- are required.
-/
