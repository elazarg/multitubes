/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

-- Label algebra
public import Maths.Algebra.JoinSemidirect

-- Graph and walk combinatorics
public import Maths.Graph.EdgeGraph
public import Maths.Graph.WalkLabel
public import Maths.Graph.Condensation
public import Maths.Graph.PathCategory
public import Maths.Graph.FlatPathFunctor
public import Maths.Graph.Quiver
public import Maths.Graph.Morphism
public import Maths.Graph.Circulation
public import Maths.Graph.EulerianTrail
public import Maths.Graph.InfiniteWalk
public import Maths.Graph.ZeroChargeLasso

-- Scalar recursions
public import Maths.Recursion.TransferSummary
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
public import Maths.Recursion.ConcaveWindow
public import Maths.Recursion.NonexpansiveCrossing
public import Maths.Recursion.Subhomogeneous
public import Maths.Recursion.ConcavePiecewiseLinear
public import Maths.Recursion.MonomialMap
public import Maths.Recursion.LivenessRounds
public import Maths.Recursion.UpperClampedLine
public import Maths.Recursion.MobiusField
public import Maths.Recursion.UnitIntervalChart
public import Maths.Recursion.QuadraticFixedPointDegree
public import Maths.Recursion.AffineCycleSum
public import Maths.Recursion.LogMobius
public import Maths.Recursion.MobiusCycleProduct

-- Linear programming: Fourier-Motzkin elimination and standard-form duality
public import Maths.LinearProgramming.FourierMotzkin
public import Maths.LinearProgramming.CertificateCheck
public import Maths.LinearProgramming.StandardForm
public import Maths.LinearProgramming.Duality
public import Maths.LinearProgramming.NormalizedFarkas
public import Maths.LinearProgramming.ScaleCover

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
public import Maths.Multitubes.Worklist
public import Maths.Multitubes.FilteredClosure
public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.ConcaveBellman
public import Maths.Multitubes.MinMaxBellman
public import Maths.Multitubes.CheapestWitness
public import Maths.Multitubes.WeightedSeeds
public import Maths.Multitubes.MobiusFixedLevels
public import Maths.Multitubes.MaxStrategyIteration
public import Maths.Multitubes.MaxStrategyHowardRule
public import Maths.Multitubes.MinMaxDuality
public import Maths.Multitubes.MobiusFixedLattice
public import Maths.Multitubes.ParametricGerm
public import Maths.Multitubes.LassoFormula
public import Maths.Multitubes.MobiusSelection
public import Maths.Multitubes.ConcaveSelection
public import Maths.Multitubes.BackwardRelaxation
public import Maths.Multitubes.SubhomogeneousNetwork
public import Maths.Multitubes.ConcaveDynamics
public import Maths.Multitubes.ConcaveGenerators
public import Maths.Multitubes.MinMaxGerm
public import Maths.Multitubes.MinMaxGermHigher
public import Maths.Multitubes.MinMaxLeastFixedPoint
public import Maths.Multitubes.SingleSourceReduction
public import Maths.Multitubes.ReciprocalConjugation
public import Maths.Multitubes.MeanPayoffEncoding
public import Maths.Multitubes.MeanPayoffGate
public import Maths.Multitubes.MinMaxMixedGeneration
public import Maths.Multitubes.DiscountedStrategyIteration
public import Maths.Multitubes.DiscountedValue
public import Maths.Multitubes.DiscountedSubdivision
public import Maths.Multitubes.AffineMobiusConjugation
public import Maths.Multitubes.WorstCaseExecution
public import Maths.Multitubes.MobiusTightField
public import Maths.Multitubes.MobiusTopValues
public import Maths.Multitubes.MobiusActivated
public import Maths.Multitubes.Linearization
public import Maths.Multitubes.ConcaveLinearization
public import Maths.Multitubes.MinMaxStrategyGerm
public import Maths.Multitubes.MinMaxGermExamples
public import Maths.Multitubes.MobiusTightCycle
public import Maths.Multitubes.MinMaxRecovery
public import Maths.Multitubes.MinMaxClippedCorrection
public import Maths.Multitubes.Morphism
public import Maths.Multitubes.Relational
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

-- Transport: finite inequality certificates
public import Maths.Multitubes.FiniteInequality.Arithmetic
public import Maths.Multitubes.FiniteInequality.Basic
public import Maths.Multitubes.FiniteInequality.CertificateCheck
public import Maths.Multitubes.FiniteInequality.Parametric
public import Maths.Multitubes.FiniteInequality.Quantitative
public import Maths.Multitubes.FiniteInequality.Sparse
public import Maths.Multitubes.FiniteInequality.OptimalCertificate

-- Transport: additive specialization and max-plus spectra
public import Maths.Multitubes.Additive.Budget
public import Maths.Multitubes.Additive.SignedCycles
public import Maths.Multitubes.Additive.CirculationDecomposition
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
public import Maths.Multitubes.MaxAffine.HowardIteration
public import Maths.Multitubes.MaxAffine.HowardLexicographic
public import Maths.Multitubes.MaxAffine.HowardBounds
public import Maths.Multitubes.MaxAffine.HowardDiscount
public import Maths.Multitubes.MaxAffine.HowardForced
public import Maths.Multitubes.MaxAffine.HowardGated
public import Maths.Multitubes.MaxAffine.HowardGatedBase
public import Maths.Multitubes.MaxAffine.HowardGatedPassage
public import Maths.Multitubes.MaxAffine.HowardGatedSteps
public import Maths.Multitubes.MaxAffine.HowardGatedRings
public import Maths.Multitubes.MaxAffine.HowardGatedOpen
public import Maths.Multitubes.MaxAffine.HowardGatedClose
public import Maths.Multitubes.MaxAffine.HowardGatedLex
public import Maths.Multitubes.MaxAffine.HowardGatedTail
public import Maths.Multitubes.MaxAffine.HowardGatedFinal
public import Maths.Multitubes.MaxAffine.HowardGatedLexFinal
public import Maths.Multitubes.MaxAffine.HowardGatedLexTail
public import Maths.Multitubes.MaxAffine.HowardGatedLexRun
public import Maths.Multitubes.MaxAffine.HowardPerturbation
public import Maths.Multitubes.MaxAffine.HowardGatedPerturbation
public import Maths.Multitubes.MaxAffine.HowardGatedStrategyIteration
public import Maths.Multitubes.MaxAffine.HowardGatedRun
public import Maths.Multitubes.MaxAffine.HowardGatedConsequences

/-!
# Maths

This umbrella imports the whole library.  Five groups sit under it.  The first four depend on
mathlib alone and on nothing else here; the fifth consumes all four.

`Maths.Graph` is the combinatorics of directed multigraphs with edge identities: typed walks,
monoid labels and sums of walks, strongly connected components, flow conservation for walk edge
multiplicities, Eulerian trails, infinite walks, and zero-charge lassos.  `Maths.Recursion` is
the scalar theory of affine and max-affine transfer summaries: their monoid completion, fixed
points, the Loynes and two-sided reflections, and the cyclic and inverse-coordinate estimates.
`Maths.LinearProgramming` is the theorem of the alternative by Fourier-Motzkin elimination
together with standard-form linear programming -- feasibility, optimality, extreme-point
sparsity, and duality.  `Maths.Algebra` carries the join-semidirect label algebra.

`Maths.Multitubes` is the theory the other four serve: operator-labelled transition
graphs, their walks, holonomy, exact, lax, oplax, and mixed-polarity sections, with categorical and
strongly connected normal forms, complete-lattice closure, gain-graph switching and balance,
additive cycle and circulation duality with its max-plus spectral theory, finite inequality
certificates, and max-affine transport.

Import `Maths.Multitubes.Basic` when only the structural walk semantics -- the
computational graph, walks, holonomy, and sections -- are required.
-/
