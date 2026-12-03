/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.InstrumentChannel
public import QuantumTransport.QubitDetector
public import QuantumTransport.DensityState
public import QuantumTransport.QubitDephasing
public import QuantumTransport.ReportWitness
public import QuantumTransport.PairedReports

/-!
# Quantum transport

Finite quantum instruments pull back observables along process edges.
Repeated detection admits finite-horizon and eventual upper certificates. For a detector with
separate reports at each stage, Kraus trajectories characterize the least cost of making one
report affect detection. Compatible faithful states force a lax observable section to satisfy
equality on every edge with a return walk.

## Main definitions

* `QuantumTransport.krausMap` - a heterogeneous finite Kraus map.
* `QuantumTransport.ofKrausFamily` - transport by edgewise Kraus maps.
* `QuantumTransport.discard` - the two-to-one-dimensional discard channel on
  positive cones.
* `QuantumTransport.FiniteInstrument` - normalized finite outcome branches.

## Main results

* `QuantumTransport.FiniteInstrument.channelEquiv` - finite instruments as unital channels.
* `QuantumTransport.exists_eventualDetection` - the least detection barrier.
* `QuantumTransport.QubitDetector.hitBy_eq` - the sharp geometric qubit detection effect.
* `QuantumTransport.walkMap_le_of_lax_or_exact` - propagation of lower bounds.
* `QuantumTransport.le_walkMap_of_oplax_or_exact` - propagation of upper bounds.
* `QuantumTransport.not_exists_discardLowerAdjoint` - the discard edge cannot
  be reversed by a lower adjoint.
* `QuantumTransport.edge_eq_of_return_walk` gives equality on returning channel edges.
* `QuantumTransport.preservesVertexStates_of_kraus_density` gives compatible faithful states
  from density propagation.
* `QuantumTransport.QubitDephasing.lax_iff_scalar` characterizes simultaneous bounds for the
  Pauli X and Z measurements.
* `QuantumTransport.reportSensitivity_eq_sum` expresses the detection loss in Kraus amplitudes.
* `QuantumTransport.isLeast_reportContextCost_iff` characterizes the minimum suppression cost.
* `QuantumTransport.exists_rationalReportContext_iff_not_reportClosure_le_ker` tests a rational
  suppression budget using the terminal subspace.

## Tags

quantum channel, Kraus map, transport, Löwner order, lower adjoint
-/
