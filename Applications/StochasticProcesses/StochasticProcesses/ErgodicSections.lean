/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.Dynamics.Ergodic.Function

/-!
# Ergodicity and exact pullback sections

Measure-preserving edge maps between possibly different measured state spaces pull back
observables modulo almost-everywhere equality. For observables with values in a nonempty metrizable
space, a closed walk with ergodic holonomy forces an exact section to be constant at its base.
Pullback propagates that constant to every vertex with a forward walk to the base.

## Main definitions

* `StochasticProcesses.observablePullbackTransport` - pullback on observable classes.

## Main results

* `StochasticProcesses.measurePreserving_walkMap` - every walk preserves the measures.
* `StochasticProcesses.walkMap_reverse_eq_compMeasurePreserving` - reversed walk transport
  is pullback along the forward composite.
* `StochasticProcesses.isSection_observablePullback_iff_exists_const` - a single ergodic
  closed-walk composite at a base reachable from every vertex forces a common constant.
-/

noncomputable section

@[expose] public section

namespace StochasticProcesses

open Maths MeasureTheory TopologicalSpace

variable {V E : Type*} {G : EdgeGraph V E} {State : V → Type*}
variable (T : Transport G State) {A : Type*} [TopologicalSpace A]
variable [∀ vertex, MeasurableSpace (State vertex)]
variable {μ : (vertex : V) → Measure (State vertex)}
variable (hk : ∀ edge, MeasurePreserving (T.edgeMap edge) (μ (G.source edge)) (μ (G.target edge)))

include hk in
/-- The forward composite along any walk preserves the source and target measures. -/
theorem measurePreserving_walkMap {start finish : V} (walk : G.Walk start finish) :
    MeasurePreserving (T.walkMap walk) (μ start) (μ finish) := by
  induction walk with
  | nil => exact MeasurePreserving.id _
  | concat edge walk ih => exact (hk edge).comp ih

/-- Pull back almost-everywhere observable classes along the reversed edges. -/
def observablePullbackTransport :
    Transport G.reverse (fun vertex => AEEqFun (State vertex) A (μ vertex)) where
  edgeMap edge f := f.compMeasurePreserving (T.edgeMap edge) (hk edge)

/-- Reversed walk transport is pullback by the forward composite. -/
theorem walkMap_reverse_eq_compMeasurePreserving {start finish : V}
    (walk : G.Walk start finish) (f : AEEqFun (State finish) A (μ finish)) :
    (observablePullbackTransport T hk).walkMap walk.reverse f =
      f.compMeasurePreserving (T.walkMap walk) (measurePreserving_walkMap T hk walk) := by
  induction walk with
  | nil => simp [Transport.walkMap]
  | concat edge walk ih =>
      rw [EdgeGraph.Walk.reverse_concat edge walk, Transport.walkMap_append,
        Transport.walkMap_singleton, ih]
      exact (AEEqFun.compMeasurePreserving_comp f (hk edge)
        (measurePreserving_walkMap T hk walk)).symm

private theorem compMeasurePreserving_const {start finish : V}
    {f : State start → State finish} (hf : MeasurePreserving f (μ start) (μ finish)) (c : A) :
    AEEqFun.compMeasurePreserving (AEEqFun.const (State finish) c) f hf =
      AEEqFun.const (State start) c :=
  AEEqFun.compMeasurePreserving_mk aestronglyMeasurable_const hf

/-- Exact sections are precisely the families equal to one constant in every fiber,
provided an ergodic closed walk exists at a base reachable from every vertex. -/
theorem isSection_observablePullback_iff_exists_const [MetrizableSpace A] [Nonempty A] {base : V}
    (cycle : G.Walk base base) (hergodic : Ergodic (T.holonomy cycle) (μ base))
    (hreach : ∀ vertex, Nonempty (G.Walk vertex base))
    (family : (vertex : V) → AEEqFun (State vertex) A (μ vertex)) :
    (observablePullbackTransport T hk).IsSection family ↔
      ∃ c : A, ∀ vertex, family vertex = AEEqFun.const (State vertex) c := by
  constructor
  · intro hsection
    have hfixed := hsection.walkMap_eq cycle.reverse
    rw [walkMap_reverse_eq_compMeasurePreserving] at hfixed
    obtain ⟨c, hc⟩ := hergodic.eq_const_of_compMeasurePreserving_eq hfixed
    refine ⟨c, fun vertex => ?_⟩
    obtain ⟨walk⟩ := hreach vertex
    have hwalk := hsection.walkMap_eq walk.reverse
    rw [walkMap_reverse_eq_compMeasurePreserving, hc, compMeasurePreserving_const] at hwalk
    exact hwalk.symm
  · rintro ⟨c, hc⟩ edge
    change (family (G.target edge)).compMeasurePreserving (T.edgeMap edge) (hk edge) = _
    rw [hc, hc]
    exact compMeasurePreserving_const (hk edge) c

end StochasticProcesses
