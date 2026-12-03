/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Additive.CriticalGraph
public import Maths.Multitubes.Additive.CycleCoefficient
public import Mathlib.Analysis.Convex.Combination

import Maths.Multitubes.Additive.Cycles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Set.Finite.List

/-!
# Directed circulations and critical edges

Nonnegative balanced edge flows of total mass one form the convex hull of the normalized
edge multiplicities of simple cycles. A flow attains a cycle mean bound exactly when every
edge in its positive support is critical at that bound.

## Main definitions

* `Maths.AdditiveTransport.IsNormalizedCirculation`: a nonnegative balanced flow of mass one.
* `Maths.AdditiveTransport.simpleCycleCoefficients`: the normalized edge multiplicities of
  simple directed cycles.

## Main results

* `Maths.AdditiveTransport.normalizedCirculation_eq_convexHull_simpleCycles`: the
  convex hull description of normalized circulations.
* `Maths.AdditiveTransport.exists_simpleCycle_decomposition`: a finite convex combination
  of simple cycle coefficients representing a normalized circulation.
* `Maths.AdditiveTransport.circulationValue_eq_iff_forall_isCriticalEdge`:
  a normalized circulation attains an upper bound on cycle means precisely when all
  its positive edges are critical.
* `Maths.AdditiveTransport.isGreatest_circulationValue`: the maximum cycle mean is the
  greatest normalized circulation value.
* `Maths.AdditiveTransport.isMaximizingCirculation_iff_forall_isCriticalEdge`: the
  normalized circulations maximizing the objective are exactly those supported on critical edges.
-/

@[expose] public section

namespace Maths.AdditiveTransport

open scoped BigOperators

variable {V E : Type*}

/-- A nonnegative edge flow of mass one, with equal outgoing and incoming flow at each vertex. -/
def IsNormalizedCirculation [Fintype E] [DecidableEq V] (G : EdgeGraph V E)
    (flow : E → ℝ) : Prop :=
  (∀ edge, 0 ≤ flow edge) ∧ (∑ edge, flow edge) = 1 ∧
    ∀ v, (∑ edge with G.source edge = v, flow edge) =
      ∑ edge with G.target edge = v, flow edge

/-- The edge multiplicities of a nonempty closed walk, divided by its length, form a
normalized circulation. -/
theorem cycleCoefficient_isNormalizedCirculation
    [Fintype E] [DecidableEq E] [DecidableEq V] {G : EdgeGraph V E} {v : V}
    (cycle : G.Walk v v) (hne : 0 < cycle.length) :
    IsNormalizedCirculation G (cycleCoefficient cycle) := by
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  · simp only [cycleCoefficient, ← Finset.sum_div]
    rw [show (∑ edge, (cycle.edgeMultiplicity edge : ℝ)) = cycle.length by
      exact_mod_cast cycle.sum_edgeMultiplicity_eq_length]
    exact div_self (by exact_mod_cast hne.ne')
  · intro vertex
    simp only [cycleCoefficient, ← Finset.sum_div]
    apply congrArg (fun total : ℝ => total / cycle.length)
    exact_mod_cast cycle.edgeMultiplicity_balanced vertex

/-- The normalized edge-multiplicity vectors of simple directed cycles. -/
def simpleCycleCoefficients [DecidableEq E] (G : EdgeGraph V E) : Set (E → ℝ) :=
  {point | ∃ (v : V) (cycle : G.Walk v v), cycle.IsSimpleCycle ∧ cycleCoefficient cycle = point}

/-- There are finitely many normalized multiplicity vectors of simple cycles of a finite graph. -/
theorem finite_simpleCycleCoefficients [Fintype V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) : (simpleCycleCoefficients G).Finite := by
  let boundedLists : Set (List E) := {edges | edges.length ≤ Fintype.card V}
  have hfinite : boundedLists.Finite := List.finite_length_le _ _
  apply (hfinite.image edgeListCoefficient).subset
  rintro point ⟨v, cycle, hsimple, rfl⟩
  refine ⟨cycle.edges, ?_, (cycleCoefficient_eq_edgeListCoefficient cycle).symm⟩
  change cycle.edges.length ≤ Fintype.card V
  simpa only [EdgeGraph.Walk.edges_length] using hsimple.length_le_card

private theorem sum_mul_endpoint_eq [Fintype E] [Fintype V] [DecidableEq V]
    {G : EdgeGraph V E} {flow : E → ℝ} (hflow : IsNormalizedCirculation G flow)
    (φ : V → ℝ) :
    ∑ edge, flow edge * φ (G.source edge) = ∑ edge, flow edge * φ (G.target edge) := by
  rw [← Finset.sum_fiberwise Finset.univ G.source (fun edge => flow edge * φ (G.source edge)),
    ← Finset.sum_fiberwise Finset.univ G.target (fun edge => flow edge * φ (G.target edge))]
  apply Finset.sum_congr rfl
  intro v _
  have regroup (endpoint : E → V) :
      (∑ edge with endpoint edge = v, flow edge * φ (endpoint edge)) =
        (∑ edge with endpoint edge = v, flow edge) * φ v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro edge hedge
    rw [(Finset.mem_filter.mp hedge).2]
  rw [regroup, regroup, hflow.2.2 v]

private theorem sum_mul_negDefect_eq [Fintype E] [Fintype V] [DecidableEq V]
    {G : EdgeGraph V E} {flow : E → ℝ} (hflow : IsNormalizedCirculation G flow)
    (weight : E → ℝ) (level : ℝ) (φ : V → ℝ) :
    ∑ edge, flow edge * -defect G (fun e => weight e - level) φ edge =
      level - ∑ edge, flow edge * weight edge := by
  simp only [defect, mul_neg, mul_sub, mul_add, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hflow.2.1, one_mul, sum_mul_endpoint_eq hflow φ]
  ring

private theorem exists_shiftedPotential [Finite E] {G : EdgeGraph V E}
    {weight : E → ℝ} {level : ℝ}
    (hcycle : ∀ (v : V) (cycle : G.Walk v v), walkSum weight cycle ≤ cycle.length * level) :
    ∃ φ, IsPotential G (fun e => weight e - level) φ := by
  apply (exists_isPotential_iff_forall_closedWalk_nonpos _).2
  intro v cycle
  rw [walkSum_sub_const, nsmul_eq_mul]
  exact sub_nonpos.mpr (hcycle v cycle)

/-- A bound on all cycle means also bounds the value of any normalized circulation. -/
theorem circulationValue_le_of_forall_cycleMean_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : EdgeGraph V E} {flow : E → ℝ} (hflow : IsNormalizedCirculation G flow)
    {weight : E → ℝ} {level : ℝ}
    (hcycle : ∀ (v : V) (cycle : G.Walk v v), walkSum weight cycle ≤ cycle.length * level) :
    ∑ edge, flow edge * weight edge ≤ level := by
  obtain ⟨φ, hφ⟩ := exists_shiftedPotential hcycle
  have hdefect := (isPotential_iff_forall_defect_nonpos G _ φ).mp hφ
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun edge _ =>
    mul_nonneg (hflow.1 edge) (neg_nonneg.mpr (hdefect edge))
  rw [sum_mul_negDefect_eq hflow weight level φ] at hsum
  exact sub_nonneg.mp hsum

private theorem continuousLinearMap_eq_sum [Fintype E] [DecidableEq E]
    (functional : (E → ℝ) →L[ℝ] ℝ) (point : E → ℝ) :
    functional point = ∑ edge, point edge * functional (Pi.single edge 1) := by
  calc
    functional point = functional (∑ edge, Pi.single edge (point edge)) := by
      rw [LinearMap.sum_single_apply]
    _ = ∑ edge, point edge * functional (Pi.single edge 1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro edge _
      rw [show point edge = point edge • (1 : ℝ) by simp, Pi.single_smul, map_smul]
      simp

/-- Every normalized circulation belongs to the convex hull of the normalized coefficient
vectors of simple directed cycles. -/
theorem normalizedCirculation_mem_convexHull_simpleCycles
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (flow : E → ℝ) (hflow : IsNormalizedCirculation G flow) :
    flow ∈ convexHull ℝ (simpleCycleCoefficients G) := by
  by_contra hnot
  obtain ⟨functional, level, hseparate, hflowLevel⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ (simpleCycleCoefficients G))
      ((finite_simpleCycleCoefficients G).isClosed_convexHull ℝ) hnot
  let weight : E → ℝ := fun edge => functional (Pi.single edge 1)
  have hsimple (v : V) (cycle : G.Walk v v) (hcycle : cycle.IsSimpleCycle) :
      walkSum weight cycle ≤ cycle.length * level := by
    have hmem : cycleCoefficient cycle ∈ simpleCycleCoefficients G := ⟨v, cycle, hcycle, rfl⟩
    have hlt := hseparate _ (subset_convexHull ℝ _ hmem)
    rw [continuousLinearMap_eq_sum] at hlt
    change (∑ edge, cycleCoefficient cycle edge * weight edge) < level at hlt
    change FiniteInequality.certificateValue weight (cycleCoefficient cycle) < level at hlt
    rw [certificateValue_cycleCoefficient] at hlt
    have hlength : (0 : ℝ) < cycle.length := by exact_mod_cast hcycle.1
    simpa only [mul_comm] using ((div_lt_iff₀ hlength).mp hlt).le
  have hcycle := (forall_closedWalk_mean_le_iff_simpleCycle weight level).2 hsimple
  rw [continuousLinearMap_eq_sum] at hflowLevel
  exact (not_lt_of_ge (circulationValue_le_of_forall_cycleMean_le hflow hcycle)) hflowLevel

/-- A finite convex combination of simple directed cycles represents any normalized circulation. -/
theorem exists_simpleCycle_decomposition
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (flow : E → ℝ) (hflow : IsNormalizedCirculation G flow) :
    ∃ (ι : Type) (_ : Fintype ι) (convexWeight : ι → ℝ) (base : ι → V)
      (cycle : ∀ i, G.Walk (base i) (base i)),
      (∀ i, 0 ≤ convexWeight i) ∧ (∑ i, convexWeight i) = 1 ∧
      (∀ i, (cycle i).IsSimpleCycle) ∧
      ∀ edge, flow edge = ∑ i, convexWeight i * cycleCoefficient (cycle i) edge := by
  have hmem := normalizedCirculation_mem_convexHull_simpleCycles G flow hflow
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, inst, convexWeight, point, hnonneg, hsum, hpoint, hflowSum⟩ := hmem
  let base : ι → V := fun i => (hpoint i).choose
  let cycle : ∀ i, G.Walk (base i) (base i) := fun i => (hpoint i).choose_spec.choose
  have hcycle (i : ι) : (cycle i).IsSimpleCycle := (hpoint i).choose_spec.choose_spec.1
  have hpointEq (i : ι) : cycleCoefficient (cycle i) = point i :=
    (hpoint i).choose_spec.choose_spec.2
  refine ⟨ι, inst, convexWeight, base, cycle, hnonneg, hsum, hcycle, ?_⟩
  intro edge
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpointEq]
    using congrFun hflowSum.symm edge

/-- The set of normalized circulations is the convex hull of simple cycle coefficients. -/
theorem normalizedCirculation_eq_convexHull_simpleCycles
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : EdgeGraph V E) :
    {flow | IsNormalizedCirculation G flow} = convexHull ℝ (simpleCycleCoefficients G) := by
  apply Set.Subset.antisymm (fun flow hflow =>
    normalizedCirculation_mem_convexHull_simpleCycles G flow hflow)
  apply convexHull_min
  · rintro flow ⟨v, cycle, hcycle, rfl⟩
    exact cycleCoefficient_isNormalizedCirculation cycle hcycle.1
  · intro f hf g hg a b ha hb hab
    change IsNormalizedCirculation G f at hf
    change IsNormalizedCirculation G g at hg
    change IsNormalizedCirculation G (a • f + b • g)
    refine ⟨fun e => add_nonneg (mul_nonneg ha (hf.1 e)) (mul_nonneg hb (hg.1 e)), ?_, ?_⟩
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hf.2.1, hg.2.1, mul_one] using hab
    · intro v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf.2.2 v, hg.2.2 v]

private theorem exists_simpleCycle_in_positive_support
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {flow : E → ℝ} {edge : E}
    (hflow : IsNormalizedCirculation G flow) (hedge : 0 < flow edge) :
    ∃ (v : V) (cycle : G.Walk v v), cycle.IsSimpleCycle ∧ edge ∈ cycle.edges ∧
      ∀ e ∈ cycle.edges, 0 < flow e := by
  obtain ⟨ι, inst, coefficient, base, cycle, hnonneg, -, hsimple, hsum⟩ :=
    exists_simpleCycle_decomposition G flow hflow
  have hterm (i : ι) (e : E) : 0 ≤ coefficient i * cycleCoefficient (cycle i) e :=
    mul_nonneg (hnonneg i) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [hsum] at hedge
  obtain ⟨i, -, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hterm i edge)).mp hedge
  have hcoeff := pos_of_mul_pos_left hi (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmem : edge ∈ (cycle i).edges := by
    have hcount := pos_of_mul_pos_right hi (hnonneg i)
    apply ((cycle i).edgeMultiplicity_pos_iff_mem_edges _).mp
    by_contra h
    have hzero : (cycle i).edgeMultiplicity edge = 0 := by omega
    simp [cycleCoefficient, hzero] at hcount
  refine ⟨base i, cycle i, hsimple i, hmem, ?_⟩
  intro e he
  have hcount := ((cycle i).edgeMultiplicity_pos_iff_mem_edges e).mpr he
  have hcoefficientPos : 0 < cycleCoefficient (cycle i) e :=
    div_pos (by exact_mod_cast hcount) (by exact_mod_cast (hsimple i).1)
  rw [hsum]
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => hterm j e)).mpr
    ⟨i, Finset.mem_univ i, mul_pos hcoeff hcoefficientPos⟩

/-- A normalized circulation attains an upper bound on closed-walk means exactly when every
edge on which it is positive is critical at that bound. -/
theorem circulationValue_eq_iff_forall_isCriticalEdge
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {flow : E → ℝ} (hflow : IsNormalizedCirculation G flow)
    {weight : E → ℝ} {level : ℝ}
    (hcycle : ∀ (v : V) (cycle : G.Walk v v), walkSum weight cycle ≤ cycle.length * level) :
    (∑ edge, flow edge * weight edge) = level ↔
      ∀ edge, 0 < flow edge → IsCriticalEdge G weight level edge := by
  obtain ⟨φ, hφ⟩ := exists_shiftedPotential hcycle
  have hdefect := (isPotential_iff_forall_defect_nonpos G _ φ).mp hφ
  have hnonneg (edge : E) (_ : edge ∈ Finset.univ) :
      0 ≤ flow edge * -defect G (fun e => weight e - level) φ edge :=
    mul_nonneg (hflow.1 edge) (neg_nonneg.mpr (hdefect edge))
  have hzero := Finset.sum_eq_zero_iff_of_nonneg hnonneg
  rw [sum_mul_negDefect_eq hflow weight level φ, sub_eq_zero, eq_comm] at hzero
  rw [hzero]
  constructor
  · intro htight edge hedge
    obtain ⟨v, cycle, hsimple, hmem, hsupport⟩ :=
      exists_simpleCycle_in_positive_support hflow hedge
    have htightCycle (e : E) (he : e ∈ cycle.edges) :
        defect G (fun e => weight e - level) φ e = 0 := by
      rcases mul_eq_zero.mp (htight e (Finset.mem_univ e)) with h | h
      · exact ((hsupport e he).ne' h).elim
      · exact neg_eq_zero.mp h
    have hshift : walkSum (fun e => weight e - level) cycle = 0 := by
      rw [walkSum_eq_of_forall_defect_eq_zero cycle htightCycle, sub_self]
    rw [walkSum_sub_const, nsmul_eq_mul, sub_eq_zero] at hshift
    exact isCriticalEdge_of_mem_edges cycle hsimple.1 hshift hmem
  · intro hcritical edge _
    rcases (hflow.1 edge).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [defect_eq_zero_of_isCriticalEdge hφ (hcritical edge h), neg_zero, mul_zero]

/-- An attained upper bound on closed-walk means is the maximum value over normalized
circulations. -/
theorem isGreatest_circulationValue
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {weight : E → ℝ} {level : ℝ}
    (hbound : ∀ (v : V) (cycle : G.Walk v v), walkSum weight cycle ≤ cycle.length * level)
    (hattained : ∃ (v : V) (cycle : G.Walk v v),
      0 < cycle.length ∧ walkSum weight cycle = cycle.length * level) :
    IsGreatest
      ((fun flow : E → ℝ => ∑ edge, flow edge * weight edge) ''
        {flow | IsNormalizedCirculation G flow}) level := by
  constructor
  · obtain ⟨v, cycle, hpos, hmean⟩ := hattained
    refine ⟨cycleCoefficient cycle, cycleCoefficient_isNormalizedCirculation cycle hpos, ?_⟩
    change FiniteInequality.certificateValue weight (cycleCoefficient cycle) = level
    have hlength : (0 : ℝ) < cycle.length := by exact_mod_cast hpos
    rw [certificateValue_cycleCoefficient, div_eq_iff hlength.ne', hmean, mul_comm]
  · rintro _ ⟨flow, hflow, rfl⟩
    exact circulationValue_le_of_forall_cycleMean_le hflow hbound

/-- At the maximum cycle mean, a normalized circulation maximizes the objective exactly when
its positive support lies in the critical graph. -/
theorem isMaximizingCirculation_iff_forall_isCriticalEdge
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {weight : E → ℝ} {level : ℝ}
    {flow : E → ℝ} (hflow : IsNormalizedCirculation G flow)
    (hbound : ∀ (v : V) (cycle : G.Walk v v), walkSum weight cycle ≤ cycle.length * level)
    (hattained : ∃ (v : V) (cycle : G.Walk v v),
      0 < cycle.length ∧ walkSum weight cycle = cycle.length * level) :
    (∀ other, IsNormalizedCirculation G other →
      (∑ edge, other edge * weight edge) ≤ ∑ edge, flow edge * weight edge) ↔
      ∀ edge, 0 < flow edge → IsCriticalEdge G weight level edge := by
  rw [← circulationValue_eq_iff_forall_isCriticalEdge hflow hbound]
  constructor
  · intro hmax
    obtain ⟨other, hother, heq⟩ := (isGreatest_circulationValue hbound hattained).1
    exact le_antisymm (circulationValue_le_of_forall_cycleMean_le hflow hbound)
      (heq ▸ hmax other hother)
  · intro heq other hother
    rw [heq]
    exact circulationValue_le_of_forall_cycleMean_le hother hbound

end Maths.AdditiveTransport
