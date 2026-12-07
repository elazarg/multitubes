/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Additive.Potentials
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Walk budgets are exactly bounded potentials

Let `weight` be real edge data on an arbitrary directed multigraph.  The **budget** is the
supremum of the weights of all finite walks.  A potential in the sense of
`Maths.AdditiveTransport.IsPotential` rises by at least the weight across every edge; it is
*bounded* when its range is bounded above and below, and its **oscillation** is
`sSup (range φ) - sInf (range φ)`.

The main theorem is a duality with no hypothesis on the vertex or edge type: a bounded potential
exists exactly when the walk weights are bounded above, and then the budget is the least
oscillation of a bounded potential.  The least value is attained by the supremum of the weights
of the walks arriving at each vertex, which is also the least nonnegative potential.
Pointwise upper bounds on arrivals suffice for this least-potential conclusion. The uniform
budget controls its oscillation over all vertices.

With finitely many edges, nonpositive closed walks give a uniform bound on walk weights.
With infinitely many edges, even an acyclic graph can have arbitrarily heavy walks between
a single pair of vertices.

## Main definitions

* `Maths.AdditiveTransport.oscillation`: the spread of the range of a real function.
* `Maths.AdditiveTransport.walkWeights`: the weights of all finite walks.
* `Maths.AdditiveTransport.HasFiniteBudget` and `Maths.AdditiveTransport.budget`: the walk
  weights are bounded above, and their supremum.
* `Maths.AdditiveTransport.budgetEN`: the same budget as a totally defined `ℝ≥0∞`.
* `Maths.AdditiveTransport.supIncomingWeight`: the supremum of the weights of the walks
  arriving at a vertex.
* `Maths.AdditiveTransport.IsBoundedPotential`: a potential with bounded range.

## Main results

* `Maths.AdditiveTransport.isLeast_supIncomingWeight_of_bddAbove`: pointwise boundedness
  gives the least nonnegative potential even when its range is unbounded above.
* `Maths.AdditiveTransport.hasFiniteBudget_iff_forall_closedWalk_nonpos`: on finite edge sets,
  nonpositive closed walks characterize a finite budget.
* `Maths.AdditiveTransport.hasFiniteBudget_iff_exists_boundedPotential`: the budget is finite
  exactly when a bounded potential exists.
* `Maths.AdditiveTransport.budget_eq_oscillation_supIncomingWeight` and
  `Maths.AdditiveTransport.isLeast_oscillation`: strong duality, the budget is the minimum
  oscillation of a bounded potential, attained by `supIncomingWeight`.  The two inequalities
  `Maths.AdditiveTransport.budget_le_oscillation` and
  `Maths.AdditiveTransport.oscillation_supIncomingWeight_le_budget` hold separately.
* `Maths.AdditiveTransport.budgetEN_eq_iInf_oscillation`: the same duality with no finiteness
  hypothesis, in `ℝ≥0∞`, both sides being `⊤` in the unbounded case.
* `Maths.AdditiveTransport.isLeast_supIncomingWeight` and
  `Maths.AdditiveTransport.supIncomingWeight_le_iff`: Bellman characterization,
  `supIncomingWeight` is the least nonnegative potential.
* `Maths.AdditiveTransport.not_hasFiniteBudget_of_positive_cycle` and
  `Maths.AdditiveTransport.not_exists_boundedPotential_of_positive_cycle`: a closed walk of
  positive weight forces an infinite budget, hence excludes bounded potentials.

## Implementation notes

No sign condition on the weights is needed.  The empty walk makes `0` a walk weight, so the
budget and `supIncomingWeight` are nonnegative whenever they are finite.

The oscillation is taken over *all* vertices, not only over those touched by an edge, and the
duality is nevertheless exact: `supIncomingWeight` is globally nonnegative and globally bounded
by the budget, so its oscillation over all vertices is already at most the budget.

No maximizing walk is assumed to exist: `supIncomingWeight` is a supremum, and its edge
inequality is obtained by extending an arbitrary walk by one edge.

## References

* R. Bellman, *On a routing problem*, Quart. Appl. Math. 16 (1958), 87-90, for shortest-path
  potentials.
* R. Dechter, I. Meiri and J. Pearl, *Temporal constraint networks*, Artificial Intelligence 49
  (1991), 61-95, Theorem 3.1, for shortest-path distances as extremal solutions of difference
  constraints.

## Tags

potential, budget, oscillation, duality, max-plus, Bellman equation
-/

@[expose] public section

namespace Maths

namespace AdditiveTransport

open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE}

/-- Oscillation of a real-valued function: the spread of its range.  For an unbounded function
the value is junk, and every statement about it carries an explicit boundedness hypothesis. -/
noncomputable def oscillation (f : V → ℝ) : ℝ :=
  sSup (Set.range f) - sInf (Set.range f)

/-- The oscillation of a function with bounded range is nonnegative. -/
theorem oscillation_nonneg {f : V → ℝ}
    (hA : BddAbove (Set.range f)) (hB : BddBelow (Set.range f)) : 0 ≤ oscillation f := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [oscillation, Set.range_eq_empty f, Real.sSup_empty, Real.sInf_empty]
  · have := csInf_le_csSup (Set.range_nonempty f) hB hA
    simpa [oscillation, sub_nonneg] using this

variable (G : EdgeGraph V E) (weight : E → ℝ)

/-- The weights of the finite walks of a weighted directed multigraph. -/
def walkWeights : Set ℝ :=
  {value | ∃ (start finish : V) (walk : G.Walk start finish), walkSum weight walk = value}

/-- The walk weights are bounded above. -/
def HasFiniteBudget : Prop := BddAbove (walkWeights G weight)

/-- The budget: the supremum of the walk weights.  When the walk weights are unbounded this is
junk; every statement about it carries a `HasFiniteBudget` hypothesis, or is stated for
`budgetEN`. -/
noncomputable def budget : ℝ := sSup (walkWeights G weight)

/-- The supremum of the weights of the finite walks arriving at a vertex. -/
noncomputable def supIncomingWeight (vertex : V) : ℝ := sSup (incomingWeights G weight vertex)

/-- A potential whose range is bounded above and below. -/
structure IsBoundedPotential (φ : V → ℝ) : Prop where
  /-- The range of the potential is bounded above. -/
  bddAbove : BddAbove (Set.range φ)
  /-- The range of the potential is bounded below. -/
  bddBelow : BddBelow (Set.range φ)
  /-- The edge increment inequality. -/
  isPotential : IsPotential G weight φ

variable {G weight}

theorem mem_walkWeights {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk ∈ walkWeights G weight :=
  ⟨start, finish, walk, rfl⟩

theorem incomingWeights_subset_walkWeights (vertex : V) :
    incomingWeights G weight vertex ⊆ walkWeights G weight := by
  rintro value ⟨start, walk, rfl⟩
  exact mem_walkWeights walk

theorem walkSum_mem_incomingWeights {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk ∈ incomingWeights G weight finish :=
  ⟨start, walk, rfl⟩

/-- The budget is nonnegative: when it is finite the empty walk is among the walk weights, and
otherwise it is the junk value `0`. -/
theorem budget_nonneg : 0 ≤ budget G weight := by
  by_cases h : HasFiniteBudget G weight
  · rcases isEmpty_or_nonempty V with hV | hV
    · simp [budget, walkWeights, Real.sSup_empty]
    · obtain ⟨vertex⟩ := hV
      exact le_csSup h (incomingWeights_subset_walkWeights vertex
        (zero_mem_incomingWeights (G := G) weight vertex))
  · simp [budget, Real.sSup_of_not_bddAbove h]

/-- Under a finite budget, every walk weight is at most the budget. -/
theorem walkSum_le_budget (h : HasFiniteBudget G weight) {start finish : V}
    (walk : G.Walk start finish) : walkSum weight walk ≤ budget G weight :=
  le_csSup h (mem_walkWeights walk)

/-- A nonnegative bound on every walk weight bounds the budget. -/
theorem budget_le {c : ℝ} (hc : 0 ≤ c)
    (hwalk : ∀ {start finish : V} (walk : G.Walk start finish), walkSum weight walk ≤ c) :
    budget G weight ≤ c :=
  Real.sSup_le (by rintro x ⟨start, finish, walk, rfl⟩; exact hwalk walk) hc

theorem bddAbove_incomingWeights_of_hasFiniteBudget (h : HasFiniteBudget G weight)
    (vertex : V) : BddAbove (incomingWeights G weight vertex) :=
  h.mono (incomingWeights_subset_walkWeights vertex)

/-- The supremum at an endpoint is nonnegative whenever the incoming weights there are bounded. -/
theorem supIncomingWeight_nonneg_of_bddAbove {v : V} (hb : BddAbove (incomingWeights G weight v)) :
    0 ≤ supIncomingWeight G weight v :=
  le_csSup hb (zero_mem_incomingWeights weight v)

/-- A finite budget gives a nonnegative supremum at every endpoint. -/
theorem supIncomingWeight_nonneg (h : HasFiniteBudget G weight) (vertex : V) :
    0 ≤ supIncomingWeight G weight vertex :=
  supIncomingWeight_nonneg_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h vertex)

/-- Bounding arrivals at the endpoint suffices to bound a walk by their supremum. -/
theorem walkSum_le_supIncomingWeight_of_bddAbove {u v : V}
    (hb : BddAbove (incomingWeights G weight v)) (p : G.Walk u v) :
    walkSum weight p ≤ supIncomingWeight G weight v :=
  le_csSup hb (walkSum_mem_incomingWeights p)

/-- A finite budget bounds a walk by the supremum at its endpoint. -/
theorem walkSum_le_supIncomingWeight (h : HasFiniteBudget G weight) {start finish : V}
    (walk : G.Walk start finish) : walkSum weight walk ≤ supIncomingWeight G weight finish :=
  walkSum_le_supIncomingWeight_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h _) walk

/-- Any common upper bound on arrivals bounds their supremum. The empty walk supplies zero. -/
theorem supIncomingWeight_le_of_forall {c : ℝ} {v : V}
    (h : ∀ {u : V} (p : G.Walk u v), walkSum weight p ≤ c) : supIncomingWeight G weight v ≤ c :=
  csSup_le ⟨_, zero_mem_incomingWeights weight v⟩ (by rintro _ ⟨u, p, rfl⟩; exact h p)

/-- A nonnegative bound on every walk arriving at a vertex bounds its supremum there. -/
theorem supIncomingWeight_le {c : ℝ} {finish : V} (hc : 0 ≤ c)
    (hwalk : ∀ {start : V} (walk : G.Walk start finish), walkSum weight walk ≤ c) :
    supIncomingWeight G weight finish ≤ c :=
  Real.sSup_le (by rintro x ⟨start, walk, rfl⟩; exact hwalk walk) hc

/-- Under a finite budget, `supIncomingWeight` never exceeds the budget. -/
theorem supIncomingWeight_le_budget (h : HasFiniteBudget G weight) (vertex : V) :
    supIncomingWeight G weight vertex ≤ budget G weight :=
  supIncomingWeight_le_of_forall fun walk => walkSum_le_budget h walk

/-! ### Bounded potentials -/

/-- Every walk weight is bounded by the oscillation of a bounded potential. -/
theorem IsBoundedPotential.walkSum_le_oscillation {φ : V → ℝ}
    (hφ : IsBoundedPotential G weight φ) {start finish : V} (walk : G.Walk start finish) :
    walkSum weight walk ≤ oscillation φ := by
  have h1 : φ finish ≤ sSup (Set.range φ) := le_csSup hφ.bddAbove ⟨finish, rfl⟩
  have h2 : sInf (Set.range φ) ≤ φ start := csInf_le hφ.bddBelow ⟨start, rfl⟩
  have h3 := hφ.isPotential.walkSum_add_le walk
  simp only [oscillation]
  linarith

/-- A bounded potential bounds the walk weights. -/
theorem IsBoundedPotential.hasFiniteBudget {φ : V → ℝ}
    (hφ : IsBoundedPotential G weight φ) : HasFiniteBudget G weight :=
  ⟨oscillation φ, by
    rintro x ⟨start, finish, walk, rfl⟩
    exact hφ.walkSum_le_oscillation walk⟩

/-- Weak duality: the budget is at most the oscillation of any bounded potential. -/
theorem budget_le_oscillation {φ : V → ℝ} (hφ : IsBoundedPotential G weight φ) :
    budget G weight ≤ oscillation φ :=
  budget_le (oscillation_nonneg hφ.bddAbove hφ.bddBelow) fun walk =>
    hφ.walkSum_le_oscillation walk

/-! ### The supremum of arriving weights is an optimal potential -/

/-- Pointwise bounded arrivals yield the least nonnegative potential, their vertexwise supremum. -/
theorem isLeast_supIncomingWeight_of_bddAbove (hb : ∀ v, BddAbove (incomingWeights G weight v)) :
    IsLeast {φ : V → ℝ | 0 ≤ φ ∧ IsPotential G weight φ} (supIncomingWeight G weight) := by
  change IsLeast _ (fun v => sSup (incomingWeights G weight v))
  simpa only [incomingValues_zero] using
    isLeast_sSup_incomingValues (G := G) (weight := weight) (lower := 0)
      (by simpa only [incomingValues_zero] using hb)

/-- A finite budget supplies the pointwise bounds for the supremum potential. -/
theorem isPotential_supIncomingWeight (h : HasFiniteBudget G weight) :
    IsPotential G weight (supIncomingWeight G weight) :=
  (isLeast_supIncomingWeight_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h)).1.2

/-- Under a finite budget, `supIncomingWeight` is a bounded potential. -/
theorem isBoundedPotential_supIncomingWeight (h : HasFiniteBudget G weight) :
    IsBoundedPotential G weight (supIncomingWeight G weight) where
  bddAbove := ⟨budget G weight, by
    rintro x ⟨vertex, rfl⟩
    exact supIncomingWeight_le_budget h vertex⟩
  bddBelow := ⟨0, by
    rintro x ⟨vertex, rfl⟩
    exact supIncomingWeight_nonneg h vertex⟩
  isPotential := isPotential_supIncomingWeight h

theorem sSup_range_supIncomingWeight_le_budget (h : HasFiniteBudget G weight) :
    sSup (Set.range (supIncomingWeight G weight)) ≤ budget G weight :=
  Real.sSup_le (by
    rintro x ⟨vertex, rfl⟩
    exact supIncomingWeight_le_budget h vertex) budget_nonneg

/-- Under pointwise bounds, the least nonnegative potential has infimum zero: subtracting
its infimum preserves the edge inequalities and leaves a nonnegative potential. -/
theorem sInf_range_supIncomingWeight_of_bddAbove (hb : ∀ v, BddAbove (incomingWeights G weight v)) :
    sInf (Set.range (supIncomingWeight G weight)) = 0 := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · simp [Set.range_eq_empty, Real.sInf_empty]
  obtain ⟨v⟩ := hne
  let φ := supIncomingWeight G weight
  let m := sInf (Set.range φ)
  have h := isLeast_supIncomingWeight_of_bddAbove hb
  have hbelow : 0 ∈ lowerBounds (Set.range φ) := by
    rintro _ ⟨u, rfl⟩
    exact h.1.1 u
  have hm : ∀ u, m ≤ φ u := fun u => csInf_le ⟨0, hbelow⟩ (Set.mem_range_self u)
  have hshift : IsPotential G weight (fun u => φ u - m) := by
    intro e
    have he : φ (G.source e) + weight e ≤ φ (G.target e) := h.1.2 e
    change φ (G.source e) - m + weight e ≤ φ (G.target e) - m
    linarith
  have hv : φ v ≤ φ v - m := h.2 ⟨fun u => sub_nonneg.mpr (hm u), hshift⟩ v
  exact le_antisymm (by change m ≤ 0; linarith) (le_csInf ⟨φ v, v, rfl⟩ fun _ hu => hbelow hu)

/-- A finite budget makes the infimum of the arriving-weight suprema nonnegative. -/
theorem sInf_range_supIncomingWeight_nonneg (h : HasFiniteBudget G weight) :
    0 ≤ sInf (Set.range (supIncomingWeight G weight)) :=
  (sInf_range_supIncomingWeight_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h)).ge

/-- The oscillation of `supIncomingWeight` is at most the budget. -/
theorem oscillation_supIncomingWeight_le_budget (h : HasFiniteBudget G weight) :
    oscillation (supIncomingWeight G weight) ≤ budget G weight := by
  have hA := sSup_range_supIncomingWeight_le_budget h
  have hB := sInf_range_supIncomingWeight_nonneg h
  simp only [oscillation]
  linarith

/-- **Budget theorem.**  The walk weights are bounded above exactly when a bounded potential
exists.  The forward witness is `supIncomingWeight`. -/
theorem hasFiniteBudget_iff_exists_boundedPotential :
    HasFiniteBudget G weight ↔ ∃ φ : V → ℝ, IsBoundedPotential G weight φ :=
  ⟨fun h => ⟨_, isBoundedPotential_supIncomingWeight h⟩, fun ⟨_, hφ⟩ => hφ.hasFiniteBudget⟩

/-- **Strong duality.**  The budget equals the oscillation of `supIncomingWeight`. -/
theorem budget_eq_oscillation_supIncomingWeight (h : HasFiniteBudget G weight) :
    budget G weight = oscillation (supIncomingWeight G weight) :=
  le_antisymm (budget_le_oscillation (isBoundedPotential_supIncomingWeight h))
    (oscillation_supIncomingWeight_le_budget h)

/-- **Strong duality, packaged.**  The budget is the least oscillation of a bounded potential,
and the least value is attained. -/
theorem isLeast_oscillation (h : HasFiniteBudget G weight) :
    IsLeast {c : ℝ | ∃ φ : V → ℝ, IsBoundedPotential G weight φ ∧ oscillation φ = c}
      (budget G weight) :=
  ⟨⟨_, isBoundedPotential_supIncomingWeight h,
      (budget_eq_oscillation_supIncomingWeight h).symm⟩,
    by rintro c ⟨φ, hφ, rfl⟩; exact budget_le_oscillation hφ⟩

/-- `supIncomingWeight` attains the budget as its supremum. -/
theorem sSup_range_supIncomingWeight (h : HasFiniteBudget G weight) :
    sSup (Set.range (supIncomingWeight G weight)) = budget G weight := by
  have hA := sSup_range_supIncomingWeight_le_budget h
  have hB := sInf_range_supIncomingWeight_nonneg h
  have hosc := budget_eq_oscillation_supIncomingWeight h
  simp only [oscillation] at hosc
  linarith

/-- `supIncomingWeight` has infimum zero. -/
theorem sInf_range_supIncomingWeight (h : HasFiniteBudget G weight) :
    sInf (Set.range (supIncomingWeight G weight)) = 0 :=
  sInf_range_supIncomingWeight_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h)

/-! ### Bellman characterization -/

/-- Every nonnegative potential dominates `supIncomingWeight`.  No finiteness hypothesis is
needed: the potential itself bounds the weights of the walks arriving at each vertex. -/
theorem supIncomingWeight_le_of_isPotential {φ : V → ℝ} (hnonneg : 0 ≤ φ)
    (hφ : IsPotential G weight φ) (vertex : V) : supIncomingWeight G weight vertex ≤ φ vertex :=
  csSup_le ⟨_, zero_mem_incomingWeights weight vertex⟩ (by
    have h := hφ.upperBounds_incomingValues hnonneg vertex
    rw [incomingValues_zero] at h
    exact fun _ hx => h hx)

/-- **Bellman characterization.**  Under a finite budget, `supIncomingWeight` is the least
nonnegative potential, in the pointwise order. -/
theorem isLeast_supIncomingWeight (h : HasFiniteBudget G weight) :
    IsLeast {φ : V → ℝ | 0 ≤ φ ∧ IsPotential G weight φ} (supIncomingWeight G weight) :=
  isLeast_supIncomingWeight_of_bddAbove (bddAbove_incomingWeights_of_hasFiniteBudget h)

/-- The finite-budget specialization of the one-vertex Bellman upper-bound test. -/
theorem supIncomingWeight_le_iff (h : HasFiniteBudget G weight) (vertex : V) (c : ℝ) :
    supIncomingWeight G weight vertex ≤ c ↔
      0 ≤ c ∧ ∀ edge : E, G.target edge = vertex →
        supIncomingWeight G weight (G.source edge) + weight edge ≤ c := by
  have hb := bddAbove_incomingWeights_of_hasFiniteBudget h vertex
  simpa only [incomingValues_zero, Pi.zero_apply, supIncomingWeight] using
    sSup_incomingValues_le_iff (lower := 0) (by simpa only [incomingValues_zero] using hb) c

/-! ### Positive closed walks destroy every bounded potential -/

/-- A closed walk of positive weight forces an infinite budget. -/
theorem not_hasFiniteBudget_of_positive_cycle {base : V} (cycle : G.Walk base base)
    (hcycle : 0 < walkSum weight cycle) : ¬ HasFiniteBudget G weight := by
  rintro h
  exact hcycle.not_ge ((isPotential_supIncomingWeight h).closedWalk_nonpos cycle)

/-- A closed walk of positive weight excludes bounded potentials. -/
theorem not_exists_boundedPotential_of_positive_cycle {base : V} (cycle : G.Walk base base)
    (hcycle : 0 < walkSum weight cycle) : ¬ ∃ φ : V → ℝ, IsBoundedPotential G weight φ :=
  fun ⟨_, hφ⟩ => hcycle.not_ge (hφ.isPotential.closedWalk_nonpos cycle)

/-- On a finite edge set, a finite budget is equivalent to nonpositivity of all closed walks. -/
theorem hasFiniteBudget_iff_forall_closedWalk_nonpos [Finite E] :
    HasFiniteBudget G weight ↔ ∀ v (c : G.Walk v v), walkSum weight c ≤ 0 := by
  refine ⟨fun h _ c => (isPotential_supIncomingWeight h).closedWalk_nonpos c, fun h => ?_⟩
  obtain ⟨b, hb⟩ := exists_bound_walkSum weight h
  exact ⟨b, by rintro _ ⟨u, v, p, rfl⟩; exact hb u v p⟩

/-! ### The budget as an extended nonnegative real -/

variable (G weight) in
/-- The budget as an extended nonnegative real.  This is totally defined and equals `⊤`
exactly when the walk weights are unbounded. -/
noncomputable def budgetEN : ℝ≥0∞ :=
  ⨆ (start : V) (finish : V) (walk : G.Walk start finish), ENNReal.ofReal (walkSum weight walk)

theorem ofReal_walkSum_le_budgetEN {start finish : V} (walk : G.Walk start finish) :
    ENNReal.ofReal (walkSum weight walk) ≤ budgetEN G weight :=
  le_iSup_of_le start (le_iSup_of_le finish
    (le_iSup (fun other : G.Walk start finish => ENNReal.ofReal (walkSum weight other)) walk))

/-- The extended budget is finite exactly when the walk weights are bounded above. -/
theorem budgetEN_lt_top_iff : budgetEN G weight < ⊤ ↔ HasFiniteBudget G weight := by
  constructor
  · intro h
    refine ⟨(budgetEN G weight).toReal, ?_⟩
    rintro x ⟨start, finish, walk, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).1 (ofReal_walkSum_le_budgetEN walk)
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (iSup_le fun start => iSup_le fun finish => iSup_le fun walk => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM (mem_walkWeights walk))

/-- The extended budget is `⊤` exactly when the walk weights are unbounded. -/
theorem budgetEN_eq_top_iff : budgetEN G weight = ⊤ ↔ ¬ HasFiniteBudget G weight := by
  rw [← budgetEN_lt_top_iff, not_lt_top_iff]

/-- Under a finite budget, the extended budget is the coercion of the budget. -/
theorem budgetEN_eq_ofReal_budget (h : HasFiniteBudget G weight) :
    budgetEN G weight = ENNReal.ofReal (budget G weight) := by
  have hne : budgetEN G weight ≠ ⊤ := (budgetEN_lt_top_iff.2 h).ne
  refine le_antisymm ?_ ?_
  · exact iSup_le fun start => iSup_le fun finish => iSup_le fun walk =>
      ENNReal.ofReal_le_ofReal (walkSum_le_budget h walk)
  · have hbudget : budget G weight ≤ (budgetEN G weight).toReal :=
      budget_le ENNReal.toReal_nonneg fun walk =>
        (ENNReal.ofReal_le_iff_le_toReal hne).1 (ofReal_walkSum_le_budgetEN walk)
    calc ENNReal.ofReal (budget G weight) ≤ ENNReal.ofReal (budgetEN G weight).toReal :=
          ENNReal.ofReal_le_ofReal hbudget
      _ = budgetEN G weight := ENNReal.ofReal_toReal hne

/-- **Strong duality without a finiteness hypothesis.**  In `ℝ≥0∞` the budget is always the
infimum of the oscillations of bounded potentials.  When no bounded potential exists the index
type is empty and both sides are `⊤`. -/
theorem budgetEN_eq_iInf_oscillation :
    budgetEN G weight =
      ⨅ φ : {φ : V → ℝ // IsBoundedPotential G weight φ}, ENNReal.ofReal (oscillation φ.1) := by
  by_cases h : HasFiniteBudget G weight
  · refine le_antisymm (le_iInf fun φ => ?_) ?_
    · rw [budgetEN_eq_ofReal_budget h]
      exact ENNReal.ofReal_le_ofReal (budget_le_oscillation φ.2)
    · refine le_trans (iInf_le _ ⟨_, isBoundedPotential_supIncomingWeight h⟩) ?_
      rw [budgetEN_eq_ofReal_budget h, ← budget_eq_oscillation_supIncomingWeight h]
  · have hempty : IsEmpty {φ : V → ℝ // IsBoundedPotential G weight φ} :=
      ⟨fun φ => h φ.2.hasFiniteBudget⟩
    rw [budgetEN_eq_top_iff.2 h, iInf_of_isEmpty, sInf_empty]

end AdditiveTransport

end Maths
