/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.ForcedActivation
public import Maths.Multitubes.ElementsGraph
public import Maths.Multitubes.FiniteBellman
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Cover
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Interval.Finset.Basic

/-!
# The threshold graph of a transport on finite chains

The vertex `(v, a)` represents the inequality `a ≤ x v`. Edges of the graph of elements
propagate thresholds across the transport, and downward cover edges propagate them to the
next smaller threshold in the same fiber. The lower data force one threshold per fiber.
In a fixed active set the active levels form a nonempty initial segment in each fiber.
Its greatest level is forced or supported by a transport edge, so the levels solve the
max-equations.

## Main definitions

* `Maths.Transport.thresholdGraph` adds descending cover edges to the graph of elements.
* `Maths.Transport.activeThresholds` and `Maths.Transport.forcedThresholds` encode a family
  and the prescribed lower data.

## Main results

* `Maths.Transport.thresholdActivationOrderIso` identifies the solutions with fixed active
  sets of the threshold graph.
* `Maths.Transport.thresholdComponentOrderIso` classifies all solutions by upward-closed
  choices of its unforced cyclic components.
* `Maths.Transport.exists_isLeast_fixedPoint_thresholdGraph` computes the least solution
  by reachability from the forced thresholds.
* `Maths.Transport.existsUnique_fixedPoint_iff_thresholdGraph` characterizes uniqueness by
  reachability of every cyclic component.

## References

* N. Tamura, A. Taga, S. Kitagawa and M. Banbara, *Compiling finite linear CSP into SAT*,
  Constraints 14 (2009), 254–272, for the order encoding of finite domains.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} [∀ v, LinearOrder (F v)]
variable {T : Transport G F}

/-- A downward edge in a fiber joins an upper level to the level that it covers. -/
abbrev ThresholdCover (F : V → Type*) [∀ v, LinearOrder (F v)] :=
  (v : V) × {ab : F v × F v // ab.1 ⋖ ab.2}

/-- The graph of elements with one additional edge down each cover in each fiber. -/
abbrev thresholdGraph (T : Transport G F) :
    EdgeGraph (Σ v, F v) ((Σ e, F (G.source e)) ⊕ ThresholdCover F) where
  source := Sum.elim T.elementsGraph.source fun ⟨v, ab⟩ => ⟨v, ab.val.2⟩
  target := Sum.elim T.elementsGraph.target fun ⟨v, ab⟩ => ⟨v, ab.val.1⟩

/-- Active thresholds of a family form the principal initial segment in each fiber. -/
def activeThresholds (x : ∀ v, F v) : Set (Σ v, F v) := {p | p.2 ≤ x p.1}

/-- The forced threshold at each vertex is the prescribed lower bound. -/
def forcedThresholds (lower : ∀ v, F v) : Set (Σ v, F v) := {p | p.2 = lower p.1}

/-- Inclusion of active thresholds is pointwise order on families. -/
theorem activeThresholds_subset_iff {x y : ∀ v, F v} :
    activeThresholds x ⊆ activeThresholds y ↔ x ≤ y :=
  ⟨fun h v => h (show (⟨v, x v⟩ : Σ v, F v) ∈ activeThresholds x from le_rfl),
    fun h p hp => le_trans hp (h p.1)⟩

variable [∀ v, Finite (F v)]

/-- Descending through the covers reaches every lesser threshold in the same fiber. -/
theorem thresholdGraph_reaches_of_le (T : Transport G F) {v : V} {a b : F v} (h : a ≤ b) :
    Nonempty (T.thresholdGraph.Walk ⟨v, b⟩ ⟨v, a⟩) := by
  let := LocallyFiniteOrder.ofFiniteIcc fun a b : F v => (Set.Icc a b).toFinite
  have hcov := le_iff_reflTransGen_covBy.mp h
  clear h
  induction hcov with
  | refl => exact ⟨.nil⟩
  | @tail b c _ hbc ih =>
      exact ⟨(EdgeGraph.Walk.singleton (G := T.thresholdGraph)
        (.inr ⟨v, (b, c), hbc⟩)).append ih.some⟩

/-- Every fixed active set is the set of thresholds of a family. Its value in each fiber
is the greatest active level there. -/
theorem exists_activeThresholds_eq_of_fixed {lower : ∀ v, F v} {A : Set (Σ v, F v)}
    (hA : T.thresholdGraph.activationStep (forcedThresholds lower) A = A) :
    ∃ x, activeThresholds x = A := by
  have fiberMax (v : V) : ∃ a, IsGreatest {b : F v | ⟨v, b⟩ ∈ A} a := by
    let S := {b : F v | (⟨v, b⟩ : Σ v, F v) ∈ A}
    have hl : lower v ∈ S := hA.le (show (⟨v, lower v⟩ : Σ v, F v) ∈
      T.thresholdGraph.activationStep (forcedThresholds lower) A from Or.inl rfl)
    obtain ⟨a, ha, hmax⟩ := S.toFinite.exists_maximal ⟨_, hl⟩
    exact ⟨a, ha, fun b hb => le_of_not_gt fun h => h.not_ge (hmax hb h.le)⟩
  choose x hx using fiberMax
  refine ⟨x, Set.ext fun ⟨v, b⟩ => ⟨fun hb => ?_, fun hb => (hx v).2 hb⟩⟩
  apply (EdgeGraph.reachesComponent_iff_mem_of_activationStep_eq hA _).mp
  exact ⟨⟨v, x v⟩, (hx v).1, toSCC_le_toSCC_iff.mpr (T.thresholdGraph_reaches_of_le hb)⟩

variable [Finite E]

/-- For monotone transport on finite chains a family solves the max-equations exactly when
its active thresholds form a fixed point of forced activation. -/
theorem activationStep_activeThresholds_eq_iff (hm : T.IsMonotone) (lower x : ∀ v, F v) :
    T.thresholdGraph.activationStep (forcedThresholds lower) (activeThresholds x) =
      activeThresholds x ↔ T.finiteBellman lower x = x := by
  let H := T.thresholdGraph
  let A := activeThresholds x
  constructor
  · intro hA
    have forward (e) (h : H.source e ∈ A) : H.target e ∈ A := hA.le (Or.inr ⟨e, h, rfl⟩)
    have hl (v : V) : lower v ≤ x v :=
      show (⟨v, lower v⟩ : Σ v, F v) ∈ A from hA.le (Or.inl rfl)
    have he (e : E) : T.edgeMap e (x (G.source e)) ≤ x (G.target e) :=
      forward (.inl ⟨e, x (G.source e)⟩) le_rfl
    refine le_antisymm (finiteBellman_le_iff.mpr ⟨hl, he⟩) fun v => ?_
    have terms := (finiteBellman_le_iff (T := T) (lower := lower) (x := x)).mp le_rfl
    have ha : (⟨v, x v⟩ : Σ v, F v) ∈ A := le_rfl
    rcases hA.ge ha with hf | ⟨⟨e, a⟩ | ⟨u, ⟨⟨a, b⟩, hab⟩⟩, hs, ht⟩
    · exact (show x v = lower v from hf) ▸ terms.1 v
    · change (⟨G.target e, T.edgeMap e a⟩ : Σ v, F v) = ⟨v, x v⟩ at ht
      obtain rfl := congrArg Sigma.fst ht
      have hval := eq_of_heq (Sigma.mk.inj ht).2
      exact hval ▸ ((hm e hs).trans (terms.2 e))
    · change (⟨u, a⟩ : Σ v, F v) = ⟨v, x v⟩ at ht
      obtain rfl := congrArg Sigma.fst ht
      have hval := eq_of_heq (Sigma.mk.inj ht).2
      exact (hab.lt.not_ge (hval ▸ hs : b ≤ a)).elim
  · intro hx
    obtain ⟨hl, he⟩ := finiteBellman_le_iff.mp hx.le
    apply Set.Subset.antisymm
    · rintro p (hf | ⟨⟨e, a⟩ | ⟨v, ⟨⟨a, b⟩, hab⟩⟩, hs, rfl⟩)
      · exact (show p.2 = lower p.1 from hf).le.trans (hl p.1)
      · exact ((hm e hs).trans (he e))
      · exact hab.le.trans hs
    · rintro ⟨v, a⟩ (ha : a ≤ x v)
      rcases ha.lt_or_eq with hlt | rfl
      · let := LocallyFiniteOrder.ofFiniteIcc fun a b : F v => (Set.Icc a b).toFinite
        obtain ⟨b, hab, hb⟩ := exists_covBy_le_of_lt hlt
        exact Or.inr ⟨.inr ⟨v, (a, b), hab⟩, hb, rfl⟩
      · rcases finiteBellman_apply_eq_or (T := T) lower x v with hl | ⟨e, rfl, he⟩
        · exact Or.inl (hx ▸ hl)
        · rw [hx, fiberCast_rfl] at he
          exact Or.inr ⟨.inl ⟨e, x (G.source e)⟩, le_rfl, congrArg _ he.symm⟩

/-- Solutions ordered pointwise correspond to fixed sets of active thresholds under inclusion. -/
noncomputable def thresholdActivationOrderIso (hm : T.IsMonotone) (lower : ∀ v, F v) :
    {x // T.finiteBellman lower x = x} ≃o
      {A // T.thresholdGraph.activationStep (forcedThresholds lower) A = A} := by
  let encode (x : {x // T.finiteBellman lower x = x}) :
      {A // T.thresholdGraph.activationStep (forcedThresholds lower) A = A} :=
    ⟨activeThresholds x.val, (activationStep_activeThresholds_eq_iff hm lower x.val).mpr x.property⟩
  have reflects {x y} : encode x ≤ encode y ↔ x ≤ y := activeThresholds_subset_iff
  refine { toEquiv := Equiv.ofBijective encode ⟨?_, ?_⟩, map_rel_iff' := reflects }
  · intro x y h
    exact le_antisymm (reflects.mp h.le) (reflects.mp h.ge)
  · intro A
    obtain ⟨x, hx⟩ := exists_activeThresholds_eq_of_fixed A.property
    have h := A.property
    rw [← hx] at h
    exact ⟨⟨x, (activationStep_activeThresholds_eq_iff hm lower x).mp h⟩, Subtype.ext hx⟩

/-- A threshold lies below the least solution exactly when it is reachable in the threshold
graph from a prescribed lower bound. -/
theorem exists_isLeast_fixedPoint_thresholdGraph (hm : T.IsMonotone) (lower : ∀ v, F v) :
    ∃ x, IsLeast {y | T.finiteBellman lower y = y} x ∧ ∀ v (a : F v), a ≤ x v ↔
      ∃ u, Nonempty (T.thresholdGraph.Walk ⟨u, lower u⟩ ⟨v, a⟩) := by
  have hl := EdgeGraph.isLeast_activationStep (G := T.thresholdGraph) (forcedThresholds lower)
  obtain ⟨x, hx⟩ := exists_activeThresholds_eq_of_fixed hl.1
  have hfix := hl.1
  rw [← hx] at hfix
  refine ⟨x, ⟨(activationStep_activeThresholds_eq_iff hm lower x).mp hfix, fun y hy => ?_⟩, ?_⟩
  · apply activeThresholds_subset_iff.mp
    rw [hx]
    exact hl.2 ((activationStep_activeThresholds_eq_iff hm lower y).mpr hy)
  · intro v a
    change (⟨v, a⟩ : Σ v, F v) ∈ activeThresholds x ↔ _
    rw [hx]
    constructor
    · rintro ⟨⟨u, b⟩, (hb : b = lower u), h⟩
      exact ⟨u, hb ▸ toSCC_le_toSCC_iff.mp h⟩
    · rintro ⟨u, w⟩
      exact ⟨⟨u, lower u⟩, rfl, toSCC_le_toSCC_iff.mpr w⟩

/-- The solution lattice of a finite-chain transport is the inclusion order on upward-closed
sets of cyclic threshold components unreachable from the forced thresholds. -/
noncomputable def thresholdComponentOrderIso [Finite V] (hm : T.IsMonotone) (lower : ∀ v, F v) :
    {x // T.finiteBellman lower x = x} ≃o
      {U : Set (T.thresholdGraph.UnforcedCyclicSCC (forcedThresholds lower)) // IsUpperSet U} :=
  (thresholdActivationOrderIso hm lower).trans (EdgeGraph.activationOrderIso _)

/-- Decoding an upward-closed choice activates precisely the thresholds reachable from a
forced threshold or a chosen component. -/
theorem activeThresholds_thresholdComponentOrderIso_symm [Finite V] (hm : T.IsMonotone)
    (lower : ∀ v, F v)
    (U : {U : Set (T.thresholdGraph.UnforcedCyclicSCC (forcedThresholds lower)) // IsUpperSet U}) :
    activeThresholds ((thresholdComponentOrderIso hm lower).symm U).val =
      T.thresholdGraph.activationFromComponents (forcedThresholds lower) U.val :=
  congrArg Subtype.val ((thresholdActivationOrderIso hm lower).apply_symm_apply
    ((EdgeGraph.activationOrderIso (G := T.thresholdGraph) (forcedThresholds lower)).symm U))

/-- The unique-solution criterion on the threshold graph: every cyclic component is reachable
from a forced threshold. -/
theorem existsUnique_fixedPoint_iff_thresholdGraph [Finite V] (hm : T.IsMonotone)
    (lower : ∀ v, F v) :
    (∃! x, T.finiteBellman lower x = x) ↔
      ∀ c, T.thresholdGraph.IsCyclicSCC c → T.thresholdGraph.ReachesComponent
        (forcedThresholds lower) c :=
  (thresholdActivationOrderIso hm lower).toEquiv.existsUnique_subtype_congr.trans
    (EdgeGraph.existsUnique_activationStep_iff _)

end Maths.Transport
