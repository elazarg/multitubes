/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import StochasticProcesses.KernelTransport
import Mathlib.Data.Fintype.Lattice

/-!
# Exactness of lax sections under compatible probability laws

A family of vertex laws is compatible if each edge kernel sends its source law
to its target law. The mean of a lax section then decreases along forward walks.
An edge with a return walk has equal source and target means. For a finite mean,
this gives harmonicity on the support of the source law.

## Main definitions

* `StochasticProcesses.AreCompatibleLaws` - compatibility of vertex laws with edge kernels.

## Main results

* `StochasticProcesses.expect_le_of_laxSection` - monotonicity of means along forward walks.
* `StochasticProcesses.harmonic_on_support_of_returnWalk` - exactness on the source support.
* `StochasticProcesses.harmonic_of_returnWalk` - pointwise exactness under full source support.
* `StochasticProcesses.harmonic_on_support_of_stationary` - the one-loop stationary case.
* `StochasticProcesses.constant_of_finite_irreducible` - the finite irreducible minimum principle.
-/

@[expose] public section

namespace StochasticProcesses

open scoped ENNReal
open Maths

variable {S : Type*} {V E : Type*} {G : EdgeGraph V E} {State : V → Type*}
  {k : (e : E) → State (G.source e) → PMF (State (G.target e))}
  {law : (v : V) → PMF (State v)} {f : (v : V) → State v → ℝ≥0∞}

/-- Every edge kernel sends its source law to its target law. -/
def AreCompatibleLaws
    (k : (e : E) → State (G.source e) → PMF (State (G.target e)))
    (law : (v : V) → PMF (State v)) : Prop :=
  ∀ e, (law (G.source e)).bind (k e) = law (G.target e)

private theorem eq_on_support_of_expect_eq (p : PMF S) {g h : S → ℝ≥0∞}
    (hle : ∀ x, g x ≤ h x) (hfin : expect p g ≠ ∞) (heq : expect p g = expect p h)
    {x : S} (hx : x ∈ p.support) : g x = h x := by
  by_contra hne
  have hlt := ENNReal.mul_lt_mul_right ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)
    (lt_of_le_of_ne (hle x) hne)
  exact (ENNReal.tsum_lt_tsum hfin (fun y => mul_le_mul_right (hle y) (p y)) hlt).ne heq

private theorem expect_target_eq (hcompat : AreCompatibleLaws k law) (e : E) :
    expect (law (G.target e)) (f (G.target e)) =
      expect (law (G.source e)) (kernelStar (k e) (f (G.target e))) := by
  rw [← hcompat e, expect_bind]
  rfl

/-- For compatible vertex laws, the mean of a lax section decreases along forward walks. -/
theorem expect_le_of_laxSection (hcompat : AreCompatibleLaws k law)
    (hlax : (kernelPullbackTransport G State k).IsLaxSection f)
    {u v : V} (walk : G.Walk u v) :
    expect (law v) (f v) ≤ expect (law u) (f u) := by
  induction walk with
  | nil => exact le_rfl
  | concat e _ ih =>
      rw [expect_target_eq hcompat e]
      exact (expect_mono _ (hlax e)).trans ih

/-- An edge with a return walk is harmonic on the support of its source law if its source
mean is finite. -/
theorem harmonic_on_support_of_returnWalk (hcompat : AreCompatibleLaws k law)
    (hlax : (kernelPullbackTransport G State k).IsLaxSection f) (e : E)
    (back : G.Walk (G.target e) (G.source e))
    (hfin : expect (law (G.source e)) (f (G.source e)) ≠ ∞)
    {x : State (G.source e)} (hx : x ∈ (law (G.source e)).support) :
    kernelStar (k e) (f (G.target e)) x = f (G.source e) x := by
  have heq := le_antisymm (expect_le_of_laxSection hcompat hlax (EdgeGraph.Walk.singleton e))
    (expect_le_of_laxSection hcompat hlax back)
  rw [expect_target_eq hcompat e] at heq
  exact eq_on_support_of_expect_eq _ (hlax e) (heq.symm ▸ hfin) heq hx

/-- With full support of the source law, an edge with a return walk is pointwise harmonic
if its source mean is finite. -/
theorem harmonic_of_returnWalk (hcompat : AreCompatibleLaws k law)
    (hlax : (kernelPullbackTransport G State k).IsLaxSection f) (e : E)
    (back : G.Walk (G.target e) (G.source e))
    (hfin : expect (law (G.source e)) (f (G.source e)) ≠ ∞)
    (hfull : (law (G.source e)).support = Set.univ) :
    kernelStar (k e) (f (G.target e)) = f (G.source e) := by
  funext x
  apply harmonic_on_support_of_returnWalk hcompat hlax e back hfin
  rw [hfull]
  exact Set.mem_univ x

/-- A finite-mean superharmonic observable is harmonic on the support of a stationary law. -/
theorem harmonic_on_support_of_stationary {P : S → PMF S} {p : PMF S} {g : S → ℝ≥0∞}
    (hstationary : p.bind P = p) (hle : ∀ x, kernelStar P g x ≤ g x)
    (hfin : expect p g ≠ ∞) {x : S} (hx : x ∈ p.support) :
    kernelStar P g x = g x :=
  harmonic_on_support_of_returnWalk (G := loopGraph) (State := fun _ => S) (k := fun _ => P)
    (law := fun _ => p) (f := fun _ => g) (fun _ => hstationary) (fun _ => hle) ()
    .nil hfin hx

/-- Every superharmonic observable of a finite irreducible kernel is constant. Irreducibility
means that each state belongs to the support of some iterate from each starting state. -/
theorem constant_of_finite_irreducible [Finite S] {P : S → PMF S} {g : S → ℝ≥0∞}
    (hirred : ∀ x y, ∃ n, y ∈ (iterateKernel P n x).support)
    (hle : ∀ x, kernelStar P g x ≤ g x) : ∃ c, ∀ x, g x = c := by
  cases isEmpty_or_nonempty S with
  | inl hempty => exact ⟨0, fun x => (hempty.false x).elim⟩
  | inr hnonempty =>
      obtain ⟨a, hmin⟩ := Finite.exists_min g
      refine ⟨g a, fun x => ?_⟩
      by_cases htop : g a = ∞
      · exact le_antisymm (htop.symm ▸ le_top) (hmin x)
      obtain ⟨n, hx⟩ := hirred a x
      let p := iterateKernel P n a
      have hconst : expect p (fun _ => g a) = g a := by
        rw [expect, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      exact (eq_on_support_of_expect_eq p hmin (hconst.symm ▸ htop)
        (le_antisymm (expect_mono p hmin)
          ((superharmonic_iterate_le P g hle n a).trans_eq hconst.symm)) hx).symm

end StochasticProcesses
