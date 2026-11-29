/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxGerm

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-order germs of min-max fixed points

Let every edge `e` of a finite directed multigraph carry a real map `F e : ℝ × ℝ → ℝ`, read as
`x ↦ F e (x, θ)` (`Maths.parametricTransport`), and let `x θ` be fixed points of the real min-max
operator (`Maths.Transport.realMinMax`) tending to `x₀` as `θ` decreases to `θ₀`.  The first-order
germ of `x θ` solves the first-order system on the tight edges
(`Maths.hasRightGerm_of_realMinMax_eq_of_tendsto`).  This file computes the germs of every order.

**Jets.**  For a jet `X v = (X v 0, …, X v n)` at every vertex, an edge is *tight through order
`n`* (`Maths.jetTightEdges`) when its jet transport (`Maths.jetTransport`) carries the jet at its
source to the jet at its target; through order `0` this is tightness at `x₀`
(`Maths.jetTightEdges_zero`).  The *order-`n + 1` system* is the min-max affine system on these
edges with slope `∂ₓ F e (X (source e) 0, θ₀)` and shift the coefficient of order `n + 1` of
the jet transport of `(X (source e), 0)` (`Maths.higherOrderTransport`).  Two facts about jet
transports of `C^(n + 1)` maps make this the right system: the first `n + 1` coefficients of the
jet transport depend only on the first `n + 1` coefficients of the jet
(`Maths.init_jetTransport`), and the top coefficient is affine in the top coefficient of the jet,
with the slope as coefficient (`Maths.jetTransport_last`).  Both follow from uniqueness of right
germs, with no formula for the coefficients.

**Germs of every order.**  Assume every edge map continuous at `(x₀ (source e), θ₀)`, every tight
edge map `C^k` there, and the absolute slopes of the tight edges admitting a contractive gauge
with rate below one, or equivalently the cycle condition on tight closed walks.  Then the right
`k`-germ of `x θ v` is `(a 0 v, …, a k v)`, where `a 0 = x₀` and `a (m + 1)` is the unique
solution of the order-`m + 1` system at the jets `(a 0, …, a m)` with the players as given
(`Maths.exists_hasRightGerm_higherOrder_of_realMinMax_eq`,
`Maths.exists_hasRightGerm_higherOrder_of_walkProd_lt_one`).  On the left the coefficients solve
the same recursion with their own lower coefficients and tight edges, with the players exchanged
at odd orders (`Maths.exists_hasLeftGerm_higherOrder_of_realMinMax_eq`), because the reflection
`θ ↦ 2 θ₀ - θ` reverses the signs of the odd coefficients of jets and of jet transports
(`Maths.jetTransport_reflect`).  For the locally unique branch of fixed points through a fixed
point this gives the implicit function theorem with germs of every order on both sides
(`Maths.exists_realMinMax_branch_higherOrder`).

The proof is by induction on the order (`Maths.hasRightGerm_succ_of_realMinMax_eq`).  An option
not tight through order `n` has a right `n`-germ different from that of the vertex, so it differs
from the value at the vertex on a right neighborhood of `θ₀` (`Maths.HasRightGerm.eventually_ne`)
and can be dropped (`Maths.Transport.realMinMax_restrictEdges_eq_of_ne`).  On the remaining edges
the strict derivative of the edge map and the gauge give the a-posteriori contraction estimate of
the first-order case, now for the deviation of `x θ` from the polynomial of its jet of order
`n + 1`.  Monotonicity of the edge maps is not used, and `x₀` need not be assumed a fixed point.

## Main definitions

* `Maths.jetTightEdges`: the edges tight through order `n` at a family of jets.
* `Maths.higherOrderTransport`: the affine edge maps of the order-`n + 1` system.

## Main results

* `Maths.HasRightGerm.sub`, `Maths.HasRightGerm.init`, `Maths.HasRightGerm.eventually_ne`,
  `Maths.HasRightGerm.eq_zero_of_eventually_eq_zero`: differences, truncation and comparison of
  right germs.
* `Maths.jetTransport_zero`, `Maths.init_jetTransport`, `Maths.jetTransport_last`: the constant
  coefficient, truncation, and the affine top coefficient of a jet transport.
* `Maths.jetTransport_reflect`, `Maths.snoc_alternatingJet_zero`: reflection of jet transports.
* `Maths.Transport.realMinMax_restrictEdges_eq_of_ne`: options that do not attain can be dropped.
* `Maths.jetTightEdges_subset_tightEdges`, `Maths.jetTightEdges_zero`: edges tight through order
  `n` are tight, and through order `0` they are the tight edges.
* `Maths.existsUnique_higherOrder_eq`: unique solvability of the order-`n + 1` system.
* `Maths.hasRightGerm_succ_of_realMinMax_eq`: the induction step.
* `Maths.exists_hasRightGerm_higherOrder_of_realMinMax_eq`,
  `Maths.exists_hasRightGerm_higherOrder_of_walkProd_lt_one`: right germs of every order.
* `Maths.exists_hasLeftGerm_higherOrder_of_realMinMax_eq`,
  `Maths.exists_hasLeftGerm_higherOrder_of_walkProd_lt_one`: left germs of every order, with the
  players exchanged at odd orders.
* `Maths.exists_realMinMax_branch_higherOrder`: the local branch with germs of every order.

## References

* S. Scholtes, *Introduction to Piecewise Differentiable Equations*, Springer, 2012.

## Tags

implicit function theorem, nonsmooth implicit function, higher-order sensitivity, Taylor jet,
one-sided derivative, min-max function, deterministic discounted game, contraction, Faà di Bruno
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics Set

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

/-! ### Truncation, differences and comparison of jets -/

section Jets

variable {n : ℕ} {θ₀ : ℝ}

/-- `θ - θ₀` tends to zero as `θ` decreases to `θ₀`. -/
private theorem tendsto_sub_nhdsGT_zero : Tendsto (fun θ => θ - θ₀) (𝓝[>] θ₀) (𝓝 0) := by
  simpa using (tendsto_id.sub_const θ₀).mono_left (nhdsWithin_le_nhds (a := θ₀))

/-- Right germs subtract. -/
theorem HasRightGerm.sub {f g : ℝ → ℝ} {a b : Fin (n + 1) → ℝ} (hf : HasRightGerm f θ₀ a)
    (hg : HasRightGerm g θ₀ b) : HasRightGerm (fun θ => f θ - g θ) θ₀ (a - b) := by
  unfold HasRightGerm at hf hg ⊢
  refine (hf.sub hg).congr_left fun θ => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Truncation.**  The first `n + 1` coefficients of a right `(n + 1)`-germ form a right
`n`-germ. -/
theorem HasRightGerm.init {f : ℝ → ℝ} {c : Fin (n + 2) → ℝ} (hf : HasRightGerm f θ₀ c) :
    HasRightGerm f θ₀ (Fin.init c) := by
  unfold HasRightGerm at hf ⊢
  have hpow : (fun θ => (θ - θ₀) ^ (n + 1)) =o[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ n :=
    (isLittleO_pow_pow (Nat.lt_succ_self n)).comp_tendsto tendsto_sub_nhdsGT_zero
  refine ((hf.trans hpow).add (hpow.const_mul_left (c (Fin.last (n + 1))))).congr_left
    fun θ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init, Fin.val_castSucc, Fin.val_last]
  ring

/-- Functions with different right germs differ on a right neighborhood. -/
theorem HasRightGerm.eventually_ne {f g : ℝ → ℝ} {a b : Fin (n + 1) → ℝ}
    (hf : HasRightGerm f θ₀ a) (hg : HasRightGerm g θ₀ b) (hab : a ≠ b) :
    ∀ᶠ θ in 𝓝[>] θ₀, f θ ≠ g θ := by
  rcases lt_or_gt_of_ne (toLex_inj.not.2 hab) with h | h
  · exact (hg.eventually_lt hf h).mono fun _ h => h.ne
  · exact (hf.eventually_lt hg h).mono fun _ h => h.ne'

/-- A function vanishing on a right neighborhood has right germ zero. -/
theorem HasRightGerm.eq_zero_of_eventually_eq_zero {f : ℝ → ℝ} {c : Fin (n + 1) → ℝ}
    (hf : HasRightGerm f θ₀ c) (hzero : ∀ᶠ θ in 𝓝[>] θ₀, f θ = 0) : c = 0 := by
  have h0 : HasRightGerm (fun _ => (0 : ℝ)) θ₀ (0 : Fin (n + 1) → ℝ) := by
    unfold HasRightGerm
    simp
  exact (hf.congr hzero).unique h0

/-- The polynomial curve of a jet passes through its constant coefficient at the base point. -/
private theorem sum_mul_sub_self_pow (c : Fin (n + 1) → ℝ) :
    ∑ j, c j * (θ₀ - θ₀) ^ (j : ℕ) = c 0 := by
  simp [Fin.sum_univ_succ]

/-- The constant coefficient of a jet transport is the value of the map at the constant
coefficient of the jet. -/
@[simp] theorem jetTransport_zero (F : ℝ × ℝ → ℝ) (c : Fin (n + 1) → ℝ) :
    jetTransport F θ₀ c 0 = F (c 0, θ₀) := by
  simp only [jetTransport, Fin.val_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, sum_mul_sub_self_pow]

/-- **Truncation of the jet transport.**  For a `C^(n + 1)` map, the first `n + 1` coefficients
of the jet transport of a jet depend only on the first `n + 1` coefficients of the jet. -/
theorem init_jetTransport {F : ℝ × ℝ → ℝ} {c : Fin (n + 2) → ℝ}
    (hF : ContDiffAt ℝ (n + 1) F (c 0, θ₀)) :
    Fin.init (jetTransport F θ₀ c) = jetTransport F θ₀ (Fin.init c) := by
  have h1 := ((hasRightGerm_sum (θ₀ := θ₀) c).comp_contDiffAt hF).init
  have h2 := (hasRightGerm_sum (θ₀ := θ₀) c).init.comp_contDiffAt
    (F := F) (hF.of_le (by norm_cast; omega))
  exact h1.unique h2

/-- A continuous linear functional on `ℝ × ℝ` at a point of the first axis. -/
private theorem clm_apply_fst (L : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ) : L (a, 0) = a * L (1, 0) := by
  have : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [this, map_smul, smul_eq_mul]

/-- **The top coefficient of a jet transport is affine in the top coefficient of the jet.**  For
a map `F` that is `C^(n + 1)` at `(c 0, θ₀)`, the coefficient of order `n + 1` of the jet
transport of `c` is that of `(c 0, …, c n, 0)` plus the slope `∂ₓ F (c 0, θ₀)` times
`c (n + 1)`. -/
theorem jetTransport_last {F : ℝ × ℝ → ℝ} {c : Fin (n + 2) → ℝ}
    (hF : ContDiffAt ℝ (n + 1) F (c 0, θ₀)) :
    jetTransport F θ₀ c (Fin.last (n + 1)) =
      jetTransport F θ₀ (Fin.snoc (Fin.init c) 0) (Fin.last (n + 1)) +
        fderiv ℝ F (c 0, θ₀) (1, 0) * c (Fin.last (n + 1)) := by
  set c' : Fin (n + 2) → ℝ := Fin.snoc (Fin.init c) 0 with hc'
  have h0 : c' 0 = c 0 := by
    change Fin.snoc (Fin.init c) 0 (Fin.castSucc 0) = c 0
    rw [Fin.snoc_castSucc]
    rfl
  set L := fderiv ℝ F (c 0, θ₀) with hL
  have hstrict : HasStrictFDerivAt F L (c 0, θ₀) :=
    hF.hasStrictFDerivAt_fderiv (by norm_cast)
  set P : (Fin (n + 2) → ℝ) → ℝ → ℝ := fun d θ => ∑ j, d j * (θ - θ₀) ^ (j : ℕ) with hP
  have hPP : ∀ θ, P c θ - P c' θ = c (Fin.last (n + 1)) * (θ - θ₀) ^ (n + 1) := fun θ => by
    simp only [hP, hc', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init,
      Fin.val_last]
    ring
  have hc := (hasRightGerm_sum (θ₀ := θ₀) c).comp_contDiffAt hF
  have hc'g := (hasRightGerm_sum (θ₀ := θ₀) c').comp_contDiffAt (F := F) (by rw [h0]; exact hF)
  have hsub := hc.sub hc'g
  have hlim : Tendsto (fun θ => ((P c θ, θ), (P c' θ, θ))) (𝓝[>] θ₀)
      (𝓝 ((c 0, θ₀), (c 0, θ₀))) := by
    have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] θ₀) (𝓝 θ₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := (hasRightGerm_sum (θ₀ := θ₀) c).tendsto
    have h2 := (hasRightGerm_sum (θ₀ := θ₀) c').tendsto
    rw [h0] at h2
    exact (h1.prodMk_nhds hid).prodMk_nhds (h2.prodMk_nhds hid)
  have hlin := hstrict.isLittleO.comp_tendsto hlim
  have hbig : (fun θ => (P c θ, θ) - (P c' θ, θ)) =O[𝓝[>] θ₀] fun θ => (θ - θ₀) ^ (n + 1) := by
    refine IsBigO.of_bound |c (Fin.last (n + 1))| (Eventually.of_forall fun θ => ?_)
    rw [Prod.mk_sub_mk, sub_self, hPP, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
      norm_mul, Real.norm_eq_abs]
  set d : Fin (n + 2) → ℝ := Fin.snoc (0 : Fin (n + 1) → ℝ) (L (1, 0) * c (Fin.last (n + 1)))
    with hd
  have hdg : HasRightGerm (fun θ => F (P c θ, θ) - F (P c' θ, θ)) θ₀ d := by
    unfold HasRightGerm
    refine (hlin.trans_isBigO hbig).congr_left fun θ => ?_
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, hPP]
    rw [clm_apply_fst]
    simp only [hd, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last]
    ring
  have := congrFun (hsub.unique hdg) (Fin.last (n + 1))
  simp only [Pi.sub_apply, hd, Fin.snoc_last] at this
  linarith

/-- **Reflection of the jet transport.**  Reflecting the parameter about `θ₀` reverses the signs
of the odd coefficients of a jet and of its jet transport. -/
theorem jetTransport_reflect (F : ℝ × ℝ → ℝ) (c : Fin (n + 1) → ℝ) :
    jetTransport (fun p => F (p.1, 2 * θ₀ - p.2)) θ₀ (alternatingJet c) =
      alternatingJet (jetTransport F θ₀ c) := by
  funext j
  set g : ℝ → ℝ := fun s => F (∑ i, c i * (s - θ₀) ^ (i : ℕ), s) with hg
  have hfun : (fun θ => F (∑ i, alternatingJet c i * (θ - θ₀) ^ (i : ℕ), 2 * θ₀ - θ)) =
      fun θ => g (2 * θ₀ - θ) := by
    funext θ
    simp only [hg, alternatingJet]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * θ₀ - θ - θ₀ = -1 * (θ - θ₀) by ring, mul_pow]
    ring
  change iteratedDeriv j (fun θ => F (∑ i, alternatingJet c i * (θ - θ₀) ^ (i : ℕ),
      2 * θ₀ - θ)) θ₀ / (j : ℕ).factorial = (-1) ^ (j : ℕ) * (iteratedDeriv j g θ₀ / _)
  rw [hfun, iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul, show 2 * θ₀ - θ₀ = θ₀ by ring]
  ring

/-- Reversing the signs of the odd coefficients commutes with appending a top coefficient `0`. -/
theorem snoc_alternatingJet_zero (c : Fin (n + 1) → ℝ) :
    (Fin.snoc (alternatingJet c) 0 : Fin (n + 2) → ℝ) = alternatingJet (Fin.snoc c 0) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [alternatingJet]
  · simp [alternatingJet]

end Jets

/-! ### Dropping options that do not attain -/

/-- **Dropping options that do not attain.**  Let a family be fixed at a vertex by the real min-max
operator, and let every incoming edge outside a set `S` transport a value different from the
value of the family there.  Then the real min-max operator of the edges of `S` also fixes the
family at that vertex. -/
theorem Transport.realMinMax_restrictEdges_eq_of_ne [Finite E] {isMax : V → Prop}
    {T : Transport G fun _ => ℝ} {S : Set E} {family : V → ℝ} {vertex : V}
    (hfix : T.realMinMax isMax family vertex = family vertex)
    (hne : ∀ edge : IncomingAt (G := G) vertex, edge.1 ∉ S →
      T.edgeMap edge.1 (family (G.source edge.1)) ≠ family vertex) :
    (T.restrictEdges S).realMinMax isMax family vertex = family vertex := by
  rcases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with h | h
  · have : IsEmpty (IncomingAt (G := G.restrictEdges S) vertex) :=
      ⟨fun edge => h.false ⟨edge.1.1, edge.2⟩⟩
    rw [realMinMax_of_isEmpty, ← hfix, realMinMax_of_isEmpty]
  · obtain ⟨best, hbest⟩ := T.exists_edgeMap_eq_realMinMax (isMax := isMax) (vertex := vertex)
      family
    rw [hfix] at hbest
    have hS : best.1 ∈ S := by
      by_contra h'
      exact hne best h' hbest
    set best' : IncomingAt (G := G.restrictEdges S) vertex := ⟨⟨best.1, hS⟩, best.2⟩
    have : Nonempty (IncomingAt (G := G.restrictEdges S) vertex) := ⟨best'⟩
    by_cases hv : isMax vertex
    · rw [realMinMax_of_isMax hv] at hfix ⊢
      refine le_antisymm (ciSup_le fun edge => ?_) ?_
      · rw [← hfix]
        exact le_ciSup (f := fun edge : IncomingAt (G := G) vertex =>
          T.edgeMap edge.1 (family (G.source edge.1))) (Finite.bddAbove_range _)
          ⟨edge.1.1, edge.2⟩
      · rw [← hbest]
        exact le_ciSup (f := fun edge : IncomingAt (G := G.restrictEdges S) vertex =>
          T.edgeMap edge.1.1 (family (G.source edge.1.1))) (Finite.bddAbove_range _) best'
    · rw [realMinMax_of_not_isMax hv] at hfix ⊢
      refine le_antisymm ?_ (le_ciInf fun edge => ?_)
      · rw [← hbest]
        exact ciInf_le (f := fun edge : IncomingAt (G := G.restrictEdges S) vertex =>
          T.edgeMap edge.1.1 (family (G.source edge.1.1))) (Finite.bddBelow_range _) best'
      · rw [← hfix]
        exact ciInf_le (f := fun edge : IncomingAt (G := G) vertex =>
          T.edgeMap edge.1 (family (G.source edge.1))) (Finite.bddBelow_range _)
          ⟨edge.1.1, edge.2⟩

open Transport

/-! ### The order-`m` system -/

variable (G) in
/-- The edges tight through order `n` at a family `X` of jets of order `n`: those whose jet
transport carries the jet at the source to the jet at the target.  At order `0` they are the
tight edges (`Maths.jetTightEdges_zero`). -/
def jetTightEdges (F : E → ℝ × ℝ → ℝ) (θ₀ : ℝ) {n : ℕ} (X : V → Fin (n + 1) → ℝ) : Set E :=
  {edge | jetTransport (F edge) θ₀ (X (G.source edge)) = X (G.target edge)}

variable (G) in
/-- The transport of the order-`n + 1` system at a family `X` of jets of order `n`: affine edge
maps `z ↦ shift e + slope e * z`, with slope `∂ₓ F e (X (source e) 0, θ₀)` and with shift the
coefficient of order `n + 1` of the jet transport of `(X (source e), 0)`. -/
def higherOrderTransport (F : E → ℝ × ℝ → ℝ) (θ₀ : ℝ) {n : ℕ} (X : V → Fin (n + 1) → ℝ) :
    Transport G fun _ => ℝ :=
  affineTransport G
    (fun edge => jetTransport (F edge) θ₀ (Fin.snoc (X (G.source edge)) 0) (Fin.last (n + 1)))
    fun edge => fderiv ℝ (F edge) (X (G.source edge) 0, θ₀) (1, 0)

section System

variable {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {n : ℕ}

/-- An edge tight through order `n` is tight. -/
theorem jetTightEdges_subset_tightEdges (X : V → Fin (n + 1) → ℝ) :
    jetTightEdges G F θ₀ X ⊆ tightEdges G F θ₀ fun vertex => X vertex 0 := fun edge he => by
  have := congrFun he 0
  rwa [jetTransport_zero] at this

/-- At order `0` the edges tight through order `0` are the tight edges. -/
theorem jetTightEdges_zero (X : V → Fin 1 → ℝ) :
    jetTightEdges G F θ₀ X = tightEdges G F θ₀ fun vertex => X vertex 0 := by
  refine (jetTightEdges_subset_tightEdges X).antisymm fun edge he => ?_
  change jetTransport (F edge) θ₀ (X (G.source edge)) = X (G.target edge)
  funext j
  rw [Fin.fin_one_eq_zero j, jetTransport_zero]
  exact he

/-- **Unique solvability of the order-`n + 1` system.**  If the absolute slopes of the edges tight
through order `n` admit a contractive gauge with rate below one, the order-`n + 1` system on
these edges has exactly one solution, for every assignment of players. -/
theorem existsUnique_higherOrder_eq [Fintype V] [Finite E] {X : V → Fin (n + 1) → ℝ} {μ : ℝ}
    (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge
      (G := G.restrictEdges (jetTightEdges G F θ₀ X))
      (fun edge => |fderiv ℝ (F edge.1) (X (G.source edge.1) 0, θ₀) (1, 0)|) μ w)
    (isMax : V → Prop) :
    ∃! z : V → ℝ, ((higherOrderTransport G F θ₀ X).restrictEdges
      (jetTightEdges G F θ₀ X)).realMinMax isMax z = z :=
  existsUnique_realMinMax_affineTransport_eq (G := G.restrictEdges (jetTightEdges G F θ₀ X))
    (fun edge => jetTransport (F edge.1) θ₀ (Fin.snoc (X (G.source edge.1)) 0)
      (Fin.last (n + 1)))
    (fun edge => fderiv ℝ (F edge.1) (X (G.source edge.1) 0, θ₀) (1, 0)) hμ hgauge isMax

end System

/-! ### The induction step -/

section Step

variable [Finite E] {isMax : V → Prop} {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ}

/-- **Bound propagation.**  If every weighted bound `|d u| ≤ C * w u` improves to
`|d v| ≤ (μ * C + K) * w v`, with `μ < 1`, then `|d v| ≤ K / (1 - μ) * w v`. -/
private theorem abs_le_div_of_bound_imp' [Finite V] {d w : V → ℝ} (hw : ∀ v, 0 < w v)
    {μ K : ℝ} (hμ : μ < 1)
    (h : ∀ C, 0 ≤ C → (∀ u, |d u| ≤ C * w u) → ∀ v, |d v| ≤ (μ * C + K) * w v) (v : V) :
    |d v| ≤ K / (1 - μ) * w v := by
  have : Nonempty V := ⟨v⟩
  have hbdd := Finite.bddAbove_range fun u => |d u| / w u
  have hle : ∀ u, |d u| ≤ (⨆ u, |d u| / w u) * w u :=
    fun u => (div_le_iff₀ (hw u)).1 (le_ciSup hbdd u)
  have hB0 : 0 ≤ ⨆ u, |d u| / w u :=
    (div_nonneg (abs_nonneg _) (hw v).le).trans (le_ciSup hbdd v)
  have hstep := h _ hB0 hle
  have hBle : (⨆ u, |d u| / w u) ≤ μ * (⨆ u, |d u| / w u) + K :=
    ciSup_le fun u => (div_le_iff₀ (hw u)).2 (hstep u)
  have hB : (⨆ u, |d u| / w u) ≤ K / (1 - μ) := by
    rw [le_div_iff₀ (sub_pos.2 hμ)]
    linarith
  exact (hle v).trans (mul_le_mul_of_nonneg_right hB (hw v).le)

/-- The strict-derivative estimate along a filter on which two points approach the base point
with the same parameter. -/
private theorem eventually_abs_sub_sub_le {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasStrictFDerivAt f L p) {ι : Type*} {l : Filter ι} {a b θ : ι → ℝ}
    (ha : Tendsto a l (𝓝 p.1)) (hb : Tendsto b l (𝓝 p.1)) (hθ : Tendsto θ l (𝓝 p.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |f (a i, θ i) - f (b i, θ i) - (a i - b i) * L (1, 0)| ≤ ε * |a i - b i| := by
  have hQ : Tendsto (fun i => ((a i, θ i), (b i, θ i))) l (𝓝 (p, p)) :=
    (ha.prodMk_nhds hθ).prodMk_nhds (hb.prodMk_nhds hθ)
  filter_upwards [(hf.isLittleO.comp_tendsto hQ).def hε] with i hi
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Real.norm_eq_abs,
    norm_zero] at hi
  rwa [max_eq_left (abs_nonneg _), clm_apply_fst] at hi

/-- **The induction step for right germs.**  Let `x θ` be fixed points at `θ > θ₀` of the real
min-max operator of the edge maps `x ↦ F e (x, θ)`, with right `n`-germs
`(a 0 v, …, a n v)` at every vertex.  Assume every edge map is continuous at
`(a 0 (source e), θ₀)`, every edge tight at `a 0` is `C^(n + 1)` there, and the absolute slopes
of the edges tight through order `n` admit a contractive gauge with rate `μ < 1`.  If `a (n + 1)`
solves the order-`n + 1` system on these edges, then `(a 0 v, …, a (n + 1) v)` is the right
`(n + 1)`-germ of `x θ v`.

The proof is an a-posteriori contraction estimate.  Options not tight through order `n` differ
from the value at the vertex on a right neighborhood of `θ₀`, by comparison of right germs, so
only the edges tight through order `n` matter there.  For such an edge the jet transport of the
jet of order `n + 1` at the source has top coefficient `shift e + slope e * a (n + 1) (source e)`
(`Maths.jetTransport_last`) and lower coefficients the jet at the target
(`Maths.init_jetTransport`); the strict derivative of the edge map and the gauge then force the
deviation from the polynomial of the jet to be `o((θ - θ₀) ^ (n + 1))`. -/
theorem hasRightGerm_succ_of_realMinMax_eq [Finite V] {n : ℕ} {a : ℕ → V → ℝ}
    (hcont : ∀ edge, ContinuousAt (F edge) (a 0 (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ (a 0),
      ContDiffAt ℝ (n + 1) (F edge) (a 0 (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge
      (G := G.restrictEdges (jetTightEdges G F θ₀ fun v (j : Fin (n + 1)) => a j v))
      (fun edge => |fderiv ℝ (F edge.1) (a 0 (G.source edge.1), θ₀) (1, 0)|) μ w)
    (hsys : ((higherOrderTransport G F θ₀ fun v (j : Fin (n + 1)) => a j v).restrictEdges
      (jetTightEdges G F θ₀ fun v (j : Fin (n + 1)) => a j v)).realMinMax isMax (a (n + 1)) =
        a (n + 1))
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hgerm : ∀ v, HasRightGerm (fun θ => x θ v) θ₀ fun j : Fin (n + 1) => a j v)
    (vertex : V) :
    HasRightGerm (fun θ => x θ vertex) θ₀ fun j : Fin (n + 2) => a j vertex := by
  set X : V → Fin (n + 1) → ℝ := fun v j => a j v with hX
  set S := jetTightEdges G F θ₀ X with hS
  set S₀ := tightEdges G F θ₀ (a 0) with hS₀
  have hSS₀ : S ⊆ S₀ := jetTightEdges_subset_tightEdges X
  set ρ := max μ 0 with hρ
  have hw := hgauge.1
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] θ₀) (𝓝 θ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto x (𝓝[>] θ₀) (𝓝 (a 0)) := tendsto_pi_nhds.2 fun v => (hgerm v).tendsto
  have hlimv : ∀ v, Tendsto (fun θ => x θ v) (𝓝[>] θ₀) (𝓝 (a 0 v)) := fun v =>
    ((continuous_apply v).tendsto _).comp hlim
  -- the polynomial curves of the jets
  set P : V → ℝ → ℝ := fun v θ => ∑ j : Fin (n + 2), a j v * (θ - θ₀) ^ (j : ℕ) with hP
  set Q : V → ℝ → ℝ := fun v θ => ∑ j : Fin (n + 1), a j v * (θ - θ₀) ^ (j : ℕ) with hQ
  have hPQ : ∀ v θ, P v θ = Q v θ + (θ - θ₀) ^ (n + 1) * a (n + 1) v := fun v θ => by
    simp only [hP, hQ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    ring
  have hPlim : ∀ v, Tendsto (P v) (𝓝[>] θ₀) (𝓝 (a 0 v)) := fun v =>
    (hasRightGerm_sum (θ₀ := θ₀) fun j : Fin (n + 2) => a j v).tendsto
  -- only the edges tight through order `n` matter on a right neighborhood
  have hne : ∀ edge, edge ∉ S →
      ∀ᶠ θ in 𝓝[>] θ₀, F edge (x θ (G.source edge), θ) ≠ x θ (G.target edge) := by
    intro edge he
    by_cases h0 : edge ∈ S₀
    · have h1 := (hgerm (G.source edge)).comp_contDiffAt (F := F edge)
        ((hreg edge h0).of_le (by norm_cast; omega))
      exact h1.eventually_ne (hgerm (G.target edge)) he
    · have h1 : Tendsto (fun θ => F edge (x θ (G.source edge), θ) - x θ (G.target edge))
          (𝓝[>] θ₀) (𝓝 (F edge (a 0 (G.source edge), θ₀) - a 0 (G.target edge))) :=
        ((hcont edge).tendsto.comp ((hlimv _).prodMk_nhds hid)).sub (hlimv _)
      filter_upwards [h1.eventually_ne (sub_ne_zero.2 h0)] with θ hθ
      exact sub_ne_zero.1 hθ
  have hA : ∀ᶠ θ in 𝓝[>] θ₀, ∀ v,
      ((parametricTransport G F θ).restrictEdges S).realMinMax isMax (x θ) v = x θ v := by
    have hall : ∀ᶠ θ in 𝓝[>] θ₀, ∀ edge, edge ∉ S →
        F edge (x θ (G.source edge), θ) ≠ x θ (G.target edge) :=
      eventually_all.2 fun edge => by
        by_cases he : edge ∈ S
        · exact Eventually.of_forall fun _ h => absurd he h
        · exact (hne edge he).mono fun _ h _ => h
    filter_upwards [hx, hall] with θ hxθ hallθ v
    refine Transport.realMinMax_restrictEdges_eq_of_ne (congrFun hxθ v) fun edge he => ?_
    have := hallθ edge.1 he
    rw [edge.2] at this
    exact this
  -- vertices without edges tight through order `n`
  have hempty : ∀ v, IsEmpty (IncomingAt (G := G.restrictEdges S) v) → ∀ θ,
      P v θ = 0 := by
    intro v hv θ
    have hxv : ∀ᶠ θ in 𝓝[>] θ₀, x θ v = 0 := hA.mono fun θ h => by
      rw [← h v]
      exact realMinMax_of_isEmpty _
    have hXv := (hgerm v).eq_zero_of_eventually_eq_zero hxv
    have hz : a (n + 1) v = 0 := by
      rw [← congrFun hsys v]
      exact realMinMax_of_isEmpty _
    rw [hPQ, hz, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hXv j
    simp only [Pi.zero_apply] at this
    rw [this, zero_mul]
  -- the jet transport along an edge tight through order `n`
  have hJinit : ∀ edge ∈ S, ∀ i : Fin (n + 1),
      jetTransport (F edge) θ₀ (fun j : Fin (n + 2) => a j (G.source edge)) (Fin.castSucc i) =
        a i (G.target edge) := fun edge he i => by
    have h1 := congrFun (init_jetTransport (θ₀ := θ₀)
      (c := fun j : Fin (n + 2) => a j (G.source edge)) (hreg edge (hSS₀ he))) i
    have h2 : Fin.init (fun j : Fin (n + 2) => a j (G.source edge)) = X (G.source edge) := rfl
    rw [h2] at h1
    have h3 := congrFun he i
    exact h1.trans h3
  have hJlast : ∀ edge ∈ S,
      jetTransport (F edge) θ₀ (fun j : Fin (n + 2) => a j (G.source edge)) (Fin.last (n + 1)) =
        (higherOrderTransport G F θ₀ X).edgeMap edge (a (n + 1) (G.source edge)) :=
    fun edge he => jetTransport_last (hreg edge (hSS₀ he))
  have hedge : ∀ edge ∈ S, ∀ θ,
      ∑ j : Fin (n + 2), jetTransport (F edge) θ₀ (fun j : Fin (n + 2) => a j (G.source edge)) j *
          (θ - θ₀) ^ (j : ℕ) =
        Q (G.target edge) θ + (θ - θ₀) ^ (n + 1) *
          (higherOrderTransport G F θ₀ X).edgeMap edge (a (n + 1) (G.source edge)) :=
    fun edge he θ => by
      rw [Fin.sum_univ_castSucc, hJlast edge he]
      simp only [hJinit edge he, hQ, Fin.val_castSucc, Fin.val_last]
      ring
  have hgermE : ∀ edge ∈ S, HasRightGerm (fun θ => F edge (P (G.source edge) θ, θ)) θ₀
      (jetTransport (F edge) θ₀ fun j : Fin (n + 2) => a j (G.source edge)) := fun edge he =>
    (hasRightGerm_sum (θ₀ := θ₀) fun j : Fin (n + 2) => a j (G.source edge)).comp_contDiffAt
      (hreg edge (hSS₀ he))
  have hstrict : ∀ edge ∈ S, HasStrictFDerivAt (F edge)
      (fderiv ℝ (F edge) (a 0 (G.source edge), θ₀)) (a 0 (G.source edge), θ₀) := fun edge he =>
    (hreg edge (hSS₀ he)).hasStrictFDerivAt_fderiv (by norm_cast)
  -- constants of the estimate
  have : Nonempty V := ⟨vertex⟩
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  set m := w vmin
  set W := w vmax
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have h1ρ : 0 < 1 - ρ := sub_pos.2 (max_lt hμ zero_lt_one)
  have hgaugeρ : ∀ edge : S, |fderiv ℝ (F edge.1) (a 0 (G.source edge.1), θ₀) (1, 0)| *
      w (G.source edge.1) ≤ ρ * w (G.target edge.1) := fun edge =>
    (hgauge.2 edge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  unfold HasRightGerm
  refine isLittleO_iff.2 fun c hc => ?_
  set ε := min (m * (1 - ρ) / (2 * W)) (c * m * (1 - ρ) / (2 * W)) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεW : ε * W ≤ (1 - ρ) / 2 * m := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left _ _ : ε ≤ m * (1 - ρ) / (2 * W))
    linarith
  have hεc : ε * (2 * W) ≤ c * m * (1 - ρ) :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hB : ∀ᶠ θ in 𝓝[>] θ₀, ∀ edge : S,
      |F edge.1 (x θ (G.source edge.1), θ) - F edge.1 (P (G.source edge.1) θ, θ) -
        (x θ (G.source edge.1) - P (G.source edge.1) θ) *
          fderiv ℝ (F edge.1) (a 0 (G.source edge.1), θ₀) (1, 0)| ≤
        ε * |x θ (G.source edge.1) - P (G.source edge.1) θ| :=
    eventually_all.2 fun edge => eventually_abs_sub_sub_le (hstrict edge.1 edge.2)
      (hlimv _) (hPlim _) hid hε
  have hC : ∀ᶠ θ in 𝓝[>] θ₀, ∀ edge : S,
      |F edge.1 (P (G.source edge.1) θ, θ) -
        ∑ j : Fin (n + 2), jetTransport (F edge.1) θ₀
          (fun j : Fin (n + 2) => a j (G.source edge.1)) j * (θ - θ₀) ^ (j : ℕ)| ≤
        ε * |(θ - θ₀) ^ (n + 1)| :=
    eventually_all.2 fun edge => by
      filter_upwards [(hgermE edge.1 edge.2).def hε] with θ hθ
      simpa only [Real.norm_eq_abs] using hθ
  filter_upwards [hA, hB, hC, self_mem_nhdsWithin] with θ hAθ hBθ hCθ hθ
  have ht : 0 < θ - θ₀ := sub_pos.2 hθ
  set T := (θ - θ₀) ^ (n + 1) with hT
  have hT0 : 0 < T := pow_pos ht _
  rw [abs_of_pos hT0] at hCθ
  have key := abs_le_div_of_bound_imp' hw (μ := (1 + ρ) / 2) (K := ε * T / m) (by linarith)
    (d := fun u => x θ u - P u θ) (fun C hC hbound v => ?_) vertex
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0]
    refine key.trans ?_
    have hrw : ε * T / m / (1 - (1 + ρ) / 2) = ε * 2 * T / (m * (1 - ρ)) := by
      rw [show 1 - (1 + ρ) / 2 = (1 - ρ) / 2 by ring]
      field_simp
    rw [hrw]
    calc ε * 2 * T / (m * (1 - ρ)) * w vertex
        ≤ ε * 2 * T / (m * (1 - ρ)) * W :=
          mul_le_mul_of_nonneg_left (hvmax vertex) (by positivity)
      _ = ε * (2 * W) * T / (m * (1 - ρ)) := by ring
      _ ≤ c * m * (1 - ρ) * T / (m * (1 - ρ)) := by gcongr
      _ = c * T := by field_simp
  · rcases isEmpty_or_nonempty (IncomingAt (G := G.restrictEdges S) v) with hv | hv
    · have hxv : x θ v = 0 := by
        rw [← hAθ v]
        exact realMinMax_of_isEmpty _
      simp only [hxv, hempty v hv θ, sub_zero, abs_zero]
      have := hw v
      positivity
    · have hxv : x θ v = ((parametricTransport G F θ).restrictEdges S).realMinMax isMax (x θ) v :=
        (hAθ v).symm
      have hPv : P v θ = Q v θ + T * ((higherOrderTransport G F θ₀ X).restrictEdges
          S).realMinMax isMax (a (n + 1)) v := by
        rw [congrFun hsys v, hPQ]
      change |x θ v - P v θ| ≤ _
      rw [hxv, hPv]
      refine Transport.abs_realMinMax_sub_const_add_mul_le hT0.le (by have := hw v; positivity)
        fun edge => ?_
      set e := edge.1.1
      set u := G.source e
      have he : G.target e = v := edge.2
      have hBe := hBθ edge.1
      have hCe := hCθ edge.1
      change |F e (x θ u, θ) - (Q v θ + T *
        (higherOrderTransport G F θ₀ X).edgeMap e (a (n + 1) u))| ≤ _
      rw [← he, ← hedge e edge.1.2 θ]
      set lam := fderiv ℝ (F e) (a 0 u, θ₀) (1, 0)
      set J := ∑ j : Fin (n + 2), jetTransport (F e) θ₀ (fun j : Fin (n + 2) => a j u) j *
        (θ - θ₀) ^ (j : ℕ)
      have h1 : |F e (x θ u, θ) - J| ≤
          ε * |x θ u - P u θ| + |lam| * |x θ u - P u θ| + ε * T := by
        have : F e (x θ u, θ) - J = (F e (x θ u, θ) - F e (P u θ, θ) - (x θ u - P u θ) * lam) +
            lam * (x θ u - P u θ) + (F e (P u θ, θ) - J) := by ring
        rw [this]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add hBe ?_)) hCe)
        rw [abs_mul]
      have h2 : |lam| * |x θ u - P u θ| ≤ ρ * C * w v :=
        calc |lam| * |x θ u - P u θ| ≤ |lam| * (C * w u) :=
              mul_le_mul_of_nonneg_left (hbound u) (abs_nonneg _)
          _ = C * (|lam| * w u) := by ring
          _ ≤ C * (ρ * w v) := mul_le_mul_of_nonneg_left (he ▸ hgaugeρ edge.1) hC
          _ = ρ * C * w v := by ring
      have h3 : ε * |x θ u - P u θ| ≤ (1 - ρ) / 2 * C * w v :=
        calc ε * |x θ u - P u θ| ≤ ε * (C * W) :=
              mul_le_mul_of_nonneg_left ((hbound u).trans
                (mul_le_mul_of_nonneg_left (hvmax u) hC)) hε.le
          _ = (ε * W) * C := by ring
          _ ≤ ((1 - ρ) / 2 * m) * C := mul_le_mul_of_nonneg_right hεW hC
          _ ≤ ((1 - ρ) / 2 * w v) * C :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvmin v) (by linarith)) hC
          _ = (1 - ρ) / 2 * C * w v := by ring
      have h4 : ε * T ≤ ε * T / m * w v := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left (hvmin v) (by positivity)
      rw [he]
      nlinarith

end Step

/-! ### Germs of every order -/

section Higher

variable [Finite E] {isMax : V → Prop} {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ}

/-- **Right germs of every order.**  Let `x θ` be fixed points at `θ > θ₀` of the real min-max
operator of the edge maps `x ↦ F e (x, θ)`, tending to `x₀` as `θ` decreases to `θ₀`.  Assume
every edge map is continuous at `(x₀ (source e), θ₀)`, every edge map tight at `x₀` is `C^k`
there, and the absolute slopes `|∂ₓ F e (x₀ (source e), θ₀)|` of the tight edges admit a
contractive gauge with rate `μ < 1`.  Then there are coefficients `a 0 = x₀, a 1, …` such that,
for every `m < k`, `a (m + 1)` is the unique solution of the order-`m + 1` system on the edges
tight through order `m` at the jets `(a 0 v, …, a m v)`, with the players as given, and
`(a 0 v, …, a k v)` is the right `k`-germ of `x θ v` at every vertex `v`.

No monotonicity is used, and `x₀` need not be assumed a fixed point at `θ₀`. -/
theorem exists_hasRightGerm_higherOrder_of_realMinMax_eq [Fintype V] {x₀ : V → ℝ} (k : ℕ)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) μ w)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀)) :
    ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax isMax z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasRightGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v := by
  induction k with
  | zero =>
    refine ⟨fun _ => x₀, rfl, fun m hm => absurd hm (Nat.not_lt_zero m), fun v => ?_⟩
    unfold HasRightGerm
    simp only [pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    have := (((continuous_apply v).tendsto _).comp hlim).sub_const (x₀ v)
    simpa using this
  | succ k ih =>
    obtain ⟨a, rfl, hrec, hgerm⟩ := ih fun e he => (hreg e he).of_le (by norm_cast; omega)
    set S := jetTightEdges G F θ₀ fun v (j : Fin (k + 1)) => a j v with hS
    have hgaugeS : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges S)
        (fun edge => |fderiv ℝ (F edge.1) (a 0 (G.source edge.1), θ₀) (1, 0)|) μ w :=
      ⟨hgauge.1, fun edge => hgauge.2
        ⟨edge.1, jetTightEdges_subset_tightEdges (fun v (j : Fin (k + 1)) => a j v) edge.2⟩⟩
    obtain ⟨z, hz, hzu⟩ := existsUnique_higherOrder_eq hμ hgaugeS isMax
    set a' := Function.update a (k + 1) z with ha'
    have ha'0 : a' 0 = a 0 := Function.update_of_ne (by omega) _ _
    have ha'X : ∀ m ≤ k,
        (fun v (j : Fin (m + 1)) => a' j v) = fun v (j : Fin (m + 1)) => a j v :=
      fun m hm => funext fun v => funext fun j => by
        rw [ha', Function.update_of_ne (by have := j.2; omega)]
    refine ⟨a', ha'0, fun m hm => ?_, fun v => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · rw [ha'X m hm.le, show a' (m + 1) = a (m + 1) from Function.update_of_ne (by omega) _ _]
        exact hrec m hm
      · rw [ha'X m le_rfl, ha', Function.update_self]
        exact fun z' => ⟨hzu z', fun h => h ▸ hz⟩
    · refine hasRightGerm_succ_of_realMinMax_eq (n := k) (a := a') (by rw [ha'0]; exact hcont)
        (by rw [ha'0]; exact hreg) hμ (w := w) (by rw [ha'X k le_rfl, ha'0]; exact hgaugeS)
        (by rw [ha'X k le_rfl, ha', Function.update_self]; exact hz) hx (fun v => ?_) v
      rw [show (fun j : Fin (k + 1) => a' j v) = fun j : Fin (k + 1) => a j v from
        congrFun (ha'X k le_rfl) v]
      exact hgerm v

/-- **Right germs of every order under the cycle condition.**  Under the hypotheses of
`Maths.exists_hasRightGerm_higherOrder_of_realMinMax_eq`, with the gauge replaced by the cycle
condition that every nonempty closed walk of tight edges has product of absolute slopes
`|∂ₓ F e (x₀ (source e), θ₀)|` below one, the same conclusion holds. -/
theorem exists_hasRightGerm_higherOrder_of_walkProd_lt_one [Fintype V] {x₀ : V → ℝ} (k : ℕ)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀)) :
    ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax isMax z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasRightGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  exact exists_hasRightGerm_higherOrder_of_realMinMax_eq k hcont hreg hμ hgauge hx hlim

/-- The reflection about `θ₀` maps the right neighborhoods to the left ones. -/
private theorem tendsto_reflect_nhdsGT_nhdsLT :
    Tendsto (fun θ => 2 * θ₀ - θ) (𝓝[>] θ₀) (𝓝[<] θ₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto' θ₀ θ₀ (by simp [two_mul])).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ₀ < θ) => show 2 * θ₀ - θ < θ₀ by linarith)

/-- **Left germs of every order.**  Under the hypotheses of
`Maths.exists_hasRightGerm_higherOrder_of_realMinMax_eq`, for a family `x θ` of fixed points at
`θ < θ₀` tending to `x₀` as `θ` increases to `θ₀`, there are coefficients `a 0 = x₀, a 1, …`
such that, for every `m < k`, `a (m + 1)` is the unique solution of the order-`m + 1` system on
the edges tight through order `m` at the jets `(a 0 v, …, a m v)`, with the players as given
when `m + 1` is even and exchanged when `m + 1` is odd, and `(a 0 v, …, a k v)` is the left
`k`-germ of `x θ v` at every vertex `v`.

The reflection `θ ↦ 2 θ₀ - θ` turns left germs into right germs with the signs of the odd
coefficients reversed (`Maths.hasLeftGerm_iff_hasRightGerm_reflect`), and the jet transports and
the edges tight through each order follow (`Maths.jetTransport_reflect`); at odd orders the sign
reversal exchanges joins and meets. -/
theorem exists_hasLeftGerm_higherOrder_of_realMinMax_eq [Fintype V] {x₀ : V → ℝ} (k : ℕ)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) μ w)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀)) :
    ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax
            (if Even (m + 1) then isMax else fun vertex => ¬isMax vertex) z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasLeftGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v := by
  rcases k with _ | k
  · refine ⟨fun _ => x₀, rfl, fun m hm => absurd hm (Nat.not_lt_zero m), fun v => ?_⟩
    unfold HasLeftGerm
    simp only [pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    have := (((continuous_apply v).tendsto _).comp hlim).sub_const (x₀ v)
    simpa using this
  set R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 2 * θ₀ - p.2) with hR
  set Lr : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hLr
  have hReq : R = fun q => Lr q + ((0 : ℝ), 2 * θ₀) := by
    funext q
    simp only [hR, hLr, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      neg_apply, ContinuousLinearMap.coe_snd', Prod.mk_add_mk, add_zero]
    congr 1
    ring
  have hRd : ∀ p, HasFDerivAt R Lr p := fun p => by
    rw [hReq]
    exact Lr.hasFDerivAt.add_const _
  have hRc : ContDiff ℝ (k + 1 : ℕ) R := by
    rw [hReq]
    exact Lr.contDiff.add contDiff_const
  have hR0 : ∀ a, R (a, θ₀) = (a, θ₀) := fun a => by
    simp only [hR, Prod.mk.injEq, true_and]
    ring
  set Fr : E → ℝ × ℝ → ℝ := fun e p => F e (p.1, 2 * θ₀ - p.2) with hFr
  have hT : tightEdges G Fr θ₀ x₀ = tightEdges G F θ₀ x₀ := by
    ext e
    simp only [mem_tightEdges, hFr, show 2 * θ₀ - θ₀ = θ₀ by ring]
  have hregr : ∀ e ∈ tightEdges G Fr θ₀ x₀,
      ContDiffAt ℝ (k + 1 : ℕ) (Fr e) (x₀ (G.source e), θ₀) := fun e he => by
    rw [hT] at he
    have hg : ContDiffAt ℝ (k + 1 : ℕ) (F e) (R (x₀ (G.source e), θ₀)) := by
      rw [hR0]
      exact hreg e he
    exact hg.comp _ hRc.contDiffAt
  have hslope : ∀ e ∈ tightEdges G F θ₀ x₀, fderiv ℝ (Fr e) (x₀ (G.source e), θ₀) (1, 0) =
      fderiv ℝ (F e) (x₀ (G.source e), θ₀) (1, 0) := fun e he => by
    have hF : HasFDerivAt (F e) (fderiv ℝ (F e) (x₀ (G.source e), θ₀))
        (R (x₀ (G.source e), θ₀)) := by
      rw [hR0]
      exact ((hreg e he).differentiableAt (by norm_cast)).hasFDerivAt
    have h := (hF.comp _ (hRd (x₀ (G.source e), θ₀))).fderiv
    change fderiv ℝ (F e ∘ R) _ (1, 0) = _
    rw [h]
    simp [hLr]
  have hcontr : ∀ e, ContinuousAt (Fr e) (x₀ (G.source e), θ₀) := fun e =>
    ContinuousAt.comp_of_eq (hcont e) (hRd _).continuousAt (hR0 _)
  have hgauger : MaxAffineTransport.IsContractiveGauge
      (G := G.restrictEdges (tightEdges G Fr θ₀ x₀))
      (fun edge => |fderiv ℝ (Fr edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) μ w := by
    rw [hT]
    refine ⟨hgauge.1, fun edge => ?_⟩
    dsimp only
    rw [hslope edge.1 edge.2]
    exact hgauge.2 edge
  obtain ⟨a', ha'0, hrec, hgerm⟩ := exists_hasRightGerm_higherOrder_of_realMinMax_eq
    (F := Fr) (isMax := isMax) (k + 1) hcontr hregr hμ hgauger (x := fun θ => x (2 * θ₀ - θ))
    (tendsto_reflect_nhdsGT_nhdsLT.eventually hx) (hlim.comp tendsto_reflect_nhdsGT_nhdsLT)
  refine ⟨fun j v => (-1) ^ j * a' j v, ?_, fun m hm z => ?_, fun v => ?_⟩
  · funext v
    simp [ha'0]
  · set X : V → Fin (m + 1) → ℝ := fun v j => (-1) ^ (j : ℕ) * a' j v with hX
    have hX' : (fun v (j : Fin (m + 1)) => a' j v) = fun v => alternatingJet (X v) := by
      funext v j
      simp only [hX, alternatingJet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_mul]
    have hX0 : ∀ v, X v 0 = x₀ v := fun v => by simp [hX, ha'0]
    have hSS : jetTightEdges G Fr θ₀ (fun v (j : Fin (m + 1)) => a' j v) =
        jetTightEdges G F θ₀ X := by
      rw [hX']
      ext e
      change jetTransport (Fr e) θ₀ (alternatingJet (X (G.source e))) =
          alternatingJet (X (G.target e)) ↔ jetTransport (F e) θ₀ (X (G.source e)) = X (G.target e)
      simp only [hFr]
      rw [jetTransport_reflect]
      exact ⟨fun h => by simpa using congrArg alternatingJet h, fun h => by rw [h]⟩
    set σ : ℝ := (-1) ^ (m + 1) with hσ
    have hσσ : σ * σ = 1 := by rw [hσ, ← mul_pow]; norm_num
    have hedge : ∀ e ∈ jetTightEdges G F θ₀ X, ∀ b,
        (higherOrderTransport G Fr θ₀ (fun v (j : Fin (m + 1)) => a' j v)).edgeMap e (σ * b) =
          σ * (higherOrderTransport G F θ₀ X).edgeMap e b := fun e he b => by
      have he0 : e ∈ tightEdges G F θ₀ x₀ := by
        have h := jetTightEdges_subset_tightEdges X he
        rwa [show (fun v => X v 0) = x₀ from funext hX0] at h
      rw [hX']
      change jetTransport (Fr e) θ₀ (Fin.snoc (alternatingJet (X (G.source e))) 0)
          (Fin.last (m + 1)) + fderiv ℝ (Fr e) (alternatingJet (X (G.source e)) 0, θ₀) (1, 0) *
            (σ * b) = σ * (jetTransport (F e) θ₀ (Fin.snoc (X (G.source e)) 0) (Fin.last (m + 1)) +
              fderiv ℝ (F e) (X (G.source e) 0, θ₀) (1, 0) * b)
      have h0 : alternatingJet (X (G.source e)) 0 = x₀ (G.source e) := by
        simp [alternatingJet, hX0]
      rw [h0, hslope e he0, hX0]
      simp only [hFr]
      rw [snoc_alternatingJet_zero, jetTransport_reflect]
      simp only [alternatingJet, Fin.val_last, hσ]
      ring
    have hiff := hrec m hm fun v => σ * z v
    rw [hSS] at hiff
    set T := (higherOrderTransport G F θ₀ X).restrictEdges (jetTightEdges G F θ₀ X) with hTdef
    set T' := (higherOrderTransport G Fr θ₀ (fun v (j : Fin (m + 1)) => a' j v)).restrictEdges
      (jetTightEdges G F θ₀ X) with hT'def
    have hB : ((fun v => σ * z v) = a' (m + 1)) ↔ z = fun v => σ * a' (m + 1) v := by
      constructor
      · intro h
        funext v
        rw [← congrFun h v, ← mul_assoc, hσσ, one_mul]
      · intro h
        funext v
        rw [h, ← mul_assoc, hσσ, one_mul]
    rw [hB] at hiff
    change T.realMinMax _ z = z ↔ z = fun v => σ * a' (m + 1) v
    rw [← hiff]
    by_cases heven : Even (m + 1)
    · have h1 : σ = 1 := heven.neg_one_pow
      have hTT : ∀ y, T'.realMinMax isMax y = T.realMinMax isMax y := fun y => by
        funext v
        have hE : ∀ (e : jetTightEdges G F θ₀ X) b, T'.edgeMap e b = T.edgeMap e b :=
          fun e b => by
            have := hedge e.1 e.2 b
            rw [h1, one_mul, one_mul] at this
            exact this
        simp only [Transport.realMinMax, hE]
      rw [ite_eq_left heven, hTT]
      simp only [h1, one_mul]
    · have h1 : σ = -1 := (Nat.not_even_iff_odd.1 heven).neg_one_pow
      have hE : ∀ (e : jetTightEdges G F θ₀ X) b, T'.edgeMap e (-b) = -T.edgeMap e b :=
        fun e b => by
          have := hedge e.1 e.2 b
          rw [h1, neg_one_mul, neg_one_mul] at this
          exact this
      have hneg := realMinMax_neg (isMax := isMax) (T := T) (T' := T') hE z
      rw [ite_eq_right heven]
      simp only [h1, neg_one_mul]
      change _ ↔ T'.realMinMax isMax (-z) = -z
      constructor
      · intro h
        funext v
        rw [hneg v, congrFun h v, Pi.neg_apply]
      · intro h
        funext v
        have := congrFun h v
        rw [hneg v, Pi.neg_apply] at this
        exact neg_injective this
  · rw [hasLeftGerm_iff_hasRightGerm_reflect]
    convert hgerm v using 1
    funext j
    simp only [alternatingJet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Left germs of every order under the cycle condition.**  Under the hypotheses of
`Maths.exists_hasLeftGerm_higherOrder_of_realMinMax_eq`, with the gauge replaced by the cycle
condition on the tight edges, the same conclusion holds. -/
theorem exists_hasLeftGerm_higherOrder_of_walkProd_lt_one [Fintype V] {x₀ : V → ℝ} (k : ℕ)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀)) :
    ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax
            (if Even (m + 1) then isMax else fun vertex => ¬isMax vertex) z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasLeftGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  exact exists_hasLeftGerm_higherOrder_of_realMinMax_eq k hcont hreg hμ hgauge hx hlim

/-- **The local branch, with germs of every order.**  Let `x₀` be a fixed point at `θ₀` of the
real min-max operator of the edge maps `x ↦ F e (x, θ₀)`, with every edge map continuous at
`(x₀ (source e), θ₀)` and every tight edge map `C^k` there for some `k ≠ 0`.  Assume the cycle
condition: every nonempty closed walk of tight edges has product of absolute slopes
`|∂ₓ F e (x₀ (source e), θ₀)|` below one.  Then there are a neighborhood `U` of `x₀` and a family
`x θ` of fixed points such that, for `θ` near `θ₀`, `x θ` is the only fixed point in `U`; `x θ`
tends to `x₀`; and at every vertex `x θ` has right and left `k`-germs whose coefficients are the
solutions of the order-by-order systems of `Maths.exists_hasRightGerm_higherOrder_of_realMinMax_eq`
and `Maths.exists_hasLeftGerm_higherOrder_of_realMinMax_eq`. -/
theorem exists_realMinMax_branch_higherOrder [Fintype V] {x₀ : V → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1) :
    ∃ U ∈ 𝓝 x₀, ∃ x : ℝ → V → ℝ,
      (∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ ∧ x θ ∈ U ∧
        ∀ y ∈ U, (parametricTransport G F θ).realMinMax isMax y = y → y = x θ) ∧
      Tendsto x (𝓝 θ₀) (𝓝 x₀) ∧
      (∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
        (∀ m < k, ∀ z : V → ℝ,
          ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
            (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax isMax z = z ↔
            z = a (m + 1)) ∧
        ∀ v, HasRightGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v) ∧
      ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
        (∀ m < k, ∀ z : V → ℝ,
          ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
            (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax
              (if Even (m + 1) then isMax else fun vertex => ¬isMax vertex) z = z ↔
            z = a (m + 1)) ∧
        ∀ v, HasLeftGerm (fun θ => x θ v) θ₀ fun j : Fin (k + 1) => a j v := by
  obtain ⟨-, -, -, -, U, hU, x, hx, hlim, -⟩ := exists_realMinMax_branch_of_walkProd_lt_one
    (F' := fun edge => fderiv ℝ (F edge) (x₀ (G.source edge), θ₀)) hfix hcont
    (fun edge he => (hreg edge he).hasStrictFDerivAt_fderiv (by exact_mod_cast hk)) hcycle
  have hfixθ := hx.mono fun _ h => h.1
  exact ⟨U, hU, x, hx, hlim,
    exists_hasRightGerm_higherOrder_of_walkProd_lt_one k hcont hreg hcycle
      (hfixθ.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds),
    exists_hasLeftGerm_higherOrder_of_walkProd_lt_one k hcont hreg hcycle
      (hfixθ.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds)⟩

end Higher

end Maths
