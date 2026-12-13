/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius

import Maths.Networks.ClampedMobiusHeight
import Mathlib.Data.Set.Finite.List

/-!
# Residuals of clamped Möbius networks

A finite residual of a clamped nonnegative Möbius map is the value of its adjugate at the
prescribed level. Along any walk that gives a finite residual, every intermediate residual is
finite, and the adjugate matrices compose in reverse order. On a finite edge set the meet
computed in each backward round is attained by a walk. After `k` rounds its finite values
therefore use products of at most `k` adjugates. With integer edge coefficients bounded by `K`,
a numeric run from a quadratic root of height `B` and in `ℚ(√r)` stays in that field and its
finite values in round `k` have height at most `6 (2K)^(2k) B`.

## Main definitions

* `Maths.Transport.clampedMobiusResidual`: the upper adjoints of the lifted clamped edge maps.

## Main results

* `Maths.Transport.clampedMobiusResidual_eq_bot_iff` and
  `Maths.Transport.clampedMobiusResidual_eq_top_iff`: guards for the two endpoint branches.
* `Maths.Transport.clampedMobiusResidual_eq_mobius`: the finite branch of a residual.
* `Maths.Transport.walkMap_clampedMobiusResidual_eq_mobius`: compositions of finite residuals.
* `Maths.Transport.backwardRelaxation_clampedMobius_eq_mobius`: a bounded-walk representation of
  each finite backward bound.
* `Maths.Transport.backwardRelaxation_clampedMobius_height`: the height and field of a finite
  backward bound.
* `Maths.Transport.isQuadRoot_or_mobius_adjugate_walkLabel_eq`: the height of a crossing of
  two products of adjugates.
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open ConcaveCrossing Subhomogeneous MobiusField
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
  {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞}

/-- The upper adjoint of a clamped edge map with an adjoined bottom element. -/
def clampedMobiusResidual (G : EdgeGraph V E) (M : E → Matrix (Fin 2) (Fin 2) ℝ)
    (low high : E → ℝ≥0∞) (edge : E) : WithBot ℝ≥0∞ → WithBot ℝ≥0∞ :=
  upperAdjoint (WithBot.map ((clampedMobius G M low high).edgeMap edge))

private theorem galoisConnection_clampedMobiusResidual {edge : E}
    (hM : IsNonnegMobius (M edge)) :
    GaloisConnection (WithBot.map ((clampedMobius G M low high).edgeMap edge))
      (clampedMobiusResidual G M low high edge) := by
  apply galoisConnection_withBotMap (preservesNonemptySSup_of_continuous
    (isMonotone_clampedMobius edge) ?_)
  change Continuous (fun x : ℝ≥0∞ => high edge ⊓ (low edge ⊔ mobiusExt (M edge) x))
  exact continuous_const.inf (continuous_const.sup (continuous_mobiusExt hM))

/-- A clamped residual is the adjoined bottom exactly below the edge value at zero. -/
theorem clampedMobiusResidual_eq_bot_iff {edge : E} (hM : IsNonnegMobius (M edge))
    (z : ℝ≥0∞) : clampedMobiusResidual G M low high edge z = ⊥ ↔
      z < (clampedMobius G M low high).edgeMap edge 0 := by
  have hgc := galoisConnection_clampedMobiusResidual (G := G) (low := low) (high := high) hM
  have h := (hgc (↑(0 : ℝ≥0∞)) z).not
  simp only [WithBot.map_coe, WithBot.coe_le_coe] at h
  rw [← not_le, h]
  cases clampedMobiusResidual G M low high edge z using WithBot.recBotCoe <;> simp

/-- A clamped residual is infinite exactly at or above the edge value at infinity. -/
theorem clampedMobiusResidual_eq_top_iff {edge : E} (hM : IsNonnegMobius (M edge)) (z : ℝ≥0∞) :
    clampedMobiusResidual G M low high edge z = ⊤ ↔
      (clampedMobius G M low high).edgeMap edge ⊤ ≤ z := by
  have hgc := galoisConnection_clampedMobiusResidual (G := G) (low := low) (high := high) hM
  rw [← top_le_iff, ← hgc]
  exact WithBot.coe_le_coe

/-- A clamped Möbius residual that is neither endpoint is the adjugate map at its input,
and the denominator of the adjugate map is positive there. -/
theorem clampedMobiusResidual_eq_mobius {edge : E} (hM : IsNonnegMobius (M edge))
    {z y : ℝ≥0∞} (hz : z ≠ ⊤) (hy : y ≠ ⊤)
    (hres : clampedMobiusResidual G M low high edge z = y) :
    0 < (M edge).adjugate 1 0 * z.toReal + (M edge).adjugate 1 1 ∧
      y.toReal = mobius (M edge).adjugate z.toReal := by
  have hgc := galoisConnection_clampedMobiusResidual (G := G) (low := low) (high := high) hM
  have hle : (clampedMobius G M low high).edgeMap edge y ≤ z :=
    WithBot.coe_le_coe.1 ((hgc (y : WithBot ℝ≥0∞) z).2 hres.ge)
  have htop : z < (clampedMobius G M low high).edgeMap edge ⊤ := by
    apply lt_of_not_ge
    intro h
    have h' := (hgc ((⊤ : ℝ≥0∞) : WithBot ℝ≥0∞) z).1 (WithBot.coe_le_coe.2 h)
    rw [hres, WithBot.coe_le_coe, top_le_iff] at h'
    exact hy h'
  simp only [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt,
    lt_inf_iff, lt_sup_iff] at htop
  rw [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt, inf_le_iff] at hle
  have hfeasible := sup_le_iff.1 (hle.resolve_left (not_le_of_gt htop.1))
  have hrawtop : z < mobiusExt (M edge) ⊤ := htop.2.resolve_left (not_lt_of_ge hfeasible.1)
  have hden : 0 < -(M edge 1 0) * z.toReal + M edge 0 0 := by
    rw [mobiusExt_top hM] at hrawtop
    split_ifs at hrawtop with hc ha
    · have hzero : mobiusExt (M edge) y = ENNReal.ofReal (M edge 0 1 / M edge 1 1) := by
        rw [← ENNReal.ofReal_toReal hy, mobiusExt_ofReal hM ENNReal.toReal_nonneg]
        simp [mobius, ha, hc]
      rw [← hzero] at hrawtop
      exact (not_lt_of_ge hfeasible.2 hrawtop).elim
    · simpa [hc] using lt_of_le_of_ne hM.nonneg_00 (Ne.symm ha)
    · have hc' := lt_of_le_of_ne hM.nonneg_10 (Ne.symm hc)
      have h := (ENNReal.lt_ofReal_iff_toReal_lt hz).mp hrawtop
      have h' := (lt_div_iff₀ hc').mp h
      linarith
  have hguard : ∀ {x : ℝ}, 0 ≤ x → (
      (clampedMobius G M low high).edgeMap edge (ENNReal.ofReal x) ≤ z ↔
        x ≤ mobius (M edge).adjugate z.toReal) := by
    intro x hx
    rw [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt,
      inf_le_iff, or_iff_right (not_le_of_gt htop.1), sup_le_iff,
      and_iff_right hfeasible.1, mobiusExt_ofReal hM hx, ENNReal.ofReal_le_iff_le_toReal hz,
      mobius, div_le_iff₀ (hM.denom_pos hx), mobius, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hforward : y.toReal ≤ mobius (M edge).adjugate z.toReal :=
    (hguard ENNReal.toReal_nonneg).1 (by
      rw [ENNReal.ofReal_toReal hy, clampedMobius_edgeMap,
        ennrealExtension_ofMobius_edgeMap_eq_mobiusExt]
      exact inf_le_right.trans (sup_le hfeasible.1 hfeasible.2))
  have htarget : 0 ≤ mobius (M edge).adjugate z.toReal := ENNReal.toReal_nonneg.trans hforward
  have hback := (hgc (↑(ENNReal.ofReal (mobius (M edge).adjugate z.toReal))) z).1
    (WithBot.coe_le_coe.2 ((hguard htarget).2 le_rfl))
  rw [hres, WithBot.coe_le_coe, ENNReal.ofReal_le_iff_le_toReal hy] at hback
  refine ⟨?_, le_antisymm hforward hback⟩
  simpa [Matrix.adjugate_fin_two] using hden

/-- Whenever a walk in the backward transport gives a finite residual, its value is the
Möbius map of the product of the adjugates along that walk, with positive denominator. -/
theorem walkMap_clampedMobiusResidual_eq_mobius (hM : ∀ edge, IsNonnegMobius (M edge))
    {start finish : V} (walk : G.reverse.Walk finish start) {z y : ℝ≥0∞}
    (hy : y ≠ ⊤)
    (hwalk : (backward (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high)).walkMap walk z = y) :
    0 < walkLabel (fun edge => (M edge).adjugate) walk 1 0 * z.toReal +
      walkLabel (fun edge => (M edge).adjugate) walk 1 1 ∧
      y.toReal = mobius (walkLabel (fun edge => (M edge).adjugate) walk) z.toReal := by
  induction walk generalizing y with
  | nil =>
      have heq : z = y := WithBot.coe_inj.mp hwalk
      simp [← heq]
  | concat edge walk ih =>
      let adj := clampedMobiusResidual G M low high
      let q := (backward (Fiber := fun _ => WithBot ℝ≥0∞) adj).walkMap walk z
      rw [walkMap_concat, backward_edgeMap] at hwalk
      change clampedMobiusResidual G M low high edge q = y at hwalk
      have hgc := galoisConnection_clampedMobiusResidual (G := G) (low := low) (high := high)
        (hM edge)
      cases hq : q using WithBot.recBotCoe with
      | bot =>
          rw [hq, clampedMobiusResidual, upperAdjoint_withBotMap_bot] at hwalk
          exact (WithBot.coe_ne_bot hwalk.symm).elim
      | coe x =>
          have hx : x ≠ ⊤ := by
            intro h
            rw [h, WithBot.coe_top] at hq
            rw [hq, hgc.u_top] at hwalk
            exact hy (WithBot.coe_inj.mp hwalk.symm)
          rw [hq] at hwalk
          obtain ⟨hdenx, hxval⟩ := ih hx hq
          obtain ⟨hdeny, hyval⟩ := clampedMobiusResidual_eq_mobius (hM edge) hx hy hwalk
          rw [walkLabel_concat, mobius_mul _ _ hdenx.ne', ← hxval]
          refine ⟨?_, hyval⟩
          let A := (M edge).adjugate
          let N := walkLabel (fun edge => (M edge).adjugate) walk
          suffices hprod : (A * N) 1 0 * z.toReal + (A * N) 1 1 =
              (A 1 0 * x.toReal + A 1 1) * (N 1 0 * z.toReal + N 1 1) by
            rw [hprod]
            exact mul_pos hdeny hdenx
          have hnum : x.toReal * (N 1 0 * z.toReal + N 1 1) = N 0 0 * z.toReal + N 0 1 :=
            (eq_div_iff hdenx.ne').1 hxval
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination -A 1 0 * hnum

private theorem exists_walkMap_eq_backwardRelaxation [Finite E] [DecidableEq V]
    (hM : ∀ edge, IsNonnegMobius (M edge)) (finish start : V) (z : ℝ≥0∞) (k : ℕ)
    (hfinite : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start ≠ ⊤) :
    ∃ walk : G.reverse.Walk finish start, walk.length ≤ k ∧
      (backward (Fiber := fun _ => WithBot ℝ≥0∞)
        (clampedMobiusResidual G M low high)).walkMap walk z =
      backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
        (clampedMobiusResidual G M low high) finish z k start := by
  let W := {walk : G.reverse.Walk finish start // walk.length ≤ k}
  let f (walk : W) := (backward (Fiber := fun _ => WithBot ℝ≥0∞)
    (clampedMobiusResidual G M low high)).walkMap walk.1 z
  have hrelax : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start = iInf f := by
    rw [backwardRelaxation_eq_iInf_reverse (T := (clampedMobius G M low high).withBot)
      (fun edge => galoisConnection_clampedMobiusResidual (hM edge)), iInf_subtype]
  have : Finite {edges : List E // edges.length ≤ k} := (List.finite_length_le E k).to_subtype
  have : Finite W := Finite.of_injective
    (fun walk : W => (⟨walk.1.edges, by simpa using walk.2⟩ : {l : List E // l.length ≤ k}))
    (fun _ _ h => Subtype.ext (EdgeGraph.Walk.ext (congrArg Subtype.val h)))
  rcases isEmpty_or_nonempty W with hempty | hnonempty
  · exact (hfinite (hrelax.trans (iInf_of_empty f))).elim
  · obtain ⟨walk, hwalk⟩ := exists_eq_ciInf_of_finite (f := f)
    exact ⟨walk.1, walk.2, hwalk.trans hrelax.symm⟩

/-- Each finite backward bound after `k` rounds is the value of a product of at most `k`
adjugates of edge matrices along a walk in the reverse graph. -/
theorem backwardRelaxation_clampedMobius_eq_mobius [Finite E] [DecidableEq V]
    (hM : ∀ edge, IsNonnegMobius (M edge)) (finish start : V) (k : ℕ) {z y : ℝ≥0∞}
    (hy : y ≠ ⊤) (hrelax : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start = y) :
    ∃ walk : G.reverse.Walk finish start, walk.length ≤ k ∧
      0 < walkLabel (fun edge => (M edge).adjugate) walk 1 0 * z.toReal +
        walkLabel (fun edge => (M edge).adjugate) walk 1 1 ∧
      y.toReal = mobius (walkLabel (fun edge => (M edge).adjugate) walk) z.toReal := by
  obtain ⟨walk, hlen, hwalk⟩ := exists_walkMap_eq_backwardRelaxation (G := G) (low := low)
    (high := high) hM finish start z k (by
      rw [hrelax, ← WithBot.coe_top]
      exact fun h => hy (WithBot.coe_inj.mp h))
  exact ⟨walk, hlen, walkMap_clampedMobiusResidual_eq_mobius hM walk hy (hwalk.trans hrelax)⟩

private theorem exists_int_adjugate {N : Matrix (Fin 2) (Fin 2) ℝ} {K : ℕ}
    (hN : ∀ i j, ∃ z : ℤ, N i j = z ∧ |z| ≤ K) (i j : Fin 2) :
    ∃ z : ℤ, N.adjugate i j = z ∧ |z| ≤ K := by
  obtain ⟨a, ha, haK⟩ := hN 0 0
  obtain ⟨b, hb, hbK⟩ := hN 0 1
  obtain ⟨c, hc, hcK⟩ := hN 1 0
  obtain ⟨d, hd, hdK⟩ := hN 1 1
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ⟨d, hd, hdK⟩
  · exact ⟨-b, by simpa using congrArg Neg.neg hb, by simpa using hbK⟩
  · exact ⟨-c, by simpa using congrArg Neg.neg hc, by simpa using hcK⟩
  · exact ⟨a, ha, haK⟩

/-- Two adjugate walk labels of length at most `k` with edge entries bounded by `K` agree
only at roots of height `4 (2K)^(2k)`, unless they agree wherever both denominators are nonzero. -/
theorem isQuadRoot_or_mobius_adjugate_walkLabel_eq {K k : ℕ} (hK : 1 ≤ K)
    (hMint : ∀ edge i j, ∃ n : ℤ, M edge i j = n ∧ |n| ≤ K)
    {s t s' t' : V} (walk : G.reverse.Walk s t) (walk' : G.reverse.Walk s' t')
    (hlen : walk.length ≤ k) (hlen' : walk'.length ≤ k) {x : ℝ}
    (hden : walkLabel (fun e => (M e).adjugate) walk 1 0 * x +
      walkLabel (fun e => (M e).adjugate) walk 1 1 ≠ 0)
    (hden' : walkLabel (fun e => (M e).adjugate) walk' 1 0 * x +
      walkLabel (fun e => (M e).adjugate) walk' 1 1 ≠ 0)
    (heq : mobius (walkLabel (fun e => (M e).adjugate) walk) x =
      mobius (walkLabel (fun e => (M e).adjugate) walk') x) :
    IsQuadRoot (4 * ((2 * K) ^ k) ^ 2) x ∨
      ∀ y, walkLabel (fun e => (M e).adjugate) walk 1 0 * y +
        walkLabel (fun e => (M e).adjugate) walk 1 1 ≠ 0 →
      walkLabel (fun e => (M e).adjugate) walk' 1 0 * y +
        walkLabel (fun e => (M e).adjugate) walk' 1 1 ≠ 0 →
      mobius (walkLabel (fun e => (M e).adjugate) walk) y =
        mobius (walkLabel (fun e => (M e).adjugate) walk') y :=
  isQuadRoot_or_mobius_walkLabel_eq (fun edge => exists_int_adjugate (hMint edge))
    hK walk walk' hlen hlen' hden hden' heq

/-- A finite bound in round `k`, at an input of height `B` in `ℚ(√r)`, remains in that field
and has height at most `6 (2K)^(2k) B` for integer edge matrices of height `K`. -/
theorem backwardRelaxation_clampedMobius_height [Finite E] [DecidableEq V]
    (hM : ∀ edge, IsNonnegMobius (M edge)) {K B : ℕ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hMint : ∀ edge i j, ∃ n : ℤ, M edge i j = n ∧ |n| ≤ K)
    (finish start : V) (k : ℕ) {z y : ℝ≥0∞} {r : ℚ}
    (hz : IsQuadRoot B z.toReal) (hzr : z.toReal ∈ quadraticSurds r) (hy : y ≠ ⊤)
    (hrelax : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start = y) :
    IsQuadRoot (6 * ((2 * K) ^ k) ^ 2 * B) y.toReal ∧ y.toReal ∈ quadraticSurds r := by
  obtain ⟨walk, hlen, hden, hyval⟩ := backwardRelaxation_clampedMobius_eq_mobius
    hM finish start k hy hrelax
  have hbase : (1 : ℤ) ≤ 2 * K := by exact_mod_cast (show 1 ≤ 2 * K by omega)
  have hentries (i j : Fin 2) :
      ∃ n : ℤ, walkLabel (fun edge => (M edge).adjugate) walk i j = n ∧
        |n| ≤ (((2 * K) ^ k : ℕ) : ℤ) := by
    obtain ⟨n, hn, hbound⟩ := exists_int_walkLabel
      (fun edge => exists_int_adjugate (hMint edge)) walk i j
    exact ⟨n, hn, hbound.trans (by push_cast; exact pow_le_pow_right₀ hbase hlen)⟩
  have hpow : 0 < (2 * K) ^ k := by
    have : 0 < K := hK
    positivity
  rw [hyval]
  refine ⟨IsQuadRoot.map_mobius hpow hB hentries hden.ne' hz,
    mobius_mem_quadraticSurds (fun i j => ?_) hzr⟩
  obtain ⟨n, hn, _⟩ := hentries i j
  exact ⟨n, by simpa using hn⟩

end Maths.Transport
