/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobiusHeight
public import Maths.Networks.MinMaxRecovery

/-!
# Heights of least fixed points of clamped Möbius min-max networks

Pinning the minimizer restricts the edge set of a clamped Möbius network. The lower data of
the resulting Bellman operator take their values from the original lower and upper data and
zero, so the clamped Möbius height bound applies with the original number of vertices. A
minimizer strategy tight at the min-max least fixed point attains that fixed point through
its strategy operator, giving the same bound for the min-max value.

## Main results

* `Maths.Transport.isQuadRoot_toReal_lfp_strategyBellmanOrderHom_clampedMobius`: every finite
  value of the least fixed point of an arbitrary minimizer strategy has bounded height.
* `Maths.Transport.isQuadRoot_toReal_lfp_minMaxBellmanOrderHom_clampedMobius`: the same bound
  holds for the least fixed point of the min-max Bellman operator.
-/

@[expose] public section

namespace Maths.Transport

open ConcaveCrossing MobiusField
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}
  {low high : E → ℝ≥0∞} {K B : ℕ}

/-- On `n` vertices, the least fixed point of any minimizer strategy of a clamped Möbius
network has height at most `(6 K²)^(2n) B` at each finite value. The edge matrices have integer
entries of magnitude at most `K ≥ 1`, and the clamp endpoints and the lower and upper data
have height at most `B ≥ K`. -/
theorem isQuadRoot_toReal_lfp_strategyBellmanOrderHom_clampedMobius [Fintype V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal)
    (isMax : V → Prop) (lower upper : V → ℝ≥0∞)
    (hlower : ∀ vertex, IsQuadRoot B (lower vertex).toReal)
    (hupper : ∀ vertex, IsQuadRoot B (upper vertex).toReal)
    (strategy : MinStrategy G) (vertex : V) :
    IsQuadRoot ((6 * K ^ 2) ^ (2 * Fintype.card V) * B)
      (OrderHom.lfp ((clampedMobius G M low high).strategyBellmanOrderHom
        isMonotone_clampedMobius isMax lower upper strategy) vertex).toReal := by
  rw [lfp_strategyBellmanOrderHom]
  have hdata : ∀ v, IsQuadRoot B (strategyLower isMax lower upper strategy v).toReal := by
    intro v
    by_cases hv : isMax v
    · simpa [strategyLower, hv] using hlower v
    · cases hchoice : strategy v with
      | none => simpa [strategyLower, hv, hchoice] using hupper v
      | some _ => simpa [strategyLower, hv, hchoice] using isQuadRoot_zero (hK.trans hKB)
  exact isQuadRoot_toReal_leastLaxMajorant_clampedMobius
    (G := G.restrictEdges (strategyEdges isMax strategy))
    (fun e => hM e.1) (fun e => hMint e.1) hK hKB (fun e => hlow e.1) (fun e => hhigh e.1)
    (strategyLower isMax lower upper strategy) hdata vertex

/-- Under the same integer edge and height bounds, every finite value of the min-max least
fixed point has height at most `(6 K²)^(2n) B`. -/
theorem isQuadRoot_toReal_lfp_minMaxBellmanOrderHom_clampedMobius [Fintype V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal)
    (isMax : V → Prop) (lower upper : V → ℝ≥0∞)
    (hlower : ∀ vertex, IsQuadRoot B (lower vertex).toReal)
    (hupper : ∀ vertex, IsQuadRoot B (upper vertex).toReal) (vertex : V) :
    IsQuadRoot ((6 * K ^ 2) ^ (2 * Fintype.card V) * B)
      (OrderHom.lfp (minMaxBellmanOrderHom (T := clampedMobius G M low high)
        isMonotone_clampedMobius isMax lower upper) vertex).toReal := by
  obtain ⟨strategy, hstrategy⟩ := (clampedMobius G M low high).exists_isTightStrategy isMax upper
    (OrderHom.lfp (minMaxBellmanOrderHom isMonotone_clampedMobius isMax lower upper))
  rw [← lfp_strategyBellmanOrderHom_eq_lfp isMonotone_clampedMobius hstrategy]
  exact isQuadRoot_toReal_lfp_strategyBellmanOrderHom_clampedMobius
    hM hMint hK hKB hlow hhigh isMax lower upper hlower hupper strategy vertex

end Maths.Transport
