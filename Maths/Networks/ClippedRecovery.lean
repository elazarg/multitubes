/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.MinMaxRecovery
public import Maths.Networks.SubhomogeneousNetwork
import Maths.Networks.ClippedUpper
import Maths.Networks.WorstCaseExecution

/-!
# A lower bound from a clipped Bellman residual

Suppose that at each vertex either the proposed value is at least `H` or its Bellman image
is at most `r` times that value. Two scalar tests suffice to bound the least fixed point
truncated at `D`. The first compares a short walk map at infinity and at `H`. The second
bounds the threshold of a simple cycle at a positive approximate pre-fixed point below `H`.
The loss is a single comparison factor times at most `2 * Nat.card V` factors of `r`.

## Main results

* `Maths.Transport.min_leastLaxMajorant_le_of_clipped` gives the bound for one player.
* `Maths.Transport.min_lfp_minMaxBellman_le_of_clipped` pins the minimizer at the proposed
  values and applies the bound to that strategy.
* `Maths.Transport.lfp_strategy_eq_of_clipped_residual` recovers the least fixed point from
  approximate minimizing choices when distinct strategy values are sufficiently separated.
-/

@[expose] public section

namespace Maths.Transport

open Subhomogeneous
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}
variable {w lower : V → ℝ≥0∞} {H D r K : ℝ≥0∞}

private theorem walk_or_suffix (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e)) (hr : 1 ≤ r) (hrt : r ≠ ∞)
    (hw : ∀ i, w i < H → T.bellman lower w i ≤ r * w i)
    {u v : V} (p : G.Walk u v) :
    (w u < H ∧ ∀ e ∈ p.edges, T.edgeMap e (w (G.source e)) ≤ r * w (G.target e)) ∨
      ∃ (b : V) (q : G.Walk b v), q.length ≤ p.length ∧
        T.walkMap p ∞ ≤ T.walkMap q ∞ ∧ T.walkMap q H ≤ r ^ q.length * w v := by
  induction p with
  | nil =>
    rcases lt_or_ge (w u) H with h | h
    · exact Or.inl ⟨h, by simp⟩
    · exact Or.inr ⟨u, .nil, le_rfl, le_rfl, by simpa⟩
  | concat e p ih =>
    rcases lt_or_ge (w (G.target e)) H with h | h
    · have he : T.edgeMap e (w (G.source e)) ≤ r * w (G.target e) :=
        (edgeMap_le_incomingSup w e).trans (le_sup_right.trans (hw _ h))
      rcases ih with ⟨hu, hp⟩ | ⟨b, q, hlen, htop, hq⟩
      · left
        refine ⟨hu, fun a ha => ?_⟩
        simp only [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hp a ha
        · exact he
      · refine Or.inr ⟨b, q.concat e, Nat.succ_le_succ hlen, hm e htop, ?_⟩
        rw [walkMap_concat, EdgeGraph.Walk.length_concat, pow_succ, mul_assoc]
        exact (hm e hq).trans ((hs e _ (one_le_pow₀ hr) (ENNReal.pow_ne_top hrt) _).trans
          (mul_le_mul_right he _))
    · exact Or.inr ⟨_, .nil, Nat.zero_le _, le_top, by simpa⟩

variable [Finite V] [Finite E]

/-- A clipped pre-fixed inequality bounds the truncated least lax majorant via short walk
maps at infinity and thresholds of simple cycles. -/
theorem min_leastLaxMajorant_le_of_clipped (hm : T.IsMonotone)
    (hc : ∀ e, Continuous (T.edgeMap e)) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hr : 1 ≤ r) (hrt : r ≠ ∞) (hk : r ≤ K) (hkt : K ≠ ∞)
    (hw : ∀ i, w i < H → T.bellman lower w i ≤ r * w i)
    (htail : ∀ u v (p : G.Walk u v), p.length ≤ 2 * Nat.card V →
      min D (T.walkMap p ∞) ≤ K * T.walkMap p H)
    (hcycle : ∀ b (c : G.Walk b b), c.IsSimpleCycle → w b < H →
      T.holonomy c (w b) ≤ r ^ c.length * w b → threshold (T.holonomy c) ≤ K * w b)
    (v : V) :
    min D (T.leastLaxMajorant lower v) ≤ K * (r ^ (2 * Nat.card V) * w v) := by
  classical
  let := Fintype.ofFinite V
  have compare (u : V) (p : G.Walk u v) (t : ℝ≥0∞) (hp : p.length ≤ 2 * Nat.card V)
      (hseed : w u < H → (∀ e ∈ p.edges, T.edgeMap e (w (G.source e)) ≤ r * w (G.target e)) →
        t ≤ K * w u) : min D (T.walkMap p t) ≤ K * (r ^ (2 * Nat.card V) * w v) := by
    rcases walk_or_suffix hm hs hr hrt hw p with ⟨hu, he⟩ | ⟨b, q, hlen, htop, hq⟩
    · refine (min_le_right _ _).trans ((hm.walkMap p (hseed hu he)).trans ?_)
      refine (isSubhomogeneous_walkMap hm hs p K (hr.trans hk) hkt _).trans ?_
      exact mul_le_mul_right ((walkMap_le_pow_mul hm hs hr hrt p he).trans
        (mul_le_mul_left (pow_le_pow_right₀ hr hp) _)) _
    · refine (min_le_min le_rfl ((hm.walkMap p le_top).trans htop)).trans ?_
      exact (htail b v q (hlen.trans hp)).trans (mul_le_mul_right
        (hq.trans (mul_le_mul_left (pow_le_pow_right₀ hr (hlen.trans hp)) _)) _)
  obtain ⟨u, p, hn, hp⟩ := (isGreatest_thresholdSeed hm hc hs lower v).1
  have hl := hn.length_le_card
  rw [EdgeGraph.Walk.length_visited, ← Nat.card_eq_fintype_card] at hl
  rw [← hp]
  rcases thresholdSeed_eq_or_exists (T := T) lower u with h | ⟨c, hsimple, -, h⟩
  · rw [h]
    apply compare u p _ (by omega)
    exact fun hu _ => le_sup_left.trans ((hw u hu).trans (mul_le_mul_left hk _))
  · rw [h]
    have hlen := hsimple.length_le_card.trans_eq Nat.card_eq_fintype_card.symm
    have hfix : threshold (T.holonomy c) ≤ T.walkMap c (threshold (T.holonomy c)) := by
      rcases eq_or_ne (threshold (T.holonomy c)) 0 with hz | hz
      · rw [hz]
        exact zero_le
      exact ((isSubhomogeneous_walkMap hm hs c).apply_threshold
        (continuous_walkMap hc c).continuousAt (pos_iff_ne_zero.mpr hz)).ge
    refine (min_le_min le_rfl (hm.walkMap p hfix)).trans ?_
    rw [← walkMap_append]
    apply compare u (c.append p) _ (by rw [EdgeGraph.Walk.length_append]; omega)
    intro hu he
    exact hcycle u c hsimple hu (walkMap_le_pow_mul hm hs hr hrt c fun e he' =>
      he e (by simp [he']))

/-- A strategy satisfying the clipped inequality gives the same bound for its own least
fixed point, even when its minimizing choices are only approximate. -/
theorem min_lfp_strategyBellman_le_of_clipped (hm : T.IsMonotone)
    (hc : ∀ e, Continuous (T.edgeMap e)) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hr : 1 ≤ r) (hrt : r ≠ ∞) (hk : r ≤ K) (hkt : K ≠ ∞)
    {isMax : V → Prop} {upper : V → ℝ≥0∞}
    {s : MinStrategy G}
    (hw : ∀ i, w i < H → T.strategyBellman isMax lower upper s w i ≤ r * w i)
    (htail : ∀ u v (p : G.Walk u v), p.length ≤ 2 * Nat.card V →
      min D (T.walkMap p ∞) ≤ K * T.walkMap p H)
    (hcycle : ∀ b (c : G.Walk b b), c.IsSimpleCycle → w b < H →
      T.holonomy c (w b) ≤ r ^ c.length * w b → threshold (T.holonomy c) ≤ K * w b)
    (v : V) :
    min D (OrderHom.lfp (T.strategyBellmanOrderHom hm isMax lower upper s) v) ≤
      K * (r ^ (2 * Nat.card V) * w v) := by
  rw [lfp_strategyBellmanOrderHom]
  refine min_leastLaxMajorant_le_of_clipped
    (fun e => hm e.1) (fun e => hc e.1) (fun e => hs e.1) hr hrt hk hkt (H := H) hw ?_ ?_ v
  · intro u v p hp
    simpa using htail u v p.ofRestrictEdges (by simpa)
  · intro b c hsimple hb hpre
    have heq : (T.restrictEdges (strategyEdges isMax s)).holonomy c =
        T.holonomy c.ofRestrictEdges := funext fun x => walkMap_restrictEdges _ _
    rw [heq] at hpre ⊢
    exact hcycle b _ hsimple.ofRestrictEdges hb (by simpa using hpre)

/-- The same two scalar tests bound the truncated least fixed point for two players.
The minimizing strategy is chosen at the approximate values, before any clipping. -/
theorem min_lfp_minMaxBellman_le_of_clipped (hm : T.IsMonotone)
    (hc : ∀ e, Continuous (T.edgeMap e)) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hr : 1 ≤ r) (hrt : r ≠ ∞) (hk : r ≤ K) (hkt : K ≠ ∞)
    {isMax : V → Prop} {upper : V → ℝ≥0∞}
    (hw : ∀ i, w i < H → T.minMaxBellman isMax lower upper w i ≤ r * w i)
    (htail : ∀ u v (p : G.Walk u v), p.length ≤ 2 * Nat.card V →
      min D (T.walkMap p ∞) ≤ K * T.walkMap p H)
    (hcycle : ∀ b (c : G.Walk b b), c.IsSimpleCycle → w b < H →
      T.holonomy c (w b) ≤ r ^ c.length * w b → threshold (T.holonomy c) ≤ K * w b)
    (v : V) :
    min D (OrderHom.lfp (minMaxBellmanOrderHom hm isMax lower upper) v) ≤
      K * (r ^ (2 * Nat.card V) * w v) := by
  obtain ⟨s, h⟩ := T.exists_isTightStrategy isMax upper w
  have hle := lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom
    (isMax := isMax) (lower := lower) (upper := upper) hm s
  refine (min_le_min le_rfl (hle v)).trans
    (min_lfp_strategyBellman_le_of_clipped hm hc hs hr hrt hk hkt ?_ htail hcycle v)
  intro i hi
  rw [strategyBellman_eq_of_isTightStrategy h]
  exact hw i hi

/-- Exact recovery by approximate minimizing choices. The upper residual controls overshoot
when `lam * a < 1`. For the lower estimate, both the residual and the error factor `b` of
the chosen strategy are absorbed into `r`. It suffices that a strict increase of a strategy
value survives truncation at `D` and exceeds the resulting multiplicative error. -/
theorem lfp_strategy_eq_of_clipped_residual (hm : T.IsMonotone)
    (hc : ∀ e, Continuous (T.edgeMap e)) (hs : ∀ e, IsSubhomogeneous (T.edgeMap e))
    (hr : 1 ≤ r) (hrt : r ≠ ∞) (hk : r ≤ K) (hkt : K ≠ ∞)
    {isMax : V → Prop} {upper x : V → ℝ≥0∞} {s : MinStrategy G}
    {lam a b m M : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞)
    (hx : x = OrderHom.lfp (minMaxBellmanOrderHom hm isMax lower upper))
    (hxpos : ∀ i, 0 < x i) (hwfin : ∀ i, w i ≠ ∞)
    (hfloor : ∀ i, lam * m ≤ x i) (hscale : lam * a < 1)
    (hcap : lam * H ≤ M) (hlam : lam ≠ 0) (hlt : lam ≠ ∞) (hb : b * lam ≤ a * r)
    (hup : ∀ i, w i ≤ lam * min M (max m (a * T.minMaxBellman isMax lower upper w i)))
    (hlo : ∀ i, min M (max m (a * T.minMaxBellman isMax lower upper w i)) ≤ lam * w i)
    (hchoice : ∀ i, T.strategyBellman isMax lower upper s w i ≤
      b * T.minMaxBellman isMax lower upper w i)
    (htail : ∀ u v (p : G.Walk u v), p.length ≤ 2 * Nat.card V →
      min D (T.walkMap p ∞) ≤ K * T.walkMap p H)
    (hcycle : ∀ i (c : G.Walk i i), c.IsSimpleCycle → w i < H →
      T.holonomy c (w i) ≤ r ^ c.length * w i → threshold (T.holonomy c) ≤ K * w i)
    (hsep : ∀ i, x i < OrderHom.lfp (T.strategyBellmanOrderHom hm isMax lower upper s) i →
      K * (r ^ (2 * Nat.card V) * x i) <
        min D (OrderHom.lfp (T.strategyBellmanOrderHom hm isMax lower upper s) i)) :
    OrderHom.lfp (T.strategyBellmanOrderHom hm isMax lower upper s) = x := by
  have hfix : T.minMaxBellman isMax lower upper x ≤ x := by
    rw [hx]
    exact (minMaxBellmanOrderHom hm isMax lower upper).map_lfp.le
  have hle := le_of_clipped_minMaxBellman hm hs hxpos hwfin hfix hfloor hscale hup
  have hpre (i : V) (hi : w i < H) : T.strategyBellman isMax lower upper s w i ≤ r * w i := by
    have hltM := (ENNReal.mul_lt_mul_right hlam hlt hi).trans_le hcap
    have hB := le_max_right m (a * T.minMaxBellman isMax lower upper w i)
    have hraw := hB.trans ((min_le_iff.mp (hlo i)).resolve_left hltM.not_ge)
    apply le_of_not_gt
    intro h
    apply (ENNReal.mul_lt_mul_right ha hat h).not_ge
    refine (mul_le_mul_right (hchoice i) a).trans ?_
    rw [mul_left_comm, ← mul_assoc a r]
    exact (mul_le_mul_right hraw b).trans (by rw [← mul_assoc]; exact mul_le_mul_left hb _)
  apply le_antisymm
  · intro i
    refine le_of_not_gt fun hi => (hsep i hi).not_ge ?_
    exact (min_lfp_strategyBellman_le_of_clipped hm hc hs hr hrt hk hkt hpre htail hcycle i).trans
      (mul_le_mul_right (mul_le_mul_right (hle i) _) _)
  · rw [hx]
    exact lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom hm s

end Maths.Transport
