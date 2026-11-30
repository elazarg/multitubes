/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pendant cycles in Howard's algorithm

Attach to a weighted graph `G` a *pendant cycle* at a vertex `v₀`: `q` new vertices
`u₀, …, u_(q-1)` and the moves `v₀ → u₀ → ⋯ → u_(q-1) → v₀`, all of weight `c`
(`Maths.HowardIteration.pendantGraph`, `Maths.HowardIteration.pendantWeight`).  Every new vertex has
one move, and a positional strategy of `G` extends to the larger graph by these moves
(`Maths.HowardIteration.extendStrategy`).

**The pendant cycle is never chosen** when `c` is below every weight of `G`.  Then every mean of
an extended strategy exceeds `c`, the new vertices have the mean `η` of `v₀`, and the pendant move
at `v₀` has appraisal `x(v₀) + (q + 1)(c - η) < x(v₀)`
(`Maths.HowardIteration.appraisal_pendant`): its target has the mean of `v₀`, so it is never a move
of a mean step, and its appraisal is below the bias of `v₀`, so it is never a move of a bias step.
Hence a step from an extended strategy leads to an extended strategy, and the steps between
extensions are the steps of `G` (`Maths.HowardIteration.isStep_extendStrategy_iff`,
`Maths.HowardIteration.eq_extendStrategy_of_isStep`).  So the runs of the larger graph from an
extended strategy are the extensions of the runs of `G`
(`Maths.HowardIteration.IsRun.exists_of_pendant`, `Maths.HowardIteration.IsRun.pendant`), and the
number of vertices grows by `q` while every run keeps its length.

## Main definitions

* `Maths.HowardIteration.pendantGraph`, `Maths.HowardIteration.pendantWeight`: the graph with a
  pendant cycle.
* `Maths.HowardIteration.extendStrategy`: the extension of a positional strategy.

## Main results

* `Maths.HowardIteration.appraisal_pendant`: the appraisal of the pendant move.
* `Maths.HowardIteration.isStep_extendStrategy_iff` and
  `Maths.HowardIteration.eq_extendStrategy_of_isStep`: **steps from extensions are extensions of
  steps**.
* `Maths.HowardIteration.IsRun.exists_of_pendant` and `Maths.HowardIteration.IsRun.pendant`:
  **runs from extensions are extensions of runs**.

## Tags

Howard's algorithm, policy iteration, padding, lower bound, pendant cycle
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Function EdgeGraph

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

variable (G) in
/-- The graph with a pendant cycle `v₀ → u₀ → ⋯ → u_(q-1) → v₀` of `q` new vertices: the move
`inr i` leaves `v₀` for `i = 0` and `u_(i-1)` otherwise, and enters `u_i` for `i < q` and `v₀`
for `i = q`. -/
def pendantGraph (v₀ : V) (q : ℕ) : EdgeGraph (V ⊕ Fin q) (E ⊕ Fin (q + 1)) where
  source
    | .inl e => .inl (G.source e)
    | .inr i => if h : (i : ℕ) = 0 then .inl v₀ else .inr ⟨i - 1, by have := i.isLt; omega⟩
  target
    | .inl e => .inl (G.target e)
    | .inr i => if h : (i : ℕ) < q then .inr ⟨i, h⟩ else .inl v₀

/-- The weights with a pendant cycle: the weights of `G`, and `c` on the pendant moves. -/
def pendantWeight {q : ℕ} (weight : E → ℝ) (c : ℝ) : E ⊕ Fin (q + 1) → ℝ
  | .inl e => weight e
  | .inr _ => c

variable {v₀ : V} {q : ℕ}

/-- The extension of a positional strategy of `G` by the moves of the pendant cycle. -/
def extendStrategy (choice : G.PositionalStrategy) : (pendantGraph G v₀ q).PositionalStrategy
  | .inl v => ⟨.inl (choice v).1, by simp [pendantGraph, (choice v).2]⟩
  | .inr j => ⟨.inr ⟨j + 1, by omega⟩, by
      simp only [pendantGraph, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]⟩

theorem extendStrategy_inl (choice : G.PositionalStrategy) (v : V) :
    ((extendStrategy (v₀ := v₀) (q := q) choice (.inl v)).1) = .inl (choice v).1 :=
  rfl

theorem next_extendStrategy_inl (choice : G.PositionalStrategy) (v : V) :
    (extendStrategy (v₀ := v₀) (q := q) choice).next (.inl v) = .inl (choice.next v) :=
  rfl

theorem next_extendStrategy_inr (choice : G.PositionalStrategy) (j : Fin q) :
    (extendStrategy (v₀ := v₀) (q := q) choice).next (.inr j) =
      if h : (j : ℕ) + 1 < q then .inr ⟨j + 1, h⟩ else .inl v₀ :=
  rfl

theorem extendStrategy_injective :
    Injective (extendStrategy (G := G) (v₀ := v₀) (q := q)) := by
  intro choice choice' h
  funext v
  have := congrArg (fun σ : (pendantGraph G v₀ q).PositionalStrategy => (σ (.inl v)).1) h
  exact Subtype.ext (Sum.inl_injective this)

/-- The only move out of a new vertex is the next pendant move. -/
theorem eq_of_source_inr {e : E ⊕ Fin (q + 1)} {j : Fin q}
    (he : (pendantGraph G v₀ q).source e = .inr j) : e = .inr ⟨j + 1, by omega⟩ := by
  cases e with
  | inl e => simp [pendantGraph] at he
  | inr i =>
      simp only [pendantGraph] at he
      split_ifs at he with h0
      simp only [Sum.inr.injEq] at he
      subst he
      congr 1
      ext
      simp only
      omega

/-- A move out of an old vertex is a move of `G` or the pendant move at `v₀`. -/
theorem eq_inl_or_of_source_inl {e : E ⊕ Fin (q + 1)} {v : V}
    (he : (pendantGraph G v₀ q).source e = .inl v) :
    (∃ e', e = .inl e' ∧ G.source e' = v) ∨ (e = .inr 0 ∧ v = v₀) := by
  cases e with
  | inl e => exact Or.inl ⟨e, rfl, by simpa [pendantGraph] using he⟩
  | inr i =>
      simp only [pendantGraph] at he
      split_ifs at he with h0
      exact Or.inr ⟨by congr 1; ext; exact h0, (Sum.inl_injective he).symm⟩

/-- A strategy of the larger graph choosing moves of `G` at the old vertices is an extension. -/
theorem eq_extendStrategy_of_forall {σ : (pendantGraph G v₀ q).PositionalStrategy}
    (h : ∀ v, ∃ e, (σ (.inl v)).1 = .inl e) : ∃ choice, σ = extendStrategy choice := by
  choose e he using h
  refine ⟨fun v => ⟨e v, ?_⟩, ?_⟩
  · have hs := (σ (.inl v)).2
    rw [he v] at hs
    simpa [pendantGraph] using hs
  · funext w
    cases w with
    | inl v => exact Subtype.ext (he v)
    | inr j => exact Subtype.ext (eq_of_source_inr (σ (.inr j)).2)

variable {weight : E → ℝ} {c : ℝ}

/-- Mean–bias pairs of an extension restrict to mean–bias pairs. -/
theorem IsMeanBias.of_extendStrategy {choice : G.PositionalStrategy}
    {mean bias : V ⊕ Fin q → ℝ}
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias) :
    IsMeanBias weight choice (mean ∘ .inl) (bias ∘ .inl) :=
  ⟨fun v => h.mean_next (.inl v), fun v => h.bias_eq (.inl v)⟩

/-- On the pendant cycle the mean is that of `v₀`, and the bias falls by `η - c` per move. -/
theorem IsMeanBias.pendant_eq {choice : G.PositionalStrategy} {mean bias : V ⊕ Fin q → ℝ}
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
    (j : Fin q) :
    mean (.inr j) = mean (.inl v₀) ∧
      bias (.inr j) = (q - j) * (c - mean (.inl v₀)) + bias (.inl v₀) := by
  suffices key : ∀ n (j : Fin q), (j : ℕ) + n + 1 = q →
      mean (.inr j) = mean (.inl v₀) ∧
        bias (.inr j) = (n + 1) * (c - mean (.inl v₀)) + bias (.inl v₀) by
    obtain ⟨h1, h2⟩ := key (q - 1 - j) j (by have := j.isLt; omega)
    refine ⟨h1, ?_⟩
    rw [h2]
    have hj := j.isLt
    obtain ⟨k, hk⟩ : ∃ k, q = (j : ℕ) + k + 1 := ⟨q - j - 1, by omega⟩
    have hq : (q : ℝ) = (j : ℝ) + k + 1 := by exact_mod_cast hk
    rw [show q - 1 - (j : ℕ) = k by omega, hq]
    ring
  intro n
  induction n with
  | zero =>
      intro j hj
      have hnext : (extendStrategy (v₀ := v₀) (q := q) choice).next (.inr j) = .inl v₀ := by
        rw [next_extendStrategy_inr, dite_eq_right (by omega)]
      have hm := h.mean_next (.inr j)
      rw [hnext] at hm
      refine ⟨hm.symm, ?_⟩
      have hb := h.bias_eq (.inr j)
      rw [hnext] at hb
      rw [hb, ← hm]
      simp only [extendStrategy, pendantWeight]
      ring
  | succ n ih =>
      intro j hj
      have hlt : (j : ℕ) + 1 < q := by omega
      have hnext : (extendStrategy (v₀ := v₀) (q := q) choice).next (.inr j) =
          .inr ⟨j + 1, hlt⟩ := by
        rw [next_extendStrategy_inr, dite_eq_left hlt]
      obtain ⟨h1, h2⟩ := ih ⟨j + 1, hlt⟩ (by simp only; omega)
      have hm := h.mean_next (.inr j)
      rw [hnext, h1] at hm
      refine ⟨hm.symm, ?_⟩
      have hb := h.bias_eq (.inr j)
      rw [hnext, h2, ← hm] at hb
      rw [hb]
      simp only [extendStrategy, pendantWeight]
      push_cast
      ring

/-- **The appraisal of the pendant move** at `v₀` is `x(v₀) + (q + 1)(c - η(v₀))`, and its
target has the mean of `v₀`. -/
theorem appraisal_pendant {choice : G.PositionalStrategy} {mean bias : V ⊕ Fin q → ℝ}
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias) :
    mean ((pendantGraph G v₀ q).target (.inr 0)) = mean (.inl v₀) ∧
      appraisal (pendantGraph G v₀ q) (pendantWeight weight c) mean bias (.inr 0) =
        bias (.inl v₀) + (q + 1) * (c - mean (.inl v₀)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have ht : (pendantGraph G v₀ 0).target (.inr 0) = .inl v₀ := by
      simp [pendantGraph]
    refine ⟨by rw [ht], ?_⟩
    simp only [appraisal, ht, pendantWeight]
    push_cast
    ring
  · have ht : (pendantGraph G v₀ q).target (.inr 0) = .inr ⟨0, hq⟩ := by
      simp [pendantGraph, hq]
    obtain ⟨h1, h2⟩ := h.pendant_eq ⟨0, hq⟩
    refine ⟨by rw [ht, h1], ?_⟩
    simp only [appraisal, ht, pendantWeight, h1, h2]
    simp only [Nat.cast_zero, sub_zero]
    ring

/-- Every cycle mean exceeds a strict lower bound of the weights. -/
theorem lt_cycleMean_of_lt [Fintype V] (hw : ∀ e, c < weight e) (choice : G.PositionalStrategy)
    (v : V) : c < choice.cycleMean weight v := by
  have hpos := choice.cycleLength_pos v
  have hposR : (0 : ℝ) < choice.cycleLength v := by exact_mod_cast hpos
  rw [PositionalStrategy.cycleMean, lt_div_iff₀ hposR, PositionalStrategy.cycleWeight]
  calc c * (choice.cycleLength v : ℝ) = ∑ _k ∈ Finset.range (choice.cycleLength v), c := by
        simp [mul_comm]
    _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hpos.ne')
        fun _ _ => hw _

/-- The mean of an extension at `v₀` exceeds a strict lower bound of the weights. -/
theorem lt_mean_of_extendStrategy [Fintype V] (hw : ∀ e, c < weight e)
    {choice : G.PositionalStrategy} {mean bias : V ⊕ Fin q → ℝ}
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias) :
    c < mean (.inl v₀) := by
  have := h.of_extendStrategy.mean_eq_cycleMean v₀
  simp only [comp_apply] at this
  rw [this]
  exact lt_cycleMean_of_lt hw choice v₀

/-! ### Steps -/

section Steps

variable [Fintype V] {choice : G.PositionalStrategy} {mean bias : V ⊕ Fin q → ℝ}

omit [Fintype V] in
theorem appraisal_pendant_inl (e : E) :
    appraisal (pendantGraph G v₀ q) (pendantWeight weight c) mean bias (.inl e) =
      appraisal G weight (mean ∘ .inl) (bias ∘ .inl) e :=
  rfl

omit [Fintype V] in
theorem hasMeanMove_pendant_inl_iff
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
    (v : V) : HasMeanMove (pendantGraph G v₀ q) mean (.inl v) ↔ HasMeanMove G (mean ∘ .inl) v := by
  refine ⟨fun ⟨e, hs, hlt⟩ => ?_, fun ⟨e, hs, hlt⟩ => ⟨.inl e, by simp [pendantGraph, hs], hlt⟩⟩
  rcases eq_inl_or_of_source_inl hs with ⟨e', rfl, hs'⟩ | ⟨rfl, rfl⟩
  · exact ⟨e', hs', hlt⟩
  · exact absurd hlt (by rw [(appraisal_pendant h).1]; exact lt_irrefl _)

omit [Fintype V] in
theorem not_hasMeanMove_pendant_inr
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
    (j : Fin q) : ¬HasMeanMove (pendantGraph G v₀ q) mean (.inr j) := by
  rintro ⟨e, hs, hlt⟩
  rw [eq_of_source_inr hs] at hlt
  have := h.mean_next (.inr j)
  exact lt_irrefl _ (this ▸ hlt)

theorem hasBiasMove_pendant_inl_iff (hw : ∀ e, c < weight e)
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
    (v : V) :
    HasBiasMove (pendantGraph G v₀ q) (pendantWeight weight c) mean bias (.inl v) ↔
      HasBiasMove G weight (mean ∘ .inl) (bias ∘ .inl) v := by
  refine ⟨fun ⟨e, hs, hm, hlt⟩ => ?_,
    fun ⟨e, hs, hm, hlt⟩ => ⟨.inl e, by simp [pendantGraph, hs], hm, hlt⟩⟩
  rcases eq_inl_or_of_source_inl hs with ⟨e', rfl, hs'⟩ | ⟨rfl, rfl⟩
  · exact ⟨e', hs', hm, hlt⟩
  · have hc := lt_mean_of_extendStrategy hw h
    rw [(appraisal_pendant h).2] at hlt
    have : ((q : ℝ) + 1) * (c - mean (.inl v)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith

omit [Fintype V] in
theorem not_hasBiasMove_pendant_inr
    (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
    (j : Fin q) :
    ¬HasBiasMove (pendantGraph G v₀ q) (pendantWeight weight c) mean bias (.inr j) := by
  rintro ⟨e, hs, -, hlt⟩
  rw [eq_of_source_inr hs] at hlt
  have hb := h.bias_eq (.inr j)
  have hm := h.mean_next (.inr j)
  simp only [appraisal] at hlt
  change bias (.inr j) < _ - mean ((extendStrategy (v₀ := v₀) choice).next (.inr j)) +
    bias ((extendStrategy (v₀ := v₀) choice).next (.inr j)) at hlt
  rw [hm] at hlt
  simp only [pendantWeight] at hlt
  change bias (.inr j) = c - mean (.inr j) +
    bias ((extendStrategy (v₀ := v₀) choice).next (.inr j)) at hb
  linarith

variable (hw : ∀ e, c < weight e)
  (h : IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias)
include hw h

/-- **Steps between extensions are the steps of `G`.** -/
theorem isStep_extendStrategy_iff (choice' : G.PositionalStrategy) :
    IsStep (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias
        (extendStrategy choice') ↔
      IsStep weight choice (mean ∘ .inl) (bias ∘ .inl) choice' := by
  have hmean := hasMeanMove_pendant_inl_iff h
  have hbias := hasBiasMove_pendant_inl_iff hw h
  have hinrm := not_hasMeanMove_pendant_inr h
  have hinrb := not_hasBiasMove_pendant_inr h
  have hext : ∀ v, extendStrategy (v₀ := v₀) (q := q) choice' (.inl v) =
      extendStrategy choice (.inl v) ↔ choice' v = choice v := fun v =>
    ⟨fun he => Subtype.ext (Sum.inl_injective (congrArg Subtype.val he)),
      fun he => Subtype.ext (by simp [extendStrategy, he])⟩
  constructor
  · rintro (hm | hb)
    · refine Or.inl ⟨?_, fun v hv e hs => ?_, fun v hv => ?_⟩
      · obtain ⟨w, hw'⟩ := hm.exists_hasMeanMove
        cases w with
        | inl v => exact ⟨v, (hmean v).1 hw'⟩
        | inr j => exact absurd hw' (hinrm j)
      · exact hm.le_mean_next (.inl v) ((hmean v).2 hv) (.inl e) (by simp [pendantGraph, hs])
      · exact (hext v).1 (hm.eq_of_not_hasMeanMove (.inl v) fun h' => hv ((hmean v).1 h'))
    · refine Or.inr ⟨fun v hv => hb.not_hasMeanMove (.inl v) ((hmean v).2 hv), ?_,
        fun v hv => hb.mean_next_of_hasBiasMove (.inl v) ((hbias v).2 hv),
        fun v hv e hs hm => hb.appraisal_le_of_hasBiasMove (.inl v) ((hbias v).2 hv) (.inl e)
          (by simp [pendantGraph, hs]) hm,
        fun v hv => (hext v).1 (hb.eq_of_not_hasBiasMove (.inl v) fun h' => hv ((hbias v).1 h'))⟩
      obtain ⟨w, hw'⟩ := hb.exists_hasBiasMove
      cases w with
      | inl v => exact ⟨v, (hbias v).1 hw'⟩
      | inr j => exact absurd hw' (hinrb j)
  · rintro (hm | hb)
    · refine Or.inl ⟨?_, fun w hv e hs => ?_, fun w hv => ?_⟩
      · obtain ⟨v, hv⟩ := hm.exists_hasMeanMove
        exact ⟨.inl v, (hmean v).2 hv⟩
      · cases w with
        | inr j => exact absurd hv (hinrm j)
        | inl v =>
            rcases eq_inl_or_of_source_inl hs with ⟨e', rfl, hs'⟩ | ⟨rfl, rfl⟩
            · exact hm.le_mean_next v ((hmean v).1 hv) e' hs'
            · obtain ⟨e', hs', hlt⟩ := (hmean v).1 hv
              rw [(appraisal_pendant h).1]
              exact hlt.le.trans (hm.le_mean_next v ((hmean v).1 hv) e' hs')
      · cases w with
        | inl v => exact (hext v).2 (hm.eq_of_not_hasMeanMove v fun h' => hv ((hmean v).2 h'))
        | inr j => rfl
    · refine Or.inr ⟨fun w hv => ?_, ?_, fun w hv => ?_, fun w hv e hs hm => ?_, fun w hv => ?_⟩
      · cases w with
        | inl v => exact hb.not_hasMeanMove v ((hmean v).1 hv)
        | inr j => exact hinrm j hv
      · obtain ⟨v, hv⟩ := hb.exists_hasBiasMove
        exact ⟨.inl v, (hbias v).2 hv⟩
      · cases w with
        | inl v => exact hb.mean_next_of_hasBiasMove v ((hbias v).1 hv)
        | inr j => exact absurd hv (hinrb j)
      · cases w with
        | inr j => exact absurd hv (hinrb j)
        | inl v =>
            rcases eq_inl_or_of_source_inl hs with ⟨e', rfl, hs'⟩ | ⟨rfl, rfl⟩
            · exact hb.appraisal_le_of_hasBiasMove v ((hbias v).1 hv) e' hs' hm
            · obtain ⟨e', hs', hm', hlt⟩ := (hbias v).1 hv
              have hc := lt_mean_of_extendStrategy hw h
              rw [(appraisal_pendant h).2]
              have hneg : ((q : ℝ) + 1) * (c - mean (.inl v)) < 0 :=
                mul_neg_of_pos_of_neg (by positivity) (by linarith)
              have := hb.appraisal_le_of_hasBiasMove v ((hbias v).1 hv) e' hs' hm'
              change bias (.inl v) < appraisal G weight (mean ∘ .inl) (bias ∘ .inl) e' at hlt
              change _ ≤ appraisal G weight (mean ∘ .inl) (bias ∘ .inl) (choice' v).1
              linarith
      · cases w with
        | inl v => exact (hext v).2 (hb.eq_of_not_hasBiasMove v fun h' => hv ((hbias v).2 h'))
        | inr j => rfl

/-- **A step from an extension leads to an extension.** -/
theorem eq_extendStrategy_of_isStep {σ : (pendantGraph G v₀ q).PositionalStrategy}
    (hstep : IsStep (pendantWeight weight c) (extendStrategy (v₀ := v₀) choice) mean bias σ) :
    ∃ choice', σ = extendStrategy choice' := by
  refine eq_extendStrategy_of_forall fun v => ?_
  rcases eq_inl_or_of_source_inl (σ (.inl v)).2 with ⟨e, he, -⟩ | ⟨he, rfl⟩
  · exact ⟨e, he⟩
  exfalso
  have hc := lt_mean_of_extendStrategy hw h
  rcases hstep with hm | hb
  · by_cases hv : HasMeanMove (pendantGraph G v q) mean (.inl v)
    · obtain ⟨e', hs', hlt⟩ := hv
      have hle := hm.le_mean_next (.inl v) ⟨e', hs', hlt⟩ e' hs'
      change _ ≤ mean ((pendantGraph G v q).target (σ (.inl v)).1) at hle
      rw [he, (appraisal_pendant h).1] at hle
      linarith
    · have := hm.eq_of_not_hasMeanMove (.inl v) hv
      have hval := congrArg Subtype.val this
      rw [he] at hval
      simp [extendStrategy] at hval
  · by_cases hv : HasBiasMove (pendantGraph G v q) (pendantWeight weight c) mean bias (.inl v)
    · obtain ⟨e', hs', hm', hlt⟩ := hv
      have hle := hb.appraisal_le_of_hasBiasMove (.inl v) ⟨e', hs', hm', hlt⟩ e' hs' hm'
      rw [he, (appraisal_pendant h).2] at hle
      have hneg : ((q : ℝ) + 1) * (c - mean (.inl v)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    · have := hb.eq_of_not_hasBiasMove (.inl v) hv
      have hval := congrArg Subtype.val this
      rw [he] at hval
      simp [extendStrategy] at hval

end Steps

/-! ### Runs -/

theorem iterate_next_extendStrategy_inl (choice : G.PositionalStrategy) (k : ℕ) (v : V) :
    (extendStrategy (v₀ := v₀) (q := q) choice).next^[k] (.inl v) =
      .inl (choice.next^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      rfl

theorem mem_periodicPts_extendStrategy_inl_iff (choice : G.PositionalStrategy) (v : V) :
    (.inl v : V ⊕ Fin q) ∈ periodicPts (extendStrategy (v₀ := v₀) choice).next ↔
      v ∈ periodicPts choice.next := by
  refine ⟨fun ⟨n, hn, hper⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hper⟩ => ⟨n, hn, ?_⟩⟩
  · have := hper
    change (extendStrategy (v₀ := v₀) (q := q) choice).next^[n] (.inl v) = .inl v at this
    rw [iterate_next_extendStrategy_inl] at this
    exact Sum.inl_injective this
  · change (extendStrategy (v₀ := v₀) (q := q) choice).next^[n] (.inl v) = .inl v
    rw [iterate_next_extendStrategy_inl]
    exact congrArg Sum.inl hper

/-- The new vertices lie on no closed walk of an extension. -/
theorem not_mem_periodicPts_extendStrategy_inr (choice : G.PositionalStrategy) (j : Fin q) :
    (.inr j : V ⊕ Fin q) ∉ periodicPts (extendStrategy (v₀ := v₀) choice).next := by
  have key : ∀ k, (∃ j' : Fin q, (extendStrategy (v₀ := v₀) choice).next^[k + 1] (.inr j) =
      .inr j' ∧ (j : ℕ) < j') ∨
      ∃ u, (extendStrategy (v₀ := v₀) choice).next^[k + 1] (.inr j) = .inl u := by
    intro k
    induction k with
    | zero =>
        rw [zero_add, iterate_one, next_extendStrategy_inr]
        split_ifs with h
        · exact Or.inl ⟨⟨j + 1, h⟩, rfl, by simp⟩
        · exact Or.inr ⟨v₀, rfl⟩
    | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with ⟨j', hj', hlt⟩ | ⟨u, hu⟩
        · rw [hj', next_extendStrategy_inr]
          split_ifs with h
          · exact Or.inl ⟨⟨j' + 1, h⟩, rfl, by simp; omega⟩
          · exact Or.inr ⟨v₀, rfl⟩
        · rw [hu, next_extendStrategy_inl]
          exact Or.inr ⟨_, rfl⟩
  rintro ⟨n, hn, hper⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change (extendStrategy (v₀ := v₀) choice).next^[k + 1] (.inr j) = .inr j at hper
  rcases key k with ⟨j', hj', hlt⟩ | ⟨u, hu⟩
  · rw [hj', Sum.inr.injEq] at hper
    rw [hper] at hlt
    exact lt_irrefl _ hlt
  · rw [hu] at hper
    exact Sum.inl_ne_inr hper

theorem inheritsBias_extendStrategy_iff {choice choice' : G.PositionalStrategy}
    {bias bias' : V ⊕ Fin q → ℝ} :
    InheritsBias (extendStrategy (v₀ := v₀) choice) (extendStrategy choice') bias bias' ↔
      InheritsBias choice choice' (bias ∘ .inl) (bias' ∘ .inl) := by
  have hext : ∀ v, extendStrategy (v₀ := v₀) (q := q) choice' (.inl v) =
      extendStrategy choice (.inl v) ↔ choice' v = choice v := fun v =>
    ⟨fun he => Subtype.ext (Sum.inl_injective (congrArg Subtype.val he)),
      fun he => Subtype.ext (by simp [extendStrategy, he])⟩
  constructor
  · intro h v hv hagree
    refine h (.inl v) ((mem_periodicPts_extendStrategy_inl_iff choice' v).2 hv) fun k => ?_
    rw [iterate_next_extendStrategy_inl]
    exact (hext _).2 (hagree k)
  · intro h w hw hagree
    cases w with
    | inr j => exact absurd hw (not_mem_periodicPts_extendStrategy_inr choice' j)
    | inl v =>
        refine h v ((mem_periodicPts_extendStrategy_inl_iff choice' v).1 hw) fun k => ?_
        have := hagree k
        rw [iterate_next_extendStrategy_inl] at this
        exact (hext _).1 this

/-- **Runs from an extension are extensions of runs of `G`.**  When `c` lies below every weight
of `G`, every run of the larger graph from the extension of a strategy consists of extensions,
and their restrictions with the restricted mean–bias pairs form a run of `G`. -/
theorem IsRun.exists_of_pendant [Fintype V] (hw : ∀ e, c < weight e)
    {choice : ℕ → (pendantGraph G v₀ q).PositionalStrategy} {mean bias : ℕ → V ⊕ Fin q → ℝ}
    {n : ℕ} (hrun : IsRun (pendantWeight weight c) choice mean bias n)
    {choice₀ : G.PositionalStrategy} (hstart : choice 0 = extendStrategy choice₀) :
    ∃ ρ : ℕ → G.PositionalStrategy, (∀ t ≤ n, choice t = extendStrategy (ρ t)) ∧
      IsRun weight ρ (fun t => mean t ∘ .inl) (fun t => bias t ∘ .inl) n := by
  have hex : ∀ t ≤ n, ∃ ρ, choice t = extendStrategy ρ := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨choice₀, hstart⟩
    | succ t ih =>
        intro ht
        obtain ⟨ρ, hρ⟩ := ih (by omega)
        have hstep := hrun.isStep t (by omega)
        have hpair := hrun.isMeanBias t (by omega)
        rw [hρ] at hstep hpair
        exact eq_extendStrategy_of_isStep hw hpair hstep
  have : Nonempty G.PositionalStrategy := ⟨choice₀⟩
  choose! ρ hρ using hex
  refine ⟨ρ, hρ, ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · have hpair := hrun.isMeanBias t ht
    rw [hρ t ht] at hpair
    exact hpair.of_extendStrategy
  · have hstep := hrun.isStep t ht
    have hpair := hrun.isMeanBias t ht.le
    rw [hρ t ht.le, hρ (t + 1) ht] at hstep
    rw [hρ t ht.le] at hpair
    exact (isStep_extendStrategy_iff hw hpair (ρ (t + 1))).1 hstep
  · have h := hrun.inheritsBias t ht
    rw [hρ t ht.le, hρ (t + 1) ht] at h
    exact inheritsBias_extendStrategy_iff.1 h

/-- The mean on the larger graph: the mean of `v₀` on the pendant cycle. -/
def extendMean (v₀ : V) (q : ℕ) (η : V → ℝ) : V ⊕ Fin q → ℝ
  | .inl v => η v
  | .inr _ => η v₀

/-- The bias on the larger graph: `x(v₀) + (q - j)(c - η(v₀))` at `u_j`. -/
def extendBias (v₀ : V) (q : ℕ) (c : ℝ) (η x : V → ℝ) : V ⊕ Fin q → ℝ
  | .inl v => x v
  | .inr j => ((q : ℝ) - j) * (c - η v₀) + x v₀

/-- Mean–bias pairs extend to the pendant cycle. -/
theorem IsMeanBias.extendPendant {choice : G.PositionalStrategy} {η x : V → ℝ}
    (h : IsMeanBias weight choice η x) :
    IsMeanBias (pendantWeight weight c) (extendStrategy (v₀ := v₀) (q := q) choice)
      (extendMean v₀ q η) (extendBias v₀ q c η x) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · cases w with
    | inl v => exact h.mean_next v
    | inr j =>
        rw [next_extendStrategy_inr]
        split_ifs <;> rfl
  · cases w with
    | inl v => exact h.bias_eq v
    | inr j =>
        change ((q : ℝ) - j) * (c - η v₀) + x v₀ = c - η v₀ +
          extendBias v₀ q c η x ((extendStrategy (v₀ := v₀) (q := q) choice).next (.inr j))
        rw [next_extendStrategy_inr]
        split_ifs with hlt
        · simp only [extendBias]
          push_cast
          ring
        · have hq : (q : ℝ) = j + 1 := by
            have := j.isLt
            exact_mod_cast (show q = (j : ℕ) + 1 by omega)
          simp only [extendBias, hq]
          ring

/-- **Runs of `G` extend to runs of the larger graph.** -/
theorem IsRun.pendant [Fintype V] (hw : ∀ e, c < weight e) {ρ : ℕ → G.PositionalStrategy}
    {η x : ℕ → V → ℝ} {n : ℕ} (hrun : IsRun weight ρ η x n) :
    IsRun (pendantWeight weight c) (fun t => extendStrategy (v₀ := v₀) (q := q) (ρ t))
      (fun t => extendMean v₀ q (η t)) (fun t => extendBias v₀ q c (η t) (x t)) n :=
  ⟨fun t ht => (hrun.isMeanBias t ht).extendPendant,
    fun t ht => (isStep_extendStrategy_iff hw (hrun.isMeanBias t ht.le).extendPendant
      (ρ (t + 1))).2 (hrun.isStep t ht),
    fun t ht => inheritsBias_extendStrategy_iff.2 (hrun.inheritsBias t ht)⟩

end Maths.HowardIteration
