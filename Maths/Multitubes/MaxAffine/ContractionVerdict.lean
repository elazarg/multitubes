/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.ContractiveGauge

/-!
# The contraction verdict with an arbitrary rate below one

For nonnegative edge slopes on a finite graph, every nonempty closed walk has slope product below
one exactly when there are a positive gauge `g` and a rate `ρ < 1` with
`slope e * g (source e) ≤ ρ * g (target e)` on every edge.  The rate is not required to be
positive: a contractive gauge for a rate `ρ < 1` is one for `max ρ 0`, so a nonpositive rate
gives nothing more, and conversely the gauge of
`Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one` has a positive rate.

## Main results

* `Maths.MaxAffineTransport.IsContractiveGauge.max_zero`: a gauge for a rate is a gauge for the
  rate raised to `0`.
* `Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one'`: **the contraction
  verdict**, with any rate below one.

## Tags

contraction, contractive gauge, cycle product, diagonal scaling, switched system
-/

@[expose] public section

namespace Maths.MaxAffineTransport

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

/-- A contractive gauge for a rate is a contractive gauge for the rate raised to `0`. -/
theorem IsContractiveGauge.max_zero {slope : E → ℝ} {rate : ℝ} {gauge : V → ℝ}
    (hgauge : IsContractiveGauge (G := G) slope rate gauge) :
    IsContractiveGauge (G := G) slope (max rate 0) gauge :=
  ⟨hgauge.1, fun edge => (hgauge.2 edge).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hgauge.1 _).le)⟩

/-- **The contraction verdict.**  On a finite graph with nonnegative edge slopes, every nonempty
closed walk has slope product below one exactly when some positive gauge and some rate below one,
of either sign, satisfy `slope e * gauge (source e) ≤ rate * gauge (target e)` on every edge. -/
theorem exists_contractiveGauge_iff_cycleProduct_lt_one' [Fintype V] [Finite E]
    (slope : E → ℝ) (hnonneg : ∀ edge, 0 ≤ slope edge) :
    (∃ (rate : ℝ) (gauge : V → ℝ), rate < 1 ∧ IsContractiveGauge (G := G) slope rate gauge) ↔
      ∀ (vertex : V) (cycle : G.Walk vertex vertex),
        0 < cycle.length → walkProd slope cycle < 1 := by
  refine ⟨fun ⟨rate, gauge, hlt, hgauge⟩ vertex cycle hcycle => ?_, fun hcycles => ?_⟩
  · exact cycleProduct_lt_one_of_contractiveGauge slope hnonneg (le_max_right rate 0)
      (max_lt hlt zero_lt_one) hgauge.max_zero cycle hcycle
  · obtain ⟨rate, gauge, -, hlt, hgauge⟩ :=
      (exists_contractiveGauge_iff_cycleProduct_lt_one slope hnonneg).2 hcycles
    exact ⟨rate, gauge, hlt, hgauge⟩

end Maths.MaxAffineTransport
