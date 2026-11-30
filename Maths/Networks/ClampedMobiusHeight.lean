/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius

/-!
# Heights of the values of clamped Möbius networks

Let the matrices of a clamped Möbius network (`Maths.Transport.clampedMobius`) have integer
entries of absolute value at most `K ≥ 1`, and let the floors and the clamp endpoints be roots of
height `B ≥ K` (`Maths.MobiusField.IsQuadRoot`): roots of nonzero integer quadratics with
coefficients at most `B`, as is every fraction `p / s` with `|p|, |s| ≤ B`; the value `∞` counts
as `0`.  On `n` vertices every finite value of the least fixed point `x*` is a root of height
`(6 K²)^(2n) B` (`Maths.Transport.isQuadRoot_toReal_leastLaxMajorant_clampedMobius`), so it is
`(u + v √D) / w` with integers `|u| ≤ H`, `|v| ≤ 1`, `0 < |w| ≤ 2H` and `0 ≤ D ≤ 5 H²` for
`H = (6 K²)^(2n) B` (`Maths.Transport.leastLaxMajorant_clampedMobius_eq_top_or_bounded`).  In
bits, `log H ≤ 2n (log 6 + 2 log K) + log B`: linear in `n` times the bits of the data.

The bound follows single-lasso generation
(`Maths.Transport.isGreatest_thresholdSeed_clampedMobius`): `x*` at a vertex is a walk map along
at most `n - 1` edges applied to a floor or to the threshold of the holonomy of a simple cycle of
at most `n` edges.

* **One edge** multiplies the height by at most `6 K²`
  (`Maths.Transport.isQuadRoot_toReal_clampedMobius_edgeMap`): a finite input goes through the
  integer Möbius map (`Maths.MobiusField.IsQuadRoot.map_mobius`), the input `∞` goes to `a / c`,
  `b / d` or `∞`, and a clamp outputs an endpoint.
* **A threshold** `θ` of the holonomy of a closed walk of length `k` has height `2 (6 K²)^k B`
  (`Maths.Transport.isQuadRoot_toReal_threshold_clampedMobius`).  Either the values of `θ` along
  the walk pass through a clamp endpoint, and then `θ = h θ` is an endpoint carried along at most
  `k` edges; or the clamps are inactive near `θ`, and then `θ` is a root of the fixed-point
  quadratic of the walk label (`Maths.Transport.threshold_isRoot_of_eventuallyEq`), whose
  integer entries are at most `(2K)^k` (`Maths.Transport.exists_int_walkLabel`).

The same edge bound applies to any integer matrix with entries at most `K`, in particular to the
adjugate of an edge matrix, which inverts its Möbius map.  Comparisons of such maps have bounded
crossings too: two integer Möbius maps with entries at most `H` agree only at roots of the
cross-multiplied quadratic, of height `4 H²`
(`Maths.MobiusField.isQuadRoot_or_mobius_eq_of_mobius_eq`), unless they agree
everywhere; for walk labels along at most `k` edges, `H = (2K)^k`
(`Maths.Transport.isQuadRoot_or_mobius_walkLabel_eq`).

## Main results

* `Maths.Transport.exists_int_walkLabel`: the walk label of integer matrices with entries at most
  `K` along `k` edges has integer entries at most `(2K)^k`.
* `Maths.Transport.isQuadRoot_or_mobius_walkLabel_eq`: **the maps of two walk labels along at
  most `k` edges cross only at roots of height `4 (2K)^(2k)`**, unless they agree.
* `Maths.Transport.isQuadRoot_toReal_mobiusExt`: the extension of an integer Möbius map
  multiplies heights by at most `6 K²`.
* `Maths.Transport.isQuadRoot_toReal_clampedMobius_edgeMap` and
  `Maths.Transport.isQuadRoot_toReal_clampedMobius_walkMap`: so do the clamped edge maps, and a
  walk of `k` edges multiplies heights by at most `(6 K²)^k`.
* `Maths.Transport.isQuadRoot_toReal_threshold_clampedMobius`: the threshold of the holonomy of a
  closed walk of `k` edges has height `2 (6 K²)^k B`.
* `Maths.Transport.isQuadRoot_toReal_leastLaxMajorant_clampedMobius`: **every finite value of the
  least fixed point has height `(6 K²)^(2n) B`**.
* `Maths.Transport.leastLaxMajorant_clampedMobius_eq_top_or_bounded`: every finite value of the
  least fixed point is `(u + v √D) / w` with integers of `O(n L)` bits, for data of `L` bits.

## Tags

Möbius transformation, height, bit length, quadratic irrationality, least fixed point, threshold,
exact arithmetic
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open Set Filter Topology ConcaveCrossing Subhomogeneous MobiusField
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
  {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞} {K B : ℕ}

/-- **Entries of walk labels.**  Along a walk of `k` edges whose matrices have integer entries
at most `K`, the walk label has integer entries at most `(2K)^k`. -/
theorem exists_int_walkLabel (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K)
    {start finish : V} (walk : G.Walk start finish) (i j : Fin 2) :
    ∃ z : ℤ, walkLabel M walk i j = z ∧ |z| ≤ (2 * K : ℤ) ^ walk.length := by
  induction walk generalizing i j with
  | nil =>
      refine ⟨if i = j then 1 else 0, ?_, ?_⟩
      · rw [walkLabel_nil, Matrix.one_apply]
        split_ifs <;> simp
      · rw [EdgeGraph.Walk.length_nil, pow_zero]
        split_ifs <;> simp
  | concat edge walk ih =>
      rw [walkLabel_concat, Matrix.mul_apply, Fin.sum_univ_two, EdgeGraph.Walk.length_concat]
      obtain ⟨a, ha, hab⟩ := hMint edge i 0
      obtain ⟨b, hb, hbb⟩ := hMint edge i 1
      obtain ⟨c, hc, hcb⟩ := ih 0 j
      obtain ⟨d, hd, hdb⟩ := ih 1 j
      refine ⟨a * c + b * d, by rw [ha, hb, hc, hd]; push_cast; ring, ?_⟩
      have hP : (0 : ℤ) ≤ (2 * K : ℤ) ^ walk.length := by positivity
      calc |a * c + b * d| ≤ |a| * |c| + |b| * |d| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ K * (2 * K : ℤ) ^ walk.length + K * (2 * K : ℤ) ^ walk.length := by
            gcongr
        _ = (2 * K : ℤ) ^ (walk.length + 1) := by ring

/-- **Crossings of walk labels.**  Let the matrices have integer entries at most `K ≥ 1`, and let
two walks have at most `k` edges.  Where the maps of their walk labels agree, with nonzero
denominators, either the point is a root of height `4 (2K)^(2k)`, or the two maps agree wherever
both denominators are nonzero.  The same holds for the adjugates of the matrices, whose entries
are those of the matrices up to sign and order. -/
theorem isQuadRoot_or_mobius_walkLabel_eq (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K)
    (hK : 1 ≤ K) {k : ℕ} {start finish start' finish' : V} (walk : G.Walk start finish)
    (walk' : G.Walk start' finish') (hlen : walk.length ≤ k) (hlen' : walk'.length ≤ k) {x : ℝ}
    (hden : walkLabel M walk 1 0 * x + walkLabel M walk 1 1 ≠ 0)
    (hden' : walkLabel M walk' 1 0 * x + walkLabel M walk' 1 1 ≠ 0)
    (heq : mobius (walkLabel M walk) x = mobius (walkLabel M walk') x) :
    IsQuadRoot (4 * ((2 * K) ^ k) ^ 2) x ∨
      ∀ y, walkLabel M walk 1 0 * y + walkLabel M walk 1 1 ≠ 0 →
      walkLabel M walk' 1 0 * y + walkLabel M walk' 1 1 ≠ 0 →
        mobius (walkLabel M walk) y = mobius (walkLabel M walk') y := by
  have h2K : (1 : ℤ) ≤ 2 * K := by
    have : (1 : ℤ) ≤ K := by exact_mod_cast hK
    linarith
  have hbound : ∀ {s f : V} (w : G.Walk s f), w.length ≤ k →
      ∀ i j, ∃ z : ℤ, walkLabel M w i j = z ∧ |z| ≤ (((2 * K) ^ k : ℕ) : ℤ) := by
    intro s f w hw i j
    obtain ⟨z, hz, hzb⟩ := exists_int_walkLabel hMint w i j
    refine ⟨z, hz, hzb.trans ?_⟩
    push_cast
    exact pow_le_pow_right₀ h2K hw
  exact isQuadRoot_or_mobius_eq_of_mobius_eq (hbound walk hlen) (hbound walk' hlen') hden hden'
    heq

/-- `B ≤ 6 K² B` for `K ≥ 1`. -/
theorem le_six_mul_sq_mul (hK : 1 ≤ K) : B ≤ 6 * K ^ 2 * B :=
  Nat.le_mul_of_pos_left B (by positivity)

/-- **The extension of an integer Möbius map multiplies heights by at most `6 K²`.**  For a
nonnegative Möbius matrix with integer entries at most `K ≥ 1` and `K ≤ B`, the extension to
`[0, ∞]` sends a value of height `B`, or `∞`, to a value of height `6 K² B`, or `∞`; the real part
of `∞` is `0`. -/
theorem isQuadRoot_toReal_mobiusExt {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : IsNonnegMobius N)
    (hNint : ∀ i j, ∃ z : ℤ, N i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B) {x : ℝ≥0∞}
    (hx : IsQuadRoot B x.toReal) : IsQuadRoot (6 * K ^ 2 * B) (mobiusExt N x).toReal := by
  have hB : 1 ≤ B := hK.trans hKB
  have hK6 : K ≤ 6 * K ^ 2 * B := hKB.trans (le_six_mul_sq_mul hK)
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · obtain ⟨n00, h00, hb00⟩ := hNint 0 0
    obtain ⟨n01, h01, hb01⟩ := hNint 0 1
    obtain ⟨n10, h10, hb10⟩ := hNint 1 0
    obtain ⟨n11, h11, hb11⟩ := hNint 1 1
    rw [mobiusExt_top hN]
    split_ifs with hc ha
    · rw [ENNReal.toReal_ofReal (div_nonneg hN.nonneg_01 hN.pos_11.le), h01, h11]
      have : n11 ≠ 0 := by
        rintro rfl
        exact hN.pos_11.ne' (by rw [h11, Int.cast_zero])
      exact (isQuadRoot_div this hb01 hb11).mono hK6
    · exact isQuadRoot_zero (hB.trans (le_six_mul_sq_mul hK))
    · rw [ENNReal.toReal_ofReal (div_nonneg hN.nonneg_00 hN.nonneg_10), h00, h10]
      have : n10 ≠ 0 := by
        rintro rfl
        exact hc (by rw [h10, Int.cast_zero])
      exact (isQuadRoot_div this hb00 hb10).mono hK6
  · have ht : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hxtop, mobiusExt_ofReal hN ht,
      ENNReal.toReal_ofReal (hN.mapsTo (mem_Ici.2 ht))]
    exact hx.map_mobius hK hB hNint (hN.denom_pos ht).ne'

/-- **A clamped edge map multiplies heights by at most `6 K²`.**  If the matrices have integer
entries at most `K ≥ 1`, the clamp endpoints have height `B ≥ K`, and `x` has height `B`, then the
image of `x` under an edge map has height `6 K² B`. -/
theorem isQuadRoot_toReal_clampedMobius_edgeMap (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal) (edge : E) {x : ℝ≥0∞}
    (hx : IsQuadRoot B x.toReal) :
    IsQuadRoot (6 * K ^ 2 * B) ((clampedMobius G M low high).edgeMap edge x).toReal := by
  have h6 := le_six_mul_sq_mul (B := B) hK
  rw [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt]
  set y := mobiusExt (M edge) x
  have hy : IsQuadRoot (6 * K ^ 2 * B) y.toReal :=
    isQuadRoot_toReal_mobiusExt (hM edge) (hMint edge) hK hKB hx
  have hjoin : IsQuadRoot (6 * K ^ 2 * B) (low edge ⊔ y).toReal := by
    rcases le_total (low edge) y with h | h
    · rwa [sup_eq_right.2 h]
    · rw [sup_eq_left.2 h]
      exact (hlow edge).mono h6
  rcases le_total (high edge) (low edge ⊔ y) with h | h
  · rw [inf_eq_left.2 h]
    exact (hhigh edge).mono h6
  · rwa [inf_eq_right.2 h]

/-- **A walk of `k` edges multiplies heights by at most `(6 K²)^k`.** -/
theorem isQuadRoot_toReal_clampedMobius_walkMap (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ≥0∞} (hx : IsQuadRoot B x.toReal) :
    IsQuadRoot ((6 * K ^ 2) ^ walk.length * B)
      ((clampedMobius G M low high).walkMap walk x).toReal := by
  induction walk with
  | nil => simpa using hx
  | concat edge walk ih =>
      rw [walkMap_concat, EdgeGraph.Walk.length_concat]
      have hle : B ≤ (6 * K ^ 2) ^ walk.length * B := Nat.le_mul_of_pos_left B (by positivity)
      have h := isQuadRoot_toReal_clampedMobius_edgeMap (G := G) hM hMint hK (hKB.trans hle)
        (fun e => (hlow e).mono hle) (fun e => (hhigh e).mono hle) edge ih
      exact h.mono (le_of_eq (by ring))

/-- **Heights of thresholds.**  The threshold of the holonomy of a closed walk of `k` edges has
height `2 (6 K²)^k B`, or is `∞`.  Either the values of the threshold `θ` along the walk pass
through a clamp endpoint, and then `θ = h θ` is an endpoint carried along at most `k` edges; or
the clamps are inactive near `θ`, and then `θ` is a root of the fixed-point quadratic of the walk
label, whose integer entries are at most `(2K)^k`. -/
theorem isQuadRoot_toReal_threshold_clampedMobius (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal) {base : V} (cycle : G.Walk base base) :
    IsQuadRoot (2 * (6 * K ^ 2) ^ cycle.length * B)
      (threshold ((clampedMobius G M low high).holonomy cycle)).toReal := by
  set T := clampedMobius G M low high
  set θ := threshold (T.holonomy cycle) with hθ
  set k := cycle.length
  have hB : 1 ≤ B := hK.trans hKB
  have hpow : 1 ≤ (6 * K ^ 2) ^ k := Nat.one_le_pow _ _ (by positivity)
  have hH : 1 ≤ 2 * (6 * K ^ 2) ^ k * B := by nlinarith
  rcases eq_or_ne θ 0 with h0 | h0
  · rw [h0, ENNReal.toReal_zero]
    exact isQuadRoot_zero hH
  rcases eq_or_ne θ ⊤ with htop | htop
  · rw [htop, ENNReal.toReal_top]
    exact isQuadRoot_zero hH
  have hθpos : 0 < θ := pos_iff_ne_zero.2 h0
  have hcont : Continuous (T.holonomy cycle) :=
    continuous_walkMap (continuous_clampedMobius_edgeMap hM) cycle
  have hsub : IsSubhomogeneous (T.holonomy cycle) :=
    isSubhomogeneous_walkMap isMonotone_clampedMobius (isSubhomogeneous_clampedMobius_edgeMap hM)
      cycle
  have hfix : T.holonomy cycle θ = θ := hsub.apply_threshold hcont.continuousAt hθpos
  rcases clampedMobius_walkMap_or_eventuallyEq hM
      (fun j y => IsQuadRoot ((6 * K ^ 2) ^ j * B) y.toReal)
      (fun edge j => (hlow edge).mono (Nat.le_mul_of_pos_left B (by positivity)))
      (fun edge j => (hhigh edge).mono (Nat.le_mul_of_pos_left B (by positivity)))
      (fun edge j x hx => by
        have hle : B ≤ (6 * K ^ 2) ^ j * B := Nat.le_mul_of_pos_left B (by positivity)
        refine (isQuadRoot_toReal_clampedMobius_edgeMap hM hMint hK (hKB.trans hle)
          (fun e => (hlow e).mono hle) (fun e => (hhigh e).mono hle) edge hx).mono
            (le_of_eq (by ring)))
      cycle θ with hA | hB'
  · rw [← hfix]
    exact hA.mono (by nlinarith)
  obtain ⟨hpoly, hnondeg⟩ := threshold_isRoot_of_eventuallyEq hM cycle hθpos htop hB'
  obtain ⟨r00, h00, hb00⟩ := exists_int_walkLabel hMint cycle 0 0
  obtain ⟨r01, h01, hb01⟩ := exists_int_walkLabel hMint cycle 0 1
  obtain ⟨r10, h10, hb10⟩ := exists_int_walkLabel hMint cycle 1 0
  obtain ⟨r11, h11, hb11⟩ := exists_int_walkLabel hMint cycle 1 1
  have hlab : (2 * K : ℤ) ^ k ≤ ((6 * K ^ 2) ^ k * B : ℕ) := by
    push_cast
    have h1 : (2 * K : ℤ) ^ k ≤ (6 * K ^ 2 : ℤ) ^ k := by
      have : (1 : ℤ) ≤ K := by exact_mod_cast hK
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have h2 : (6 * K ^ 2 : ℤ) ^ k ≤ (6 * K ^ 2 : ℤ) ^ k * B := by
      have : (1 : ℤ) ≤ B := by exact_mod_cast hB
      have : (0 : ℤ) ≤ (6 * K ^ 2 : ℤ) ^ k := by positivity
      nlinarith
    linarith
  have hcast : ((2 * (6 * K ^ 2) ^ k * B : ℕ) : ℤ) = 2 * ((6 * K ^ 2) ^ k * B : ℕ) := by
    push_cast; ring
  refine ⟨r10, r11 - r00, -r01, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hnondeg with h | h | h
    · exact Or.inl fun h' => h (by rw [h10, h', Int.cast_zero])
    · exact Or.inr (Or.inl fun h' => h (by rw [h11, h00, sub_eq_zero.1 h']))
    · exact Or.inr (Or.inr fun h' => h (by rw [h01, neg_eq_zero.1 h', Int.cast_zero]))
  · rw [hcast]
    have := abs_nonneg r10
    linarith
  · rw [hcast]
    have := abs_sub r11 r00
    linarith
  · rw [hcast, abs_neg]
    have := abs_nonneg r01
    linarith
  · rw [InverseCoordinate.projectiveFixedPolynomial, h10, h11, h00, h01] at hpoly
    push_cast
    linear_combination hpoly

/-- **Heights of the least fixed point.**  Let the matrices of a clamped Möbius network on `n`
vertices have integer entries at most `K ≥ 1`, and let the floors and the clamp endpoints have
height `B ≥ K`.  Every finite value of the least fixed point has height `(6 K²)^(2n) B`. -/
theorem isQuadRoot_toReal_leastLaxMajorant_clampedMobius [Fintype V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal) (lower : V → ℝ≥0∞)
    (hlower : ∀ vertex, IsQuadRoot B (lower vertex).toReal) (vertex : V) :
    IsQuadRoot ((6 * K ^ 2) ^ (2 * Fintype.card V) * B)
      ((clampedMobius G M low high).leastLaxMajorant lower vertex).toReal := by
  set T := clampedMobius G M low high
  set n := Fintype.card V
  set c := 6 * K ^ 2 with hc
  have hc2 : 2 ≤ c := by nlinarith
  have hc1 : 1 ≤ c := by omega
  obtain ⟨start, walk, hnodup, hwalk⟩ :=
    (isGreatest_thresholdSeed_clampedMobius (G := G) (low := low) (high := high) hM lower
      vertex).1
  have hlen : walk.length + 1 ≤ n := by
    have := hnodup.length_le_card
    rwa [EdgeGraph.Walk.length_visited] at this
  set S := 2 * c ^ n * B
  have hBS : B ≤ S := by
    have : 1 ≤ c ^ n := Nat.one_le_pow _ _ (by omega)
    calc B = 1 * 1 * B := by ring
      _ ≤ 2 * c ^ n * B := by gcongr; omega
  have hseed : IsQuadRoot S (T.thresholdSeed lower start).toReal := by
    rcases thresholdSeed_eq_or_exists (T := T) lower start with hs | ⟨cycle, hcycle, -, hs⟩
    · rw [hs]
      exact (hlower start).mono hBS
    · rw [hs]
      refine (isQuadRoot_toReal_threshold_clampedMobius hM hMint hK hKB hlow hhigh cycle).mono ?_
      have : c ^ cycle.length ≤ c ^ n := Nat.pow_le_pow_right (by omega) hcycle.length_le_card
      exact Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 this)
  have h := isQuadRoot_toReal_clampedMobius_walkMap hM hMint hK (hKB.trans hBS)
    (fun e => (hlow e).mono hBS) (fun e => (hhigh e).mono hBS) walk hseed
  rw [hwalk] at h
  refine h.mono ?_
  calc c ^ walk.length * S = c ^ walk.length * 2 * c ^ n * B := by ring
    _ ≤ c ^ walk.length * c * c ^ n * B := by gcongr
    _ = c ^ (walk.length + 1 + n) * B := by ring
    _ ≤ c ^ (2 * n) * B := by gcongr; omega

/-- **Finite values of the least fixed point in bounded integers.**  Under the hypotheses of
`Maths.Transport.isQuadRoot_toReal_leastLaxMajorant_clampedMobius`, write
`H = (6 K²)^(2n) B`.  Every value of the least fixed point is `∞` or `(u + v √D) / w` with
integers `|u| ≤ H`, `|v| ≤ 1`, `0 < |w| ≤ 2H` and `0 ≤ D ≤ 5 H²`.  For data of `L` bits these
integers have `O(n L)` bits. -/
theorem leastLaxMajorant_clampedMobius_eq_top_or_bounded [Fintype V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge))
    (hMint : ∀ edge i j, ∃ z : ℤ, M edge i j = z ∧ |z| ≤ K) (hK : 1 ≤ K) (hKB : K ≤ B)
    (hlow : ∀ edge, IsQuadRoot B (low edge).toReal)
    (hhigh : ∀ edge, IsQuadRoot B (high edge).toReal) (lower : V → ℝ≥0∞)
    (hlower : ∀ vertex, IsQuadRoot B (lower vertex).toReal) (vertex : V) :
    (clampedMobius G M low high).leastLaxMajorant lower vertex = ⊤ ∨
      ∃ u v w D : ℤ, w ≠ 0 ∧ |u| ≤ ((6 * K ^ 2) ^ (2 * Fintype.card V) * B : ℕ) ∧ |v| ≤ 1 ∧
        |w| ≤ 2 * ((6 * K ^ 2) ^ (2 * Fintype.card V) * B : ℕ) ∧ 0 ≤ D ∧
        D ≤ 5 * ((6 * K ^ 2) ^ (2 * Fintype.card V) * B : ℕ) ^ 2 ∧
        (clampedMobius G M low high).leastLaxMajorant lower vertex =
          ENNReal.ofReal ((u + v * √(D : ℝ)) / w) := by
  rcases eq_or_ne ((clampedMobius G M low high).leastLaxMajorant lower vertex) ⊤ with h | h
  · exact Or.inl h
  obtain ⟨u, v, w, D, hw, hu, hv, hwb, hD0, hD, hx⟩ :=
    (isQuadRoot_toReal_leastLaxMajorant_clampedMobius hM hMint hK hKB hlow hhigh lower hlower
      vertex).exists_eq
  exact Or.inr ⟨u, v, w, D, hw, hu, hv, hwb, hD0, hD, by rw [← hx, ENNReal.ofReal_toReal h]⟩

end Maths.Transport

end
