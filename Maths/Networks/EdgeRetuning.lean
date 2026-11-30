/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.SubhomogeneousNetwork

/-!
# New edges into one vertex under a cap

Let `T` be a transport with fibers `[0, ∞]` whose edge maps are nondecreasing, continuous and
subhomogeneous, with lower data `lower`, and let `cap` be an upper bound that the least lax
majorant meets.  A *capped lax majorant* is a lax section between `lower` and `cap`
(`Maths.Transport.cappedLaxMajorants`); one exists exactly when the least lax majorant meets the
cap.  The question is which new edges `u ↦ F (x u)` into a fixed vertex `v` keep the cap.

The *entry bound* `U` (`Maths.Transport.entryBound`) is the largest value at `v` of a capped lax
majorant, and the *entry witness* `z` (`Maths.Transport.entryWitness`) is the least lax majorant
after raising the lower data at `v` to `U`.  The witness is itself a capped lax majorant with
value `U` at `v`, because the pointwise supremum of all capped lax majorants is one: continuity
of the edge maps lets them commute with that supremum.  The entry bound is also the largest lower
data at `v` that keeps the least lax majorant below the cap
(`Maths.Transport.le_entryBound_iff`), which is what the decision oracle of
`Maths.Networks.SubhomogeneousNetwork` tests.

**One test per candidate edge.**  For nondecreasing subhomogeneous candidate maps `F i` from
vertices `u i`, a capped lax majorant satisfying every candidate inequality `F i (y (u i)) ≤ y v`
exists exactly when `F i (z (u i)) ≤ U` for every `i`
(`Maths.Transport.exists_cappedLaxMajorant_iff`).  Sufficiency is immediate: `z` satisfies every
passing candidate at once.  Necessity is a scaling argument.  If a capped lax majorant `y`
satisfies a candidate, then `0 < y v ≤ U`, and for `λ = U / y v ≥ 1` subhomogeneity makes `λ • y`
a lax section above the raised lower data, so `z ≤ λ • y` and
`F (z u) ≤ F (λ * y u) ≤ λ * F (y u) ≤ λ * y v = U`.  So the joint feasible region of any
collection of candidates into `v` is the product of the individual ones, with one shared witness.

For affine edge maps `x ↦ a * x + b` with `b ≥ 0` this removes any restriction on the candidate
gain.  Subhomogeneity of the base edge maps is what the scaling uses: an affine map with a negative
shift is not subhomogeneous, and with such maps the same test is exact only for small gains.

## Main definitions

* `Maths.Transport.cappedLaxMajorants`: the lax sections between the lower data and a cap.
* `Maths.Transport.entryBound`: the largest value at a vertex of a capped lax majorant.
* `Maths.Transport.entryWitness`: the least lax majorant with the lower data at that vertex
  raised to the entry bound.

## Main results

* `Maths.Transport.sSup_mem_cappedLaxMajorants`: the supremum of the capped lax majorants is one.
* `Maths.Transport.le_entryBound_iff`: the entry bound is the largest lower data at the vertex
  that keeps the least lax majorant below the cap.
* `Maths.Transport.entryWitness_mem_cappedLaxMajorants` and
  `Maths.Transport.entryWitness_apply_self`: the entry witness is a capped lax majorant with the
  entry bound at the vertex.
* `Maths.Transport.le_entryBound_of_mem`: necessity of the test, by scaling.
* `Maths.Transport.exists_cappedLaxMajorant_iff`: **one test per candidate edge**, with the
  entry witness serving every passing candidate at once.

## Tags

subhomogeneous map, least fixed point, cap, retuning, sensitivity, feedback margin, Bellman
operator, worst case
-/

@[expose] public section

noncomputable section

namespace Maths

namespace Transport

open Function Subhomogeneous
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

variable (T) in
/-- The lax sections between the lower data and a cap.  One exists exactly when the least lax
majorant meets the cap. -/
def cappedLaxMajorants (lower cap : V → ℝ≥0∞) : Set (V → ℝ≥0∞) :=
  {family | lower ≤ family ∧ T.IsLaxSection family ∧ family ≤ cap}

variable (T) in
/-- The largest value at `vertex` of a lax section between the lower data and a cap. -/
def entryBound (lower cap : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  ⨆ family ∈ T.cappedLaxMajorants lower cap, family vertex

variable (T) in
/-- The least lax majorant after raising the lower data at `vertex` to the entry bound. -/
def entryWitness [DecidableEq V] (lower cap : V → ℝ≥0∞) (vertex : V) : V → ℝ≥0∞ :=
  T.leastLaxMajorant (lower ⊔ Function.update ⊥ vertex (T.entryBound lower cap vertex))

variable {lower cap : V → ℝ≥0∞}

/-- The least lax majorant is a capped lax majorant when it meets the cap. -/
theorem leastLaxMajorant_mem_cappedLaxMajorants (hmono : T.IsMonotone)
    (hbase : T.leastLaxMajorant lower ≤ cap) :
    T.leastLaxMajorant lower ∈ T.cappedLaxMajorants lower cap :=
  ⟨le_leastLaxMajorant lower, isLaxSection_leastLaxMajorant hmono lower, hbase⟩

/-- **The supremum of the capped lax majorants is one.**  Continuous nondecreasing edge maps
commute with the supremum of a nonempty set. -/
theorem sSup_mem_cappedLaxMajorants (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hne : (T.cappedLaxMajorants lower cap).Nonempty) :
    sSup (T.cappedLaxMajorants lower cap) ∈ T.cappedLaxMajorants lower cap := by
  obtain ⟨family, hfamily⟩ := hne
  refine ⟨hfamily.1.trans (le_sSup hfamily), fun edge => ?_, sSup_le fun _ h => h.2.2⟩
  set S := T.cappedLaxMajorants lower cap
  have : Nonempty S := ⟨⟨family, hfamily⟩⟩
  rw [sSup_apply, sSup_apply,
    Monotone.map_ciSup_of_continuousAt (hcont edge).continuousAt (hmono edge)]
  exact iSup_mono fun f => f.2.2.1 edge

/-- The supremum of the capped lax majorants has the entry bound at every vertex. -/
theorem sSup_cappedLaxMajorants_apply (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hne : (T.cappedLaxMajorants lower cap).Nonempty) (vertex : V) :
    sSup (T.cappedLaxMajorants lower cap) vertex = T.entryBound lower cap vertex := by
  refine le_antisymm ?_ ?_
  · exact le_iSup₂_of_le _ (sSup_mem_cappedLaxMajorants hmono hcont hne) le_rfl
  · exact iSup₂_le fun family hfamily => le_sSup (α := V → ℝ≥0∞) hfamily vertex

section Witness

variable [DecidableEq V]

/-- **The entry bound is the largest lower data at the vertex that keeps the cap**: raising the
lower data at `vertex` to `level` keeps the least lax majorant below the cap exactly when
`level` is at most the entry bound. -/
theorem le_entryBound_iff (hmono : T.IsMonotone) (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hbase : T.leastLaxMajorant lower ≤ cap) (vertex : V) (level : ℝ≥0∞) :
    level ≤ T.entryBound lower cap vertex ↔
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ vertex level) ≤ cap := by
  have hne : (T.cappedLaxMajorants lower cap).Nonempty :=
    ⟨_, leastLaxMajorant_mem_cappedLaxMajorants hmono hbase⟩
  have hsup := sSup_mem_cappedLaxMajorants hmono hcont hne
  constructor
  · intro hlevel
    refine (leastLaxMajorant_le (sup_le hsup.1 (update_le_iff.2 ⟨?_, fun _ _ => bot_le⟩))
      hsup.2.1).trans hsup.2.2
    exact hlevel.trans (sSup_cappedLaxMajorants_apply hmono hcont hne vertex).ge
  · intro hcap
    have hle := le_leastLaxMajorant (T := T) (lower ⊔ Function.update ⊥ vertex level)
    have hvertex : level ≤ T.leastLaxMajorant (lower ⊔ Function.update ⊥ vertex level) vertex :=
      by simpa using (le_sup_right.trans hle) vertex
    exact hvertex.trans (le_iSup₂_of_le _
      ⟨le_sup_left.trans hle, isLaxSection_leastLaxMajorant hmono _, hcap⟩ le_rfl)

/-- The entry witness is a capped lax majorant. -/
theorem entryWitness_mem_cappedLaxMajorants (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge)) (hbase : T.leastLaxMajorant lower ≤ cap)
    (vertex : V) : T.entryWitness lower cap vertex ∈ T.cappedLaxMajorants lower cap := by
  have hle := le_leastLaxMajorant (T := T)
    (lower ⊔ Function.update ⊥ vertex (T.entryBound lower cap vertex))
  exact ⟨le_sup_left.trans hle, isLaxSection_leastLaxMajorant hmono _,
    (le_entryBound_iff hmono hcont hbase vertex _).1 le_rfl⟩

/-- The entry witness takes the entry bound at the vertex. -/
theorem entryWitness_apply_self (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge)) (hbase : T.leastLaxMajorant lower ≤ cap)
    (vertex : V) : T.entryWitness lower cap vertex vertex = T.entryBound lower cap vertex := by
  refine le_antisymm (le_iSup₂_of_le _
    (entryWitness_mem_cappedLaxMajorants hmono hcont hbase vertex) le_rfl) ?_
  have hle := le_leastLaxMajorant (T := T)
    (lower ⊔ Function.update ⊥ vertex (T.entryBound lower cap vertex))
  simpa [entryWitness] using (le_sup_right.trans hle) vertex

/-- **Necessity by scaling.**  If a capped lax majorant `family` satisfies a candidate edge
`u ↦ F (x u)` into `vertex`, where the lower data is positive, then the candidate passes the test
at the entry witness.  Only subhomogeneity is used, of the edge maps and of `F`. -/
theorem le_entryBound_of_mem (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge))
    {vertex source : V} (hpos : 0 < lower vertex) {F : ℝ≥0∞ → ℝ≥0∞} (hFmono : Monotone F)
    (hFsub : IsSubhomogeneous F) {family : V → ℝ≥0∞}
    (hfamily : family ∈ T.cappedLaxMajorants lower cap)
    (hcand : F (family source) ≤ family vertex) :
    F (T.entryWitness lower cap vertex source) ≤ T.entryBound lower cap vertex := by
  set bound := T.entryBound lower cap vertex
  rcases eq_or_ne bound ∞ with htop | htop
  · exact htop ▸ le_top
  have hle : family vertex ≤ bound := le_iSup₂_of_le family hfamily le_rfl
  have hne0 : family vertex ≠ 0 := (hpos.trans_le (hfamily.1 vertex)).ne'
  have hnetop : family vertex ≠ ∞ := ne_top_of_le_ne_top htop hle
  set scale := bound / family vertex
  have hscale1 : 1 ≤ scale := (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).2
    (by rwa [one_mul])
  have hscaletop : scale ≠ ∞ := ENNReal.div_ne_top htop hne0
  have hscale_v : scale * family vertex = bound := ENNReal.div_mul_cancel hne0 hnetop
  have hlax : T.IsLaxSection fun w => scale * family w := fun edge =>
    (hsub edge scale hscale1 hscaletop _).trans (mul_le_mul_right (hfamily.2.1 edge) scale)
  have hwitness : T.entryWitness lower cap vertex ≤ fun w => scale * family w := by
    refine leastLaxMajorant_le (sup_le (fun w => (hfamily.1 w).trans
      (le_mul_of_one_le_left' hscale1)) (update_le_iff.2 ⟨hscale_v.ge, fun _ _ => bot_le⟩)) hlax
  calc F (T.entryWitness lower cap vertex source)
      ≤ F (scale * family source) := hFmono (hwitness source)
    _ ≤ scale * F (family source) := hFsub scale hscale1 hscaletop _
    _ ≤ scale * family vertex := mul_le_mul_right hcand scale
    _ = bound := hscale_v

/-- **One test per candidate edge.**  For candidate edges `u i ↦ F i (x (u i))` into a vertex
with positive lower data, with nondecreasing subhomogeneous maps, a capped lax majorant satisfying
all of them exists exactly when each passes the test `F i (z (u i)) ≤ U` at the entry witness `z`
and the entry bound `U`.  The entry witness then satisfies all of them. -/
theorem exists_cappedLaxMajorant_iff (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (hbase : T.leastLaxMajorant lower ≤ cap)
    {vertex : V} (hpos : 0 < lower vertex) {ι : Type*} (source : ι → V)
    (F : ι → ℝ≥0∞ → ℝ≥0∞) (hFmono : ∀ i, Monotone (F i)) (hFsub : ∀ i, IsSubhomogeneous (F i)) :
    (∃ family ∈ T.cappedLaxMajorants lower cap, ∀ i, F i (family (source i)) ≤ family vertex) ↔
      ∀ i, F i (T.entryWitness lower cap vertex (source i)) ≤ T.entryBound lower cap vertex := by
  constructor
  · rintro ⟨family, hfamily, hcand⟩ i
    exact le_entryBound_of_mem hsub hpos (hFmono i) (hFsub i) hfamily (hcand i)
  · intro hpass
    refine ⟨_, entryWitness_mem_cappedLaxMajorants hmono hcont hbase vertex, fun i => ?_⟩
    rw [entryWitness_apply_self hmono hcont hbase vertex]
    exact hpass i

end Witness

end Transport

end Maths
