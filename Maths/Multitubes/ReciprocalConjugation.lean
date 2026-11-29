/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxBellman
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Reciprocal conjugation of min-coupled networks

The reciprocal `y ↦ y⁻¹` is an order-reversing involution of `[0, ∞]` exchanging `0` and `∞`, and
it sends meets to joins.  Conjugating every edge map of a transport with fibers `[0, ∞]` by it
gives the *reciprocal transport* `Maths.Transport.reciprocal`, with edge maps
`z ↦ (T_e z⁻¹)⁻¹`.  The reciprocal carries the min-max Bellman operator to the min-max Bellman
operator of the reciprocal transport, with the players exchanged and with the reciprocals of the
upper data as lower data and of the lower data as upper data
(`Maths.Transport.reciprocal_minMaxBellman`).  Being an order-reversing bijection, it carries the
greatest fixed point of the one to the reciprocal of the least fixed point of the other
(`Maths.Transport.gfp_minMaxBellmanOrderHom`).  For a min-coupled network, every vertex
minimizing, the greatest fixed point is the reciprocal of the least lax majorant of the
reciprocal transport above the reciprocal upper data
(`Maths.Transport.gfp_minMaxBellmanOrderHom_min`): greatest fixed points of min-coupled networks
are least fixed points of max-coupled ones.  Unlike negation, the reciprocal keeps edge maps
nondecreasing and keeps `[0, ∞]`.

**Clamps.**  In a min-coupled network a cap on an edge is upper data at its target: the incoming
meet of the maps `K_e ⊓ S_e` is the meet of the caps with the incoming meet of the maps `S_e`
(`Maths.Transport.incomingInf_of_edgeMap_eq_inf`).  A floor on an edge becomes a cap under the
reciprocal, since `(L ⊔ t)⁻¹ = L⁻¹ ⊓ t⁻¹` (`Maths.Transport.reciprocal_edgeMap_of_eq_sup`).  So
the greatest fixed point of a min-coupled network with clamped edge maps `K_e ⊓ (L_e ⊔ S_e)` and
upper data `u` is the reciprocal of the least fixed point of the max-coupled network with lower
data `(u ⊓ ⨅ K_e)⁻¹` and capped edge maps `L_e⁻¹ ⊓ S_e⁻`, where `S_e⁻` is the reciprocal conjugate
of `S_e` (`Maths.Transport.gfp_minMaxBellmanOrderHom_min_of_edgeMap_eq_inf`).

**Möbius maps.**  For a nonnegative Möbius map `T y = (a * y + b) / (c * y + d)` with `a > 0`, the
reciprocal conjugate is `z ↦ (d * z + c) / (b * z + a)` on `(0, ∞)`, the Möbius map of the
reversed matrix (`Maths.ConcaveCrossing.mobius_reverseMatrix`), which is again a nonnegative
Möbius matrix with the same determinant (`Maths.ConcaveCrossing.isNonnegMobius_reverseMatrix`).
At `0` the two agree by continuity when `T` is continuous at `∞`.  So the reciprocal of a
transport agreeing with nonnegative Möbius maps on finite values and continuous at `∞` is concave
on finite values, relative to the Möbius transport of the reversed matrices
(`Maths.Transport.isConcaveOnFinite_reciprocal_of_isNonnegMobius`).  When `a = 0` the map is
constant, and as an edge into a minimizing vertex it is upper data at its target.

## Main definitions

* `Maths.ConcaveCrossing.reverseMatrix`: the matrix `!![d, c; b, a]` of `!![a, b; c, d]`.
* `Maths.Transport.reciprocal`: the reciprocal transport, with edge maps `z ↦ (T_e z⁻¹)⁻¹`.

## Main results

* `Maths.ConcaveCrossing.isNonnegMobius_reverseMatrix` and
  `Maths.ConcaveCrossing.mobius_reverseMatrix`: the reciprocal conjugate of a nonnegative Möbius
  map is the nonnegative Möbius map of the reversed matrix.
* `Maths.Transport.reciprocal_reciprocal` and `Maths.Transport.IsMonotone.reciprocal`: the
  reciprocal is an involution of transports keeping monotone edge maps monotone.
* `Maths.Transport.reciprocal_incomingSup` and `Maths.Transport.reciprocal_incomingInf`: the
  reciprocal exchanges the incoming meet and the incoming join.
* `Maths.Transport.reciprocal_minMaxBellman`: **reciprocal duality of min-max operators**.
* `Maths.Transport.gfp_minMaxBellmanOrderHom` and
  `Maths.Transport.gfp_minMaxBellmanOrderHom_min`: greatest fixed points are reciprocals of least
  fixed points.
* `Maths.Transport.incomingInf_of_edgeMap_eq_inf` and
  `Maths.Transport.minMaxBellman_min_of_edgeMap_eq_inf`: caps on edges into minimizing vertices
  are upper data.
* `Maths.Transport.reciprocal_edgeMap_of_eq_sup`: floors become caps.
* `Maths.Transport.gfp_minMaxBellmanOrderHom_min_of_edgeMap_eq_inf`: **greatest fixed points of
  clamped min-coupled networks**.
* `Maths.Transport.reciprocal_edgeMap_ofReal_of_pos`, `Maths.Transport.reciprocal_edgeMap_zero`,
  and `Maths.Transport.isConcaveOnFinite_reciprocal_of_isNonnegMobius`: reciprocals of Möbius
  transports.

## Tags

reciprocal, order-reversing involution, greatest fixed point, min-coupled network, lower bound,
interval analysis, Möbius transformation, linear-fractional map, clamp, floor, cap
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uA

variable {V : Type uV} {E : Type uE}

namespace ConcaveCrossing

/-! ### The reversed matrix -/

/-- The reversed matrix `!![d, c; b, a]` of `!![a, b; c, d]`, with rows and columns in reverse
order.  Its Möbius map is the reciprocal conjugate of the Möbius map of the matrix. -/
def reverseMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, M 1 0; M 0 1, M 0 0]

/-- The reversed matrix has the same determinant. -/
theorem det_reverseMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : (reverseMatrix M).det = M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [reverseMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The reversed matrix of a nonnegative Möbius matrix with positive upper left entry is a
nonnegative Möbius matrix. -/
theorem isNonnegMobius_reverseMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M)
    (h00 : 0 < M 0 0) : IsNonnegMobius (reverseMatrix M) where
  nonneg_00 := by simpa [reverseMatrix] using hM.pos_11.le
  nonneg_01 := by simpa [reverseMatrix] using hM.nonneg_10
  nonneg_10 := by simpa [reverseMatrix] using hM.nonneg_01
  pos_11 := by simpa [reverseMatrix] using h00
  det_nonneg := by
    rw [det_reverseMatrix]
    exact hM.det_nonneg

/-- A nonnegative Möbius map with positive upper left entry is positive at positive inputs. -/
theorem mobius_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M) (h00 : 0 < M 0 0)
    {x : ℝ} (hx : 0 < x) : 0 < mobius M x := by
  have := hM.nonneg_01
  exact div_pos (by positivity) (hM.denom_pos hx.le)

/-- **The reciprocal conjugate of a Möbius map.**  For a nonnegative Möbius matrix with positive
upper left entry and `z > 0`, `(d * z + c) / (b * z + a) = 1 / T (1 / z)`. -/
theorem mobius_reverseMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M)
    (h00 : 0 < M 0 0) {z : ℝ} (hz : 0 < z) :
    mobius (reverseMatrix M) z = (mobius M z⁻¹)⁻¹ := by
  have := hM.nonneg_01
  have := hM.nonneg_10
  have := hM.pos_11
  have hnum : M 0 0 * z⁻¹ + M 0 1 ≠ 0 := by positivity
  have hden : M 1 0 * z⁻¹ + M 1 1 ≠ 0 := by positivity
  have hrev : M 0 1 * z + M 0 0 ≠ 0 := by positivity
  simp only [mobius, reverseMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [inv_div]
  field_simp
  ring

end ConcaveCrossing

namespace Transport

open Set Filter Topology ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E}

/-- The reciprocal transport: every edge map conjugated by the reciprocal, `z ↦ (T_e z⁻¹)⁻¹`. -/
def reciprocal (T : Transport G fun _ : V => ℝ≥0∞) : Transport G fun _ : V => ℝ≥0∞ where
  edgeMap edge z := (T.edgeMap edge z⁻¹)⁻¹

variable {T : Transport G fun _ : V => ℝ≥0∞}

/-- The edge maps of the reciprocal transport. -/
@[simp] theorem reciprocal_edgeMap (edge : E) (z : ℝ≥0∞) :
    T.reciprocal.edgeMap edge z = (T.edgeMap edge z⁻¹)⁻¹ := rfl

/-- The reciprocal is an involution of transports. -/
@[simp] theorem reciprocal_reciprocal (T : Transport G fun _ : V => ℝ≥0∞) :
    T.reciprocal.reciprocal = T := by
  cases T
  simp [reciprocal]

/-- The reciprocal of a transport with monotone edge maps has monotone edge maps. -/
theorem IsMonotone.reciprocal (hmono : T.IsMonotone) : T.reciprocal.IsMonotone :=
  fun edge _ _ hxy => ENNReal.inv_le_inv' (hmono edge (ENNReal.inv_le_inv' hxy))

/-- The reciprocal sends binary joins to binary meets. -/
private theorem inv_sup_eq (a b : ℝ≥0∞) : (a ⊔ b)⁻¹ = a⁻¹ ⊓ b⁻¹ :=
  ENNReal.inv_strictAnti.antitone.map_max

/-- The reciprocal sends binary meets to binary joins. -/
private theorem inv_inf_eq (a b : ℝ≥0∞) : (a ⊓ b)⁻¹ = a⁻¹ ⊔ b⁻¹ :=
  ENNReal.inv_strictAnti.antitone.map_min

/-- The incoming join of the reciprocal transport at the reciprocal family is the reciprocal of
the incoming meet. -/
theorem reciprocal_incomingSup (family : V → ℝ≥0∞) (vertex : V) :
    T.reciprocal.incomingSup family⁻¹ vertex = (T.incomingInf family vertex)⁻¹ := by
  simp only [incomingSup, incomingInf, fiberCast_const, reciprocal_edgeMap, Pi.inv_apply, inv_inv,
    ENNReal.inv_iInf]

/-- The incoming meet of the reciprocal transport at the reciprocal family is the reciprocal of
the incoming join. -/
theorem reciprocal_incomingInf (family : V → ℝ≥0∞) (vertex : V) :
    T.reciprocal.incomingInf family⁻¹ vertex = (T.incomingSup family vertex)⁻¹ := by
  simp only [incomingSup, incomingInf, fiberCast_const, reciprocal_edgeMap, Pi.inv_apply, inv_inv,
    ENNReal.inv_iSup]

/-- **Reciprocal duality of min-max operators.**  The min-max Bellman operator of the reciprocal
transport, with the players exchanged, the reciprocal upper data as lower data and the reciprocal
lower data as upper data, is the reciprocal conjugate of the min-max Bellman operator. -/
theorem reciprocal_minMaxBellman (isMax : V → Prop) (lower upper family : V → ℝ≥0∞) :
    T.reciprocal.minMaxBellman (fun vertex => ¬isMax vertex) upper⁻¹ lower⁻¹ family⁻¹ =
      (T.minMaxBellman isMax lower upper family)⁻¹ := by
  funext vertex
  rw [Pi.inv_apply]
  by_cases hvertex : isMax vertex
  · rw [minMaxBellman_of_not_isMax (isMax := fun vertex => ¬isMax vertex) (not_not.2 hvertex),
      minMaxBellman_of_isMax hvertex, bellman, Pi.sup_apply, inv_sup_eq, reciprocal_incomingInf,
      Pi.inv_apply]
  · rw [minMaxBellman_of_isMax (isMax := fun vertex => ¬isMax vertex) hvertex,
      minMaxBellman_of_not_isMax hvertex, bellman, Pi.sup_apply, inv_inf_eq,
      reciprocal_incomingSup, Pi.inv_apply]

/-- **Greatest fixed points are reciprocals of least fixed points.**  The greatest fixed point of
a min-max Bellman operator is the reciprocal of the least fixed point of the min-max Bellman
operator of the reciprocal transport, with the players exchanged and the data exchanged and
inverted. -/
theorem gfp_minMaxBellmanOrderHom (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : V → ℝ≥0∞) :
    OrderHom.gfp (T.minMaxBellmanOrderHom hmono isMax lower upper) =
      (OrderHom.lfp (T.reciprocal.minMaxBellmanOrderHom hmono.reciprocal
        (fun vertex => ¬isMax vertex) upper⁻¹ lower⁻¹))⁻¹ := by
  set F := T.minMaxBellmanOrderHom hmono isMax lower upper
  set F' := T.reciprocal.minMaxBellmanOrderHom hmono.reciprocal
    (fun vertex => ¬isMax vertex) upper⁻¹ lower⁻¹
  have hconj : ∀ family, F' family⁻¹ = (F family)⁻¹ := fun family =>
    reciprocal_minMaxBellman isMax lower upper family
  have hinv : ∀ x y : V → ℝ≥0∞, x ≤ y⁻¹ → y ≤ x⁻¹ := fun x y h vertex =>
    ENNReal.le_inv_iff_le_inv.1 (h vertex)
  refine le_antisymm (hinv _ _ (OrderHom.lfp_le_fixed F' ?_)) (OrderHom.le_gfp F (le_of_eq ?_))
  · rw [hconj, F.map_gfp]
  · have h := congrArg Inv.inv (hconj (OrderHom.lfp F')⁻¹)
    simpa only [inv_inv, OrderHom.map_lfp] using h

/-- **Min-coupled networks.**  The greatest fixed point of a min-coupled network, every vertex
minimizing, is the reciprocal of the least lax majorant of the reciprocal transport above the
reciprocal upper data. -/
theorem gfp_minMaxBellmanOrderHom_min (hmono : T.IsMonotone) (upper : V → ℝ≥0∞) :
    OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) =
      (T.reciprocal.leastLaxMajorant upper⁻¹)⁻¹ := by
  have hop : T.reciprocal.minMaxBellmanOrderHom hmono.reciprocal (fun _ => ¬False) upper⁻¹
      (⊥ : V → ℝ≥0∞)⁻¹ = bellmanOrderHom hmono.reciprocal upper⁻¹ :=
    OrderHom.ext _ _ (funext fun family => funext fun _ =>
      minMaxBellman_of_isMax (isMax := fun _ => ¬False) not_false family)
  rw [gfp_minMaxBellmanOrderHom, hop, leastLaxMajorant_eq_lfp hmono.reciprocal]

/-! ### Clamps -/

/-- **Caps are upper data.**  If every edge map is a cap `K_e` met with the edge map of another
transport, the incoming meet is the meet of the caps of the incoming edges with the incoming meet
of the other transport. -/
theorem incomingInf_of_edgeMap_eq_inf {α : Type uA} [CompleteLattice α]
    {T S : Transport G fun _ : V => α} {cap : E → α}
    (hT : ∀ edge y, T.edgeMap edge y = cap edge ⊓ S.edgeMap edge y) (family : V → α)
    (vertex : V) :
    T.incomingInf family vertex =
      (⨅ edge : IncomingAt (G := G) vertex, cap edge.1) ⊓ S.incomingInf family vertex := by
  simp only [incomingInf, fiberCast_const, hT, iInf_inf_eq]

/-- In a min-coupled network, caps on the edges are upper data at their targets. -/
theorem minMaxBellman_min_of_edgeMap_eq_inf {α : Type uA} [CompleteLattice α]
    {T S : Transport G fun _ : V => α} {cap : E → α}
    (hT : ∀ edge y, T.edgeMap edge y = cap edge ⊓ S.edgeMap edge y) (lower upper : V → α) :
    T.minMaxBellman (fun _ => False) lower upper =
      S.minMaxBellman (fun _ => False) lower
        fun vertex => upper vertex ⊓ ⨅ edge : IncomingAt (G := G) vertex, cap edge.1 := by
  funext family vertex
  rw [minMaxBellman_of_not_isMax (isMax := fun _ => False) not_false,
    minMaxBellman_of_not_isMax (isMax := fun _ => False) not_false,
    incomingInf_of_edgeMap_eq_inf hT, inf_assoc]

/-- **Floors become caps.**  If every edge map is a floor `L_e` joined with the edge map of
another transport, the edge maps of the reciprocal transport are the caps `L_e⁻¹` met with the
edge maps of the reciprocal of the other transport. -/
theorem reciprocal_edgeMap_of_eq_sup {S : Transport G fun _ : V => ℝ≥0∞} {floor : E → ℝ≥0∞}
    (hT : ∀ edge y, T.edgeMap edge y = floor edge ⊔ S.edgeMap edge y) (edge : E) (z : ℝ≥0∞) :
    T.reciprocal.edgeMap edge z = (floor edge)⁻¹ ⊓ S.reciprocal.edgeMap edge z := by
  rw [reciprocal_edgeMap, hT, inv_sup_eq, reciprocal_edgeMap]

/-- **Greatest fixed points of clamped min-coupled networks.**  Let every edge map be a cap
`K_e` met with the edge map of a transport `U` with monotone edge maps.  Then the greatest fixed
point of the min-coupled network with upper data `u` is the reciprocal of the least lax majorant
of the reciprocal of `U` above the reciprocals of `u ⊓ ⨅ K_e`.  When the edge maps of `U` are
floors `L_e` joined with maps `S_e`, those of its reciprocal are the caps `L_e⁻¹` met with the
reciprocal conjugates of the `S_e` (`Maths.Transport.reciprocal_edgeMap_of_eq_sup`). -/
theorem gfp_minMaxBellmanOrderHom_min_of_edgeMap_eq_inf {U : Transport G fun _ : V => ℝ≥0∞}
    (hmono : T.IsMonotone) (hmonoU : U.IsMonotone) {cap : E → ℝ≥0∞}
    (hT : ∀ edge y, T.edgeMap edge y = cap edge ⊓ U.edgeMap edge y) (upper : V → ℝ≥0∞) :
    OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) =
      (U.reciprocal.leastLaxMajorant
        fun vertex => (upper vertex ⊓ ⨅ edge : IncomingAt (G := G) vertex, cap edge.1)⁻¹)⁻¹ := by
  have hop : T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper =
      U.minMaxBellmanOrderHom hmonoU (fun _ => False) ⊥
        fun vertex => upper vertex ⊓ ⨅ edge : IncomingAt (G := G) vertex, cap edge.1 :=
    OrderHom.ext _ _ (minMaxBellman_min_of_edgeMap_eq_inf hT ⊥ upper)
  rw [hop, gfp_minMaxBellmanOrderHom_min]
  rfl

/-! ### Möbius transports -/

/-- On positive finite values, the reciprocal of an edge map agreeing on finite values with a
nonnegative Möbius map with positive upper left entry is the Möbius map of the reversed
matrix. -/
theorem reciprocal_edgeMap_ofReal_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M)
    (h00 : 0 < M 0 0) {edge : E}
    (hT : ∀ {x : ℝ}, 0 ≤ x → T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (mobius M x))
    {z : ℝ} (hz : 0 < z) :
    T.reciprocal.edgeMap edge (ENNReal.ofReal z) =
      ENNReal.ofReal (mobius (reverseMatrix M) z) := by
  rw [reciprocal_edgeMap, ← ENNReal.ofReal_inv_of_pos hz, hT (inv_nonneg.2 hz.le),
    ← ENNReal.ofReal_inv_of_pos (mobius_pos hM h00 (inv_pos.2 hz)), mobius_reverseMatrix hM h00 hz]

/-- At `0`, the reciprocal of an edge map agreeing on finite values with a nonnegative Möbius map
with positive upper left entry, and continuous at `∞`, is the value at `0` of the Möbius map of
the reversed matrix: both are continuous at `0` and agree on `(0, ∞)`. -/
theorem reciprocal_edgeMap_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M)
    (h00 : 0 < M 0 0) {edge : E}
    (hT : ∀ {x : ℝ}, 0 ≤ x → T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (mobius M x))
    (hc : ContinuousAt (T.edgeMap edge) ⊤) :
    T.reciprocal.edgeMap edge 0 = ENNReal.ofReal (mobius (reverseMatrix M) 0) := by
  have hg : ContinuousAt (T.reciprocal.edgeMap edge) 0 := by
    have h1 : ContinuousAt (fun z : ℝ≥0∞ => T.edgeMap edge z⁻¹) 0 :=
      ContinuousAt.comp (by rwa [ENNReal.inv_zero]) continuous_inv.continuousAt
    exact continuous_inv.continuousAt.comp h1
  have hmob : ContinuousAt (mobius (reverseMatrix M)) 0 := by
    have hden : reverseMatrix M 1 0 * 0 + reverseMatrix M 1 1 ≠ 0 := by
      simpa [reverseMatrix] using h00.ne'
    exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden
  have hh : ContinuousAt (fun z : ℝ≥0∞ => ENNReal.ofReal (mobius (reverseMatrix M) z.toReal)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (hmob.comp_of_eq (ENNReal.continuousAt_toReal ENNReal.zero_ne_top) ENNReal.toReal_zero)
  have heq : T.reciprocal.edgeMap edge =ᶠ[𝓝[>] 0]
      fun z : ℝ≥0∞ => ENNReal.ofReal (mobius (reverseMatrix M) z.toReal) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with z hz
    have hztop : z ≠ ⊤ := ne_top_of_lt hz.2
    have hzpos : 0 < z.toReal := ENNReal.toReal_pos hz.1.ne' hztop
    conv_lhs => rw [← ENNReal.ofReal_toReal hztop]
    exact reciprocal_edgeMap_ofReal_of_pos hM h00 hT hzpos
  have : (𝓝[>] (0 : ℝ≥0∞)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have hlim := tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds)
    ((hh.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  rw [hlim, ENNReal.toReal_zero]

/-- **Reciprocals of Möbius transports.**  The reciprocal of a transport agreeing on finite values
with nonnegative Möbius maps with positive upper left entries, and continuous at `∞`, is concave
on finite values, relative to the Möbius transport of the reversed matrices. -/
theorem isConcaveOnFinite_reciprocal_of_isNonnegMobius {M : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ edge, IsNonnegMobius (M edge)) (h00 : ∀ edge, 0 < M edge 0 0)
    (hT : ∀ edge {x : ℝ}, 0 ≤ x →
      T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (mobius (M edge) x))
    (hc : ∀ edge, ContinuousAt (T.edgeMap edge) ⊤) :
    IsConcaveOnFinite T.reciprocal (ofMobius G fun edge => reverseMatrix (M edge)) :=
  isConcaveOnFinite_ofMobius (fun edge => isNonnegMobius_reverseMatrix (hM edge) (h00 edge))
    fun edge {x} hx => by
      rcases hx.eq_or_lt with rfl | hpos
      · rw [ENNReal.ofReal_zero]
        exact reciprocal_edgeMap_zero (hM edge) (h00 edge) (hT edge) (hc edge)
      · exact reciprocal_edgeMap_ofReal_of_pos (hM edge) (h00 edge) (hT edge) hpos

end Transport

end Maths
