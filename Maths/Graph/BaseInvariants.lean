/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers

/-!
# Limits from endomorphisms at a base object

Let `F` be a diagram and `b` an object of its indexing category. Suppose each object `j`
is reachable from `b` and admits a return arrow whose image under `F` is monic.
An arrow into `F.obj b` fixed by every base endomorphism extends uniquely to a cone.
Indeed, two outward routes become loops after the same return; cancellation of its image
gives independence of the route. The identity is among the base endomorphisms, so jointly
equalizing their images is equivalent to being fixed by all of them.

For a path category the endomorphisms are the closed walks at the base. For a set-valued
diagram a monic return is an injective return map.

## Main definitions

* `Maths.coneOfBaseInvariant` extends an invariant arrow to a cone by outward transport.
* `Maths.baseTrident` restricts a cone to the wide equalizer diagram at the base.

## Main results

* `Maths.coneLegsEquivBaseInvariants` identifies cones of each fixed apex with invariant arrows.
* `Maths.hasLimit_iff_hasWideEqualizer_baseEndomorphisms` reduces existence of the diagram limit
  to existence of the wide equalizer of the images of the endomorphisms at the base.
* `Maths.limitIsoBaseInvariants` identifies the two chosen universal objects.

## References

* Emily Riehl, *Category Theory in Context*, §3.2, for limits of set-valued diagrams as
  compatible families and fixed points of group actions.
  [Text](https://emilyriehl.github.io/files/context.pdf)
* Anna Seigal, Heather A. Harrington and Vidit Nanda, *Principal Components along Quiver
  Representations*, for fixed-point and equalizer constraints on sections of linear quivers.
  [Paper](https://arxiv.org/abs/2104.10666)
* Bhavik Mehta, mathlib, `Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers`, for tridents
  and the universal property of the wide equalizer.
-/

@[expose] public section

namespace Maths

open CategoryTheory CategoryTheory.Limits

variable {J C : Type*} [Category* J] [Category* C] (F : J ⥤ C) (b : J)
    (out : ∀ j, b ⟶ j) (returns : ∀ j, ∃ r : j ⟶ b, Mono (F.map r))

local instance : Nonempty (b ⟶ b) := ⟨𝟙 b⟩

/-- An arrow fixed by all base endomorphisms has the same image along any two outward routes
to an object admitting a monic return. -/
theorem comp_map_eq_of_baseInvariant {Z : C} {k : Z ⟶ F.obj b}
    (hk : ∀ e : b ⟶ b, k ≫ F.map e = k) {j : J} (p q : b ⟶ j)
    (hr : ∃ r : j ⟶ b, Mono (F.map r)) : k ≫ F.map p = k ≫ F.map q := by
  obtain ⟨r, hr⟩ := hr
  apply (cancel_mono (F.map r)).1
  simpa only [Functor.map_comp, Category.assoc] using (hk (p ≫ r)).trans (hk (q ≫ r)).symm

/-- Extend an invariant arrow at the base to a cone using the chosen outward arrows. -/
def coneOfBaseInvariant {Z : C} (k : Z ⟶ F.obj b) (hk : ∀ e : b ⟶ b, k ≫ F.map e = k) :
    Cone F where
  pt := Z
  π :=
    { app := fun j => k ≫ F.map (out j)
      naturality := fun {i j} f => by
        change 𝟙 Z ≫ k ≫ F.map (out j) = (k ≫ F.map (out i)) ≫ F.map f
        simpa only [Category.id_comp, Functor.map_comp, Category.assoc] using
          comp_map_eq_of_baseInvariant F b hk (out j) (out i ≫ f) (returns j) }

/-- The legs of the extended cone are obtained by outward transport. -/
@[simp] theorem coneOfBaseInvariant_π_app {Z : C} (k : Z ⟶ F.obj b)
    (hk : ∀ e : b ⟶ b, k ≫ F.map e = k) (j : J) :
    (coneOfBaseInvariant F b out returns k hk).π.app j = k ≫ F.map (out j) := rfl

/-- Evaluation at the base identifies cones with apex `Z` with arrows from `Z` fixed by all
base endomorphisms. -/
def coneLegsEquivBaseInvariants (Z : C) :
    ((Functor.const J).obj Z ⟶ F) ≃ {k : Z ⟶ F.obj b // ∀ e : b ⟶ b, k ≫ F.map e = k} where
  toFun π := ⟨π.app b, fun e => (Cone.mk Z π).w e⟩
  invFun k := (coneOfBaseInvariant F b out returns k.1 k.2).π
  left_inv π := by
    ext j
    exact (Cone.mk Z π).w (out j)
  right_inv k := Subtype.ext (k.2 (out b))

/-- The invariant arrow corresponding to a cone is its base leg. -/
@[simp] theorem coneLegsEquivBaseInvariants_apply (Z : C) (π : (Functor.const J).obj Z ⟶ F) :
    (coneLegsEquivBaseInvariants F b out returns Z π).1 = π.app b := rfl

/-- The cone corresponding to an invariant arrow has its given outward transports as legs. -/
@[simp] theorem coneLegsEquivBaseInvariants_symm_app (Z : C)
    (k : {k : Z ⟶ F.obj b // ∀ e : b ⟶ b, k ≫ F.map e = k}) (j : J) :
    ((coneLegsEquivBaseInvariants F b out returns Z).symm k).app j = k.1 ≫ F.map (out j) := rfl

/-- Evaluation of cone legs at the base commutes with changing the apex by precomposition. -/
theorem coneLegsEquivBaseInvariants_natural {Z W : C} (u : W ⟶ Z)
    (π : (Functor.const J).obj Z ⟶ F) :
    (coneLegsEquivBaseInvariants F b out returns W ((Functor.const J).map u ≫ π)).1 =
      u ≫ (coneLegsEquivBaseInvariants F b out returns Z π).1 := rfl

noncomputable section

/-- A cone restricts at its base to a trident over all base endomorphisms. -/
abbrev baseTrident (s : Cone F) : Trident (fun e : b ⟶ b => F.map e) :=
  Trident.ofι (s.π.app b) fun e e' => (s.w e).trans (s.w e').symm

/-- The leg of a trident over base endomorphisms is fixed by each of their images. -/
theorem baseTrident_ι_invariant (t : Trident (fun e : b ⟶ b => F.map e)) (e : b ⟶ b) :
    t.ι ≫ F.map e = t.ι := by
  calc
    _ = t.ι ≫ F.map (𝟙 b) := t.condition e (𝟙 b)
    _ = _ := by rw [F.map_id]; exact Category.comp_id t.ι

/-- A factorization through the base leg determines the composites with every leg along
outward arrows. -/
theorem comp_π_eq_of_base (s : Cone F) {Z : C} {m : Z ⟶ s.pt} {k : Z ⟶ F.obj b}
    (hm : m ≫ s.π.app b = k) (j : J) : m ≫ s.π.app j = k ≫ F.map (out j) := by
  rw [← s.w (out j), ← Category.assoc, hm]

/-- If restriction to the base is limiting, so is the original cone, provided every object
is reachable from the base. -/
def isLimitOfBaseTrident (s : Cone F) (h : IsLimit (baseTrident F b s)) : IsLimit s where
  lift t := h.lift (baseTrident F b t)
  fac t j := by
    have he : h.lift (baseTrident F b t) ≫ s.π.app b = t.π.app b := h.fac _ .zero
    exact (comp_π_eq_of_base F b out s he j).trans (t.w (out j))
  uniq t m hm := Trident.IsLimit.hom_ext h ((hm b).trans (h.fac (baseTrident F b t) .zero).symm)

/-- A limiting cone restricts to a wide equalizer at the base when every object admits a
monic return. -/
def isLimitBaseTrident (s : Cone F) (h : IsLimit s) : IsLimit (baseTrident F b s) := by
  refine Trident.IsLimit.mk' _ fun t => ?_
  let c := coneOfBaseInvariant F b out returns t.ι (baseTrident_ι_invariant F b t)
  refine ⟨h.lift c, (h.fac c b).trans (baseTrident_ι_invariant F b t (out b)), ?_⟩
  intro m hm
  apply h.hom_ext
  intro j
  exact (comp_π_eq_of_base F b out s (m := m) (k := t.ι) hm j).trans (h.fac c j).symm

/-- Extending the leg of a limiting trident yields a limit cone for the entire diagram. -/
def isLimitConeOfBaseInvariant (t : Trident (fun e : b ⟶ b => F.map e)) (h : IsLimit t) :
    IsLimit (coneOfBaseInvariant F b out returns t.ι (baseTrident_ι_invariant F b t)) := by
  apply isLimitOfBaseTrident F b out
  apply IsLimit.ofIsoLimit h
  refine Trident.ext (s := t) (t := baseTrident F b _) (Iso.refl _) ?_
  exact (Category.id_comp _).trans (baseTrident_ι_invariant F b t (out b))

include returns in
/-- The diagram has a limit exactly when the images of all base endomorphisms admit a wide
equalizer. -/
theorem hasLimit_iff_hasWideEqualizer_baseEndomorphisms (reach : ∀ j, Nonempty (b ⟶ j)) :
    HasLimit F ↔ HasWideEqualizer (fun e : b ⟶ b => F.map e) := by
  let out (j : J) := Classical.choice (reach j)
  constructor <;> intro h
  · exact HasLimit.mk ⟨_, isLimitBaseTrident F b out returns _ (limit.isLimit F)⟩
  · exact HasLimit.mk ⟨_, isLimitConeOfBaseInvariant F b out returns _ (limit.isLimit _)⟩

variable [HasLimit F] [HasWideEqualizer (fun e : b ⟶ b => F.map e)]

/-- The canonical isomorphism from the diagram limit to the common fixed-point object at
the base. -/
noncomputable def limitIsoBaseInvariants :
    limit F ≅ wideEqualizer (fun e : b ⟶ b => F.map e) :=
  (isLimitBaseTrident F b out returns _ (limit.isLimit F)).conePointUniqueUpToIso (limit.isLimit _)

/-- Under the canonical isomorphism, the wide equalizer inclusion is the limit projection at
the base. -/
@[reassoc (attr := simp)] theorem limitIsoBaseInvariants_hom_ι :
    (limitIsoBaseInvariants F b out returns).hom ≫ wideEqualizer.ι (fun e : b ⟶ b => F.map e) =
      limit.π F b :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitBaseTrident F b out returns _ (limit.isLimit F))
    (limit.isLimit _) WalkingParallelFamily.zero

/-- The inverse comparison transports the common fixed-point inclusion to every vertex
along any outward route. -/
@[reassoc] theorem limitIsoBaseInvariants_inv_π_of_hom {j : J} (p : b ⟶ j) :
    (limitIsoBaseInvariants F b out returns).inv ≫ limit.π F j =
      wideEqualizer.ι (fun e : b ⟶ b => F.map e) ≫ F.map p := by
  apply (cancel_epi (limitIsoBaseInvariants F b out returns).hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, limitIsoBaseInvariants_hom_ι, limit.w]

/-- The projection formula for the inverse comparison along the chosen outward arrow. -/
@[reassoc (attr := simp)] theorem limitIsoBaseInvariants_inv_π (j : J) :
    (limitIsoBaseInvariants F b out returns).inv ≫ limit.π F j =
      wideEqualizer.ι (fun e : b ⟶ b => F.map e) ≫ F.map (out j) :=
  limitIsoBaseInvariants_inv_π_of_hom F b out returns (out j)

end

end Maths
