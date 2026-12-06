/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.PathCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Fixed-point objects of a rotated closed walk

For arrows `f : X ⟶ Y` and `g : Y ⟶ X`, a fixed-point object of `f ≫ g` is an equalizer of
that endomorphism and the identity. If its inclusion is `i`, the composite `i ≫ f` exhibits
the very same object as an equalizer at the other cut of the walk. A cone at that cut factors
uniquely by following its leg with `g` and using the original equalizer.

In a category with finite limits, represent each arrow by the span with identity left leg.
The shadow of an endospan is the equalizer of its legs. For these graph spans, cyclic symmetry
of the shadow identifies the two fixed-point objects (Ponto and Shulman, Example 5.6).

## Main definitions

* `Maths.fixedPointForkRotate` moves the leg of a fixed-point fork along the first arrow.

## Main results

* `Maths.isLimit_fixedPointForkRotate` transports the universal property of a fixed-point fork.
* `Maths.isLimit_fixedPointForkOfRetraction` identifies a retract as the fixed-point object of
  its projector.
* `Maths.hasEqualizer_rotate_iff` gives simultaneous existence of the two fixed-point objects.
* `Maths.fixedPointIsoRotate` identifies the chosen fixed-point objects by the two arrows.
* `Maths.PathCategory.fixedPointIsoRotate` applies rotation to a closed walk in a path functor.

## References

* Kate Ponto and Michael Shulman, *Duality and traces for indexed monoidal categories*,
  Theory Appl. Categ. 26 (2012), 582–659, Theorem 5.2 and Example 5.6, for the cyclic
  isomorphism of shadows and its case for spans. [Paper](https://arxiv.org/abs/1211.1555)
* Emily Riehl, *Category Theory in Context*, Definition 3.1.13, for the universal property
  of an equalizer. [Text](https://emilyriehl.github.io/files/context.pdf)
* Yury Kudryashov, mathlib, `Mathlib.Dynamics.FixedPoints.Basic`, for the set-level
  bijection `Function.bijOn_fixedPoints_comp` and its inverse laws.
* Kim Morrison and Markus Himmel, mathlib, `Mathlib.CategoryTheory.Limits.Shapes.Equalizers`,
  for the fork, its universal property, and the chosen equalizer.
* Joël Riou, mathlib, `Mathlib.CategoryTheory.Idempotents.Basic`, for the characterization
  of split idempotents using equalizers of idempotents and identities.

## Tags

closed walk, fixed-point object, equalizer, cyclic rotation
-/

@[expose] public section

namespace Maths

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)

/-- Following both legs fixes the inclusion of any fixed-point fork. -/
theorem fixedPointFork_comp_return (s : Fork (f ≫ g) (𝟙 X)) :
    (s.ι ≫ f) ≫ g = s.ι := by
  simpa only [Category.assoc, Category.comp_id] using s.condition

/-- Postcomposing the leg of a fixed-point fork with the first arrow rotates the fork. -/
abbrev fixedPointForkRotate (s : Fork (f ≫ g) (𝟙 X)) : Fork (g ≫ f) (𝟙 Y) :=
  Fork.ofι (s.ι ≫ f) (by rw [← Category.assoc, fixedPointFork_comp_return, Category.comp_id])

/-- The rotated fork has the same vertex and its leg follows the first arrow. -/
@[simp] theorem fixedPointForkRotate_ι (s : Fork (f ≫ g) (𝟙 X)) :
    (fixedPointForkRotate f g s).ι = s.ι ≫ f := rfl

/-- Rotating an equalizing fork preserves its universal property. -/
def isLimit_fixedPointForkRotate {s : Fork (f ≫ g) (𝟙 X)} (hs : IsLimit s) :
    IsLimit (fixedPointForkRotate f g s) := by
  refine Fork.IsLimit.mk _ (fun t => hs.lift (fixedPointForkRotate g f t)) ?_ ?_
  · intro t
    rw [fixedPointForkRotate_ι, ← Category.assoc, Fork.IsLimit.lift_ι, fixedPointForkRotate_ι]
    exact fixedPointFork_comp_return g f t
  · intro t m hm
    apply Fork.IsLimit.hom_ext hs
    rw [Fork.IsLimit.lift_ι, fixedPointForkRotate_ι, ← hm, fixedPointForkRotate_ι,
      Category.assoc, fixedPointFork_comp_return]

/-- A fixed-point equalizer exists at one end of a round trip exactly when one exists at the
other end. -/
theorem hasEqualizer_rotate_iff : HasEqualizer (f ≫ g) (𝟙 X) ↔ HasEqualizer (g ≫ f) (𝟙 Y) := by
  constructor <;> intro h
  · exact HasLimit.mk ⟨_, isLimit_fixedPointForkRotate f g (equalizerIsEqualizer _ _)⟩
  · exact HasLimit.mk ⟨_, isLimit_fixedPointForkRotate g f (equalizerIsEqualizer _ _)⟩

/-- If the round trip at the source is the identity, the first arrow exhibits the source as
the fixed-point object of the projector at the target. -/
def isLimit_fixedPointForkOfRetraction (h : f ≫ g = 𝟙 X) :
    IsLimit (Fork.ofι f (show f ≫ (g ≫ f) = f ≫ 𝟙 Y by
      rw [← Category.assoc, h, Category.id_comp, Category.comp_id])) := by
  simpa [fixedPointForkRotate, idFork] using isLimit_fixedPointForkRotate f g (isLimitIdFork h)

variable [HasEqualizer (f ≫ g) (𝟙 X)] [HasEqualizer (g ≫ f) (𝟙 Y)]

/-- The canonical isomorphism between the fixed-point objects at the two cuts of a round trip. -/
noncomputable def fixedPointIsoRotate :
    equalizer (f ≫ g) (𝟙 X) ≅ equalizer (g ≫ f) (𝟙 Y) :=
  (isLimit_fixedPointForkRotate f g (equalizerIsEqualizer _ _)).conePointUniqueUpToIso
    (limit.isLimit _)

/-- The forward map of fixed-point rotation is induced by the first arrow. -/
@[reassoc (attr := simp)] theorem fixedPointIsoRotate_hom_ι :
    (fixedPointIsoRotate f g).hom ≫ equalizer.ι (g ≫ f) (𝟙 Y) =
      equalizer.ι (f ≫ g) (𝟙 X) ≫ f :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The inverse map of fixed-point rotation is induced by the return arrow. -/
@[reassoc (attr := simp)] theorem fixedPointIsoRotate_inv_ι :
    (fixedPointIsoRotate f g).inv ≫ equalizer.ι (f ≫ g) (𝟙 X) =
      equalizer.ι (g ≫ f) (𝟙 Y) ≫ g := by
  apply (cancel_epi (fixedPointIsoRotate f g).hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, fixedPointIsoRotate_hom_ι]
  exact (fixedPointFork_comp_return f g (equalizer.fork _ _)).symm

namespace PathCategory

variable {V E : Type*} {G : EdgeGraph V E} (F : PathCategory G ⥤ C)
    {x y : PathCategory G} (front : x ⟶ y) (back : y ⟶ x)

/-- Cutting a closed walk at either endpoint of its first leg gives isomorphic fixed-point
objects for its image under any path functor. -/
noncomputable def fixedPointIsoRotate
    [hx : HasEqualizer (F.map (front ≫ back)) (𝟙 (F.obj x))]
    [hy : HasEqualizer (F.map (back ≫ front)) (𝟙 (F.obj y))] :
    equalizer (F.map (front ≫ back)) (𝟙 (F.obj x)) ≅
      equalizer (F.map (back ≫ front)) (𝟙 (F.obj y)) := by
  revert hx hy
  rw [F.map_comp front back, F.map_comp back front]
  intro hx hy
  exact Maths.fixedPointIsoRotate (F.map front) (F.map back)

end PathCategory

end Maths
