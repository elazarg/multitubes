/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The inertia groupoid

An object of the inertia groupoid is an object with a chosen automorphism. Its arrows are the
arrows of the original groupoid intertwining the chosen automorphisms. Evaluation at the
positive generator of the integers identifies this groupoid with the functor category from the
one-object groupoid of the integers.

## Main definitions

* `Maths.Inertia` is the category of identity-functor algebras on a groupoid.
* `Maths.Inertia.generator` evaluates an integer action at the positive generator.
* `Maths.Inertia.ofParallel` follows one arrow and returns along the inverse of another.

## Main results

* `Maths.Inertia.functorEquivalence` identifies functors from the one-object integer groupoid
  with objects equipped with an automorphism, including their intertwining arrows.
* `Maths.Inertia.ofParallel_str_eq_id_iff` detects agreement of parallel arrows.

## References

* S. Willerton, *The twisted Drinfeld double of a finite group via gerbes and finite groupoids*,
  Algebr. Geom. Topol. 8 (2008), §1.3, doi:10.2140/agt.2008.8.1419.
* K. Morrison, mathlib, `Mathlib.CategoryTheory.Action.Basic`, for the equivalence between
  monoid actions and functors from the one-object category.
-/

@[expose] public section

namespace Maths

open CategoryTheory

universe v u

variable (C : Type u) [Category.{v} C]

/-- Objects equipped with an endomorphism and arrows intertwining those endomorphisms.
For a groupoid each chosen endomorphism is an automorphism. -/
abbrev Inertia [IsGroupoid C] := Endofunctor.Algebra (𝟭 C)

namespace Inertia

variable [IsGroupoid C]

/-- The object with its chosen automorphism obtained by following one arrow and returning
along the inverse of a parallel arrow. -/
noncomputable def ofParallel {X Y : C} (p q : X ⟶ Y) : Inertia C :=
  ⟨X, p ≫ inv q⟩

/-- The relative automorphism is the identity exactly when the two parallel arrows agree. -/
theorem ofParallel_str_eq_id_iff {X Y : C} (p q : X ⟶ Y) :
    (ofParallel C p q).str = 𝟙 X ↔ p = q := by
  change p ≫ (asIso q).inv = 𝟙 X ↔ _
  rw [(asIso q).comp_inv_eq, Category.id_comp]
  rfl

/-- Evaluation of an integer action at its positive generator. -/
def generator : Action C (Multiplicative ℤ) ⥤ Inertia C where
  obj X := ⟨X.V, (X.ρ (Multiplicative.ofAdd 1)).asHom⟩
  map f := ⟨f.hom, (f.comm _).symm⟩

instance : (generator C).Faithful where
  map_injective h := Action.Hom.ext (congrArg Endofunctor.Algebra.Hom.f h)

instance : IsGroupoid (Inertia C) :=
  isGroupoid_of_reflects_iso (Endofunctor.Algebra.forget (𝟭 C))

instance : (generator C).Full where
  map_surjective {X Y} f := by
    let e := asIso f.f
    have conjugate : (Aut.autMulEquivOfIso e).toMonoidHom.comp X.ρAut = Y.ρAut := by
      apply (zpowersHom _).symm.injective
      apply Aut.ext
      apply Iso.ext
      change e.inv ≫ (X.ρ _).asHom ≫ e.hom = (Y.ρ _).asHom
      exact e.inv_comp_eq.mpr f.h.symm
    refine ⟨⟨f.f, fun n => ?_⟩, rfl⟩
    have hn := congrArg (fun h : Multiplicative ℤ →* Aut Y.V => (h n).asIso.hom) conjugate
    change e.inv ≫ (X.ρ n).asHom ≫ e.hom = (Y.ρ n).asHom at hn
    exact (e.eq_inv_comp.mp hn.symm).symm

instance : (generator C).EssSurj where
  mem_essImage X := by
    let a : Aut X.a := .of (asIso X.str)
    let A : Action C (Multiplicative ℤ) := ⟨X.a, Aut.toEnd.comp (zpowersHom _ a)⟩
    refine ⟨A, ⟨Endofunctor.Algebra.isoMk (Iso.refl _) ?_⟩⟩
    change 𝟙 _ ≫ X.str = ((a ^ (1 : ℤ)).asIso.hom) ≫ 𝟙 _
    simp [a]

instance : (generator C).IsEquivalence where

/-- Evaluation at the unique object and positive generator of the integer groupoid gives
an equivalence with the inertia groupoid. -/
noncomputable def functorEquivalence :
    (SingleObj (Multiplicative ℤ) ⥤ C) ≌ Inertia C :=
  (Action.functorCategoryEquivalence C (Multiplicative ℤ)).symm.trans
    (generator C).asEquivalence

/-- The chosen automorphism is the image of the positive generator. -/
@[simp] theorem functorEquivalence_obj_str (F : SingleObj (Multiplicative ℤ) ⥤ C) :
    ((functorEquivalence C).functor.obj F).str =
      F.map (X := PUnit.unit) (Y := PUnit.unit) (Multiplicative.ofAdd 1) := rfl

/-- The intertwining arrow is the natural transformation at the unique object. -/
@[simp] theorem functorEquivalence_map_f {F H : SingleObj (Multiplicative ℤ) ⥤ C} (η : F ⟶ H) :
    ((functorEquivalence C).functor.map η).f = η.app PUnit.unit := rfl

end Inertia

end Maths
