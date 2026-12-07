/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.ReturnWords
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Return orbits and reachable fibers

A word maps the reachable fiber over its source into the reachable fiber over its target.
Words acting injectively on those fibers give embeddings. Mutually reachable states with such
words have equipotent fibers, including infinite fibers. In a finite fiber the forward word
itself gives a bijection.

## Main definitions

* `Automata.returnOrbit` is the set of values reached by words returning downstairs.
* `Automata.reachableFiberMap` reads a word on a reachable fiber.

## Main results

* `Automata.returnOrbit_eq_range_holonomy` identifies return words with closed-walk holonomies.
* `Automata.reachableFiber_equiv_of_words` compares two fibers by local injections.
* `Automata.reachableFiber_equiv_returnOrbit` compares a reachable fiber with the return orbit.
* `Automata.bijective_reachableFiberMap_of_return` gives bijectivity of the actual word map.
-/

@[expose] public section

namespace Automata

variable {α Q S : Type*} {A : DFA α Q} {B : DFA α S} {π : S → Q} {p : S} {q r : Q}

/-- Images of the seed under words returning to the initial observable state. -/
def returnOrbit (A : DFA α Q) (B : DFA α S) (p : S) : Set S :=
  B.evalFrom p '' {w | A.eval w = A.start}

/-- The return orbit is the reachable fiber at the initial state. -/
theorem returnOrbit_eq_reachableFiber : returnOrbit A B p = reachableFiber A B p A.start := rfl

/-- Fiber transport along a transition walk runs its letters upstairs. -/
theorem walkMap_val_eq_evalFrom (h : RespectsStep B A π) (w : (transitionGraph A).Walk q r)
    (b : {s // π s = q}) :
    ((fiberTransport h).walkMap w b).val = B.evalFrom b.val (w.edges.map Prod.snd) := by
  induction w with
  | nil => rfl
  | concat e w ih =>
    rw [Maths.EdgeGraph.Walk.edges_concat, List.map_append]
    change B.step _ e.2 = B.evalFrom b.val (w.edges.map Prod.snd ++ [e.2])
    rw [DFA.evalFrom_append_singleton, ih]

/-- The reachable hidden states over an observation are the values of all transport walks
from the chosen seed to that observation. -/
theorem reachableFiber_eq_range_walkMap (h : RespectsStep B A π) (hp : π p = A.start) :
    reachableFiber A B p q = Set.range (fun w : (transitionGraph A).Walk A.start q ↦
      ((fiberTransport h).walkMap w ⟨p, hp⟩).val) := by
  ext b
  constructor
  · rintro ⟨w, hw, rfl⟩
    let c := (wordWalk A A.start w).castFinish hw
    refine ⟨c, (walkMap_val_eq_evalFrom h c ⟨p, hp⟩).trans ?_⟩
    have he := (wordWalk A A.start w).edges_castFinish hw
    exact congrArg (B.evalFrom p) ((congrArg (List.map Prod.snd) he).trans (letters_wordWalk ..))
  · rintro ⟨c, rfl⟩
    exact ⟨_, evalFrom_walk_letters c, (walkMap_val_eq_evalFrom h c ⟨p, hp⟩).symm⟩

/-- The entire return orbit is the range of the closed-walk holonomies acting on the seed. -/
theorem returnOrbit_eq_range_holonomy (h : RespectsStep B A π) (hp : π p = A.start) :
    returnOrbit A B p = Set.range (fun c : (transitionGraph A).Walk A.start A.start ↦
      ((fiberTransport h).holonomy c ⟨p, hp⟩).val) :=
  reachableFiber_eq_range_walkMap h hp

/-- Transport on reachable hidden states by a word of known observable endpoints. -/
def reachableFiberMap (B : DFA α S) (p : S) (w : List α) (hw : A.evalFrom q w = r)
    (x : reachableFiber A B p q) : reachableFiber A B p r :=
  ⟨B.evalFrom x.val w, by
    obtain ⟨u, hu, hx⟩ := x.property
    refine ⟨u ++ w, ?_, ?_⟩
    · change A.evalFrom A.start (u ++ w) = r
      rw [DFA.evalFrom_of_append]
      exact (congrArg (A.evalFrom · w) hu).trans hw
    · rw [DFA.evalFrom_of_append, hx]⟩

/-- A word injective on reachable states above its source embeds this fiber in the next. -/
def reachableFiberEmbedding (w : List α) (hw : A.evalFrom q w = r)
    (hi : Set.InjOn (B.evalFrom · w) (reachableFiber A B p q)) :
    reachableFiber A B p q ↪ reachableFiber A B p r where
  toFun := reachableFiberMap B p w hw
  inj' := fun x y he ↦ Subtype.ext (hi x.property y.property (congrArg Subtype.val he))

/-- One locally injective word in each direction gives equally large reachable fibers. -/
theorem reachableFiber_equiv_of_words (u v : List α)
    (hu : A.evalFrom q u = r) (hv : A.evalFrom r v = q)
    (iu : Set.InjOn (B.evalFrom · u) (reachableFiber A B p q))
    (iv : Set.InjOn (B.evalFrom · v) (reachableFiber A B p r)) :
    Nonempty (reachableFiber A B p q ≃ reachableFiber A B p r) :=
  (reachableFiberEmbedding u hu iu).antisymm (reachableFiberEmbedding v hv iv)

/-- With injective upper letters, the fiber over any state accessible from and returning to
the root is equipotent to the return orbit, regardless of cardinality. -/
theorem reachableFiber_equiv_returnOrbit (access back : List α)
    (ha : A.eval access = q) (hb : A.evalFrom q back = A.start)
    (hi : ∀ a, Function.Injective (B.step · a)) :
    Nonempty (reachableFiber A B p q ≃ returnOrbit A B p) :=
  reachableFiber_equiv_of_words back access hb ha
    (evalFrom_injective hi back).injOn (evalFrom_injective hi access).injOn

/-- For a finite source fiber, a locally injective forward word with a locally injective
return gives a bijection by reading the forward word itself. -/
theorem bijective_reachableFiberMap_of_return [Finite (reachableFiber A B p q)] (u v : List α)
    (hu : A.evalFrom q u = r) (hv : A.evalFrom r v = q)
    (iu : Set.InjOn (B.evalFrom · u) (reachableFiber A B p q))
    (iv : Set.InjOn (B.evalFrom · v) (reachableFiber A B p r)) :
    Function.Bijective (reachableFiberMap B p u hu) := by
  let f := reachableFiberEmbedding u hu iu
  let g := reachableFiberEmbedding v hv iv
  refine ⟨f.injective, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective (g.injective.comp f.injective) (g y)
  exact ⟨x, g.injective hx⟩

end Automata
