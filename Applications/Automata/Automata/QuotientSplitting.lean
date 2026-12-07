/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Computability.DFA
public import Maths.Multitubes.Basic

/-!
# Splitting a deterministic automaton quotient

Fix a representative above the initial quotient state. A section chooses representatives that
commute with every transition. Its image consists precisely of the states reached from the
chosen representative. Accepting states enter only when comparing languages.

## Main definitions

* `Automata.RespectsStep` expresses commutation with each input letter.
* `Automata.IsSectionAt` specifies a transition-preserving section through a given state.
* `Automata.fiberTransport` transports representatives along quotient transitions.

## Main results

* `Automata.isSection_iff_respectsStep` identifies exact fiber sections with transition maps.
* `Automata.existsUnique_section_iff_wordPairs` characterizes splitting by pairs of runs.
* `Automata.existsUnique_section_iff_injOn_orbit` characterizes splitting on a forward orbit.
* `Automata.IsSectionAt.bijective_of_reachable` gives rigidity for a generating representative.
-/

@[expose] public section

namespace Automata

variable {α Q S : Type*} {A : DFA α Q} {B : DFA α S} {π : S → Q} {p : S}

/-- A state map preserves each letter transition. -/
def RespectsStep (B : DFA α S) (A : DFA α Q) (π : S → Q) : Prop :=
  ∀ s a, π (B.step s a) = A.step (π s) a

/-- A transition map commutes with reading a word from any state. -/
theorem RespectsStep.evalFrom (h : RespectsStep B A π) (s : S) (w : List α) :
    π (B.evalFrom s w) = A.evalFrom (π s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [DFA.evalFrom_cons, ih, h s a]

/-- A transition map reflecting and preserving acceptance preserves all right languages. -/
theorem RespectsStep.acceptsFrom_eq (h : RespectsStep B A π)
    (ha : ∀ s, s ∈ B.accept ↔ π s ∈ A.accept) (s : S) :
    B.acceptsFrom s = A.acceptsFrom (π s) := by
  ext w
  simp only [DFA.mem_acceptsFrom, ha, h.evalFrom]

/-- A section of a state projection, commuting with letters and rooted at a representative. -/
structure IsSectionAt (B : DFA α S) (A : DFA α Q) (π : S → Q) (p : S) (s : Q → S) : Prop where
  /-- Each selected state projects to its index. -/
  project (q : Q) : π (s q) = q
  /-- Reading a letter preserves selected representatives. -/
  step : RespectsStep A B s
  /-- The initial quotient state has the prescribed representative. -/
  root : s A.start = p

/-- Every state is reached by a word read from the indicated state. -/
def ReachesAll (A : DFA α Q) (q : Q) : Prop := Function.Surjective (A.evalFrom q)

/-- The labelled transition graph has one outgoing edge per letter at each state. -/
def transitionGraph (A : DFA α Q) : Maths.EdgeGraph Q (Q × α) :=
  ⟨Prod.fst, fun e ↦ A.step e.1 e.2⟩

/-- The state projection transports its fibers by reading the edge's letter. -/
def fiberTransport (h : RespectsStep B A π) :
    Maths.Transport (transitionGraph A) (fun q ↦ {s // π s = q}) where
  edgeMap e s := ⟨B.step s.1 e.2, (h _ _).trans (congrArg (fun q ↦ A.step q e.2) s.2)⟩

/-- A choice of representatives is an exact transport section iff it preserves letters. -/
theorem isSection_iff_respectsStep (h : RespectsStep B A π) (s : ∀ q, {b // π b = q}) :
    (fiberTransport h).IsSection s ↔ RespectsStep A B (fun q ↦ (s q).1) := by
  constructor
  · exact fun hs q a ↦ (congrArg Subtype.val (hs (q, a))).symm
  · exact fun hs e ↦ Subtype.ext (hs e.1 e.2).symm

/-- A rooted section maps each quotient run to its run from the chosen representative. -/
theorem IsSectionAt.eval {s : Q → S} (hs : IsSectionAt B A π p s) (w : List α) :
    s (A.eval w) = B.evalFrom p w := by
  simpa only [DFA.eval, hs.root] using hs.step.evalFrom A.start w

/-- For an arbitrary state map on an accessible quotient, splitting requires exactly that
each reachable lift project to its run endpoint and parallel runs agree upstairs. -/
theorem existsUnique_section_iff_runs (hr : ReachesAll A A.start) :
    (∃! s, IsSectionAt B A π p s) ↔
      (∀ u, π (B.evalFrom p u) = A.eval u) ∧
      ∀ u v, A.eval u = A.eval v → B.evalFrom p u = B.evalFrom p v := by
  constructor
  · rintro ⟨s, hs, -⟩
    refine ⟨fun u ↦ (congrArg π (hs.eval u).symm).trans (hs.project _), ?_⟩
    intro u v huv
    rw [← hs.eval u, ← hs.eval v, huv]
  · rintro ⟨runs, pairs⟩
    choose access ha using hr
    change ∀ q, A.eval (access q) = q at ha
    let s := fun q ↦ B.evalFrom p (access q)
    refine ⟨s, ⟨fun q ↦ ?_, fun q a ↦ ?_, ?_⟩, ?_⟩
    · exact (runs _).trans (ha q)
    · change B.evalFrom p (access (A.step q a)) = B.step (B.evalFrom p (access q)) a
      rw [← DFA.evalFrom_append_singleton]
      exact pairs _ _ (by rw [ha, DFA.eval_append_singleton, ha])
    · exact pairs _ [] (ha _)
    · intro t ht
      funext q
      simpa only [ha] using ht.eval (access q)

/-- For a transition map and a representative over the initial state, only the parallel-word
condition remains. -/
theorem existsUnique_section_iff_wordPairs (h : RespectsStep B A π) (hp : π p = A.start)
    (hr : ReachesAll A A.start) :
    (∃! s, IsSectionAt B A π p s) ↔
      ∀ u v, A.eval u = A.eval v → B.evalFrom p u = B.evalFrom p v := by
  rw [existsUnique_section_iff_runs hr]
  exact and_iff_right (fun u ↦ (h.evalFrom p u).trans (congrArg (A.evalFrom · u) hp))

/-- Splitting means precisely that projection is injective on states reached from the seed. -/
theorem existsUnique_section_iff_injOn_orbit (h : RespectsStep B A π) (hp : π p = A.start)
    (hr : ReachesAll A A.start) :
    (∃! s, IsSectionAt B A π p s) ↔ Set.InjOn π (Set.range (B.evalFrom p)) := by
  rw [existsUnique_section_iff_wordPairs h hp hr]
  have runs (w : List α) : π (B.evalFrom p w) = A.eval w := by rw [h.evalFrom, hp, DFA.eval]
  constructor
  · rintro pairs _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ he
    exact pairs u v (by simpa only [← runs] using he)
  · intro hi u v he
    exact hi ⟨u, rfl⟩ ⟨v, rfl⟩ (by simpa only [runs] using he)

/-- The image of a section on an accessible quotient is exactly the orbit of its seed. -/
theorem IsSectionAt.range_eq_orbit {s : Q → S} (hs : IsSectionAt B A π p s)
    (hr : ReachesAll A A.start) : Set.range s = Set.range (B.evalFrom p) := by
  ext b
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨w, rfl⟩ := hr q
    exact ⟨w, (hs.eval w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, hs.eval w⟩

/-- If the chosen representative generates the upper automaton, a section forces the projection
to be bijective. In particular this applies to pointed sections of accessible automata. -/
theorem IsSectionAt.bijective_of_reachable {s : Q → S} (hs : IsSectionAt B A π p s)
    (hr : ReachesAll B p) : Function.Bijective π := by
  have inv (b : S) : s (π b) = b := by
    obtain ⟨w, rfl⟩ := hr b
    rw [← hs.eval, hs.project]
  exact ⟨fun _ _ he ↦ (inv _).symm.trans ((congrArg s he).trans (inv _)),
    fun q ↦ ⟨s q, hs.project q⟩⟩

/-- If every state can reach the root, two sections with different
seeds have disjoint images. Agreement at one state would propagate back to the root. -/
theorem IsSectionAt.disjoint_range_of_ne {p' : S} {s t : Q → S} (hs : IsSectionAt B A π p s)
    (ht : IsSectionAt B A π p' t) (hb : ∀ q, ∃ w, A.evalFrom q w = A.start) (hne : p ≠ p') :
    Disjoint (Set.range s) (Set.range t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨r, he⟩
  have hr : r = q := (ht.project r).symm.trans ((congrArg π he).trans (hs.project q))
  subst r
  obtain ⟨w, hw⟩ := hb q
  apply hne
  rw [← hs.root, ← ht.root, ← hw, hs.step.evalFrom, ht.step.evalFrom, he]

end Automata
