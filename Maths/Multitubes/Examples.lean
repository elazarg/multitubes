/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Exact
public import Maths.Multitubes.Mixed.Order
public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.LoopResidues
public import Maths.Multitubes.Additive.Potentials
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Data.Fintype.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Examples and counterexamples for transports

Each statement of this file exhibits a transport on a small graph.  Most of them show that a
hypothesis of a theorem on sections, lax sections, mixed sections or Bellman fixed points cannot
be dropped: the remaining hypotheses hold and the conclusion fails.  The others evaluate such a
theorem on a transport where the answer can be read off.  A counterexample is stated as the
existence of a transport, on an explicit graph and with explicit fibers.

## Main results

* `Maths.Transport.exists_eq_holonomy_and_not_exists_isLaxSection`: a bridge changes feasibility
  while preserving every closed-walk map.

Exact sections.

* `Maths.Transport.exists_hasTrivialHolonomy_and_not_exists_isSection`: on a pair of parallel
  edges every holonomy is the identity and there is no section; a base point fixed by every
  holonomy need not extend when the vertices do not return to the base.
* `Maths.Transport.exists_isHolonomyFixedAt_and_not_exists_isSection`: every vertex returns to
  the base, the base point is fixed by every holonomy, and there is no section; the walk map of
  the return is not injective.
* `Maths.Transport.exists_isSection_and_not_hasTrivialHolonomy`: a loop carrying a transposition
  has a section and a holonomy that is not the identity.

Lax and mixed sections.

* `Maths.AdditiveTransport.exists_potential_and_unbounded_incomingWeights`: on an infinite
  inward star an unrestricted potential exists while incoming weights at the center are unbounded.
* `Maths.AdditiveTransport.exists_acyclic_not_exists_isPotential`: unbounded parallel edges
  rule out even an unrestricted potential on a two-vertex acyclic graph.

* `Maths.Transport.exists_preservesNonemptySSup_and_not_exists_isLaxSection`: an edge map
  preserving nonempty joins, a point that is a pre-fixed point of every holonomy at a vertex,
  and no lax section through it; the edge map does not preserve `⊥`.
* `Maths.Transport.exists_isMonotone_and_not_exists_isLeast_isMixedSection`: a monotone map on
  an oplax loop over the unit interval with no least mixed section above given lower data; the
  map has no lower adjoint.
* `Maths.Transport.exists_forall_exists_holonomy_eq_and_not_exists_isLaxSection`: two increasing
  affine bijections of `ℝ` on two loops, every holonomy with a fixed point, and no lax section.
* `Maths.Transport.exists_loopResidue_components_fail`: in that example each maximal interval of
  the middle residue fails a one-edge test.
* `Maths.Transport.exists_forall_simplePath_loopResidue_and_not_exists_isLaxSection`: a path of
  three vertices of `ℝ` with a loop at each, every simple path passing its test between the loop
  residues, and no lax section.

Bellman fixed points and their generation by holonomy fixed points.

* `Maths.Transport.exists_monotone_bellman_not_isMonotone`: parallel Boolean loops have monotone
  Bellman operators for all seeds although one loop reverses the order.
* `Maths.Transport.exists_forall_isLaxSection_leastLaxMajorant_and_no_bellman_fixedPoint`: a
  negating Boolean loop has least lax majorants for all seeds and no Bellman fixed point at bottom.

* `Maths.Transport.exists_isMonotone_and_not_exists_isLaxSection`: a loop on `ℝ` with no lax
  section, so that the max-equations have no solution.
* `Maths.Transport.exists_iSup_iterate_bellman_ne_fixedPoint`: a monotone loop on `[0, ∞]` for
  which the Bellman iterates from the lower data converge to a point that is not fixed, the only
  fixed point being held up by the loop.
* `Maths.Transport.exists_holonomy_eq_id_and_bellman_eq_iff`: a holonomy fixing every point,
  only one of which is the value of a Bellman fixed point.
* `Maths.Transport.exists_forall_exists_isTightAt_and_not_isLeast_tightCycleLower`: with
  infinitely many edges, a lax section with attained values that is not the least lax section
  above its tight-closed-walk lower data.
* `Maths.Transport.exists_bellman_eq_and_not_isLeast_tightCycleLower`: the same failure on a
  Boolean lattice with two loops, where a join of two values is attained by neither.
* `Maths.Transport.exists_existsUnique_holonomy_eq_and_two_solutions`: on `ℝ`, every holonomy
  of a nonempty closed walk with exactly one fixed point, and two solutions of the
  max-equations.
* `Maths.Transport.exists_bellman_eq_iff_eq_bot_or_eq_top`: the loop `x ↦ min 1 (2 * x)` on the
  unit interval, with the two Bellman fixed points `0` and `1`.
* `Maths.Transport.eq_leastLaxMajorant_of_bellman_eq_of_walkProd_slope_lt_one`: for edge maps
  `x ↦ min 1 (slope * x + shift)` on the unit interval whose slopes multiply to less than `1`
  around every simple cycle, the Bellman operator has exactly one fixed point.
* `Maths.walkSum_eq_zero_of_forall_isTightAt`: a tight closed walk of a translation transport
  has weight zero.

## Tags

counterexample, parallel pair, two loops, latch, small-gain condition, saturating amplifier,
unit interval, discontinuous map, Kleene iteration, critical cycle
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Maths

namespace Transport

/-- Two increasing affine transports on the same real-fiber graph have identical holonomies
on every closed walk, although only one admits a lax section. The loops force opposite
bounds and the edge between them tests their compatibility. -/
theorem exists_eq_holonomy_and_not_exists_isLaxSection :
    ∃ (G : EdgeGraph Bool (Option Bool)) (T S : Transport G fun _ => ℝ),
      (∀ (b : Bool) (c : G.Walk b b), T.holonomy c = S.holonomy c) ∧
      (∀ U ∈ ({T, S} : Set _), ∀ e, ∃ a b : ℝ, 0 < a ∧ ∀ t, U.edgeMap e t = a * t + b) ∧
      (∃ x, T.IsLaxSection x) ∧ ¬∃ x, S.IsLaxSection x := by
  let G : EdgeGraph Bool (Option Bool) := ⟨fun e => e.getD false, fun e => e.getD true⟩
  let T (d : ℝ) : Transport G (fun _ => ℝ) :=
    ⟨fun e t => match e with
      | none => t + d
      | some false => t / 2
      | some true => 2 * t⟩
  have hinc (e : Option Bool) : G.source e ≤ G.target e := by cases e <;> simp [G]
  have hwalk {a b : Bool} (w : G.Walk a b) : a ≤ b := by
    induction w with
    | nil => rfl
    | concat e _ ih => exact ih.trans (hinc e)
  have hagree {a b : Bool} (w : G.Walk a b) (h : a = b) (t : ℝ) :
      (T 0).walkMap w t = (T 1).walkMap w t := by
    induction w with
    | nil => rfl
    | concat e w ih =>
      have hs := le_antisymm (hwalk w) ((hinc e).trans h.ge)
      have he := hs.symm.trans h
      simp only [walkMap_concat, ih hs]
      cases e with
      | none => exact (Bool.false_ne_true he).elim
      | some b => cases b <;> rfl
  have haff (d : ℝ) (e : Option Bool) :
      ∃ a b : ℝ, 0 < a ∧ ∀ t, (T d).edgeMap e t = a * t + b := by
    rcases e with _ | (_ | _)
    · exact ⟨1, d, by norm_num, fun t => by simp [T]⟩
    · exact ⟨1 / 2, 0, by norm_num, fun t => by dsimp [T]; ring⟩
    · exact ⟨2, 0, by norm_num, fun t => by simp [T]⟩
  refine ⟨G, T 0, T 1, fun _ c => funext (hagree c rfl), ?_, ⟨fun _ => 0, ?_⟩, ?_⟩
  · rintro U (rfl | h)
    · exact haff 0
    · exact h ▸ haff 1
  · rintro (_ | (_ | _)) <;> norm_num [T]
  · rintro ⟨x, hx⟩
    have ha : x false / 2 ≤ x false := hx (some false)
    have hb : 2 * x true ≤ x true := hx (some true)
    have hab : x false + 1 ≤ x true := hx none
    linarith

/-! ### Exact sections -/

/-- **Returns are needed.**  On the parallel pair, two edges from one vertex to another, take the
fibers `ℤ` and the edge maps `x ↦ x` and `x ↦ x + 1`.  The first vertex reaches every vertex and
every holonomy is the identity, the only closed walks being the empty ones, yet there is no
section: its value at the second vertex would be both `x` and `x + 1`.  So a base point fixed by
every holonomy need not extend to a section when the vertices do not return to the base
(`Maths.Transport.existsUnique_section_of_base_fixed_of_injective_returns`). -/
theorem exists_hasTrivialHolonomy_and_not_exists_isSection :
    ∃ (G : EdgeGraph Bool Bool) (T : Transport G fun _ => ℤ),
      RootReaches G false ∧ T.HasTrivialHolonomy ∧ ¬∃ family, T.IsSection family := by
  let G : EdgeGraph Bool Bool := ⟨fun _ => false, fun _ => true⟩
  let T : Transport G fun _ => ℤ := ⟨fun edge point => cond edge (point + 1) point⟩
  have hnil : ∀ {start : Bool} (walk : G.Walk start false), walk.length = 0 := by
    intro start walk
    by_contra hpos
    obtain ⟨edge, -, hedge, -⟩ := walk.exists_last_edge (Nat.pos_of_ne_zero hpos)
    exact Bool.false_ne_true hedge.symm
  refine ⟨G, T, fun vertex => ?_, fun base cycle => ?_, fun ⟨family, hfamily⟩ => ?_⟩
  · cases vertex
    · exact ⟨.nil⟩
    · exact ⟨EdgeGraph.Walk.singleton (G := G) false⟩
  · have hlength : cycle.length = 0 := by
      by_contra hpos
      obtain ⟨edge, before, hedge, -⟩ := cycle.exists_last_edge (Nat.pos_of_ne_zero hpos)
      exact Bool.false_ne_true
        ((before.eq_of_length_eq_zero (hnil before)).symm.trans hedge.symm)
    rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero hlength]
    rfl
  · have hfirst : family false = family true := hfamily false
    have hsecond : family false + 1 = family true := hfamily true
    omega

/-- **Injectivity of the returns is needed.**  Take two vertices, the fiber `Unit` at the first
and `Bool` at the second, two edges from the first to the second whose maps take the two values
of `Bool`, and one edge back.  Every vertex is reached from the first and returns to it, and the
point of the first fiber is fixed by every holonomy there, yet there is no section: its value at
the second vertex would be both `false` and `true`.  The walk map of the return is not
injective (`Maths.Transport.existsUnique_section_of_base_fixed_of_injective_returns`). -/
theorem exists_isHolonomyFixedAt_and_not_exists_isSection :
    ∃ (G : EdgeGraph Bool (Option Bool)) (Fiber : Bool → Type) (T : Transport G Fiber)
      (point : Fiber false), RootReaches G false ∧ (∀ vertex, Nonempty (G.Walk vertex false)) ∧
        T.IsHolonomyFixedAt false point ∧ ¬∃ family, T.IsSection family := by
  let G : EdgeGraph Bool (Option Bool) := ⟨Option.isNone, Option.isSome⟩
  let Fiber : Bool → Type := fun vertex => cond vertex Bool Unit
  let T : Transport G Fiber := ⟨fun edge =>
    match edge with
    | some value => fun _ => value
    | none => fun _ => ()⟩
  refine ⟨G, Fiber, T, (), fun vertex => ?_, fun vertex => ?_, fun cycle => rfl,
    fun ⟨family, hfamily⟩ => ?_⟩
  · cases vertex
    · exact ⟨.nil⟩
    · exact ⟨EdgeGraph.Walk.singleton (G := G) (some false)⟩
  · cases vertex
    · exact ⟨.nil⟩
    · exact ⟨EdgeGraph.Walk.singleton (G := G) none⟩
  · have hfirst : false = family true := hfamily (some false)
    have hsecond : true = family true := hfamily (some true)
    exact Bool.false_ne_true (hfirst.trans hsecond.symm)

/-- **A section needs less than trivial holonomy.**  One vertex with fiber `Fin 3` and one loop
carrying the transposition of `0` and `1`: the edge map is a bijection and the holonomy of the
loop is not the identity, yet the constant family `2` is a section. -/
theorem exists_isSection_and_not_hasTrivialHolonomy :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => Fin 3),
      (∀ edge, Function.Bijective (T.edgeMap edge)) ∧ ¬T.HasTrivialHolonomy ∧
        ∃ family, T.IsSection family := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => Fin 3 := ⟨fun _ => Equiv.swap 0 1⟩
  refine ⟨G, T, fun _ => (Equiv.swap (0 : Fin 3) 1).bijective, fun hflat => ?_, fun _ => 2,
    fun _ => ?_⟩
  · have hloop : Equiv.swap (0 : Fin 3) 1 0 = 0 :=
      hflat.holonomy_eq_self (EdgeGraph.Walk.singleton (G := G) ()) (0 : Fin 3)
    rw [Equiv.swap_apply_left] at hloop
    exact absurd hloop (by decide)
  · exact Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)

/-! ### Lax sections -/

/-- **The empty join is needed.**  Take one edge from a vertex `false` to a vertex `true`, both
fibers a complete lattice with `⊥ ≠ ⊤`, and the constant edge map `⊤`.  It preserves the joins of
nonempty sets, and `⊥` is a pre-fixed point of every holonomy at `true`, the only closed walk
there being empty; yet no lax section takes the value `⊥` at `true`.  The edge map does not
preserve the empty join, which the criterion for lax sections through a point assumes
(`Maths.Transport.pathClosure_update_bot_self`). -/
theorem exists_preservesNonemptySSup_and_not_exists_isLaxSection (α : Type*) [CompleteLattice α]
    [Nontrivial α] :
    ∃ (G : EdgeGraph Bool Unit) (T : Transport G fun _ => α), T.PreservesNonemptySSup ∧
      (∀ cycle : G.Walk true true, T.holonomy cycle ⊥ ≤ ⊥) ∧
        ¬∃ family, T.IsLaxSection family ∧ family true = ⊥ := by
  let G : EdgeGraph Bool Unit := ⟨fun _ => false, fun _ => true⟩
  let T : Transport G fun _ => α := ⟨fun _ _ => ⊤⟩
  have hnil : ∀ {start : Bool} (walk : G.Walk start false), walk.length = 0 := by
    intro start walk
    by_contra hpos
    obtain ⟨edge, -, hedge, -⟩ := walk.exists_last_edge (Nat.pos_of_ne_zero hpos)
    exact Bool.false_ne_true hedge.symm
  refine ⟨G, T, fun edge points hpoints => ?_, fun cycle => ?_, fun ⟨family, hfamily, hbase⟩ => ?_⟩
  · change (⊤ : α) = sSup ((fun _ => (⊤ : α)) '' points)
    rw [hpoints.image_const, sSup_singleton]
  · have hlength : cycle.length = 0 := by
      by_contra hpos
      obtain ⟨edge, before, -, -⟩ := cycle.exists_last_edge (Nat.pos_of_ne_zero hpos)
      exact Bool.false_ne_true (before.eq_of_length_eq_zero (hnil before)).symm
    rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero hlength]
    exact le_rfl
  · have hedge : (⊤ : α) ≤ family true := hfamily ()
    exact bot_ne_top (le_antisymm bot_le (hbase ▸ hedge))

/-! ### Mixed sections -/

/-- **The lower adjoint is needed.**  On one vertex with fiber the unit interval, a complete
chain, put on an oplax loop the monotone map that is `0` on `[0, 1/2]` and the identity on
`(1/2, 1]`.  A point `x` is a mixed section exactly when `x = 0` or `1/2 < x`, and there is no
least mixed section above `1/4`.  The map has no lower adjoint, which the existence of least
mixed sections assumes (`Maths.Transport.leastMixedMajorant_isLeast`). -/
theorem exists_isMonotone_and_not_exists_isLeast_isMixedSection :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => Set.Icc (0 : ℝ) 1)
      (lower : Unit → Set.Icc (0 : ℝ) 1), T.IsMonotone ∧
      (∀ family : Unit → Set.Icc (0 : ℝ) 1,
        T.IsMixedSection (fun _ => EdgeMode.oplax) family ↔
          (family () : ℝ) = 0 ∨ 1 / 2 < (family () : ℝ)) ∧
      ¬∃ least, IsLeast
        {family | lower ≤ family ∧ T.IsMixedSection (fun _ => EdgeMode.oplax) family} least := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let zero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let T : Transport G fun _ => Set.Icc (0 : ℝ) 1 :=
    ⟨fun _ point => if (point : ℝ) ≤ 1 / 2 then zero else point⟩
  have hmixed : ∀ family : Unit → Set.Icc (0 : ℝ) 1,
      T.IsMixedSection (fun _ => EdgeMode.oplax) family ↔
        (family () : ℝ) = 0 ∨ 1 / 2 < (family () : ℝ) := by
    intro family
    rw [isMixedSection_const_oplax_iff]
    constructor
    · intro hfamily
      have hloop : family () ≤ if (family () : ℝ) ≤ 1 / 2 then zero else family () := hfamily ()
      by_cases hhalf : (family () : ℝ) ≤ 1 / 2
      · rw [ite_eq_left hhalf] at hloop
        exact Or.inl (le_antisymm hloop (family ()).2.1)
      · exact Or.inr (not_le.1 hhalf)
    · rintro (hzero | hhalf) edge
      · change family () ≤ if (family () : ℝ) ≤ 1 / 2 then zero else family ()
        rw [ite_eq_left (by rw [hzero]; norm_num)]
        exact hzero.le
      · change family () ≤ if (family () : ℝ) ≤ 1 / 2 then zero else family ()
        rw [ite_eq_right (not_le.2 hhalf)]
  refine ⟨G, T, fun _ => ⟨1 / 4, by norm_num, by norm_num⟩, fun _ first second hle => ?_, hmixed,
    ?_⟩
  · change (if (first : ℝ) ≤ 1 / 2 then zero else first) ≤
      if (second : ℝ) ≤ 1 / 2 then zero else second
    split_ifs with hfirst hsecond hsecond
    · exact le_rfl
    · exact second.2.1
    · exact absurd (le_trans (show (first : ℝ) ≤ second from hle) hsecond) hfirst
    · exact hle
  · rintro ⟨least, ⟨hlower, hleast⟩, hmin⟩
    have hquarter : (1 / 4 : ℝ) ≤ least () := hlower ()
    rcases (hmixed least).1 hleast with hzero | hhalf
    · linarith
    · have hmem : ((least () : ℝ) + 1 / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [(least ()).2.2]⟩
      obtain ⟨other, hother⟩ : ∃ other : Unit → Set.Icc (0 : ℝ) 1,
          (other () : ℝ) = ((least () : ℝ) + 1 / 2) / 2 := ⟨fun _ => ⟨_, hmem⟩, rfl⟩
      have hle : (least () : ℝ) ≤ other () :=
        hmin ⟨fun _ => show (1 / 4 : ℝ) ≤ other () by rw [hother]; linarith,
          (hmixed other).2 (Or.inr (by rw [hother]; linarith))⟩ ()
      rw [hother] at hle
      linarith

/-! ### Closed walks tested one at a time -/

/-- **Every holonomy has a fixed point and there is no lax section.**  One vertex with fiber `ℝ`
and two loops, `x ↦ 2 * x` and `x ↦ x / 3 + 1`, both increasing bijections.  A walk using the
first loop `k` times and the second `m` times has an affine walk map of slope `2 ^ k / 3 ^ m`,
which is `1` only for the empty walk, so every holonomy has a fixed point; yet a lax section
would be a number `x` with `2 * x ≤ x` and `x / 3 + 1 ≤ x`.  So for monotone maps other than
translations, fixed points of the holonomies one closed walk at a time do not give a lax
section. -/
theorem exists_forall_exists_holonomy_eq_and_not_exists_isLaxSection :
    ∃ (G : EdgeGraph Unit Bool) (T : Transport G fun _ => ℝ), T.IsMonotone ∧
      (∀ edge, Function.Bijective (T.edgeMap edge)) ∧
      (∀ (base : Unit) (cycle : G.Walk base base), ∃ point, T.holonomy cycle point = point) ∧
        ¬∃ family, T.IsLaxSection family := by
  let G : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ := ⟨fun edge point => cond edge (point / 3 + 1) (2 * point)⟩
  have hwalk : ∀ {start finish : Unit} (walk : G.Walk start finish),
      ∃ (k m : ℕ) (b : ℝ), k + m = walk.length ∧
        ∀ point : ℝ, T.walkMap walk point = 2 ^ k / 3 ^ m * point + b := by
    intro start finish walk
    induction walk with
    | nil => exact ⟨0, 0, 0, rfl, fun point => by simp⟩
    | concat edge walk ih =>
        obtain ⟨k, m, b, hlength, hmap⟩ := ih
        cases edge
        · refine ⟨k + 1, m, 2 * b, by rw [EdgeGraph.Walk.length_concat]; omega, fun point => ?_⟩
          rw [walkMap_concat, hmap]
          change 2 * (2 ^ k / 3 ^ m * point + b) = 2 ^ (k + 1) / 3 ^ m * point + 2 * b
          ring
        · refine ⟨k, m + 1, b / 3 + 1, by rw [EdgeGraph.Walk.length_concat]; omega,
            fun point => ?_⟩
          rw [walkMap_concat, hmap]
          change (2 ^ k / 3 ^ m * point + b) / 3 + 1 =
            2 ^ k / 3 ^ (m + 1) * point + (b / 3 + 1)
          ring
  refine ⟨G, T, fun edge first second hle => ?_, fun edge => ?_, fun base cycle => ?_,
    fun ⟨family, hfamily⟩ => ?_⟩
  · cases edge
    · change 2 * first ≤ 2 * second
      linarith
    · change first / 3 + 1 ≤ second / 3 + 1
      linarith
  · cases edge
    · refine ⟨fun first second hequal => ?_, fun value => ⟨value / 2, ?_⟩⟩
      · change 2 * first = 2 * second at hequal
        linarith
      · change 2 * (value / 2) = value
        ring
    · refine ⟨fun first second hequal => ?_, fun value => ⟨3 * (value - 1), ?_⟩⟩
      · change first / 3 + 1 = second / 3 + 1 at hequal
        linarith
      · change 3 * (value - 1) / 3 + 1 = value
        ring
  · obtain ⟨k, m, b, hlength, hmap⟩ := hwalk cycle
    by_cases hslope : (2 : ℝ) ^ k / 3 ^ m = 1
    · have hpow : (2 : ℝ) ^ k = 3 ^ m := (div_eq_one_iff_eq (by positivity)).1 hslope
      have hnat : 2 ^ k = 3 ^ m := by exact_mod_cast hpow
      have hk : k = 0 := by
        by_contra hk
        have heven : Even (3 ^ m) := hnat ▸ Nat.even_pow.2 ⟨even_two, hk⟩
        exact (Nat.not_even_iff_odd.2 (Odd.pow (by decide))) heven
      subst hk
      have hm : m = 0 := by
        by_contra hm
        have hlt : 1 < 3 ^ m := Nat.one_lt_pow hm (by norm_num)
        rw [pow_zero] at hnat
        omega
      subst hm
      refine ⟨0, ?_⟩
      rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero hlength.symm]
      rfl
    · refine ⟨b / (1 - 2 ^ k / 3 ^ m), ?_⟩
      rw [holonomy, hmap]
      generalize (2 : ℝ) ^ k / 3 ^ m = slope at hslope
      have hne : 1 - slope ≠ 0 := sub_ne_zero.2 (Ne.symm hslope)
      field_simp
      ring
  · have hdouble : 2 * family () ≤ family () := hfamily false
    have hthird : family () / 3 + 1 ≤ family () := hfamily true
    linarith

/-- **Components cannot be replaced by loop residues.**  On the path `0 → 1 → 2` with fibers `ℝ`,
let the two edges carry `t ↦ t + 5` and `t ↦ t`, and put a loop at each vertex: `t ↦ 0` at `0`,
whose loop residue is `[0, ∞)`; `t ↦ max t (min (2 * t) 10)` at `1`, whose loop residue is
`(-∞, 0] ∪ [10, ∞)`; and `t ↦ 2 * t - 7` at `2`, whose loop residue is `(-∞, 7]`.  Every simple
path passes its test between the loop residues themselves, yet there is no lax section: its
value at `1` is at least `5`, hence at least `10`, while its value at `2` is at most `7`.  So the
choice of order-connected components in
`Maths.Transport.exists_isLaxSection_iff_loopResidue_components` cannot be dropped. -/
theorem exists_forall_simplePath_loopResidue_and_not_exists_isLaxSection :
    ∃ (G : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2)) (T : Transport G fun _ => ℝ), T.IsMonotone ∧
      (∀ (u v : Fin 3) (w : G.Walk u v), w.visited.Nodup →
        ∃ a ∈ T.loopResidue u, ∃ b ∈ T.loopResidue v, T.walkMap w a ≤ b) ∧
      ¬∃ x, T.IsLaxSection x := by
  let G : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2) :=
    ⟨Sum.elim id Fin.castSucc, Sum.elim id Fin.succ⟩
  let loop : Fin 3 → ℝ → ℝ :=
    ![fun _ => 0, fun t => max t (min (2 * t) 10), fun t => 2 * t - 7]
  let step : Fin 2 → ℝ → ℝ := ![fun t => t + 5, fun t => t]
  let T : Transport G fun _ => ℝ := ⟨Sum.elim loop step⟩
  have hm : T.IsMonotone := by
    rintro (i | j) s t hst
    · fin_cases i
      · exact le_refl (0 : ℝ)
      · change max s (min (2 * s) 10) ≤ max t (min (2 * t) 10)
        exact max_le_max hst (min_le_min (by linarith) le_rfl)
      · change 2 * s - 7 ≤ 2 * t - 7
        linarith
    · fin_cases j
      · change s + 5 ≤ t + 5
        linarith
      · exact hst
  have hinc (e : Fin 3 ⊕ Fin 2) : G.source e ≤ G.target e := by
    rcases e with i | j
    · exact le_rfl
    · exact (Fin.castSucc_lt_succ (i := j)).le
  have hwalk {s t : Fin 3} (w : G.Walk s t) : s ≤ t := by
    induction w with
    | nil => rfl
    | concat e _ ih => exact ih.trans (hinc e)
  have hres (s : Fin 3) (p : ℝ) (hp : loop s p ≤ p) : p ∈ T.loopResidue s := by
    have key {t : Fin 3} (w : G.Walk s t) (h : s = t) : T.walkMap w p ≤ p := by
      induction w with
      | nil => exact le_rfl
      | concat e w ih =>
        have hs : G.source e = s := le_antisymm ((hinc e).trans h.ge) (hwalk w)
        have ht : G.target e = s := h.symm
        rw [walkMap_concat]
        rcases e with i | j
        · change i = s at hs
          subst hs
          exact (hm _ (ih rfl)).trans hp
        · exact absurd (hs.trans h) (Fin.castSucc_lt_succ (i := j)).ne
    exact fun c _ => key c rfl
  let a : Fin 3 → ℝ := ![0, 0, 7]
  let b : Fin 3 → ℝ := ![0, 10, 7]
  let c : Fin 3 → ℝ := ![0, 5, 7]
  have hpath {s t : Fin 3} (w : G.Walk s t) (hw : w.visited.Nodup) : T.walkMap w (c s) ≤ c t := by
    induction w with
    | nil => exact le_rfl
    | concat e w ih =>
      rw [EdgeGraph.Walk.visited_concat, List.nodup_append] at hw
      have hsrc : G.source e ∈ w.visited := by simp [EdgeGraph.Walk.visited_eq_sources]
      rw [walkMap_concat]
      refine (hm e (ih hw.1)).trans ?_
      rcases e with i | j
      · exact absurd rfl (hw.2.2 _ hsrc _ (List.mem_singleton_self _))
      · fin_cases j
        · change (0 : ℝ) + 5 ≤ 5
          norm_num
        · change (5 : ℝ) ≤ 7
          norm_num
  refine ⟨G, T, hm, fun s t w hw => ⟨a s, hres s _ ?_, b t, hres t _ ?_, ?_⟩, ?_⟩
  · fin_cases s <;> norm_num [loop, a]
  · fin_cases t <;> norm_num [loop, b]
  · refine ((hm.walkMap w) ?_).trans ((hpath w hw).trans ?_)
    · fin_cases s <;> norm_num [a, c]
    · fin_cases t <;> norm_num [b, c]
  · rintro ⟨x, hx⟩
    have h0 : (0 : ℝ) ≤ x 0 := hx (.inl 0)
    have h1 : x 0 + 5 ≤ x 1 := hx (.inr 0)
    have h2 : max (x 1) (min (2 * x 1) 10) ≤ x 1 := hx (.inl 1)
    have h3 : x 1 ≤ x 2 := hx (.inr 1)
    have h4 : 2 * x 2 - 7 ≤ x 2 := hx (.inl 2)
    rcases min_le_iff.1 (max_le_iff.1 h2).2 with h | h <;> linarith

/-- **Each maximal interval of the middle residue fails a test.**  In the example of
`Maths.Transport.exists_forall_simplePath_loopResidue_and_not_exists_isLaxSection`, the loop
residue at `1` lies in `(-∞, 0] ∪ [10, ∞)` and meets both parts, at `0` and at `10`.  The edge
from `0` carries every point of the residue at `0` to at least `5`, above every point of
`(-∞, 0]`; and no point of `[10, ∞)` lies below a point of the residue at `2`, which the edge to
`2` would need. -/
theorem exists_loopResidue_components_fail :
    ∃ (G : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2)) (T : Transport G fun _ => ℝ), T.IsMonotone ∧
      (∀ p ∈ T.loopResidue 1, p ≤ 0 ∨ 10 ≤ p) ∧ (0 : ℝ) ∈ T.loopResidue 1 ∧
      (10 : ℝ) ∈ T.loopResidue 1 ∧
      (∀ a ∈ T.loopResidue 0, ∀ b : ℝ, b ≤ 0 → ¬T.edgeMap (.inr 0) a ≤ b) ∧
      ∀ a : ℝ, 10 ≤ a → ∀ b ∈ T.loopResidue 2, ¬T.edgeMap (.inr 1) a ≤ b := by
  let G : EdgeGraph (Fin 3) (Fin 3 ⊕ Fin 2) :=
    ⟨Sum.elim id Fin.castSucc, Sum.elim id Fin.succ⟩
  let loop : Fin 3 → ℝ → ℝ :=
    ![fun _ => 0, fun t => max t (min (2 * t) 10), fun t => 2 * t - 7]
  let step : Fin 2 → ℝ → ℝ := ![fun t => t + 5, fun t => t]
  let T : Transport G fun _ => ℝ := ⟨Sum.elim loop step⟩
  have hm : T.IsMonotone := by
    rintro (i | j) s t hst
    · fin_cases i
      · exact le_refl (0 : ℝ)
      · change max s (min (2 * s) 10) ≤ max t (min (2 * t) 10)
        exact max_le_max hst (min_le_min (by linarith) le_rfl)
      · change 2 * s - 7 ≤ 2 * t - 7
        linarith
    · fin_cases j
      · change s + 5 ≤ t + 5
        linarith
      · exact hst
  have hinc (e : Fin 3 ⊕ Fin 2) : G.source e ≤ G.target e := by
    rcases e with i | j
    · exact le_rfl
    · exact (Fin.castSucc_lt_succ (i := j)).le
  have hwalk {s t : Fin 3} (w : G.Walk s t) : s ≤ t := by
    induction w with
    | nil => rfl
    | concat e _ ih => exact ih.trans (hinc e)
  have hres (s : Fin 3) (p : ℝ) (hp : loop s p ≤ p) : p ∈ T.loopResidue s := by
    have key {t : Fin 3} (w : G.Walk s t) (h : s = t) : T.walkMap w p ≤ p := by
      induction w with
      | nil => exact le_rfl
      | concat e w ih =>
        have hs : G.source e = s := le_antisymm ((hinc e).trans h.ge) (hwalk w)
        rw [walkMap_concat]
        rcases e with i | j
        · change i = s at hs
          subst hs
          exact (hm _ (ih rfl)).trans hp
        · exact absurd (hs.trans h) (Fin.castSucc_lt_succ (i := j)).ne
    exact fun c _ => key c rfl
  have hloop (i : Fin 3) (p : ℝ) (hp : p ∈ T.loopResidue i) : loop i p ≤ p := by
    let c : G.Walk i i := .concat (Sum.inl i : Fin 3 ⊕ Fin 2) .nil
    have hc : c.IsSimpleCycle :=
      EdgeGraph.Walk.isSimpleCycle_of_sources_nodup c Nat.one_pos (List.nodup_singleton _)
    have h := hp c hc
    exact h
  refine ⟨G, T, hm, fun p hp => ?_, hres 1 0 ?_, hres 1 10 ?_, fun a ha b hb h => ?_,
    fun a ha b hb h => ?_⟩
  · have h2 : max p (min (2 * p) 10) ≤ p := hloop 1 p hp
    rcases min_le_iff.1 (max_le_iff.1 h2).2 with h | h
    · left; linarith
    · right; linarith
  · norm_num [loop]
  · norm_num [loop]
  · have h0 : (0 : ℝ) ≤ a := hloop 0 a ha
    change a + 5 ≤ b at h
    linarith
  · have h2 : 2 * b - 7 ≤ b := hloop 2 b hb
    change a ≤ b at h
    linarith

/-! ### Holonomy generation -/

/-- **Solutions need not exist.**  On `ℝ`, the loop `t ↦ t + 1` at one vertex has no lax section,
so the max-equations have no solution whatever the lower data: holonomy generation describes
the solutions and does not provide one. -/
theorem exists_isMonotone_and_not_exists_isLaxSection :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ),
      T.IsMonotone ∧ ¬∃ family, T.IsLaxSection family := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ := ⟨fun _ point => point + 1⟩
  refine ⟨G, T, fun _ first second hle => ?_, fun ⟨family, hfamily⟩ => ?_⟩
  · change first + 1 ≤ second + 1
    linarith
  · have hloop : family () + 1 ≤ family () := hfamily ()
    linarith

/-- On two Boolean loops a constant top contribution makes the assembled Bellman operator
monotone even when the other loop reverses the order. -/
theorem exists_monotone_bellman_not_isMonotone :
    ∃ (G : EdgeGraph Unit Bool) (T : Transport G fun _ => Bool),
      (∀ lower, Monotone (T.bellman lower)) ∧ ¬ T.IsMonotone := by
  let G : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => Bool := ⟨fun e x => if e then true else !x⟩
  refine ⟨G, T, ?_, ?_⟩
  · intro lower x y _ v
    cases v
    have h : ⊤ ≤ T.incomingSup y () := edgeMap_le_incomingSup (T := T) y true
    exact le_top.trans (h.trans le_sup_right)
  · intro hm
    exact (by decide : ¬ (true ≤ false)) (hm false (show false ≤ true by decide))

/-- A single negating Boolean loop has a least lax majorant for every seed, but the Bellman
operator with bottom seed has no fixed point. -/
theorem exists_forall_isLaxSection_leastLaxMajorant_and_no_bellman_fixedPoint :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => Bool),
      (∀ lower, T.IsLaxSection (T.leastLaxMajorant lower)) ∧ ¬ ∃ x, T.bellman ⊥ x = x := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => Bool := ⟨fun _ x => !x⟩
  have ht (x : Unit → Bool) (hx : T.IsLaxSection x) : true ≤ x () := by
    have h : (!x ()) ≤ x () := hx ()
    cases hval : x ()
    · simpa only [hval, Bool.not_false] using h
    · exact le_rfl
  refine ⟨G, T, ?_, ?_⟩
  · intro lower
    have h : (⊤ : Unit → Bool) ≤ T.leastLaxMajorant lower := by
      apply le_sInf
      exact fun x hx _ => ht x hx.2
    rw [top_unique h]
    exact fun _ => le_top
  · rintro ⟨x, hx⟩
    have hl := ((bellman_le_iff (T := T)).1 hx.le).2
    have h : x () = true := top_unique (ht x hl)
    have hi : T.incomingSup x ≤ ⊥ := incomingSup_le_iff.2 fun e => by
      change (!x ()) ≤ false
      simp [h]
    have hb : T.bellman ⊥ x ≤ ⊥ := sup_le le_rfl hi
    exact (by decide : ¬ (true ≤ false)) (by simpa [hx, h] using hb ())

/-- **Iteration from the lower data need not reach a solution.**  One vertex with fiber
`[0, ∞]`, lower data `0`, and one loop sending `t < 1` to `(t + 1) / 2` and `t ≥ 1` to `2`, a
monotone map that is not continuous from below.  The iterates of the Bellman operator from the
lower data have supremum `1`, which the Bellman operator sends to `2`, and the only fixed point
is `2`.  It is held up by the loop, which is tight at the fixed point `2` of its holonomy, and
one round from its tight-closed-walk lower data reaches it
(`Maths.Transport.iterate_bellman_tightCycleLower`). -/
theorem exists_iSup_iterate_bellman_ne_fixedPoint :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ≥0∞), T.IsMonotone ∧
      (⨆ n, (T.bellman ⊥)^[n] ⊥) = (fun _ => 1) ∧ T.bellman ⊥ (fun _ => 1) = (fun _ => 2) ∧
        ∀ family, T.bellman ⊥ family = family ↔ family = fun _ => 2 := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let step : ℝ≥0∞ → ℝ≥0∞ := fun point => if point < 1 then (point + 1) / 2 else 2
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ => step⟩
  have hbellman : ∀ family : Unit → ℝ≥0∞, T.bellman ⊥ family = fun _ => step (family ()) := by
    intro family
    funext vertex
    change (⊥ : ℝ≥0∞) ⊔ T.incomingSup family vertex = _
    rw [bot_sup_eq]
    exact le_antisymm (iSup_le fun ⟨(), _⟩ => le_rfl) (edgeMap_le_incomingSup (T := T) family ())
  have hhalf : ∀ point : ℝ≥0∞, point < 1 → step point = (point + 1) / 2 :=
    fun point hpoint => ite_eq_left hpoint
  have hlt : ∀ point : ℝ≥0∞, point < 1 → point < step point := by
    intro point hpoint
    rw [hhalf point hpoint,
      ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    exact ENNReal.add_lt_add_left hpoint.ne_top hpoint
  have hiterate : ∀ n : ℕ, ((T.bellman ⊥)^[n] ⊥) () + 2⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hle : ((T.bellman ⊥)^[n] ⊥) () ≤ 1 := le_self_add.trans_eq ih
        have hone : ((T.bellman ⊥)^[n] ⊥) () < 1 :=
          (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
            (pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))).trans_eq ih
        rw [Function.iterate_succ_apply', hbellman]
        change step (((T.bellman ⊥)^[n] ⊥) ()) + 2⁻¹ ^ (n + 1) = 1
        rw [hhalf _ hone, pow_succ, div_eq_mul_inv, ← add_mul, add_right_comm, ih,
          one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨G, T, fun _ first second hle => ?_, ?_, ?_, fun family => ?_⟩
  · change (if first < 1 then (first + 1) / 2 else 2) ≤ if second < 1 then (second + 1) / 2 else 2
    split_ifs with hfirst hsecond hsecond
    · exact ENNReal.div_le_div_right (add_le_add_left hle 1) 2
    · rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      calc first + 1 ≤ 1 + 1 := add_le_add_left hfirst.le 1
        _ ≤ 2 * 2 := by norm_num
    · exact absurd (hle.trans_lt hsecond) hfirst
    · exact le_rfl
  · funext vertex
    rw [iSup_apply]
    refine le_antisymm (iSup_le fun n => le_self_add.trans_eq (hiterate n))
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_ne_zero.2 hε.ne')
    calc (1 : ℝ≥0∞) = ((T.bellman ⊥)^[n] ⊥) () + 2⁻¹ ^ n := (hiterate n).symm
      _ ≤ (⨆ n, ((T.bellman ⊥)^[n] ⊥) vertex) + ε :=
        add_le_add (le_iSup (fun n => ((T.bellman ⊥)^[n] ⊥) vertex) n) hn.le
  · rw [hbellman]
    funext vertex
    exact ite_eq_right (lt_irrefl 1)
  · rw [hbellman]
    constructor
    · intro hfamily
      have hfixed : step (family ()) = family () := congrFun hfamily ()
      funext vertex
      by_cases hone : family () < 1
      · exact absurd hfixed (hlt _ hone).ne'
      · exact hfixed.symm.trans (ite_eq_right hone)
    · rintro rfl
      funext vertex
      exact ite_eq_right (not_lt.2 one_le_two)

/-- **Not every holonomy fixed point is a value of a solution.**  One vertex whose fiber is a
complete lattice, lower data `⊥`, and two loops: the identity and the constant map `⊤`.  The
holonomy of the first loop fixes every point, and the only fixed point of the Bellman operator
is `⊤`.  Holonomy generation recovers a solution from its values at the bases of its tight
closed walks; it does not say which fixed points of holonomies are such values. -/
theorem exists_holonomy_eq_id_and_bellman_eq_iff (α : Type*) [CompleteLattice α] :
    ∃ (G : EdgeGraph Unit Bool) (T : Transport G fun _ => α), T.IsMonotone ∧
      (∃ cycle : G.Walk () (), 0 < cycle.length ∧ T.holonomy cycle = id) ∧
        ∀ family, T.bellman ⊥ family = family ↔ family = ⊤ := by
  let G : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => α := ⟨fun edge point => cond edge ⊤ point⟩
  have htop : ∀ family : Unit → α, ⊤ ≤ T.bellman ⊥ family := fun family vertex =>
    (edgeMap_le_incomingSup (T := T) family true).trans
      (le_sup_right : _ ≤ (⊥ : α) ⊔ T.incomingSup family ())
  refine ⟨G, T, fun edge first second hle => ?_,
    ⟨EdgeGraph.Walk.singleton (G := G) false, Nat.one_pos, rfl⟩, fun family =>
      ⟨fun hfamily => top_le_iff.1 ((htop family).trans_eq hfamily), ?_⟩⟩
  · cases edge
    · exact hle
    · exact le_rfl
  · rintro rfl
    exact top_le_iff.1 (htop ⊤)

/-- **Finitely many edges are needed.**  On the graph with vertices `ℕ` and an edge from `n + 1`
to `n` for every `n`, take identity edge maps on a preordered set with two elements `a < b`, the
lower data `a` and the constant family `b`.  The family is a lax section above the lower data, and
each of its values is attained along the incoming edge; but there is no closed walk to hold it
up, its tight-closed-walk lower data are the lower data, and the constant family `a` is a
smaller lax section above them.  So holonomy generation fails without finitely many edges
(`Maths.Transport.isLeast_tightCycleLower`). -/
theorem exists_forall_exists_isTightAt_and_not_isLeast_tightCycleLower {α : Type*} [Preorder α]
    {a b : α} (hab : a < b) :
    ∃ (G : EdgeGraph ℕ ℕ) (T : Transport G fun _ => α) (lower family : ℕ → α), T.IsMonotone ∧
      lower ≤ family ∧ T.IsLaxSection family ∧
      (∀ vertex, family vertex ≠ lower vertex →
        ∃ edge, G.target edge = vertex ∧ T.IsTightAt family edge) ∧
      ¬IsLeast {other | T.tightCycleLower lower family ≤ other ∧ T.IsLaxSection other}
        family := by
  let G : EdgeGraph ℕ ℕ := ⟨fun edge => edge + 1, fun edge => edge⟩
  let T : Transport G fun _ => α := ⟨fun _ point => point⟩
  have hwalk : ∀ {start finish : ℕ} (walk : G.Walk start finish),
      start = finish + walk.length := by
    intro start finish walk
    induction walk with
    | nil => rfl
    | concat edge walk ih =>
        have hstart : start = edge + 1 + walk.length := ih
        change start = edge + (walk.length + 1)
        omega
  have hseed : T.tightCycleLower (fun _ => a) (fun _ => b) = fun _ => a := by
    funext vertex
    classical
    refine ite_eq_right ?_
    rintro ⟨cycle, hpos, -⟩
    have hlength := hwalk cycle
    omega
  refine ⟨G, T, fun _ => a, fun _ => b, fun _ _ _ hle => hle, fun _ => hab.le, fun _ => le_rfl,
    fun vertex _ => ⟨vertex, rfl, rfl⟩, fun hleast => ?_⟩
  have hle : (fun _ : ℕ => b) ≤ fun _ => a := hleast.2 ⟨hseed.le, fun _ => le_rfl⟩
  exact hab.not_ge (hle 0)

/-- **Chains are needed.**  One vertex whose fiber is the lattice of subsets of `Bool`, lower
data `∅`, and the two loops `X ↦ X ∩ {false}` and `X ↦ X ∩ {true}`, which preserve all joins.
Every family is a fixed point of the Bellman operator, but neither loop is tight at the full
set, whose tight-closed-walk lower data are therefore `∅`, and `∅` is a smaller lax section.  On
a chain a finite join is attained by one of its terms; here it is not, and holonomy generation
fails (`Maths.Transport.isLeast_tightCycleLower`,
`Maths.Transport.leastLaxMajorant_sup_tightCycleSeed`). -/
theorem exists_bellman_eq_and_not_isLeast_tightCycleLower :
    ∃ (G : EdgeGraph Unit Bool) (T : Transport G fun _ => Set Bool), T.PreservesSSup ∧
      (∀ family, T.bellman ⊥ family = family) ∧ (∀ edge, ¬T.IsTightAt ⊤ edge) ∧
        ¬IsLeast {other | T.tightCycleLower ⊥ ⊤ ≤ other ∧ T.IsLaxSection other} ⊤ := by
  let G : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => Set Bool := ⟨fun edge points => points ⊓ {edge}⟩
  have htight : ∀ edge, ¬T.IsTightAt ⊤ edge := by
    intro edge hedge
    have hset : (Set.univ : Set Bool) ⊓ {edge} = Set.univ := hedge
    have hmem : (!edge) ∈ (Set.univ : Set Bool) ⊓ {edge} := by
      rw [hset]
      exact Set.mem_univ _
    exact Bool.not_ne_self edge hmem.2
  have hseed : T.tightCycleLower ⊥ ⊤ = ⊥ := by
    funext vertex
    classical
    refine ite_eq_right ?_
    rintro ⟨cycle, hpos, hcycle⟩
    obtain ⟨edge, before, -, hedges⟩ := cycle.exists_last_edge hpos
    exact htight edge (hcycle edge (by rw [hedges]; simp))
  refine ⟨G, T, fun edge points => ?_, fun family => ?_, htight, fun hleast => ?_⟩
  · change sSup points ⊓ {edge} = sSup ((fun point => point ⊓ {edge}) '' points)
    rw [sSup_inf_eq, sSup_image]
  · funext vertex
    change (⊥ : Set Bool) ⊔ T.incomingSup family vertex = family vertex
    rw [bot_sup_eq]
    refine le_antisymm (iSup_le fun ⟨edge, _⟩ => inf_le_left) fun value hvalue => ?_
    exact edgeMap_le_incomingSup (T := T) family value ⟨hvalue, rfl⟩
  · have hle : (⊤ : Unit → Set Bool) ≤ ⊥ := hleast.2 ⟨hseed.le, fun _ => inf_le_left⟩
    exact hle () (Set.mem_univ true)

/-- **Completeness is needed for uniqueness.**  One vertex with fiber `ℝ`, lower data `-1`, and
one loop sending `t < 0` to `t - 1` and `t ≥ 0` to `t / 2`.  The holonomy of every nonempty
closed walk has exactly one fixed point, `0`, and yet two families are lax sections above the
lower data with attained values: `-1` and `0`.  On complete chains a single fixed point of each
holonomy lies below all its pre-fixed points, which gives uniqueness
(`Maths.Transport.eq_leastLaxMajorant_of_bellman_eq_of_holonomy`); here the pre-fixed point `-1`
lies below the fixed point. -/
theorem exists_existsUnique_holonomy_eq_and_two_solutions :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ) (lower : Unit → ℝ), T.IsMonotone ∧
      (∀ (base : Unit) (cycle : G.Walk base base), 0 < cycle.length →
        ∃! point, T.holonomy cycle point = point) ∧
      ∀ family : Unit → ℝ, (lower ≤ family ∧ T.IsLaxSection family ∧
        ∀ vertex, family vertex ≠ lower vertex →
          ∃ edge, G.target edge = vertex ∧ T.IsTightAt family edge) ↔
        family = (fun _ => -1) ∨ family = fun _ => 0 := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let step : ℝ → ℝ := fun point => if point < 0 then point - 1 else point / 2
  let T : Transport G fun _ => ℝ := ⟨fun _ => step⟩
  have hnegStep : ∀ point : ℝ, point < 0 → step point = point - 1 := fun point h => ite_eq_left h
  have hposStep : ∀ point : ℝ, 0 ≤ point → step point = point / 2 :=
    fun point h => ite_eq_right (not_lt.2 h)
  have hwalk : ∀ {start finish : Unit} (walk : G.Walk start finish) (point : ℝ),
      T.walkMap walk point = step^[walk.length] point := by
    intro start finish walk point
    induction walk with
    | nil => rfl
    | concat edge walk ih =>
        rw [walkMap_concat, ih, EdgeGraph.Walk.length_concat, Function.iterate_succ_apply']
  have hneg : ∀ (n : ℕ) (point : ℝ), point < 0 → step^[n + 1] point < point := by
    intro n
    induction n with
    | zero =>
        intro point hpoint
        rw [Function.iterate_one, hnegStep point hpoint]
        linarith
    | succ n ih =>
        intro point hpoint
        rw [Function.iterate_succ_apply, hnegStep point hpoint]
        linarith [ih (point - 1) (by linarith)]
  have hpos : ∀ (n : ℕ) (point : ℝ), 0 < point → step^[n + 1] point < point := by
    intro n
    induction n with
    | zero =>
        intro point hpoint
        rw [Function.iterate_one, hposStep point hpoint.le]
        linarith
    | succ n ih =>
        intro point hpoint
        rw [Function.iterate_succ_apply, hposStep point hpoint.le]
        linarith [ih (point / 2) (by linarith)]
  have hzero : step 0 = 0 := by rw [hposStep 0 le_rfl, zero_div]
  refine ⟨G, T, fun _ => -1, fun _ first second hle => ?_, fun base cycle hlength => ?_,
    fun family => ⟨fun ⟨hlower, _, hattain⟩ => ?_, ?_⟩⟩
  · change (if first < 0 then first - 1 else first / 2) ≤
      if second < 0 then second - 1 else second / 2
    split_ifs <;> linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlength.ne'
    refine ⟨0, ?_, fun point hpoint => ?_⟩
    · change T.walkMap cycle 0 = 0
      rw [hwalk, Function.iterate_fixed hzero]
    · change T.walkMap cycle point = point at hpoint
      rw [hwalk, hn] at hpoint
      rcases lt_trichotomy point 0 with hlt | heq | hgt
      · exact absurd hpoint (hneg n point hlt).ne
      · exact heq
      · exact absurd hpoint (hpos n point hgt).ne
  · by_cases hbase : family () = -1
    · exact Or.inl (funext fun _ => hbase)
    · obtain ⟨edge, -, htight⟩ := hattain () hbase
      have hfixed : step (family ()) = family () := htight
      have hge : (-1 : ℝ) ≤ family () := hlower ()
      refine Or.inr (funext fun _ => ?_)
      by_cases hlt : family () < 0
      · rw [hnegStep _ hlt] at hfixed
        linarith
      · rw [hposStep _ (not_lt.1 hlt)] at hfixed
        linarith
  · rintro (rfl | rfl)
    · refine ⟨fun _ => le_rfl, fun _ => ?_, fun vertex hvertex => absurd rfl hvertex⟩
      change step (-1) ≤ -1
      rw [hnegStep _ (by norm_num)]
      norm_num
    · refine ⟨fun _ => by norm_num, fun _ => hzero.le, fun vertex _ => ⟨(), rfl, hzero⟩⟩

/-! ### Saturating feedback -/

/-- **Two fixed points on a loop of slope two.**  One vertex with fiber the unit interval, lower
data `0`, and the loop `x ↦ min 1 (2 * x)`, an upper-clamped affine map of slope `2`.  The
Bellman operator has exactly two fixed points, `0` and `1`.  The first is the least lax majorant
of the lower data; the second is held up by the loop, which is tight at the fixed point `1` of
its holonomy.  In a circuit such a loop is a latch. -/
theorem exists_bellman_eq_iff_eq_bot_or_eq_top :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => Set.Icc (0 : ℝ) 1), T.IsMonotone ∧
      (∀ point : Set.Icc (0 : ℝ) 1, (T.edgeMap () point : ℝ) = min 1 (2 * (point : ℝ))) ∧
        ∀ family, T.bellman ⊥ family = family ↔ family = ⊥ ∨ family = ⊤ := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => Set.Icc (0 : ℝ) 1 := ⟨fun _ point =>
    ⟨min 1 (2 * (point : ℝ)), le_min zero_le_one (by linarith [point.2.1]), min_le_left _ _⟩⟩
  have hbellman : ∀ family : Unit → Set.Icc (0 : ℝ) 1,
      T.bellman ⊥ family = fun _ => T.edgeMap () (family ()) := by
    intro family
    funext vertex
    change (⊥ : Set.Icc (0 : ℝ) 1) ⊔ T.incomingSup family vertex = _
    rw [bot_sup_eq]
    exact le_antisymm (iSup_le fun ⟨(), _⟩ => le_rfl) (edgeMap_le_incomingSup (T := T) family ())
  refine ⟨G, T, fun _ first second hle => ?_, fun _ => rfl, fun family => ?_⟩
  · exact min_le_min le_rfl (by linarith [show (first : ℝ) ≤ second from hle])
  · rw [hbellman]
    have hvalue : (T.edgeMap () (family ()) : ℝ) = min 1 (2 * (family () : ℝ)) := rfl
    constructor
    · intro hfamily
      have hfixed : min 1 (2 * (family () : ℝ)) = family () :=
        hvalue.symm.trans (congrArg Subtype.val (congrFun hfamily ()))
      rcases le_total (2 * (family () : ℝ)) 1 with hle | hle
      · rw [min_eq_right hle] at hfixed
        exact Or.inl (funext fun _ => Subtype.ext (show (family () : ℝ) = 0 by linarith))
      · rw [min_eq_left hle] at hfixed
        exact Or.inr (funext fun _ => Subtype.ext hfixed.symm)
    · rintro (rfl | rfl)
      · funext vertex
        exact Subtype.ext (hvalue.trans (by norm_num))
      · funext vertex
        exact Subtype.ext (hvalue.trans (by norm_num))

/-- **Slope products below one give uniqueness.**  Let every fiber be the unit interval and
every edge map an upper-clamped affine map `x ↦ min 1 (slope * x + shift)` with nonnegative
slope, on a graph with finitely many edges, and suppose the slopes multiply to less than `1`
around every simple cycle.  Then the Bellman operator has exactly one fixed point, the least lax
majorant of the lower data.  The walk map of a walk has the form `x ↦ min κ (a * x + b)` with
`a` the product of the slopes along the walk, and for `a < 1` its fixed points lie below its
pre-fixed points.  In control theory the hypothesis is a small-gain condition. -/
theorem eq_leastLaxMajorant_of_bellman_eq_of_walkProd_slope_lt_one {V E : Type*}
    {G : EdgeGraph V E} [Finite E] {T : Transport G fun _ => Set.Icc (0 : ℝ) 1}
    {slope shift : E → ℝ} (hslope : ∀ edge, 0 ≤ slope edge)
    (hT : ∀ (edge : E) (point : Set.Icc (0 : ℝ) 1),
      (T.edgeMap edge point : ℝ) = min 1 (slope edge * (point : ℝ) + shift edge))
    (hprod : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      walkProd slope cycle < 1)
    {lower family : V → Set.Icc (0 : ℝ) 1} (hfamily : T.bellman lower family = family) :
    family = T.leastLaxMajorant lower := by
  have hmono : T.IsMonotone := fun edge first second hle => by
    change (T.edgeMap edge first : ℝ) ≤ T.edgeMap edge second
    rw [hT, hT]
    exact min_le_min le_rfl (add_le_add_left
      (mul_le_mul_of_nonneg_left (show (first : ℝ) ≤ second from hle) (hslope edge)) _)
  have hwalk : ∀ {start finish : V} (walk : G.Walk start finish), ∃ cap rise : ℝ,
      ∀ point : Set.Icc (0 : ℝ) 1,
        (T.walkMap walk point : ℝ) = min cap (walkProd slope walk * (point : ℝ) + rise) := by
    intro start finish walk
    induction walk with
    | nil =>
        refine ⟨1, 0, fun point => ?_⟩
        rw [walkMap_nil, walkProd_nil, one_mul, add_zero, min_eq_right point.2.2]
    | concat edge walk ih =>
        obtain ⟨cap, rise, hmap⟩ := ih
        refine ⟨min 1 (slope edge * cap + shift edge), slope edge * rise + shift edge,
          fun point => ?_⟩
        rw [walkMap_concat, hT, hmap, mul_min_of_nonneg _ _ (hslope edge), ← min_add_add_right,
          walkProd_concat, min_assoc]
        congr 2
        ring
  refine eq_leastLaxMajorant_of_bellman_eq_of_isSimpleCycle_holonomy hmono
    (fun base cycle hsimple point other hfixed hprefixed => ?_) hfamily
  obtain ⟨cap, rise, hmap⟩ := hwalk cycle
  have hlt := hprod base cycle hsimple
  have hpoint : min cap (walkProd slope cycle * (point : ℝ) + rise) = (point : ℝ) :=
    (hmap point).symm.trans (congrArg Subtype.val hfixed)
  have hother : min cap (walkProd slope cycle * (other : ℝ) + rise) ≤ (other : ℝ) :=
    (hmap other).symm.trans_le hprefixed
  change (point : ℝ) ≤ other
  by_contra hnot
  have hcap : (point : ℝ) ≤ cap := hpoint.symm.trans_le (min_le_left _ _)
  have hline : (point : ℝ) ≤ walkProd slope cycle * (point : ℝ) + rise :=
    hpoint.symm.trans_le (min_le_right _ _)
  rcases le_total cap (walkProd slope cycle * other + rise) with hle | hle
  · rw [min_eq_left hle] at hother
    exact hnot (hcap.trans hother)
  · rw [min_eq_right hle] at hother
    nlinarith [not_le.1 hnot]

end Transport

/-! ### Translations -/

/-- **Tight closed walks of translations have weight zero.**  If every edge of a closed walk is
tight at a family of the translation transport, the weights along the walk sum to zero: for
weights without positive closed walks, the tight closed walks are the critical ones. -/
theorem walkSum_eq_zero_of_forall_isTightAt {V E A : Type*} {G : EdgeGraph V E} [AddMonoid A]
    [IsLeftCancelAdd A] {weight : E → A} {family : V → A} {base : V} (cycle : G.Walk base base)
    (hcycle : ∀ edge ∈ cycle.edges, (translationTransport G weight).IsTightAt family edge) :
    walkSum weight cycle = 0 := by
  have hfixed := Transport.walkMap_eq_of_forall_isTightAt cycle hcycle
  rw [walkMap_translationTransport] at hfixed
  exact add_eq_left.1 hfixed

namespace AdditiveTransport

/-- The edges from leaf `n` to the center of an infinite star have weight `n`. The potential
with leaf values `-n` and center value zero realizes every edge with equality. -/
theorem exists_potential_and_unbounded_incomingWeights :
    ∃ (G : EdgeGraph (Option ℕ) ℕ) (w : ℕ → ℝ),
      (∃ φ, IsPotential G w φ) ∧ ¬ BddAbove (incomingWeights G w none) := by
  let G : EdgeGraph (Option ℕ) ℕ := ⟨some, fun _ => none⟩
  refine ⟨G, Nat.cast, ⟨fun v => v.elim 0 (fun n => -(n : ℝ)), fun e => ?_⟩, ?_⟩
  · change -(e : ℝ) + e ≤ 0
    simp
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact hn.not_ge (hb ⟨some n, .singleton n, by simp⟩)

/-- Parallel edges of weight `n` between two distinct vertices have no nonempty closed walk
and admit no real potential. -/
theorem exists_acyclic_not_exists_isPotential :
    ∃ (G : EdgeGraph Bool ℕ) (w : ℕ → ℝ),
      (∀ v (c : G.Walk v v), c.length = 0) ∧ ¬ ∃ φ, IsPotential G w φ := by
  let G : EdgeGraph Bool ℕ := ⟨fun _ => false, fun _ => true⟩
  refine ⟨G, Nat.cast, fun v c => ?_, ?_⟩
  · by_contra hn
    obtain ⟨e, _, hstart, _⟩ :=
      c.reverse.exists_last_edge (by simpa using Nat.pos_of_ne_zero hn)
    obtain ⟨f, _, hend, _⟩ := c.exists_last_edge (Nat.pos_of_ne_zero hn)
    exact Bool.false_ne_true (hstart.trans hend.symm)
  · rintro ⟨φ, hφ⟩
    obtain ⟨⟨b, hb⟩, _⟩ :=
      (exists_isPotential_iff_bddAbove_edgeWeights_and_closedWalk_nonpos _).mp ⟨φ, hφ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact hn.not_ge (hb (Set.mem_range_self n))

end AdditiveTransport

end Maths
