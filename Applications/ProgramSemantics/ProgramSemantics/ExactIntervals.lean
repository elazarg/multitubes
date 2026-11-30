/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius
public import Maths.Networks.MinMaxDuality
public import Maths.Recursion.LivenessRounds

/-!
# Exact interval analysis by liveness rounds on a doubled network

A program has points `P`, edges `E` between them, variables `X`, an entry point, an interval
`[lo x, hi x] ⊆ [0, ∞]` for every variable at the entry, and a statement on every edge
(`ProgramSemantics.ExactIntervals.Statement`): `skip`, an update `x := T(y)` with `T`
nondecreasing or nonincreasing on `[0, ∞]`, or a guard `assume L ≤ x ≤ K`.

**Abstract values.**  An abstract value at a point records whether the point is reached, the
upper end `u x` of the interval of every variable, and the reciprocal `l⁻¹` of its lower end
(`ProgramSemantics.ExactIntervals.Box`).  The interval `[l, u]` lies in `[l', u']` exactly when
`u ≤ u'` and `l⁻¹ ≤ l'⁻¹`, so inclusion is the product order and the hull is the coordinatewise
join.  The transfer function of a statement (`ProgramSemantics.ExactIntervals.transfer`) sends
an interval through a nondecreasing update end by end, `[T l, T u]`, through a nonincreasing one
crosswise, `[T u, T l]`, and through a guard to the meet `[max l L, min u K]` when the meet is
nonempty and to `⊥` otherwise.  The interval equations `X_q = I_q ⊔ ⨆_{e : p → q} f_e (X_p)`
(`ProgramSemantics.ExactIntervals.Program.equations`) have a least solution `X*`, the
classical interval analysis of the program.

**The doubled network.**  Fix a set `S` of enabled guards.  The doubled network
(`ProgramSemantics.ExactIntervals.Program.network`) has a vertex `(p, x, s)` for every point,
variable and *sheet* `s`: the upper sheet `true` carries upper ends, the reciprocal sheet
`false` the reciprocals of lower ends.  An edge `e` of the program gives one network edge into
every `(target e, x, s)`.  It reads the point `source e` at the variable and sheet the statement
reads (`ProgramSemantics.ExactIntervals.readFrom`): a nonincreasing update crosses the sheets.
It carries the corresponding map (`ProgramSemantics.ExactIntervals.netMap`): `T` or
`r ↦ (T r⁻¹)⁻¹` for a nondecreasing update, `r ↦ T r⁻¹` or `u ↦ (T u)⁻¹` for a nonincreasing
one, and the clamp `y ↦ min K (max L y)` or `r ↦ min L⁻¹ (max K⁻¹ r)` for a guard.  The edges
are enabled when they leave a point reached from the entry through unguarded and enabled edges
and are unguarded or enabled; disabled edges carry the constant `0`.  The solution of `S`
(`ProgramSemantics.ExactIntervals.Program.solve`) reads the least lax majorant of the network
above the entry intervals off the reached points, and is `⊥` elsewhere.

**Exactness.**  Starting from no enabled guard, each round enables the guards live at the
solution of the previous one.  After as many rounds as there are guards, the solution is `X*`
(`ProgramSemantics.ExactIntervals.Program.solve_rounds_eq_lfp`).  Through the abstract rounds of
`Maths.Recursion.LivenessRounds` this rests on one identity: at a reached point, on an unguarded
edge or a guard live there, the network edges compute the interval image end by end
(`ProgramSemantics.ExactIntervals.sheet_transfer`), so the transfer function is the network
edge map on live edges.  The solution of a set containing every guard live at it is then a
pre-fixed point of the equations, and the upper and reciprocal lower ends of `X*` form a lax
section of the network of any set of guards live at `X*`.  Only monotonicity of the updates is
used.

**Two networks without nonincreasing updates.**  When no update is nonincreasing, no network edge
crosses the sheets, and the two ends obey separate systems.  The *upper network*
(`ProgramSemantics.ExactIntervals.Program.upperNetwork`) is max-coupled, with the nondecreasing
updates and the clamps of the guards on its edges and the upper ends of the entry intervals as
floors; its least lax majorant gives the upper ends `U_S`.  The *lower network*
(`ProgramSemantics.ExactIntervals.Program.lowerNetwork`) carries the same maps, min-coupled, with
the lower ends of the entry intervals as upper data; its greatest oplax section below them, the
least lax majorant of its order dual, gives the lower ends `D_S`
(`ProgramSemantics.ExactIntervals.Program.lowerEnds`,
`ProgramSemantics.ExactIntervals.Program.le_lowerEnds`).  If every guard has `L ≤ K`, the upper
sheet of the doubled network carries `U_S` and the reciprocal sheet `D_S⁻¹`
(`ProgramSemantics.ExactIntervals.Program.ends_eq_of_isAnti_eq_false`): the reciprocal sheet
conjugates the lower network by `y ↦ y⁻¹`, since `(min K (max L r⁻¹))⁻¹ = min L⁻¹ (max K⁻¹ r)`
(`ProgramSemantics.ExactIntervals.inv_clamp_inv`).  So the doubled network gives the abstract value
of the two networks (`ProgramSemantics.ExactIntervals.Program.solve_eq_solveTwo`), and the rounds
on the two networks compute `X*` (`ProgramSemantics.ExactIntervals.Program.solveTwo_rounds_eq_lfp`).

**Möbius programs.**  Let every nondecreasing update be the extension of a nonnegative Möbius
matrix with rational entries, every nonincreasing update `T y = (a y + b) / (c y + d)` be
`y ↦ T' y⁻¹` for the extension `T'` of the rational matrix `!![b, a; d, c]` with `b > 0`, and
guard bounds and entry intervals be rational or `∞`
(`ProgramSemantics.ExactIntervals.Program.IsRationalMobius`).  Then every network edge map is a
clamped Möbius map with rational data
(`ProgramSemantics.ExactIntervals.Program.exists_clampedMobius_edgeMap`): on the reciprocal sheet
a nondecreasing update carries the reversed matrix, or a constant, and a nonincreasing one the
reversed matrix of `T'`.  So every end of every interval of `X*` is `∞` or `p + q √r` with
`p, q, r` rational (`ProgramSemantics.ExactIntervals.Program.lfp_eq_top_or`).

## Main definitions

* `ProgramSemantics.ExactIntervals.Statement`: statements of interval programs.
* `ProgramSemantics.ExactIntervals.Box`: abstract values.
* `ProgramSemantics.ExactIntervals.transfer`: transfer functions.
* `ProgramSemantics.ExactIntervals.Program.equations`: the interval equations.
* `ProgramSemantics.ExactIntervals.Program.network`: the doubled network of a set of guards.
* `ProgramSemantics.ExactIntervals.Program.solve`: the abstract value it gives.
* `ProgramSemantics.ExactIntervals.Program.live`: the guards live at an abstract value.
* `ProgramSemantics.ExactIntervals.Program.upperNetwork`,
  `ProgramSemantics.ExactIntervals.Program.lowerNetwork`: the two networks of a program without
  nonincreasing updates.
* `ProgramSemantics.ExactIntervals.Program.upperEnds`,
  `ProgramSemantics.ExactIntervals.Program.lowerEnds`, and
  `ProgramSemantics.ExactIntervals.Program.solveTwo`: their least lax majorant, greatest oplax
  section, and the abstract value they give.
* `ProgramSemantics.ExactIntervals.Program.IsRationalMobius`: programs with rational Möbius data.

## Main results

* `ProgramSemantics.ExactIntervals.sheet_transfer`: on live edges the transfer function is the
  network edge map, end by end.
* `ProgramSemantics.ExactIntervals.Program.monotone_solve`: more enabled guards give a larger
  solution.
* `ProgramSemantics.ExactIntervals.Program.equations_solve_le`: a set of guards containing every
  guard live at its solution gives a pre-fixed point of the equations.
* `ProgramSemantics.ExactIntervals.Program.solve_le_lfp`: a set of guards live at the least
  solution gives a value below it.
* `ProgramSemantics.ExactIntervals.Program.solve_rounds_eq_lfp`: **exactness of the rounds**.
* `ProgramSemantics.ExactIntervals.Program.ends_eq_of_isAnti_eq_false` and
  `ProgramSemantics.ExactIntervals.Program.solve_eq_solveTwo`: **without nonincreasing updates the
  doubled network is the two networks** (Theorem D(4)).
* `ProgramSemantics.ExactIntervals.Program.solveTwo_rounds_eq_lfp`: the rounds on the two networks
  compute the least solution (Theorem L).
* `ProgramSemantics.ExactIntervals.Program.exists_clampedMobius_edgeMap`: the doubled network of a
  Möbius program is a clamped Möbius network.
* `ProgramSemantics.ExactIntervals.Program.lfp_eq_top_or`: **the bounds of a Möbius program are
  `p + q √r`**.

## Tags

interval analysis, abstract interpretation, widening, guard, liveness, least fixed point,
reciprocal, doubled network
-/

@[expose] public section

noncomputable section

namespace ProgramSemantics.ExactIntervals

open Maths Transport
open scoped ENNReal

universe uP uE uX

variable {X : Type uX}

/-- The clamp of `y` to the interval from `L` to `K`: `min K (max L y)`. -/
def clamp (L K y : ℝ≥0∞) : ℝ≥0∞ :=
  min K (max L y)

theorem monotone_clamp (L K : ℝ≥0∞) : Monotone (clamp L K) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

/-- A statement of an interval program on the variables `X`. -/
inductive Statement (X : Type uX) where
  /-- Do nothing. -/
  | skip
  /-- `x := T(y)` with `T` nondecreasing on `[0, ∞]`. -/
  | assign (x y : X) (T : ℝ≥0∞ → ℝ≥0∞) (hT : Monotone T)
  /-- `x := T(y)` with `T` nonincreasing on `[0, ∞]`. -/
  | assignAnti (x y : X) (T : ℝ≥0∞ → ℝ≥0∞) (hT : Antitone T)
  /-- `assume L ≤ x ≤ K`. -/
  | guard (x : X) (L K : ℝ≥0∞)

/-- Whether a statement is a guard. -/
def Statement.isGuard : Statement X → Bool
  | .guard _ _ _ => true
  | _ => false

/-- An abstract value at a program point: whether the point is reached, the upper ends of the
intervals of the variables, and the reciprocals of their lower ends. -/
abbrev Box (X : Type uX) := Prop × (X → ℝ≥0∞) × (X → ℝ≥0∞)

/-- The value of an abstract value on a sheet: the upper end on the upper sheet `true`, the
reciprocal of the lower end on the reciprocal sheet `false`. -/
def sheet (b : Box X) (x : X) : Bool → ℝ≥0∞
  | true => b.2.1 x
  | false => b.2.2 x

theorem sheet_mono {b b' : Box X} (h : b ≤ b') (x : X) (s : Bool) : sheet b x s ≤ sheet b' x s := by
  cases s
  · exact h.2.2 x
  · exact h.2.1 x

theorem le_of_sheet {b b' : Box X} (h1 : b.1 → b'.1) (h : ∀ x s, sheet b x s ≤ sheet b' x s) :
    b ≤ b' :=
  ⟨h1, fun x => h x true, fun x => h x false⟩

/-- A statement passes an abstract value when it is not a guard, or when it is a guard whose
interval meets the interval of its variable. -/
def Passes : Statement X → Box X → Prop
  | .guard x L K, b => max (b.2.2 x)⁻¹ L ≤ min (b.2.1 x) K
  | _, _ => True

theorem Passes.mono {st : Statement X} {b b' : Box X} (h : b ≤ b') (hp : Passes st b) :
    Passes st b' := by
  cases st with
  | guard x L K =>
      exact (max_le_max (ENNReal.inv_le_inv.2 (h.2.2 x)) le_rfl).trans
        (hp.trans (min_le_min (h.2.1 x) le_rfl))
  | _ => trivial

variable [DecidableEq X]

open scoped Classical in
/-- The transfer function of a statement.  A nondecreasing update sends the interval of its
source variable end by end, a nonincreasing one crosswise, and a guard meets the interval of its
variable with its own when they meet; an unreached point and a failing guard give `⊥`. -/
def transfer : Statement X → Box X → Box X
  | .skip, b => if b.1 then b else ⊥
  | .assign x y T _, b =>
      if b.1 then (True, Function.update b.2.1 x (T (b.2.1 y)),
        Function.update b.2.2 x (T (b.2.2 y)⁻¹)⁻¹) else ⊥
  | .assignAnti x y T _, b =>
      if b.1 then (True, Function.update b.2.1 x (T (b.2.2 y)⁻¹),
        Function.update b.2.2 x (T (b.2.1 y))⁻¹) else ⊥
  | .guard x L K, b =>
      if b.1 ∧ max (b.2.2 x)⁻¹ L ≤ min (b.2.1 x) K then
        (True, Function.update b.2.1 x (min (b.2.1 x) K),
          Function.update b.2.2 x (max (b.2.2 x)⁻¹ L)⁻¹) else ⊥

/-- The variable and sheet that the network edge of a statement into `(x, s)` reads. -/
def readFrom : Statement X → X → Bool → X × Bool
  | .assign x' y _ _, x, s => if x = x' then (y, s) else (x, s)
  | .assignAnti x' y _ _, x, s => if x = x' then (y, !s) else (x, s)
  | _, x, s => (x, s)

/-- The map of the network edge of a statement into `(x, s)`. -/
def netMap : Statement X → X → Bool → ℝ≥0∞ → ℝ≥0∞
  | .skip, _, _ => id
  | .assign x' _ T _, x, s =>
      if x = x' then (if s then T else fun r => (T r⁻¹)⁻¹) else id
  | .assignAnti x' _ T _, x, s =>
      if x = x' then (if s then fun r => T r⁻¹ else fun u => (T u)⁻¹) else id
  | .guard x' L K, x, s =>
      if x = x' then (if s then clamp L K else fun r => min L⁻¹ (max K⁻¹ r)) else id

theorem monotone_netMap (st : Statement X) (x : X) (s : Bool) : Monotone (netMap st x s) := by
  cases st with
  | skip => exact monotone_id
  | assign x' y T hT =>
      simp only [netMap]
      split_ifs
      · exact hT
      · exact fun _ _ h => ENNReal.inv_le_inv.2 (hT (ENNReal.inv_le_inv.2 h))
      · exact monotone_id
  | assignAnti x' y T hT =>
      simp only [netMap]
      split_ifs
      · exact fun _ _ h => hT (ENNReal.inv_le_inv.2 h)
      · exact fun _ _ h => ENNReal.inv_le_inv.2 (hT h)
      · exact monotone_id
  | guard x' L K =>
      simp only [netMap]
      split_ifs
      · exact monotone_clamp L K
      · exact fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
      · exact monotone_id

/-- A failing statement gives `⊥`. -/
theorem transfer_eq_bot {st : Statement X} {b : Box X} (h : ¬(b.1 ∧ Passes st b)) :
    transfer st b = ⊥ := by
  cases st with
  | guard x L K => exact ite_eq_right h
  | skip => exact ite_eq_right fun hb => h ⟨hb, trivial⟩
  | assign x y T hT => exact ite_eq_right fun hb => h ⟨hb, trivial⟩
  | assignAnti x y T hT => exact ite_eq_right fun hb => h ⟨hb, trivial⟩

/-- A passing statement at a reached point reaches its target. -/
theorem transfer_fst {st : Statement X} {b : Box X} (hb : b.1) (hp : Passes st b) :
    (transfer st b).1 := by
  cases st with
  | skip => simp [transfer, hb]
  | assign x y T hT => simp [transfer, hb]
  | assignAnti x y T hT => simp [transfer, hb]
  | guard x L K =>
      have hp' : max (b.2.2 x)⁻¹ L ≤ min (b.2.1 x) K := hp
      simp [transfer, hb, hp']

/-- **The network computes the transfer function on live edges.**  At a reached abstract value
that the statement passes, each end of the image is the network edge map applied to the end it
reads. -/
theorem sheet_transfer {st : Statement X} {b : Box X} (hb : b.1) (hp : Passes st b) (x : X)
    (s : Bool) :
    sheet (transfer st b) x s =
      netMap st x s (sheet b (readFrom st x s).1 (readFrom st x s).2) := by
  cases st with
  | skip => cases s <;> simp [transfer, hb, netMap, readFrom]
  | assign x' y T hT =>
      by_cases hx : x = x' <;> cases s <;>
        simp [transfer, hb, netMap, readFrom, sheet, hx]
  | assignAnti x' y T hT =>
      by_cases hx : x = x' <;> cases s <;>
        simp [transfer, hb, netMap, readFrom, sheet, hx]
  | guard x' L K =>
      have hp' : max (b.2.2 x')⁻¹ L ≤ min (b.2.1 x') K := hp
      have hLu : L ≤ b.2.1 x' := (le_max_right _ _).trans (hp'.trans (min_le_left _ _))
      have hlK : max L (b.2.2 x')⁻¹ ≤ K := (max_comm L _).le.trans (hp'.trans (min_le_right _ _))
      by_cases hx : x = x'
      · subst hx
        cases s
        · simp only [transfer, hb, hp', and_self, ↓reduceIte, sheet, Function.update_self, netMap,
            readFrom, Bool.false_eq_true]
          have hKρ : K⁻¹ ≤ b.2.2 x :=
            ENNReal.inv_le_iff_inv_le.1 ((le_max_right _ _).trans hlK)
          rw [max_eq_right hKρ]
          rcases le_total (b.2.2 x)⁻¹ L with h | h
          · rw [max_eq_right h, min_eq_left (by simpa using ENNReal.inv_le_inv.2 h)]
          · rw [max_eq_left h, inv_inv, min_eq_right (by simpa using ENNReal.inv_le_inv.2 h)]
        · simp only [transfer, hb, hp', and_self, ↓reduceIte, sheet, Function.update_self, netMap,
            readFrom, clamp]
          rw [max_eq_right hLu, min_comm]
      · cases s <;> simp [transfer, hb, hp', netMap, readFrom, sheet, hx]

/-- Transfer functions are monotone. -/
theorem transfer_mono (st : Statement X) : Monotone (transfer st) := by
  intro b b' h
  by_cases hb : b.1 ∧ Passes st b
  · have hb' : b'.1 ∧ Passes st b' := ⟨h.1 hb.1, hb.2.mono h⟩
    refine le_of_sheet (fun _ => transfer_fst hb'.1 hb'.2) fun x s => ?_
    rw [sheet_transfer hb.1 hb.2, sheet_transfer hb'.1 hb'.2]
    exact monotone_netMap st x s (sheet_mono h _ _)
  · rw [transfer_eq_bot hb]
    exact bot_le

/-! ### Statements without nonincreasing updates -/

/-- Whether a statement is a nonincreasing update. -/
def Statement.isAnti : Statement X → Bool
  | .assignAnti .. => true
  | _ => false

/-- The variable that the network edge of a statement into `x` reads. -/
def readVar (st : Statement X) (x : X) : X :=
  (readFrom st x true).1

/-- The map of the edge of the lower network of a statement into `x`: a nondecreasing update `T`
or the clamp `min K (max L ·)` of a guard on the variable it writes, the identity otherwise.  The
lower network is meant for statements other than nonincreasing updates. -/
def lowerMap : Statement X → X → ℝ≥0∞ → ℝ≥0∞
  | .assign x' _ T _, x => if x = x' then T else id
  | .guard x' L K, x => if x = x' then clamp L K else id
  | _, _ => id

theorem monotone_lowerMap (st : Statement X) (x : X) : Monotone (lowerMap st x) := by
  cases st with
  | assign x' y T hT =>
      simp only [lowerMap]
      split_ifs
      · exact hT
      · exact monotone_id
  | guard x' L K =>
      simp only [lowerMap]
      split_ifs
      · exact monotone_clamp L K
      · exact monotone_id
  | skip => exact monotone_id
  | assignAnti x' y T hT => exact monotone_id

/-- Without a nonincreasing update, an edge reads the sheet it writes. -/
theorem readFrom_eq_of_isAnti_eq_false {st : Statement X} (hst : st.isAnti = false) (x : X)
    (s : Bool) : readFrom st x s = (readVar st x, s) := by
  cases st with
  | assign x' y T hT =>
      by_cases hx : x = x' <;> simp [readFrom, readVar, hx]
  | assignAnti x' y T hT => simp [Statement.isAnti] at hst
  | skip => rfl
  | guard x' L K => rfl

/-- The reciprocal of the clamp of a reciprocal: `(min K (max L r⁻¹))⁻¹ = min L⁻¹ (max K⁻¹ r)`
for `L ≤ K`. -/
theorem inv_clamp_inv {L K : ℝ≥0∞} (hLK : L ≤ K) (r : ℝ≥0∞) :
    (clamp L K r⁻¹)⁻¹ = min L⁻¹ (max K⁻¹ r) := by
  have hKL : K⁻¹ ≤ L⁻¹ := ENNReal.inv_le_inv.2 hLK
  unfold clamp
  rcases le_total r⁻¹ L with h | h
  · have hr : L⁻¹ ≤ r := ENNReal.inv_le_iff_inv_le.2 h
    rw [max_eq_left h, min_eq_right hLK, max_eq_right (hKL.trans hr), min_eq_left hr]
  · rcases le_total r⁻¹ K with h' | h'
    · have hr : r ≤ L⁻¹ := ENNReal.le_inv_iff_le_inv.1 h
      have hr' : K⁻¹ ≤ r := ENNReal.inv_le_iff_inv_le.2 h'
      rw [max_eq_right h, min_eq_right h', inv_inv, max_eq_right hr', min_eq_right hr]
    · have hr : r ≤ K⁻¹ := ENNReal.le_inv_iff_le_inv.1 h'
      rw [max_eq_right h, min_eq_left h', max_eq_left hr, min_eq_right hKL]

/-- **The reciprocal sheet conjugates the lower map.**  Without a nonincreasing update, and for a
guard with `L ≤ K`, the map of the reciprocal sheet is `r ↦ (E r⁻¹)⁻¹` for the lower map `E`. -/
theorem netMap_false_eq {st : Statement X} (hst : st.isAnti = false)
    (hguard : ∀ x L K, st = .guard x L K → L ≤ K) (x : X) (r : ℝ≥0∞) :
    netMap st x false r = (lowerMap st x r⁻¹)⁻¹ := by
  cases st with
  | assign x' y T hT =>
      by_cases hx : x = x' <;> simp [netMap, lowerMap, hx]
  | assignAnti x' y T hT => simp [Statement.isAnti] at hst
  | skip => simp [netMap, lowerMap]
  | guard x' L K =>
      by_cases hx : x = x'
      · simp only [netMap, lowerMap, hx, ↓reduceIte, Bool.false_eq_true]
        exact (inv_clamp_inv (hguard x' L K rfl) r).symm
      · simp [netMap, lowerMap, hx]

/-- The map of the upper sheet is the upper map: the update or the clamp of the guard. -/
theorem netMap_true_eq_lowerMap {st : Statement X} (hst : st.isAnti = false) (x : X) :
    netMap st x true = lowerMap st x := by
  cases st with
  | assign x' y T hT => by_cases hx : x = x' <;> simp [netMap, lowerMap, hx]
  | assignAnti x' y T hT => simp [Statement.isAnti] at hst
  | skip => rfl
  | guard x' L K => by_cases hx : x = x' <;> simp [netMap, lowerMap, hx]

/-- An interval program: a control-flow graph with an entry point, a statement on every edge,
and the interval `[lo x, hi x]` of every variable at the entry. -/
structure Program (P : Type uP) (E : Type uE) (X : Type uX) where
  /-- The control-flow graph. -/
  graph : EdgeGraph P E
  /-- The entry point. -/
  entry : P
  /-- The statement on each edge. -/
  statement : E → Statement X
  /-- The lower ends of the entry intervals. -/
  lo : X → ℝ≥0∞
  /-- The upper ends of the entry intervals. -/
  hi : X → ℝ≥0∞

namespace Program

variable {P : Type uP} {E : Type uE} (prog : Program P E X)

open scoped Classical in
/-- The initial abstract value: the entry intervals at the entry point, `⊥` elsewhere. -/
def initial (p : P) : Box X :=
  if p = prog.entry then (True, prog.hi, fun x => (prog.lo x)⁻¹) else ⊥

/-- The interval equations `X_q = I_q ⊔ ⨆_{e : p → q} f_e (X_p)`. -/
def equations : (P → Box X) →o (P → Box X) where
  toFun A q := prog.initial q ⊔
    ⨆ (e : E) (_ : prog.graph.target e = q), transfer (prog.statement e) (A (prog.graph.source e))
  monotone' := fun _ _ h _ =>
    sup_le_sup le_rfl (iSup₂_mono fun _ _ => transfer_mono _ (h _))

/-- The guard edges of the program. -/
abbrev Guard := {e : E // (prog.statement e).isGuard = true}

/-- An edge passes a set of enabled guards when it is unguarded or enabled. -/
def Allowed (S : Finset prog.Guard) (e : E) : Prop :=
  (prog.statement e).isGuard = false ∨ ∃ h : (prog.statement e).isGuard = true, ⟨e, h⟩ ∈ S

/-- The points reached from the entry through unguarded edges and enabled guards. -/
inductive Reached (S : Finset prog.Guard) : P → Prop
  /-- The entry is reached. -/
  | entry : Reached S prog.entry
  /-- An allowed edge from a reached point reaches its target. -/
  | step {e : E} : Reached S (prog.graph.source e) → prog.Allowed S e →
      Reached S (prog.graph.target e)

omit [DecidableEq X] in
theorem Allowed.mono {S S' : Finset prog.Guard} (h : S ⊆ S') {e : E} (he : prog.Allowed S e) :
    prog.Allowed S' e := by
  rcases he with he | ⟨hg, hS⟩
  · exact Or.inl he
  · exact Or.inr ⟨hg, h hS⟩

omit [DecidableEq X] in
theorem Reached.mono {S S' : Finset prog.Guard} (h : S ⊆ S') {p : P} (hp : prog.Reached S p) :
    prog.Reached S' p := by
  induction hp with
  | entry => exact .entry
  | step _ he ih => exact .step ih (he.mono prog h)

/-- The graph of the doubled network: a vertex for every point, variable and sheet, and an edge
from the point, variable and sheet that the statement of an edge reads into every variable and
sheet at its target. -/
def netGraph : EdgeGraph (P × X × Bool) (E × X × Bool) where
  source n := (prog.graph.source n.1, readFrom (prog.statement n.1) n.2.1 n.2.2)
  target n := (prog.graph.target n.1, n.2.1, n.2.2)

open scoped Classical in
/-- The doubled network of a set of enabled guards.  A network edge carries the map of its
statement when its program edge starts at a reached point and is allowed, and the constant `0`
otherwise. -/
def network (S : Finset prog.Guard) : Transport prog.netGraph fun _ => ℝ≥0∞ where
  edgeMap n :=
    if prog.Reached S (prog.graph.source n.1) ∧ prog.Allowed S n.1 then
      netMap (prog.statement n.1) n.2.1 n.2.2
    else fun _ => 0

open scoped Classical in
theorem network_edgeMap (S : Finset prog.Guard) (n : E × X × Bool) :
    (prog.network S).edgeMap n =
      if prog.Reached S (prog.graph.source n.1) ∧ prog.Allowed S n.1 then
        netMap (prog.statement n.1) n.2.1 n.2.2
      else fun _ => 0 :=
  rfl

theorem isMonotone_network (S : Finset prog.Guard) : (prog.network S).IsMonotone := by
  intro n
  rw [network_edgeMap]
  split_ifs
  · exact monotone_netMap _ _ _
  · exact monotone_const

open scoped Classical in
/-- The floors of the doubled network: the upper ends of the entry intervals on the upper sheet
and the reciprocals of their lower ends on the reciprocal sheet, at the entry. -/
def floors (v : P × X × Bool) : ℝ≥0∞ :=
  if v.1 = prog.entry then (if v.2.2 then prog.hi v.2.1 else (prog.lo v.2.1)⁻¹) else 0

/-- The least lax majorant of the doubled network above its floors. -/
def ends (S : Finset prog.Guard) : P × X × Bool → ℝ≥0∞ :=
  (prog.network S).leastLaxMajorant prog.floors

open scoped Classical in
/-- The abstract value given by a set of enabled guards: the ends of the doubled network at the
reached points, `⊥` elsewhere. -/
def solve (S : Finset prog.Guard) (p : P) : Box X :=
  if prog.Reached S p then
    (True, fun x => prog.ends S (p, x, true), fun x => prog.ends S (p, x, false))
  else ⊥

theorem sheet_solve {S : Finset prog.Guard} {p : P} (hp : prog.Reached S p) (x : X) (s : Bool) :
    sheet (prog.solve S p) x s = prog.ends S (p, x, s) := by
  cases s <;> simp [solve, hp, sheet]

variable [Fintype E]

open scoped Classical in
/-- The guards live at a family of abstract values: their source is reached and their interval
meets that of their variable. -/
def live (A : P → Box X) : Finset prog.Guard :=
  Finset.univ.filter fun g =>
    (A (prog.graph.source g.1)).1 ∧ Passes (prog.statement g.1) (A (prog.graph.source g.1))

omit [DecidableEq X] in
theorem monotone_live : Monotone prog.live := by
  intro A A' h g hg
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact ⟨(h _).1 hg.1, hg.2.mono (h _)⟩

omit [Fintype E] in
/-- **More guards, larger solutions.** -/
theorem monotone_solve : Monotone prog.solve := by
  intro S S' h p
  by_cases hp : prog.Reached S p
  · have hp' := hp.mono prog h
    have hends : prog.ends S ≤ prog.ends S' := by
      refine leastLaxMajorant_le (le_leastLaxMajorant _) fun n => ?_
      refine le_trans ?_ ((isLaxSection_leastLaxMajorant (prog.isMonotone_network S') _) n)
      rw [network_edgeMap, network_edgeMap]
      by_cases hn : prog.Reached S (prog.graph.source n.1) ∧ prog.Allowed S n.1
      · rw [ite_eq_left hn, ite_eq_left ⟨hn.1.mono prog h, hn.2.mono prog h⟩]
        exact le_rfl
      · rw [ite_eq_right hn]
        exact zero_le
    refine le_of_sheet (fun _ => by simp [solve, hp']) fun x s => ?_
    rw [prog.sheet_solve hp, prog.sheet_solve hp']
    exact hends _
  · simp [solve, hp]

omit [Fintype E] in
/-- The ends are a lax section of the network above the floors. -/
theorem ends_isLaxSection (S : Finset prog.Guard) : (prog.network S).IsLaxSection (prog.ends S) :=
  isLaxSection_leastLaxMajorant (prog.isMonotone_network S) _

/-- **Solutions closed under liveness are pre-fixed points.**  If every guard live at the
solution of `S` is enabled, the solution is a pre-fixed point of the interval equations. -/
theorem equations_solve_le {S : Finset prog.Guard}
    (hS : prog.live (prog.solve S) ⊆ S) : prog.equations (prog.solve S) ≤ prog.solve S := by
  intro q
  refine sup_le ?_ (iSup₂_le fun e he => ?_)
  · unfold initial
    split_ifs with hq
    · subst hq
      refine le_of_sheet (fun _ => by simp [solve, Reached.entry]) fun x s => ?_
      rw [prog.sheet_solve .entry]
      refine le_trans ?_ (le_leastLaxMajorant prog.floors (prog.entry, x, s))
      cases s <;> simp [sheet, floors]
    · exact bot_le
  · subst he
    set p := prog.graph.source e
    by_cases hpass : (prog.solve S p).1 ∧ Passes (prog.statement e) (prog.solve S p)
    · have hp : prog.Reached S p := by
        by_contra hp
        simp [solve, hp] at hpass
      have hallow : prog.Allowed S e := by
        cases hg : (prog.statement e).isGuard
        · exact Or.inl hg
        · refine Or.inr ⟨hg, hS ?_⟩
          simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hpass
      have hq : prog.Reached S (prog.graph.target e) := .step hp hallow
      refine le_of_sheet (fun _ => by simp [solve, hq]) fun x s => ?_
      rw [sheet_transfer hpass.1 hpass.2, prog.sheet_solve hp, prog.sheet_solve hq]
      have hlax := prog.ends_isLaxSection S (e, x, s)
      have hmap : (prog.network S).edgeMap (e, x, s) =
          netMap (prog.statement e) x s := by
        rw [network_edgeMap]
        exact ite_eq_left ⟨hp, hallow⟩
      rw [hmap] at hlax
      exact hlax
    · rw [transfer_eq_bot hpass]
      exact bot_le

/-- **Solutions of live guards lie below the least solution.**  If every enabled guard is live
at the least solution of the interval equations, the solution of `S` lies below it. -/
theorem solve_le_lfp {S : Finset prog.Guard}
    (hS : S ⊆ prog.live (OrderHom.lfp prog.equations)) :
    prog.solve S ≤ OrderHom.lfp prog.equations := by
  set A := OrderHom.lfp prog.equations
  have hfix : prog.equations A = A := OrderHom.map_lfp _
  have hinit : prog.initial prog.entry ≤ A prog.entry :=
    le_sup_left.trans (le_of_eq (congrFun hfix prog.entry))
  have hedge : ∀ e : E, transfer (prog.statement e) (A (prog.graph.source e)) ≤
      A (prog.graph.target e) := fun e =>
    (le_iSup₂_of_le (f := fun (e' : E) (_ : prog.graph.target e' = prog.graph.target e) =>
      transfer (prog.statement e') (A (prog.graph.source e'))) e rfl le_rfl).trans
      (le_sup_right.trans (le_of_eq (congrFun hfix _)))
  have hpassA : ∀ e, prog.Allowed S e → (A (prog.graph.source e)).1 →
      Passes (prog.statement e) (A (prog.graph.source e)) := by
    intro e he hreach
    rcases he with he | ⟨hg, hmem⟩
    · cases hst : prog.statement e <;> simp_all [Statement.isGuard, Passes]
    · have := hS hmem
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2
  have hreached : ∀ p, prog.Reached S p → (A p).1 := by
    intro p hp
    induction hp with
    | entry =>
        have := hinit.1
        simp [initial] at this
        exact this
    | step _ he ih => exact (hedge _).1 (transfer_fst ih (hpassA _ he ih))
  have hends : prog.ends S ≤ fun v => sheet (A v.1) v.2.1 v.2.2 := by
    refine leastLaxMajorant_le (fun v => ?_) fun n => ?_
    · unfold floors
      split_ifs with hv hs
      · rw [hv]
        have := hinit.2.1 v.2.1
        simpa [initial, sheet, hs] using this
      · rw [hv]
        have := hinit.2.2 v.2.1
        simpa [initial, sheet, hs] using this
      · exact zero_le
    · rw [network_edgeMap]
      split_ifs with hn
      · have hr := hreached _ hn.1
        have hp := hpassA _ hn.2 hr
        have h := sheet_mono (hedge n.1) n.2.1 n.2.2
        rw [sheet_transfer hr hp] at h
        exact h
      · exact zero_le
  intro p
  by_cases hp : prog.Reached S p
  · refine le_of_sheet (fun _ => hreached p hp) fun x s => ?_
    rw [prog.sheet_solve hp]
    exact hends (p, x, s)
  · simp [solve, hp]

/-- **Exactness of the rounds.**  Start with no guard enabled, and at each round enable the
guards live at the solution of the previous round.  After as many rounds as there are guards,
the solution of the doubled network is the least solution of the interval equations. -/
theorem solve_rounds_eq_lfp :
    prog.solve (LivenessRounds.rounds prog.solve prog.live (Fintype.card prog.Guard)) =
      OrderHom.lfp prog.equations :=
  LivenessRounds.solve_rounds_card_eq_lfp prog.equations prog.monotone_solve prog.monotone_live
    (fun _ hS => prog.equations_solve_le hS) (fun _ hS => prog.solve_le_lfp hS)

/-! ### Two separate networks without nonincreasing updates -/

/-- The graph of the upper and the lower network: a vertex for every point and variable, and an
edge from the point and variable that the statement of an edge reads into every variable at its
target. -/
def halfGraph : EdgeGraph (P × X) (E × X) where
  source n := (prog.graph.source n.1, readVar (prog.statement n.1) n.2)
  target n := (prog.graph.target n.1, n.2)

open scoped Classical in
/-- The upper network of a set of enabled guards, max-coupled: a nondecreasing update `T` or the
clamp of a guard on the variable it writes.  Disabled edges carry the constant `0`. -/
def upperNetwork (S : Finset prog.Guard) : Transport prog.halfGraph fun _ => ℝ≥0∞ where
  edgeMap n :=
    if prog.Reached S (prog.graph.source n.1) ∧ prog.Allowed S n.1 then
      lowerMap (prog.statement n.1) n.2
    else fun _ => 0

open scoped Classical in
/-- The lower network of a set of enabled guards, min-coupled, with the same maps.  Disabled edges
carry the constant `∞`. -/
def lowerNetwork (S : Finset prog.Guard) : Transport prog.halfGraph fun _ => ℝ≥0∞ where
  edgeMap n :=
    if prog.Reached S (prog.graph.source n.1) ∧ prog.Allowed S n.1 then
      lowerMap (prog.statement n.1) n.2
    else fun _ => ⊤

omit [Fintype E] in
theorem isMonotone_upperNetwork (S : Finset prog.Guard) : (prog.upperNetwork S).IsMonotone := by
  intro n
  simp only [upperNetwork]
  split_ifs
  · exact monotone_lowerMap _ _
  · exact monotone_const

omit [Fintype E] in
theorem isMonotone_lowerNetwork (S : Finset prog.Guard) : (prog.lowerNetwork S).IsMonotone := by
  intro n
  simp only [lowerNetwork]
  split_ifs
  · exact monotone_lowerMap _ _
  · exact monotone_const

open scoped Classical in
/-- The floors of the upper network: the upper ends of the entry intervals at the entry. -/
def upperFloors (v : P × X) : ℝ≥0∞ :=
  if v.1 = prog.entry then prog.hi v.2 else 0

open scoped Classical in
/-- The upper data of the lower network: the lower ends of the entry intervals at the entry, and
`∞` elsewhere. -/
def lowerData (v : P × X) : ℝ≥0∞ :=
  if v.1 = prog.entry then prog.lo v.2 else ⊤

/-- The upper ends `U_S`: the least lax majorant of the upper network above its floors. -/
def upperEnds (S : Finset prog.Guard) : P × X → ℝ≥0∞ :=
  (prog.upperNetwork S).leastLaxMajorant prog.upperFloors

/-- The lower ends `D_S`: the greatest oplax section of the lower network below its upper data,
the least lax majorant of its order dual. -/
def lowerEnds (S : Finset prog.Guard) (v : P × X) : ℝ≥0∞ :=
  OrderDual.ofDual ((prog.lowerNetwork S).orderDual.leastLaxMajorant
    (fun w => OrderDual.toDual (prog.lowerData w)) v)

omit [Fintype E] in
/-- The lower ends lie below the upper data. -/
theorem lowerEnds_le_lowerData (S : Finset prog.Guard) (v : P × X) :
    prog.lowerEnds S v ≤ prog.lowerData v :=
  le_leastLaxMajorant (T := (prog.lowerNetwork S).orderDual)
    (fun w => OrderDual.toDual (prog.lowerData w)) v

omit [Fintype E] in
/-- The lower ends are an oplax section of the lower network. -/
theorem isOplaxSection_lowerEnds (S : Finset prog.Guard) :
    (prog.lowerNetwork S).IsOplaxSection (prog.lowerEnds S) := fun n =>
  isLaxSection_leastLaxMajorant (prog.isMonotone_lowerNetwork S).orderDual _ n

omit [Fintype E] in
/-- **The lower ends are the greatest oplax section below the upper data.** -/
theorem le_lowerEnds (S : Finset prog.Guard) {family : P × X → ℝ≥0∞}
    (hdata : family ≤ prog.lowerData) (hfamily : (prog.lowerNetwork S).IsOplaxSection family) :
    family ≤ prog.lowerEnds S := fun v =>
  leastLaxMajorant_le (T := (prog.lowerNetwork S).orderDual)
    (family := fun w => OrderDual.toDual (family w)) (fun w => hdata w) (fun n => hfamily n) v

open scoped Classical in
/-- The abstract value `Φ(S)` of the two networks: the lower and upper ends at the reached
points, `⊥` elsewhere. -/
def solveTwo (S : Finset prog.Guard) (p : P) : Box X :=
  if prog.Reached S p then
    (True, fun x => prog.upperEnds S (p, x), fun x => (prog.lowerEnds S (p, x))⁻¹)
  else ⊥

omit [Fintype E] in
/-- **Without nonincreasing updates the doubled network separates.**  If no statement is a
nonincreasing update and every guard has `L ≤ K`, the upper sheet of the doubled network carries
the upper ends of the upper network and the reciprocal sheet the reciprocals of the lower ends of
the lower network: `U(p, x) = U_S(p, x)` and `R(p, x) = D_S(p, x)⁻¹`. -/
theorem ends_eq_of_isAnti_eq_false (hanti : ∀ e, (prog.statement e).isAnti = false)
    (hguard : ∀ e x L K, prog.statement e = .guard x L K → L ≤ K) (S : Finset prog.Guard)
    (p : P) (x : X) :
    prog.ends S (p, x, true) = prog.upperEnds S (p, x) ∧
      prog.ends S (p, x, false) = (prog.lowerEnds S (p, x))⁻¹ := by
  have hread := fun e x s => readFrom_eq_of_isAnti_eq_false (hanti e) x s
  have hfalse := fun e => netMap_false_eq (hanti e) (hguard e)
  have htrue := fun e => netMap_true_eq_lowerMap (hanti e)
  have hlax := prog.ends_isLaxSection S
  set F : P × X × Bool → ℝ≥0∞ := fun v =>
    if v.2.2 then prog.upperEnds S (v.1, v.2.1) else (prog.lowerEnds S (v.1, v.2.1))⁻¹ with hF
  -- the doubled network lies below the two networks
  have hle : prog.ends S ≤ F := by
    refine leastLaxMajorant_le (fun v => ?_) fun n => ?_
    · obtain ⟨q, y, s⟩ := v
      simp only [floors, hF]
      by_cases hq : q = prog.entry
      · subst hq
        cases s
        · simp only [↓reduceIte, Bool.false_eq_true]
          exact ENNReal.inv_le_inv.2 ((prog.lowerEnds_le_lowerData S _).trans (by
            simp [lowerData]))
        · simp only [↓reduceIte]
          exact (le_of_eq (by simp [upperFloors])).trans
            (le_leastLaxMajorant prog.upperFloors (prog.entry, y))
      · simp [hq]
    · obtain ⟨e, y, s⟩ := n
      change (prog.network S).edgeMap (e, y, s)
          (F (prog.graph.source e, readFrom (prog.statement e) y s)) ≤ F (prog.graph.target e, y, s)
      rw [hread e y s, network_edgeMap]
      split_ifs with hen
      · cases s
        · simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [hfalse e y, inv_inv]
          refine ENNReal.inv_le_inv.2 ?_
          have := prog.isOplaxSection_lowerEnds S (e, y)
          simp only [lowerNetwork, ite_eq_left hen] at this
          exact this
        · simp only [hF, ↓reduceIte]
          rw [htrue e y]
          have := isLaxSection_leastLaxMajorant (prog.isMonotone_upperNetwork S)
            prog.upperFloors (e, y)
          simp only [upperNetwork, ite_eq_left hen] at this
          exact this
      · exact zero_le
  -- the upper sheet lies above the upper network
  have hup : prog.upperEnds S ≤ fun v => prog.ends S (v.1, v.2, true) := by
    refine leastLaxMajorant_le (fun v => ?_) fun n => ?_
    · refine le_trans ?_ (le_leastLaxMajorant prog.floors (v.1, v.2, true))
      simp only [upperFloors, floors]
      split_ifs <;> simp
    · obtain ⟨e, y⟩ := n
      have := hlax (e, y, true)
      change (prog.network S).edgeMap (e, y, true)
          (prog.ends S (prog.graph.source e, readFrom (prog.statement e) y true)) ≤ _ at this
      rw [hread e y true, network_edgeMap] at this
      change (prog.upperNetwork S).edgeMap (e, y)
          (prog.ends S (prog.graph.source e, readVar (prog.statement e) y, true)) ≤ _
      simp only [upperNetwork]
      split_ifs with hen
      · rw [ite_eq_left hen, htrue e y] at this
        exact this
      · exact zero_le
  -- the reciprocal sheet lies above the reciprocal of the lower network
  have hdown : (fun v => (prog.ends S (v.1, v.2, false))⁻¹) ≤ prog.lowerEnds S := by
    refine prog.le_lowerEnds S (fun v => ?_) fun n => ?_
    · simp only [lowerData]
      split_ifs with hq
      · refine ENNReal.inv_le_iff_inv_le.2 ((le_of_eq ?_).trans
          (le_leastLaxMajorant prog.floors (v.1, v.2, false)))
        simp [floors, hq]
      · exact le_top
    · obtain ⟨e, y⟩ := n
      have := hlax (e, y, false)
      change (prog.network S).edgeMap (e, y, false)
          (prog.ends S (prog.graph.source e, readFrom (prog.statement e) y false)) ≤ _ at this
      rw [hread e y false, network_edgeMap] at this
      change (prog.ends S (prog.graph.target e, y, false))⁻¹ ≤ (prog.lowerNetwork S).edgeMap (e, y)
          (prog.ends S (prog.graph.source e, readVar (prog.statement e) y, false))⁻¹
      simp only [lowerNetwork]
      split_ifs with hen
      · rw [ite_eq_left hen, hfalse e y] at this
        exact ENNReal.inv_le_iff_inv_le.2 this
      · exact le_top
  refine ⟨le_antisymm ?_ (hup (p, x)), le_antisymm ?_ ?_⟩
  · simpa [hF] using hle (p, x, true)
  · simpa [hF] using hle (p, x, false)
  · exact ENNReal.inv_le_iff_inv_le.2 (hdown (p, x))

omit [Fintype E] in
/-- **Theorem D(4): without nonincreasing updates the doubled network gives the two networks.**
If no statement is a nonincreasing update and every guard has `L ≤ K`, the solution of the doubled
network is the abstract value `Φ(S)` of the upper and lower networks. -/
theorem solve_eq_solveTwo (hanti : ∀ e, (prog.statement e).isAnti = false)
    (hguard : ∀ e x L K, prog.statement e = .guard x L K → L ≤ K) (S : Finset prog.Guard) :
    prog.solve S = prog.solveTwo S := by
  funext p
  by_cases hp : prog.Reached S p
  · simp only [solve, solveTwo, hp, ↓reduceIte]
    congr 2
    · funext x
      exact (prog.ends_eq_of_isAnti_eq_false hanti hguard S p x).1
    · funext x
      exact (prog.ends_eq_of_isAnti_eq_false hanti hguard S p x).2
  · simp [solve, solveTwo, hp]

/-- **Theorem L: rounds on the two networks.**  If no statement is a nonincreasing update and every
guard has `L ≤ K`, then starting with no guard enabled and enabling at each round the guards live
at the abstract value of the upper and lower networks, after as many rounds as there are guards
that value is the least solution of the interval equations. -/
theorem solveTwo_rounds_eq_lfp (hanti : ∀ e, (prog.statement e).isAnti = false)
    (hguard : ∀ e x L K, prog.statement e = .guard x L K → L ≤ K) :
    prog.solveTwo (LivenessRounds.rounds prog.solveTwo prog.live (Fintype.card prog.Guard)) =
      OrderHom.lfp prog.equations := by
  have h : prog.solveTwo = prog.solve :=
    funext fun S => (prog.solve_eq_solveTwo hanti hguard S).symm
  rw [h]
  exact prog.solve_rounds_eq_lfp

end Program

/-! ### Möbius programs -/

/-- Transports with the same edge maps are equal. -/
theorem transport_eq {V E' : Type*} {G : EdgeGraph V E'} {T T' : Transport G fun _ : V => ℝ≥0∞}
    (h : T.edgeMap = T'.edgeMap) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- The identity matrix has rational entries. -/
theorem rat_one (i j : Fin 2) : ∃ q : ℚ, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = q := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- The reversed matrix of a rational matrix is rational. -/
theorem rat_reverseMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, ∃ q : ℚ, M i j = q)
    (i j : Fin 2) : ∃ q : ℚ, ConcaveCrossing.reverseMatrix M i j = q := by
  fin_cases i <;> fin_cases j <;> simpa [ConcaveCrossing.reverseMatrix] using hM _ _

/-- A statement with rational Möbius data.  A nondecreasing update is the extension of a
nonnegative Möbius matrix with rational entries.  A nonincreasing update
`T y = (a y + b) / (c y + d)` with `b c > a d` is `y ↦ T' y⁻¹` for the extension `T'` of the
nonnegative Möbius matrix `!![b, a; d, c]`, whose upper left entry `b` is positive.  The bounds
of a guard are rational or `∞`. -/
def Statement.IsRationalMobius : Statement X → Prop
  | .skip => True
  | .assign _ _ T _ => ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ConcaveCrossing.IsNonnegMobius M ∧
      (∀ i j, ∃ q : ℚ, M i j = q) ∧ T = Transport.mobiusExt M
  | .assignAnti _ _ T _ => ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ConcaveCrossing.IsNonnegMobius M ∧
      (∀ i j, ∃ q : ℚ, M i j = q) ∧ 0 < M 0 0 ∧ ∀ y, T y = Transport.mobiusExt M y⁻¹
  | .guard _ L K => (∃ q : ℚ, L.toReal = q) ∧ ∃ q : ℚ, K.toReal = q

namespace Program

variable {P : Type uP} {E : Type uE} (prog : Program P E X)

/-- A program with rational Möbius data: every statement has rational Möbius data, and the ends
of the entry intervals are rational or `∞`. -/
structure IsRationalMobius : Prop where
  /-- Every statement has rational Möbius data. -/
  statement : ∀ e, (prog.statement e).IsRationalMobius
  /-- The lower ends of the entry intervals are rational or `∞`. -/
  lo : ∀ x, ∃ q : ℚ, (prog.lo x).toReal = q
  /-- The upper ends of the entry intervals are rational or `∞`. -/
  hi : ∀ x, ∃ q : ℚ, (prog.hi x).toReal = q

/-- **The doubled network of a Möbius program is a clamped Möbius network** (Theorem D(1)):
every network edge map is `y ↦ hi ⊓ (lo ⊔ T' y)` for the extension `T'` of a nonnegative Möbius
matrix with rational entries and bounds that are rational or `∞`. -/
theorem exists_clampedMobius_edgeMap (hprog : prog.IsRationalMobius) (S : Finset prog.Guard)
    (n : E × X × Bool) :
    ∃ (N : Matrix (Fin 2) (Fin 2) ℝ) (lo hi : ℝ≥0∞), ConcaveCrossing.IsNonnegMobius N ∧
      (∀ i j, ∃ q : ℚ, N i j = q) ∧ (∃ q : ℚ, lo.toReal = q) ∧ (∃ q : ℚ, hi.toReal = q) ∧
      ∀ y, (prog.network S).edgeMap n y = hi ⊓ (lo ⊔ Transport.mobiusExt N y) := by
  have hid : ∃ (N : Matrix (Fin 2) (Fin 2) ℝ) (lo hi : ℝ≥0∞), ConcaveCrossing.IsNonnegMobius N ∧
      (∀ i j, ∃ q : ℚ, N i j = q) ∧ (∃ q : ℚ, lo.toReal = q) ∧ (∃ q : ℚ, hi.toReal = q) ∧
      ∀ y, y = hi ⊓ (lo ⊔ Transport.mobiusExt N y) :=
    ⟨1, 0, ⊤, ConcaveCrossing.IsNonnegMobius.one, rat_one, ⟨0, by simp⟩, ⟨0, by simp⟩,
      fun y => by simp [Transport.mobiusExt_one]⟩
  have hconst : ∀ κ : ℝ≥0∞, (∃ q : ℚ, κ.toReal = q) → ∃ (N : Matrix (Fin 2) (Fin 2) ℝ)
      (lo hi : ℝ≥0∞), ConcaveCrossing.IsNonnegMobius N ∧ (∀ i j, ∃ q : ℚ, N i j = q) ∧
      (∃ q : ℚ, lo.toReal = q) ∧ (∃ q : ℚ, hi.toReal = q) ∧
      ∀ y, κ = hi ⊓ (lo ⊔ Transport.mobiusExt N y) := fun κ hκ =>
    ⟨1, κ, κ, ConcaveCrossing.IsNonnegMobius.one, rat_one, hκ, hκ, fun y => by simp⟩
  rw [network_edgeMap]
  split_ifs with hen
  swap
  · exact ⟨1, 0, 0, ConcaveCrossing.IsNonnegMobius.one, rat_one, ⟨0, by simp⟩, ⟨0, by simp⟩,
      fun y => by simp⟩
  have hdata := hprog.statement n.1
  obtain ⟨e, x, s⟩ := n
  cases hst : prog.statement e with
  | skip =>
      obtain ⟨N, lo, hi, h1, h2, h3, h4, h5⟩ := hid
      exact ⟨N, lo, hi, h1, h2, h3, h4, fun y => by simpa [hst, netMap] using h5 y⟩
  | assign x' y' T hT =>
      rw [hst] at hdata
      obtain ⟨M, hM, hMr, rfl⟩ := hdata
      simp only [netMap]
      by_cases hx : x = x'
      · cases s
        · simp only [hx, ↓reduceIte, Bool.false_eq_true]
          rcases hM.nonneg_00.lt_or_eq with h00 | h00
          · exact ⟨_, 0, ⊤, ConcaveCrossing.isNonnegMobius_reverseMatrix hM h00,
              rat_reverseMatrix hMr, ⟨0, by simp⟩, ⟨0, by simp⟩,
              fun y => by simp [Transport.inv_mobiusExt_inv hM h00]⟩
          · obtain ⟨N, lo, hi, h1, h2, h3, h4, h5⟩ :=
              hconst (ENNReal.ofReal (M 0 1 / M 1 1))⁻¹ (by
                obtain ⟨b, hb⟩ := hMr 0 1
                obtain ⟨d, hd⟩ := hMr 1 1
                refine ⟨(b / d)⁻¹, ?_⟩
                rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal
                  (div_nonneg hM.nonneg_01 hM.pos_11.le), hb, hd]
                push_cast
                rfl)
            refine ⟨N, lo, hi, h1, h2, h3, h4, fun y => ?_⟩
            rw [Transport.mobiusExt_eq_of_zero hM h00.symm]
            exact h5 y
        · simp only [hx, ↓reduceIte]
          exact ⟨M, 0, ⊤, hM, hMr, ⟨0, by simp⟩, ⟨0, by simp⟩, fun y => by simp⟩
      · obtain ⟨N, lo, hi, h1, h2, h3, h4, h5⟩ := hid
        exact ⟨N, lo, hi, h1, h2, h3, h4, fun y => by simpa [hx] using h5 y⟩
  | assignAnti x' y' T hT =>
      rw [hst] at hdata
      obtain ⟨M, hM, hMr, h00, hTM⟩ := hdata
      simp only [netMap]
      by_cases hx : x = x'
      · cases s
        · simp only [hx, ↓reduceIte, Bool.false_eq_true]
          exact ⟨_, 0, ⊤, ConcaveCrossing.isNonnegMobius_reverseMatrix hM h00,
            rat_reverseMatrix hMr, ⟨0, by simp⟩, ⟨0, by simp⟩,
            fun y => by simp [hTM, Transport.inv_mobiusExt_inv hM h00]⟩
        · simp only [hx, ↓reduceIte]
          exact ⟨M, 0, ⊤, hM, hMr, ⟨0, by simp⟩, ⟨0, by simp⟩, fun y => by simp [hTM]⟩
      · obtain ⟨N, lo, hi, h1, h2, h3, h4, h5⟩ := hid
        exact ⟨N, lo, hi, h1, h2, h3, h4, fun y => by simpa [hx] using h5 y⟩
  | guard x' L K =>
      rw [hst] at hdata
      obtain ⟨⟨qL, hL⟩, ⟨qK, hK⟩⟩ := hdata
      simp only [netMap]
      by_cases hx : x = x'
      · cases s
        · simp only [hx, ↓reduceIte, Bool.false_eq_true]
          exact ⟨1, K⁻¹, L⁻¹, ConcaveCrossing.IsNonnegMobius.one, rat_one,
            ⟨qK⁻¹, by rw [ENNReal.toReal_inv, hK, Rat.cast_inv]⟩,
            ⟨qL⁻¹, by rw [ENNReal.toReal_inv, hL, Rat.cast_inv]⟩,
            fun y => by rw [Transport.mobiusExt_one]⟩
        · simp only [hx, ↓reduceIte]
          exact ⟨1, L, K, ConcaveCrossing.IsNonnegMobius.one, rat_one, ⟨qL, hL⟩, ⟨qK, hK⟩,
            fun y => by rw [Transport.mobiusExt_one, clamp]⟩
      · obtain ⟨N, lo, hi, h1, h2, h3, h4, h5⟩ := hid
        exact ⟨N, lo, hi, h1, h2, h3, h4, fun y => by simpa [hx] using h5 y⟩

/-- An extended real that is `∞` or `p + q √r` has an inverse of the same form. -/
theorem inv_eq_top_or {y : ℝ≥0∞}
    (hy : y = ⊤ ∨ ∃ a b r : ℚ, y = ENNReal.ofReal (a + b * √(r : ℝ))) :
    y⁻¹ = ⊤ ∨ ∃ a b r : ℚ, y⁻¹ = ENNReal.ofReal (a + b * √(r : ℝ)) := by
  rcases hy with rfl | ⟨a, b, r, rfl⟩
  · exact Or.inr ⟨0, 0, 0, by simp⟩
  rcases le_or_gt (a + b * √(r : ℝ)) 0 with hv | hv
  · exact Or.inl (by rw [ENNReal.ofReal_of_nonpos hv, ENNReal.inv_zero])
  obtain ⟨a', b', h⟩ := MobiusField.mem_quadraticSurds.1
    (inv_mem (MobiusField.mem_quadraticSurds.2 ⟨a, b, rfl⟩) :
      (a + b * √(r : ℝ) : ℝ)⁻¹ ∈ MobiusField.quadraticSurds r)
  exact Or.inr ⟨a', b', r, by rw [← ENNReal.ofReal_inv_of_pos hv, h]⟩

variable [Fintype E]

/-- **Interval bounds of Möbius programs are `p + q √r`.**  For a program with rational Möbius
data on finitely many points, edges and variables, every end of every interval of the least
solution of the interval equations is `∞` or `p + q √r` with `p, q, r` rational. -/
theorem lfp_eq_top_or [Finite P] [Finite X] (hprog : prog.IsRationalMobius) (p : P) (x : X) :
    ((OrderHom.lfp prog.equations p).2.1 x = ⊤ ∨
      ∃ a b r : ℚ, (OrderHom.lfp prog.equations p).2.1 x = ENNReal.ofReal (a + b * √(r : ℝ))) ∧
    (((OrderHom.lfp prog.equations p).2.2 x)⁻¹ = ⊤ ∨
      ∃ a b r : ℚ, ((OrderHom.lfp prog.equations p).2.2 x)⁻¹ =
        ENNReal.ofReal (a + b * √(r : ℝ))) := by
  rw [← prog.solve_rounds_eq_lfp]
  set S := LivenessRounds.rounds prog.solve prog.live (Fintype.card prog.Guard)
  choose N lo hi hN hNr hlo hhi hspec using prog.exists_clampedMobius_edgeMap hprog S
  have hT : prog.network S = Transport.clampedMobius prog.netGraph N lo hi := by
    refine transport_eq (funext fun n => funext fun y => ?_)
    rw [hspec n y, Transport.clampedMobius_edgeMap,
      Transport.ennrealExtension_ofMobius_edgeMap_eq_mobiusExt]
  have hfloors : ∀ v, ∃ q : ℚ, (prog.floors v).toReal = q := by
    intro v
    unfold floors
    split_ifs
    · exact hprog.hi v.2.1
    · obtain ⟨q, hq⟩ := hprog.lo v.2.1
      exact ⟨q⁻¹, by rw [ENNReal.toReal_inv, hq, Rat.cast_inv]⟩
    · exact ⟨0, by simp⟩
  have hends : ∀ v, prog.ends S v = ⊤ ∨
      ∃ a b r : ℚ, prog.ends S v = ENNReal.ofReal (a + b * √(r : ℝ)) := fun v => by
    rw [ends, hT]
    exact Transport.leastLaxMajorant_clampedMobius_eq_top_or hN hNr hlo hhi _ hfloors v
  by_cases hp : prog.Reached S p
  · simp only [solve, hp, ↓reduceIte]
    exact ⟨hends _, inv_eq_top_or (hends _)⟩
  · simp only [solve, hp, ↓reduceIte]
    exact ⟨Or.inr ⟨0, 0, 0, by simp⟩, Or.inl (by simp)⟩

end Program

end ProgramSemantics.ExactIntervals

end
