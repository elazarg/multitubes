/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardDominated
public import Maths.Networks.StrategyIteration.HowardGatedPerturbation
public import Maths.Networks.StrategyIteration.HowardGatedRun
public import Maths.Networks.StrategyIteration.HowardGatedConsequences

/-!
# The gated instance as a max-plus matrix

The gated two-ring instance (`Maths.HowardGated.graph`) is a multigraph: at the last position
`j = 4` of every lane, the reset and the advance both go to the head of the block, and the advance
has the larger weight, `r^p ≥ -16 > -24`.  These are its only parallel moves.  Dropping the `8d`
dominated resets (`Maths.HowardGated.Move.isKept`) leaves the *matrix graph*
(`Maths.HowardGated.matrixGraph`): `55d` vertices, `146d` moves
(`Maths.HowardGated.card_matrixMove`), at most one move between two vertices
(`Maths.HowardGated.matrixMove_eq_of_source_eq_of_target_eq`), and strongly connected
(`Maths.HowardGated.isStronglyConnected_matrixGraph`).  So it is the graph of a max-plus matrix
with `55d` rows and `146d` finite entries.

**The run on the matrix.**  The start strategy of the multigraph resets every vertex of lane one
of ring `A`.  Mapping it to the matrix by successor (`Maths.HowardGated.target_matrixStart`)
replaces the reset at `j = 4` by the advance, so lane one of ring `A` starts with suffix length
one instead of zero (`Maths.HowardGated.matrixShape`).  During the first passage the opposite
lanes of `A` run one step ahead, with suffix lengths `1, 2, 3` instead of `0, 1, 2`; the steps of
the passage are those of the multigraph with this suffix length, and after the first mean step
every vertex of `A` exits and the run is the run of the multigraph.  No strategy of this run uses
a dropped reset (`Maths.HowardGated.matrixShape_isKept`).  Since dropped moves are dominated,
runs through strategies of the matrix graph are runs of the multigraph through their lifts
(`Maths.HowardIteration.isRun_liftStrategy_iff`), and the forced run of the multigraph from the
shifted start transfers to the matrix: for `d ≥ 2`, every run of Howard's algorithm in the form of
Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat on the matrix graph from its start
strategy follows one run (`Maths.HowardGated.eq_matrixRun_of_isRun`), and every such run that
stops has exactly `6 · 2^d + 3` steps (`Maths.HowardGated.length_eq_of_isRun_matrix`); one does
stop (`Maths.HowardGated.exists_isRun_stops_matrix`).

## Main definitions

* `Maths.HowardGated.Move.isKept`: every move except the reset at the last position of a lane.
* `Maths.HowardGated.matrixGraph`, `Maths.HowardGated.matrixWeight`: the matrix graph.
* `Maths.HowardGated.matrixShape`, `Maths.HowardGated.matrixRun`: the run on the matrix graph.

## Main results

* `Maths.HowardGated.isDominatedOutside`: the dropped resets are dominated.
* `Maths.HowardGated.card_matrixMove`: **`146d` moves**.
* `Maths.HowardGated.matrixMove_eq_of_source_eq_of_target_eq`: **at most one move between two
  vertices**.
* `Maths.HowardGated.isStronglyConnected_matrixGraph`: **the matrix graph is strongly connected**.
* `Maths.HowardGated.target_matrixStart`: the start strategy of the matrix is that of the
  multigraph mapped by successor.
* `Maths.HowardGated.eq_matrixRun_of_isRun`, `Maths.HowardGated.length_eq_of_isRun_matrix` and
  `Maths.HowardGated.exists_isRun_stops_matrix`: **every run on the matrix from its start follows
  one forced run, which stops after exactly `6 · 2^d + 3` steps**.
* `Maths.HowardGated.eq_matrixRun_of_isRun_intWeight` and
  `Maths.HowardGated.length_eq_of_isRun_matrix_intWeight`: the same with the positive integer
  weights `Q (w + 256d) + 1` of `O(d)` bits.

## Tags

Howard's algorithm, policy iteration, max-plus matrix, lower bound, exponential run
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Function EdgeGraph HowardIteration

variable {d : ℕ}

/-! ### The matrix graph -/

/-- Every move except the reset at the last position of a lane, which has a parallel advance of
larger weight. -/
def Move.isKept : Move d → Bool
  | .reset _ _ _ j => (j : ℕ) != 4
  | _ => true

variable (d) in
/-- The moves of the matrix graph. -/
abbrev MatrixMove := {m : Move d // m.isKept = true}

variable (d) in
/-- The matrix graph: the gated instance without the dominated resets. -/
abbrev matrixGraph : EdgeGraph (Vertex d) (MatrixMove d) :=
  keptGraph (graph d) fun m => m.isKept = true

variable (d) in
/-- The weights of the matrix graph. -/
abbrev matrixWeight (m : MatrixMove d) : ℝ :=
  weight d m.1

/-- **The dropped resets are dominated** by the advance at the same position, which goes to the
same head with the larger weight `r^p ≥ -16`. -/
theorem isDominatedOutside :
    IsDominatedOutside (graph d) (weight d) fun m : Move d => m.isKept = true := by
  intro m hm
  cases m with
  | reset r k p j =>
      have hj : (j : ℕ) = 4 := by simpa [Move.isKept] using hm
      refine ⟨.advance r k p j, rfl, rfl, ?_, ?_⟩
      · simp [graph, Move.target, advanceTarget, hj]
      · have := lastReward_ge (d := d) r k p
        simp only [weight, hj]
        norm_num
        linarith
  | _ => simp [Move.isKept] at hm

/-- The dropped resets, one for each lane of each block. -/
def droppedEquiv : {m : Move d // m.isKept = false} ≃ (Fin d × Bool) ⊕ (Fin (3 * d) × Bool) where
  toFun x := match x with
    | ⟨.reset .a k p _, _⟩ => .inl (k, p)
    | ⟨.reset .b k p _, _⟩ => .inr (k, p)
    | ⟨.advance .., h⟩ => absurd h (by simp [Move.isKept])
    | ⟨.exit .., h⟩ => absurd h (by simp [Move.isKept])
    | ⟨.enter .., h⟩ => absurd h (by simp [Move.isKept])
    | ⟨.headExit .., h⟩ => absurd h (by simp [Move.isKept])
    | ⟨.laneGateMove .., h⟩ => absurd h (by simp [Move.isKept])
    | ⟨.headGateMove .., h⟩ => absurd h (by simp [Move.isKept])
  invFun
    | .inl (k, p) => ⟨.reset .a k p 4, rfl⟩
    | .inr (k, p) => ⟨.reset .b k p 4, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨_ | _, k, p, j⟩ | _ | _ | _ | _ | _ | _, h⟩ <;>
      first
      | (have hj : j = 4 := Fin.ext (by simpa [Move.isKept] using h)
         subst hj
         rfl)
      | simp [Move.isKept] at h
  right_inv x := by
    rcases x with ⟨k, p⟩ | ⟨k, p⟩ <;> rfl

/-- **The matrix graph has `146d` moves**: the `154d` moves of the instance without its `8d`
dominated resets. -/
theorem card_matrixMove : Fintype.card (MatrixMove d) = 146 * d := by
  have hdrop : Fintype.card {m : Move d // ¬m.isKept = true} = 8 * d := by
    rw [Fintype.card_congr ((Equiv.subtypeEquivRight fun m => by simp).trans droppedEquiv)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have h := Fintype.card_subtype_compl (fun m : Move d => m.isKept = true)
  have hle := Fintype.card_subtype_le (fun m : Move d => m.isKept = true)
  rw [hdrop, card_move] at h
  rw [card_move] at hle
  have heq : Fintype.card (MatrixMove d) = Fintype.card {m : Move d // m.isKept = true} :=
    Fintype.card_congr (Equiv.refl _)
  omega

theorem middleBlock_ne_firstBlock (i : Fin d) : middleBlock i ≠ firstBlock i := by
  intro h
  have := congrArg Fin.val h
  rw [val_middleBlock, val_firstBlock] at this
  have := i.isLt
  omega

theorem cyclicPred_middleBlock_ne (i : Fin d) :
    cyclicPred (middleBlock i) ≠ cyclicPred (firstBlock i) := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_cyclicPred_middleBlock, val_cyclicPred_firstBlock] at hv
  have hi := i.isLt
  split_ifs at hv <;> omega

/-- **At most one move between two vertices**: two moves of the matrix graph with the same source
and target are equal, so the matrix graph is the graph of a max-plus matrix. -/
theorem matrixMove_eq_of_source_eq_of_target_eq {m m' : MatrixMove d}
    (hs : (matrixGraph d).source m = (matrixGraph d).source m')
    (ht : (matrixGraph d).target m = (matrixGraph d).target m') : m = m' := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨m', hm'⟩ := m'
  apply Subtype.ext
  change Move.source m = Move.source m' at hs
  change Move.target m = Move.target m' at ht
  rcases m with ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p⟩ |
      ⟨_ | _, k⟩ | ⟨i, p, j, _ | _⟩ | ⟨i, _ | _⟩ <;>
    rcases m' with ⟨_ | _, k', p', j'⟩ | ⟨_ | _, k', p', j'⟩ | ⟨_ | _, k', p', j'⟩ |
      ⟨_ | _, k', p'⟩ | ⟨_ | _, k'⟩ | ⟨i', p', j', _ | _⟩ | ⟨i', _ | _⟩ <;>
    simp_all [Move.source, Move.target, advanceTarget]
  -- the cases `simp_all` leaves: a reset or an exit against an advance from the same lane
  -- vertex, two enters from the same head, and the two moves of a head gate
  all_goals first
    | (obtain ⟨-, -, hjj⟩ := hs
       subst hjj
       have hj5 := j.isLt
       by_cases hlt : (j : ℕ) + 1 < 5
       · simp only [hlt, ↓reduceDIte] at ht
         cases ht
       · first
         | (simp only [hlt, ↓reduceDIte] at ht
            cases ht
            done)
         | (simp only [Move.isKept, bne_iff_ne, ne_eq] at hm hm'
            omega))
    | (obtain rfl := eq_of_heq hs
       injection ht)
    | (subst hs
       injection ht with _ h2
       first
       | done
       | exact cyclicPred_middleBlock_ne _ h2
       | exact cyclicPred_middleBlock_ne _ h2.symm)

/-! ### Strong connectivity -/

variable (d) in
/-- `u` reaches `v` in the matrix graph. -/
abbrev MReaches (u v : Vertex d) : Prop :=
  Nonempty ((matrixGraph d).Walk u v)

theorem MReaches.refl (u : Vertex d) : MReaches d u u :=
  ⟨.nil⟩

theorem MReaches.trans {u v w : Vertex d} (h1 : MReaches d u v) (h2 : MReaches d v w) :
    MReaches d u w :=
  ⟨h1.some.append h2.some⟩

/-- A kept move joins its source to its target. -/
theorem mreaches_move (m : Move d) (hm : m.isKept = true) : MReaches d m.source m.target :=
  ⟨EdgeGraph.Walk.concat (G := matrixGraph d) ⟨m, hm⟩ .nil⟩

theorem mreaches_lane_head (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    MReaches d (.lane r k p j) (.head r k) := by
  suffices h : ∀ n (j : Fin 5), (j : ℕ) + n = 4 → MReaches d (.lane r k p j) (.head r k) from
    h (4 - j) j (by have := j.isLt; omega)
  intro n
  induction n with
  | zero =>
      intro j hj
      have h := mreaches_move (Move.advance r k p j) rfl
      rwa [Move.source, Move.target, advanceTarget, dite_eq_right (by omega)] at h
  | succ n ih =>
      intro j hj
      have h := mreaches_move (Move.advance r k p j) rfl
      rw [Move.source, Move.target, advanceTarget, dite_eq_left (by omega)] at h
      exact h.trans (ih _ (by simp only; omega))

theorem mreaches_root_lane (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    MReaches d (.lane r k p 0) (.lane r k p j) := by
  suffices h : ∀ n (hn : n < 5), MReaches d (.lane r k p 0) (.lane r k p ⟨n, hn⟩) from
    h j j.isLt
  intro n
  induction n with
  | zero => exact fun _ => MReaches.refl _
  | succ n ih =>
      intro hn
      have h := mreaches_move (Move.advance r k p ⟨n, by omega⟩) rfl
      rw [Move.source, Move.target, advanceTarget, dite_eq_left (show n + 1 < 5 from hn)] at h
      exact (ih (by omega)).trans h

theorem val_iterate_cyclicSucc_mod {n : ℕ} (k : Fin n) (m : ℕ) :
    ((cyclicSucc^[m] k : Fin n) : ℕ) = ((k : ℕ) + m) % n := by
  induction m with
  | zero => exact (Nat.mod_eq_of_lt k.isLt).symm
  | succ m ih =>
      rw [Function.iterate_succ_apply', val_cyclicSucc, ih]
      have hlt := Nat.mod_lt ((k : ℕ) + m) (Nat.zero_lt_of_lt k.isLt)
      have key : (((k : ℕ) + m) % n + 1) % n = ((k : ℕ) + (m + 1)) % n := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← key]
      split_ifs with h
      · exact (Nat.mod_eq_of_lt h).symm
      · rw [show ((k : ℕ) + m) % n + 1 = n by omega, Nat.mod_self]

theorem cyclicSucc_cyclicPred {n : ℕ} (k : Fin n) : cyclicSucc (cyclicPred k) = k := by
  have hk := k.isLt
  apply Fin.ext
  rw [val_cyclicSucc, val_cyclicPred]
  split_ifs <;> omega

theorem mreaches_head_next (r : Side) (k : Fin (r.size d)) :
    MReaches d (.head r k) (.head r (cyclicSucc k)) :=
  (mreaches_move (Move.enter r k false) rfl).trans (mreaches_lane_head r _ false 0)

theorem mreaches_head_head (r : Side) (k k' : Fin (r.size d)) :
    MReaches d (.head r k) (.head r k') := by
  have hiter : ∀ m, MReaches d (.head r k) (.head r (cyclicSucc^[m] k)) := by
    intro m
    induction m with
    | zero => exact MReaches.refl _
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (mreaches_head_next r _)
  have hk := k.isLt
  have hk' := k'.isLt
  have heq : cyclicSucc^[(k' : ℕ) + r.size d - k] k = k' := by
    apply Fin.ext
    rw [val_iterate_cyclicSucc_mod,
      show (k : ℕ) + ((k' : ℕ) + r.size d - k) = k' + r.size d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk']
  rw [← heq]
  exact hiter _

theorem mreaches_head_lane (r : Side) (k k' : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    MReaches d (.head r k) (.lane r k' p j) := by
  have h := mreaches_move (Move.enter r (cyclicPred k') p) rfl
  rw [Move.source, Move.target, cyclicSucc_cyclicPred] at h
  exact ((mreaches_head_head r k _).trans h).trans (mreaches_root_lane r k' p j)

/-- **The matrix graph is strongly connected**: every vertex reaches the head of `A_0` and is
reached from it. -/
theorem isStronglyConnected_matrixGraph (hd : d ≠ 0) : (matrixGraph d).IsStronglyConnected := by
  have h0 : 0 < Side.a.size d := Nat.pos_of_ne_zero hd
  set hub : Vertex d := .head .a ⟨0, h0⟩
  have hbHub : ∀ k : Fin (Side.b.size d), MReaches d (.head .b k) hub := fun k =>
    (mreaches_move (Move.headExit .b k) rfl).trans (mreaches_head_head .a _ _)
  have hHubB : MReaches d hub (.head .b (middleBlock ⟨0, h0⟩)) := by
    have h1 := mreaches_move (Move.exit .a ⟨0, h0⟩ false 0) rfl
    have h2 := mreaches_move (Move.laneGateMove ⟨0, h0⟩ false 0 false) rfl
    exact ((((mreaches_head_lane .a _ ⟨0, h0⟩ false 0).trans h1).trans h2)).trans
      (mreaches_lane_head .b _ false 0)
  refine (isStronglyConnected_iff_forall_linkedTo hub).2 fun v => ?_
  cases v with
  | lane r k p j =>
      cases r with
      | a => exact ⟨mreaches_head_lane .a _ _ p j,
          (mreaches_lane_head .a k p j).trans (mreaches_head_head .a _ _)⟩
      | b => exact ⟨hHubB.trans (mreaches_head_lane .b _ _ p j),
          (mreaches_lane_head .b k p j).trans (hbHub k)⟩
  | head r k =>
      cases r with
      | a => exact ⟨mreaches_head_head .a _ _, mreaches_head_head .a _ _⟩
      | b => exact ⟨hHubB.trans (mreaches_head_head .b _ _), hbHub k⟩
  | laneGate i p j =>
      refine ⟨(mreaches_head_lane .a _ i p j).trans (mreaches_move (Move.exit .a i p j) rfl), ?_⟩
      exact ((mreaches_move (Move.laneGateMove i p j false) rfl).trans
        (mreaches_lane_head .b _ p 0)).trans (hbHub _)
  | headGate i =>
      exact ⟨(mreaches_head_head .a _ i).trans (mreaches_move (Move.headExit .a i) rfl),
        (mreaches_move (Move.headGateMove i false) rfl).trans (hbHub _)⟩

/-! ### The run from the shifted start -/

variable (d) in
/-- The shape of the run on the matrix graph after `t` steps.  During the first passage the
opposite lanes of ring `A` have suffix lengths `1, 2, 3`; from the first mean step on it is the
shape of the run of the multigraph. -/
def matrixShape (t : ℕ) : Shape d :=
  if t = 0 then lapShape .a (word 0) 1 .first
  else if t = 1 then pairShape (word 0) 2 true (word 0) 1 false .opening
  else if t = 2 then pairShape (word 0) 3 true (word 0) 2 true (.ofWord (word 0))
  else runShape d t

variable (d) in
/-- The biases of the run on the matrix graph. -/
def matrixBias (t : ℕ) : Vertex d → ℝ :=
  if t = 0 then lapBias d .a (word 0) 1 .first
  else if t = 1 then openBiasB d (word 0) 2 (word 0) 1 .opening (lastHeadB d (word 0))
  else if t = 2 then twoLapBias d (word 0) 3 (word 0) 2 (.ofWord (word 0))
  else runBias d t

theorem matrixShape_zero : matrixShape d 0 = lapShape .a (word 0) 1 .first := by
  simp [matrixShape]

theorem matrixShape_one :
    matrixShape d 1 = pairShape (word 0) 2 true (word 0) 1 false .opening := by
  simp [matrixShape]

theorem matrixShape_two :
    matrixShape d 2 = pairShape (word 0) 3 true (word 0) 2 true (.ofWord (word 0)) := by
  simp [matrixShape]

theorem matrixBias_zero : matrixBias d 0 = lapBias d .a (word 0) 1 .first := by
  simp [matrixBias]

theorem matrixBias_one :
    matrixBias d 1 = openBiasB d (word 0) 2 (word 0) 1 .opening (lastHeadB d (word 0)) := by
  simp [matrixBias]

theorem matrixBias_two :
    matrixBias d 2 = twoLapBias d (word 0) 3 (word 0) 2 (.ofWord (word 0)) := by
  simp [matrixBias]

theorem matrixShape_of_three_le {t : ℕ} (ht : 3 ≤ t) : matrixShape d t = runShape d t := by
  simp only [matrixShape, ite_eq_right (show t ≠ 0 by omega), ite_eq_right (show t ≠ 1 by omega),
    ite_eq_right (show t ≠ 2 by omega)]

theorem matrixBias_of_three_le {t : ℕ} (ht : 3 ≤ t) : matrixBias d t = runBias d t := by
  simp only [matrixBias, ite_eq_right (show t ≠ 0 by omega), ite_eq_right (show t ≠ 1 by omega),
    ite_eq_right (show t ≠ 2 by omega)]

theorem word_zero : word 0 = fun _ => false := by
  funext i
  simp [word]

theorem lapMean_a_word_zero : lapMean d .a (word 0) = baseMean d 0 := rfl

theorem lapMean_b_word_zero : lapMean d .b (word 0) = baseMean d 1 := by
  rw [baseMean, activeSide, ite_eq_right (by norm_num), ← word_succ_of_even (n := 0) rfl]

theorem one_le_passages : 1 ≤ passages d := by
  have : 2 ≤ 2 ^ (d + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold passages
  omega

theorem runMean_zero_eq_lapMean : runMean d 0 = fun _ => lapMean d .a (word 0) :=
  runMean_three_mul (n := 0) (Nat.zero_le _)

theorem runMean_one_eq_lapMean : runMean d 1 = fun _ => lapMean d .a (word 0) :=
  runMean_three_mul_add_one (n := 0) one_le_passages

theorem runMean_two_eq_twoLapMean : runMean d 2 = twoLapMean d (word 0) (word 0) := by
  rw [show 2 = 3 * 0 + 2 from rfl, runMean_three_mul_add_two one_le_passages, passMean,
    ite_eq_left rfl]

/-- After the first mean step the run is at the closed lap of the word `0` on ring `B`. -/
theorem matrixShape_three :
    (matrixShape d 3).strategy = (lapShape .b (word 0) 2 (.ofWord (word 0))).strategy := by
  rw [matrixShape_of_three_le le_rfl, ← runStrategy, show 3 = 3 * 0 + 3 from rfl,
    runStrategy_three_mul_add_three one_le_passages, activeSide, ite_eq_right (by norm_num),
    word_succ_of_even (n := 0) rfl]

/-- **The mean–bias pairs of the run on the matrix graph.** -/
theorem isMeanBias_matrix {t : ℕ} (ht : t ≤ runLength d) :
    IsMeanBias (weight d) (matrixShape d t).strategy (runMean d t) (matrixBias d t) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · rw [runMean_zero_eq_lapMean]
    exact isMeanBias_lapShape .a _ _ _
  · rw [runMean_one_eq_lapMean]
    exact isMeanBias_openBiasB _ _ _ _ _ _ (lastHeadB_eq _)
  · rw [runMean_two_eq_twoLapMean]
    exact isMeanBias_twoLap _ _ _ _ _
  · rw [matrixShape_of_three_le h3, matrixBias_of_three_le h3]
    exact isMeanBias_run ht

/-- The closed walks of every strategy of the run on the matrix graph have distinct means. -/
theorem hasDistinctCycleMeans_matrix (hd : d ≠ 0) {t : ℕ} (ht : t ≤ runLength d) :
    HasDistinctCycleMeans (weight d) (matrixShape d t).strategy := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · exact hasDistinctCycleMeans_lapShape
  · exact hasDistinctCycleMeans_openB
  · refine hasDistinctCycleMeans_twoLap ?_
    rw [lapMean_a_word_zero, lapMean_b_word_zero]
    exact (baseMean_lt_succ hd one_le_passages).ne
  · rw [matrixShape_of_three_le h3]
    exact hasDistinctCycleMeans_run hd ht

/-- **Every step of the run on the matrix graph is forced.** -/
theorem isStep_matrix (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) :
    IsStep (weight d) (matrixShape d t).strategy (runMean d t) (matrixBias d t)
        (matrixShape d (t + 1)).strategy ∧
      ∀ choice', IsStep (weight d) (matrixShape d t).strategy (runMean d t) (matrixBias d t)
        choice' → choice' = (matrixShape d (t + 1)).strategy := by
  have hd0 : d ≠ 0 := by omega
  have hpos : (0 : ℝ) < 6 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    positivity
  have hu_of : ∀ m, m ≤ passages d → 6 * d * baseMean d m < 1 := fun m hm => by
    have := baseMean_lt hd0 hm
    rw [lt_div_iff₀ hpos] at this
    linarith
  have hlt01 := baseMean_lt_succ hd0 (n := 0) one_le_passages
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · rw [runMean_zero_eq_lapMean]
    exact isStep_and_forced_of_forall_biasChoice (isMeanBias_lapShape .a _ _ _)
      (biasChoice_open_toB hd0 (by norm_num) (hu_of 0 (Nat.zero_le _)))
      (exists_move_ne_open_toB hd0)
  · rw [runMean_one_eq_lapMean]
    exact isStep_and_forced_of_forall_biasChoice
      (isMeanBias_openBiasB _ _ _ _ _ _ (lastHeadB_eq _))
      (biasChoice_close_toB hd0 (by norm_num) (hu_of 0 (Nat.zero_le _))
        (by rw [lapMean_a_word_zero, lapMean_b_word_zero]; exact hlt01)
        (by rw [lapMean_b_word_zero]; exact hu_of 1 one_le_passages))
      (exists_move_ne_close_toB hd0)
  · rw [runMean_two_eq_twoLapMean]
    rw [matrixShape_three]
    exact isStep_toB hd0 (by rw [lapMean_a_word_zero, lapMean_b_word_zero]; exact hlt01) _
  · rw [matrixShape_of_three_le h3, matrixShape_of_three_le (by omega),
      matrixBias_of_three_le h3]
    exact isStep_run hd ht

/-- The last strategy of the run on the matrix graph admits no step. -/
theorem not_isStep_matrix (hd : 2 ≤ d) (choice' : (graph d).PositionalStrategy) :
    ¬IsStep (weight d) (matrixShape d (runLength d)).strategy (runMean d (runLength d))
      (matrixBias d (runLength d)) choice' := by
  have h3 : 3 ≤ runLength d := by unfold runLength; omega
  rw [matrixShape_of_three_le h3, matrixBias_of_three_le h3]
  exact not_isStep_runStrategy_runLength hd choice'

/-- **The biases of the run on the matrix graph are inherited** on the closed walks each step
keeps: each is `0` at the selected root of block `0` of a ring holding a closed lap. -/
theorem inheritsBias_matrix (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) :
    InheritsBias (matrixShape d t).strategy (matrixShape d (t + 1)).strategy (matrixBias d t)
      (matrixBias d (t + 1)) := by
  have hd0 : d ≠ 0 := by omega
  have h0a : 0 < Side.a.size d := Nat.pos_of_ne_zero hd0
  have h0b : 0 < Side.b.size d := by simp only [Side.size_b]; omega
  have hmean := isMeanBias_matrix (d := d) (t := t) ht.le
  have hmean' := isMeanBias_matrix (d := d) (t := t + 1) ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · refine inheritsBias_of_reach hmean hmean' (.lane .a ⟨0, h0a⟩ (word 0 (bitPos d .a 0)) 0)
      ?_ fun v hv _ => ?_
    · rw [show 0 + 1 = 1 from rfl, matrixBias_one, matrixBias_zero]
      simp only [openBiasB, lapBias, lapBiasA, Fin.val_zero, lapLane_root]
    · rw [show 0 + 1 = 1 from rfl, matrixShape_one] at hv ⊢
      exact exists_iterate_next_eq_of rfl (mem_periodicPts_openB_iff.1 hv) ⟨rfl, rfl⟩
  · refine inheritsBias_of_reach hmean hmean' (.lane .a ⟨0, h0a⟩ (word 0 (bitPos d .a 0)) 0)
      ?_ fun v hv hagree => ?_
    · rw [show 1 + 1 = 2 from rfl, matrixBias_two, matrixBias_one]
      simp only [openBiasB, twoLapBias, Fin.val_zero, lapLane_root]
    · have hv0 := mem_periodicPts_of_agree hagree hv
      rw [matrixShape_one] at hv0
      obtain ⟨m, hm⟩ := exists_iterate_next_eq_of (σ := pairShape (word 0) 2 true (word 0) 1 false
        .opening) rfl (mem_periodicPts_openB_iff.1 hv0)
        (show OnLap d .a (word 0) (.lane .a ⟨0, h0a⟩ (word 0 (bitPos d .a 0)) 0) from ⟨rfl, rfl⟩)
      refine ⟨m, ?_⟩
      rw [← iterate_next_eq_of_agree hagree m, matrixShape_one]
      exact hm
  · refine inheritsBias_of_reach hmean hmean' (.lane .b ⟨0, h0b⟩ (word 0 (bitPos d .b 0)) 0)
      ?_ fun v hv _ => ?_
    · rw [show 2 + 1 = 3 * 1 from rfl, matrixBias_of_three_le le_rfl,
        runBias_three_mul one_le_passages, baseBias, activeSide, ite_eq_right (by norm_num)]
      rw [matrixBias_two]
      simp only [lapBias, lapBiasB, twoLapBias, Fin.val_zero, word_succ_of_even (n := 0) rfl,
        lapLane_root]
    · rw [show 2 + 1 = 3 from rfl, matrixShape_three] at hv ⊢
      exact exists_iterate_next_eq_of rfl (mem_periodicPts_lapShape_iff.1 hv) ⟨rfl, rfl⟩
  · rw [matrixShape_of_three_le h3, matrixShape_of_three_le (by omega),
      matrixBias_of_three_le h3, matrixBias_of_three_le (by omega)]
    exact inheritsBias_run hd ht

/-! ### No dropped reset -/

/-- A shape none of whose lanes has suffix length `0` chooses only kept moves. -/
theorem Shape.move_isKept_of_ne_zero (σ : Shape d)
    (h : ∀ r k p, (σ.ring r).lane k p ≠ some 0) (v : Vertex d) : (σ.move v).isKept = true := by
  cases v with
  | lane r k p j =>
      simp only [Shape.move]
      split
      · rfl
      · rename_i s hs
        split_ifs with h5
        · rfl
        · have hs0 : s ≠ 0 := fun h0 => h r k p (h0 ▸ hs)
          simp only [Move.isKept, bne_iff_ne, ne_eq]
          omega
  | head r k =>
      simp only [Shape.move]
      split <;> rfl
  | laneGate i p j => rfl
  | headGate i => rfl

theorem lap_lane_ne_zero {r : Side} {b : ℕ → Bool} {s : ℕ} {c : Bool} (hs : s ≠ 0)
    (k : Fin (r.size d)) (p : Bool) : (RingShape.lap b s c : RingShape d r).lane k p ≠ some 0 := by
  simp only [RingShape.lap]
  split_ifs <;> simp [hs]

theorem exits_lane_ne_zero {r : Side} (k : Fin (r.size d)) (p : Bool) :
    (RingShape.exits : RingShape d r).lane k p ≠ some 0 := by
  simp [RingShape.exits]

/-- **The run on the matrix graph uses no dropped reset.** -/
theorem matrixShape_isKept (t : ℕ) (v : Vertex d) : ((matrixShape d t).move v).isKept = true := by
  refine Shape.move_isKept_of_ne_zero _ (fun r k p => ?_) v
  have hlap : ∀ (R : Side) (b : ℕ → Bool) (s : ℕ) (g : GateShape d), s ≠ 0 →
      ((lapShape R b s g).ring r).lane k p ≠ some 0 := fun R b s g hs => by
    simp only [lapShape]
    split_ifs
    · exact lap_lane_ne_zero hs k p
    · exact exits_lane_ne_zero k p
  have hpair : ∀ (bA : ℕ → Bool) (sA : ℕ) (cA : Bool) (bB : ℕ → Bool) (sB : ℕ) (cB : Bool)
      (g : GateShape d), sA ≠ 0 → sB ≠ 0 →
      ((pairShape bA sA cA bB sB cB g).ring r).lane k p ≠ some 0 := fun _ _ _ _ _ _ _ hA hB => by
    cases r
    · exact lap_lane_ne_zero hA k p
    · exact lap_lane_ne_zero hB k p
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · exact hlap _ _ _ _ (by norm_num)
  · exact hpair _ _ _ _ _ _ _ (by norm_num) (by norm_num)
  · exact hpair _ _ _ _ _ _ _ (by norm_num) (by norm_num)
  rw [matrixShape_of_three_le h3]
  unfold runShape
  split_ifs with h1 h2 h4
  · unfold baseShape
    exact hlap _ _ _ _ (by unfold baseSuffix; split_ifs <;> omega)
  · simp only [passageShape]
    split_ifs
    · exact lap_lane_ne_zero (by omega) k p
    · exact lap_lane_ne_zero (by omega) k p
  · unfold baseShape
    exact hlap _ _ _ _ (by unfold baseSuffix; split_ifs <;> omega)
  · have hs1 : 1 ≤ t - 3 * passages d := by omega
    cases r
    · simp only [finalShape, ne_eq, Option.some.injEq]
      split_ifs
      · omega
      · exact not_false
    · simp only [finalShape, ne_eq, Option.some.injEq]
      split_ifs
      · exact not_false
      · omega

variable (d) in
/-- The strategies of the run on the matrix graph. -/
def matrixRun (t : ℕ) : (matrixGraph d).PositionalStrategy :=
  restrictStrategy (matrixShape d t).strategy fun v => matrixShape_isKept t v

theorem liftStrategy_matrixRun (t : ℕ) :
    liftStrategy (matrixRun d t) = (matrixShape d t).strategy :=
  rfl

/-- **The start strategy of the matrix graph is that of the multigraph mapped by successor**:
both choose a move to the same target at every vertex. -/
theorem target_matrixStart (v : Vertex d) :
    (matrixGraph d).target (matrixRun d 0 v).1 = (graph d).target (startStrategy d v).1 := by
  have hstart : startStrategy d = (lapShape .a (word 0) 0 (.first : GateShape d)).strategy := by
    rw [← runStrategy_zero, show (0 : ℕ) = 3 * 0 from rfl, runStrategy_three_mul (Nat.zero_le _)]
    simp [activeSide, baseSuffix, baseGate]
  rw [hstart]
  change ((matrixShape d 0).move v).target =
    ((lapShape .a (word 0) 0 (.first : GateShape d)).move v).target
  rw [matrixShape_zero]
  cases v with
  | lane r k p j =>
      cases r with
      | a =>
          rw [Shape.move_lane_of_lap rfl, Shape.move_lane_of_lap rfl, word_zero]
          have hj := j.isLt
          cases p
          · simp
          · by_cases h4 : (j : ℕ) = 4
            · simp [h4, Move.target, advanceTarget]
            · simp [Move.target, show ¬5 ≤ (j : ℕ) + 1 by omega, show ¬5 ≤ (j : ℕ) by omega]
      | b => rfl
  | head r k => cases r <;> rfl
  | laneGate i p j => rfl
  | headGate i => rfl

/-! ### Runs on the matrix graph -/

/-- **Every run on the matrix graph from its start strategy follows the run** `matrixRun`, for
`d ≥ 2`: it has at most `6 · 2^d + 3` steps and its strategies are those of `matrixRun`, whatever
choices the rule leaves open and whatever mean–bias pairs it uses. -/
theorem eq_matrixRun_of_isRun (hd : 2 ≤ d) {choice : ℕ → (matrixGraph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (matrixWeight d) choice mean bias n)
    (hstart : choice 0 = matrixRun d 0) :
    n ≤ 6 * 2 ^ d + 3 ∧ ∀ t ≤ n, choice t = matrixRun d t := by
  have hlift : IsRun (weight d) (fun t => liftStrategy (choice t)) mean bias n :=
    (isRun_liftStrategy_iff isDominatedOutside).2 hrun
  rw [← runLength_eq]
  obtain ⟨hle, heq⟩ := hlift.eq_of_forced (π := fun t => (matrixShape d t).strategy)
    (η := runMean d) (x := matrixBias d) (fun _ ht => isMeanBias_matrix ht)
    (fun _ ht => hasDistinctCycleMeans_matrix (by omega) ht) (fun _ ht => (isStep_matrix hd ht).2)
    (not_isStep_matrix hd) (by rw [hstart]; rfl)
  exact ⟨hle, fun t ht => liftStrategy_injective ((heq t ht).trans (liftStrategy_matrixRun t).symm)⟩

/-- **An exponential forced run on the max-plus matrix.**  For `d ≥ 2`, every run of Howard's
algorithm on the matrix graph from its start strategy whose last strategy admits no step has
exactly `6 · 2^d + 3` steps, whatever choices the rule leaves open and whatever normalization of
the bias it uses. -/
theorem length_eq_of_isRun_matrix (hd : 2 ≤ d) {choice : ℕ → (matrixGraph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (matrixWeight d) choice mean bias n)
    (hstart : choice 0 = matrixRun d 0)
    (hlast : ∀ choice', ¬IsStep (matrixWeight d) (choice n) (mean n) (bias n) choice') :
    n = 6 * 2 ^ d + 3 := by
  obtain ⟨hle, heq⟩ := eq_matrixRun_of_isRun hd hrun hstart
  rw [← runLength_eq] at hle ⊢
  by_contra hne
  have hlt : n < runLength d := lt_of_le_of_ne hle hne
  have hlift : IsRun (weight d) (fun t => liftStrategy (choice t)) mean bias n :=
    (isRun_liftStrategy_iff isDominatedOutside).2 hrun
  have hpair := hlift.isMeanBias n le_rfl
  have hcn : liftStrategy (choice n) = (matrixShape d n).strategy := by
    rw [heq n le_rfl]
    rfl
  rw [hcn] at hpair
  have hstep := (isStep_iff_of_hasDistinctCycleMeans hpair (isMeanBias_matrix hlt.le)
    (hasDistinctCycleMeans_matrix (by omega) hlt.le)).2 (isStep_matrix hd hlt).1
  rw [← liftStrategy_matrixRun n, ← liftStrategy_matrixRun (n + 1)] at hstep
  rw [heq n le_rfl] at hlast
  exact hlast _ ((isStep_liftStrategy_iff isDominatedOutside).1 hstep)

/-- **A run on the matrix that stops after `6 · 2^d + 3` steps**: for `d ≥ 2` there is a run of
`6 · 2^d + 3` steps on the matrix graph from its start strategy whose last strategy admits no
step. -/
theorem exists_isRun_stops_matrix (hd : 2 ≤ d) :
    ∃ (choice : ℕ → (matrixGraph d).PositionalStrategy) (mean bias : ℕ → Vertex d → ℝ),
      IsRun (matrixWeight d) choice mean bias (6 * 2 ^ d + 3) ∧ choice 0 = matrixRun d 0 ∧
        ∀ choice', ¬IsStep (matrixWeight d) (choice (6 * 2 ^ d + 3)) (mean (6 * 2 ^ d + 3))
          (bias (6 * 2 ^ d + 3)) choice' := by
  refine ⟨matrixRun d, runMean d, matrixBias d, ?_, rfl, fun choice' hstep => ?_⟩
  · rw [← runLength_eq]
    exact (isRun_liftStrategy_iff isDominatedOutside).1 ⟨fun _ ht => isMeanBias_matrix ht,
      fun _ ht => (isStep_matrix hd ht).1, fun _ ht => inheritsBias_matrix hd ht⟩
  · rw [← runLength_eq] at hstep
    exact not_isStep_matrix hd _ ((isStep_liftStrategy_iff isDominatedOutside).2 hstep)

/-- The positive integer weights `Q (w + 256d) + 1` on the matrix graph are a positive affine
change of its weights. -/
theorem matrix_intWeight_eq :
    (fun m : MatrixMove d => intWeight d m.1) = fun m =>
      (gatedScale d : ℝ) * matrixWeight d m + ((gatedScale d : ℝ) * (256 * d) + 1) := by
  funext m
  rw [intWeight_eq]

/-- **The forced run on the matrix persists with positive integer weights**: for `d ≥ 2` every
run of the weights `Q (w + 256d) + 1` on the matrix graph from its start strategy follows
`matrixRun`. -/
theorem eq_matrixRun_of_isRun_intWeight (hd : 2 ≤ d)
    {choice : ℕ → (matrixGraph d).PositionalStrategy} {mean bias : ℕ → Vertex d → ℝ} {n : ℕ}
    (hrun : IsRun (fun m : MatrixMove d => intWeight d m.1) choice mean bias n)
    (hstart : choice 0 = matrixRun d 0) :
    n ≤ 6 * 2 ^ d + 3 ∧ ∀ t ≤ n, choice t = matrixRun d t := by
  rw [matrix_intWeight_eq] at hrun
  exact eq_matrixRun_of_isRun hd (isRun_of_affine (gatedScale_pos (by omega)) hrun) hstart

/-- **An exponential forced run on a max-plus matrix with positive integer weights of `O(d)`
bits**: for `d ≥ 2`, every run of the weights `Q (w + 256d) + 1` on the matrix graph from its
start strategy whose last strategy admits no step has exactly `6 · 2^d + 3` steps. -/
theorem length_eq_of_isRun_matrix_intWeight (hd : 2 ≤ d)
    {choice : ℕ → (matrixGraph d).PositionalStrategy} {mean bias : ℕ → Vertex d → ℝ} {n : ℕ}
    (hrun : IsRun (fun m : MatrixMove d => intWeight d m.1) choice mean bias n)
    (hstart : choice 0 = matrixRun d 0)
    (hlast : ∀ choice', ¬IsStep (fun m : MatrixMove d => intWeight d m.1) (choice n) (mean n)
      (bias n) choice') :
    n = 6 * 2 ^ d + 3 := by
  have hQ := gatedScale_pos (d := d) (by omega)
  rw [matrix_intWeight_eq] at hrun hlast
  exact length_eq_of_isRun_matrix hd (isRun_of_affine hQ hrun) hstart
    fun choice' h => hlast choice' ((isStep_of_affine hQ).2 h)

end Maths.HowardGated
