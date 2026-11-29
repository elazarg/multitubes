/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# The gated two-ring instance of Howard's algorithm

This file builds a weighted directed multigraph, the gated two-ring instance, together with a
start strategy and a sequence of `6 · 2^d + 4` positional strategies on it
(`Maths.HowardGated.runStrategy`) that implement a binary counter, for the study of Howard's
algorithm in the form of Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat
(`Maths.HowardIteration.IsStep`).  The steps between consecutive strategies are not treated in
this file.

**Rings, blocks and lanes.**  There are two rings of blocks (`Maths.HowardGated.Side`), ring `A`
of `d` blocks and ring `B` of `3d` blocks, with block indices starting at zero and wrapping in
their own ring (`Maths.HowardGated.cyclicSucc`).  Block `k` of ring `B` carries the bit
`k mod d` (`Maths.HowardGated.bitPos`), and block `i` of ring `A` the bit `i`.  Each block has a
*head* and two *lanes* `p = 0, 1`, here `false, true`; each lane has five vertices
`j = 0, …, 4`, and its *root* is `j = 0`.  A lane vertex *resets* to its head with weight `-24` or
*advances* one place with weight `0`, except that the advance at `j = 4` goes to the head and
pays the last-advance reward `r^p` of the block (`Maths.HowardGated.lastReward`).  A head
*enters* either root of the next block of its ring with weight `0`.  With
`f_i = 2^(i - d)` (`Maths.HowardGated.bitWeight`), `ε = 3 / (d 2^(d+1))`
(`Maths.HowardGated.perturbation`) and `K_h = 64 (h - 4d)` (`Maths.HowardGated.exitOffset`), the
last-advance rewards are, for `0 ≤ i < d`,

| block | `r^0` | `r^1` |
| --- | --- | --- |
| `A_i` | `0` | `f_i` |
| `B_i` | `0` | `0` |
| `B_(d+i)` | `-16` | `0` |
| `B_(2d+i)` | `16 + ε` | `3 f_i + ε` |

**Exits and private gates.**  Every lane vertex and head has one more move, its *exit*.  At block
`B_k`, with `i = k mod d`, the lane vertex `(p, j)` exits to root `p` of `A_i` with weight
`K_k + j`, and the head exits to the head of `A_(i-1)` with weight `K_k + 24`.  In ring `A` an
exit has weight `0` and goes to a *private gate* of its vertex
(`Maths.HowardGated.Vertex.laneGate`, `Maths.HowardGated.Vertex.headGate`).  The gate of the lane
vertex `(p, j)` of `A_i` has two moves, in this order: to root `p` of `B_(d+i)` with weight
`K_i + j`, and to root `1 - p` of `B_i` with weight `K_i + j + 8`.  The gate of the head of `A_i`
moves to the head of `B_(d+i-1)` with weight `K_i + 24`, or to the head of `B_(i-1)` with weight
`K_i + 32`.  The graph (`Maths.HowardGated.graph`) has `55d` vertices and `154d` moves, with
weights `Maths.HowardGated.weight`.

**Shapes.**  Every positional strategy of the run is described by a *shape*
(`Maths.HowardGated.Shape`): for each lane either *exit* at every vertex or a *suffix length*
`s`, meaning that exactly the last `s` vertices of the lane advance and the others reset; for
each head the lane it enters or its exit; and for each private gate whether it takes its second
move.  A word `b` with bits `b_0, b_1, …` selects lane `b_(k mod d)` in block `k`; its *lap*
(`Maths.HowardGated.RingShape.lap`) advances along the selected lanes, gives every opposite lane
one suffix length, and lets each head enter the selected root of the next block, except that the
last head of an *open* lap exits.

**The run.**  Write `P = 2^(d+1) - 1`.  For `n ≤ P` the strategy after `3n` steps
(`Maths.HowardGated.baseShape`) is the closed lap of the word `⌊n / 2⌋` in ring `A` for even `n`
and in ring `B` for odd `n`, with opposite suffix length `0` for `n = 0` and `2` otherwise, while
every lane vertex and head of the other ring exits.  The two strategies in between
(`Maths.HowardGated.passageShape`) build the lap of the next word in the other ring, first open
with opposite suffix length one and then closed with suffix length two, while the opposite
suffixes of the old ring grow by one each time.  The six strategies after `3P` steps
(`Maths.HowardGated.finalShape`) complete the lanes and change the heads that end the run.  The
private gates follow `Maths.HowardGated.GateShape.ofWord`, which takes the first move except at
the lane vertices `(p, j)` of `A_i` with `p ≠ b_i` and at most one zero among `b_0, …, b_i`, and
at the heads of `A_i` with no zero among `b_0, …, b_(i-1)`.  The run's strategies are
`Maths.HowardGated.runStrategy`, of which there are `6 · 2^d + 4`
(`Maths.HowardGated.runLength`), and the first is the start strategy
`Maths.HowardGated.startStrategy` (`Maths.HowardGated.runStrategy_zero`): the heads of `A` enter
lane zero, lane zero of `A` advances, lane one of `A` resets, every lane vertex and head of `B`
exits, and every private gate takes its first move.

## Main definitions

* `Maths.HowardGated.Side`, `Maths.HowardGated.Vertex`, `Maths.HowardGated.Move`: the rings, the
  vertices and the moves.
* `Maths.HowardGated.graph` and `Maths.HowardGated.weight`: the weighted directed multigraph.
* `Maths.HowardGated.Shape` and `Maths.HowardGated.Shape.strategy`: shapes and their positional
  strategies.
* `Maths.HowardGated.RingShape.lap`, `Maths.HowardGated.RingShape.exits`,
  `Maths.HowardGated.GateShape.ofWord`, `Maths.HowardGated.lapShape`: laps, exiting rings,
  private gates, and the strategies with one lap.
* `Maths.HowardGated.startStrategy`: the start strategy.
* `Maths.HowardGated.baseShape`, `Maths.HowardGated.passageShape`,
  `Maths.HowardGated.finalShape`, `Maths.HowardGated.runShape`,
  `Maths.HowardGated.runStrategy`, `Maths.HowardGated.runLength`: the strategies of the run.

## Main results

* `Maths.HowardGated.Shape.source_move`: a shape chooses a move out of every vertex.
* `Maths.HowardGated.runStrategy_zero`: the run starts at the start strategy.
* `Maths.HowardGated.runShape_three_mul`, `Maths.HowardGated.runShape_three_mul_add_one`,
  `Maths.HowardGated.runShape_three_mul_add_two`, `Maths.HowardGated.runShape_final`: the shapes
  of the run by position.
* `Maths.HowardGated.runLength_eq`: the run has `3 (2^(d+1) - 1) + 6 = 6 · 2^d + 3` steps.

## Implementation notes

Lanes are indexed by `Bool`, with lane `p = 1` written `true`, so that a word is a function
`ℕ → Bool`, the bits `Nat.testBit l` of a number `l` in the run.  Blocks of both rings are
indexed by `Fin (Side.size d r)`, and the functions of blocks used in sums (`lastReward`,
`bitPos`) take the block index in `ℕ`.  Position and group of a block of ring `B` are computed
by comparisons with `d` and `2d` rather than by division, so that index arithmetic stays linear.

## References

* J. Cochet-Terrasson, G. Cohen, S. Gaubert, M. McGettrick and J.-P. Quadrat, *Numerical
  computation of spectral elements in max-plus algebra*, IFAC Conference on System Structure and
  Control, Nantes, 1998.
* H. Zhong and Y. Ye, *Policy Iteration Is Not Polynomial for Deterministic Markov Decision
  Processes*, Section 5.

## Tags

Howard's algorithm, policy iteration, max-plus, lower bound, exponential run, binary counter,
Zhong–Ye family
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset EdgeGraph

/-! ### Rings and blocks -/

/-- The two rings of the instance: ring `A` with `d` blocks and ring `B` with `3d` blocks. -/
inductive Side : Type
  /-- Ring `A`. -/
  | a
  /-- Ring `B`. -/
  | b
  deriving DecidableEq

/-- The two rings form a finite type. -/
instance : Fintype Side where
  elems := {.a, .b}
  complete side := by cases side <;> simp

/-- The number of blocks of a ring: `d` for ring `A` and `3d` for ring `B`. -/
def Side.size (d : ℕ) : Side → ℕ
  | .a => d
  | .b => 3 * d

/-- Ring `A` has `d` blocks. -/
@[simp]
theorem Side.size_a (d : ℕ) : Side.a.size d = d := rfl

/-- Ring `B` has `3d` blocks. -/
@[simp]
theorem Side.size_b (d : ℕ) : Side.b.size d = 3 * d := rfl

/-- The next block of a ring of `n` blocks: `k + 1` modulo `n`. -/
def cyclicSucc {n : ℕ} (k : Fin n) : Fin n :=
  ⟨if (k : ℕ) + 1 < n then (k : ℕ) + 1 else 0, by have := k.isLt; split <;> omega⟩

/-- The previous block of a ring of `n` blocks: `k - 1` modulo `n`. -/
def cyclicPred {n : ℕ} (k : Fin n) : Fin n :=
  ⟨if (k : ℕ) = 0 then n - 1 else (k : ℕ) - 1, by have := k.isLt; split <;> omega⟩

/-- The value of the next block. -/
theorem val_cyclicSucc {n : ℕ} (k : Fin n) :
    (cyclicSucc k : ℕ) = if (k : ℕ) + 1 < n then (k : ℕ) + 1 else 0 := rfl

/-- The value of the previous block. -/
theorem val_cyclicPred {n : ℕ} (k : Fin n) :
    (cyclicPred k : ℕ) = if (k : ℕ) = 0 then n - 1 else (k : ℕ) - 1 := rfl

variable (d : ℕ)

/-- The bit carried by block `k` of a ring: `k` itself in ring `A`, and `k mod d` in ring `B`,
computed for `k < 3d` by comparisons with `d` and `2d`. -/
def bitPos : Side → ℕ → ℕ
  | .a, k => k
  | .b, k => if k < d then k else if k < 2 * d then k - d else k - 2 * d

variable {d}

/-- A block of ring `B` carries a bit below `d`. -/
theorem bitPos_b_lt {k : ℕ} (hk : k < 3 * d) : bitPos d .b k < d := by
  simp only [bitPos]
  split_ifs <;> omega

/-- The bit carried by a block of ring `B`, as a block of ring `A`. -/
def bitOf (k : Fin (Side.b.size d)) : Fin d :=
  ⟨bitPos d .b k, bitPos_b_lt k.isLt⟩

/-- Block `B_i` of ring `B`, for a block `i` of ring `A`. -/
def firstBlock (i : Fin d) : Fin (Side.b.size d) :=
  ⟨i, by simp only [Side.size_b]; omega⟩

/-- Block `B_(d+i)` of ring `B`, for a block `i` of ring `A`. -/
def middleBlock (i : Fin d) : Fin (Side.b.size d) :=
  ⟨d + i, by simp only [Side.size_b]; omega⟩

/-! ### Weights -/

variable (d)

/-- The weight `f_i = 2^(i - d)` of bit `i`. -/
def bitWeight (i : ℕ) : ℝ :=
  2 ^ i / 2 ^ d

/-- The perturbation `ε = 3 / (d 2^(d+1))`. -/
def perturbation : ℝ :=
  3 / (d * 2 ^ (d + 1))

/-- The exit offset `K_h = 64 (h - 4d)`. -/
def exitOffset (h : ℕ) : ℝ :=
  64 * ((h : ℝ) - 4 * d)

/-- The last-advance reward `r^p` of block `k` of a ring: `f_i` on lane one of `A_i` and `0` on
its lane zero; `0` on both lanes of `B_i`; `-16` and `0` on lanes zero and one of `B_(d+i)`; and
`16 + ε` and `3 f_i + ε` on lanes zero and one of `B_(2d+i)`. -/
def lastReward : Side → ℕ → Bool → ℝ
  | .a, i, p => if p then bitWeight d i else 0
  | .b, k, p =>
    if k < d then 0
    else if k < 2 * d then (if p then 0 else -16)
    else if p then 3 * bitWeight d (k - 2 * d) + perturbation d else 16 + perturbation d

/-! ### Vertices, moves and the graph -/

/-- The vertices of the instance: the five vertices of each lane, the head of each block, and
the private gates of the lane vertices and heads of ring `A`. -/
inductive Vertex : Type
  /-- The vertex at position `j` of lane `p` of block `k` of ring `r`; its root is `j = 0`. -/
  | lane (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5)
  /-- The head of block `k` of ring `r`. -/
  | head (r : Side) (k : Fin (r.size d))
  /-- The private gate of the vertex at position `j` of lane `p` of block `A_i`. -/
  | laneGate (i : Fin d) (p : Bool) (j : Fin 5)
  /-- The private gate of the head of block `A_i`. -/
  | headGate (i : Fin d)
  deriving DecidableEq, Fintype

/-- The moves of the instance. -/
inductive Move : Type
  /-- A lane vertex resets to its head. -/
  | reset (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5)
  /-- A lane vertex advances one place, or to its head from position `4`. -/
  | advance (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5)
  /-- A lane vertex exits: in ring `A` to its private gate, in ring `B` to a root of ring `A`. -/
  | exit (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5)
  /-- A head enters root `p` of the next block of its ring. -/
  | enter (r : Side) (k : Fin (r.size d)) (p : Bool)
  /-- A head exits: in ring `A` to its private gate, in ring `B` to a head of ring `A`. -/
  | headExit (r : Side) (k : Fin (r.size d))
  /-- A move of the private gate of a lane vertex of ring `A`: its first move for
  `second = false`, its second for `second = true`. -/
  | laneGateMove (i : Fin d) (p : Bool) (j : Fin 5) (second : Bool)
  /-- A move of the private gate of a head of ring `A`: its first move for `second = false`, its
  second for `second = true`. -/
  | headGateMove (i : Fin d) (second : Bool)

variable {d}

/-- The vertex a move starts at. -/
def Move.source : Move d → Vertex d
  | .reset r k p j => .lane r k p j
  | .advance r k p j => .lane r k p j
  | .exit r k p j => .lane r k p j
  | .enter r k _ => .head r k
  | .headExit r k => .head r k
  | .laneGateMove i p j _ => .laneGate i p j
  | .headGateMove i _ => .headGate i

/-- The target of an advance: the next vertex of the lane, or the head from position `4`. -/
def advanceTarget (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) : Vertex d :=
  if h : (j : ℕ) + 1 < 5 then .lane r k p ⟨j + 1, h⟩ else .head r k

/-- The vertex a move ends at. -/
def Move.target : Move d → Vertex d
  | .reset r k _ _ => .head r k
  | .advance r k p j => advanceTarget r k p j
  | .exit .a k p j => .laneGate k p j
  | .exit .b k p _ => .lane .a (bitOf k) p 0
  | .enter r k p => .lane r (cyclicSucc k) p 0
  | .headExit .a k => .headGate k
  | .headExit .b k => .head .a (cyclicPred (bitOf k))
  | .laneGateMove i p _ false => .lane .b (middleBlock i) p 0
  | .laneGateMove i p _ true => .lane .b (firstBlock i) (!p) 0
  | .headGateMove i false => .head .b (cyclicPred (middleBlock i))
  | .headGateMove i true => .head .b (cyclicPred (firstBlock i))

variable (d)

/-- The directed multigraph of the instance. -/
def graph : EdgeGraph (Vertex d) (Move d) where
  source := Move.source
  target := Move.target

/-- The weights of the moves. -/
def weight : Move d → ℝ
  | .reset .. => -24
  | .advance r k p j => if (j : ℕ) + 1 < 5 then 0 else lastReward d r k p
  | .exit .a .. => 0
  | .exit .b k _ j => exitOffset d k + j
  | .enter .. => 0
  | .headExit .a _ => 0
  | .headExit .b k => exitOffset d k + 24
  | .laneGateMove i _ j second => exitOffset d i + j + if second then 8 else 0
  | .headGateMove i second => exitOffset d i + if second then 32 else 24

/-! ### Shapes of positional strategies -/

/-- The shape of a positional strategy on one ring: for each lane its suffix length, or `none`
when every vertex of the lane exits; for each head the lane it enters, or `none` when it
exits. -/
@[ext]
structure RingShape (r : Side) where
  /-- The suffix length of each lane, `none` when the lane exits. -/
  lane : Fin (r.size d) → Bool → Option ℕ
  /-- The lane each head enters, `none` when the head exits. -/
  head : Fin (r.size d) → Option Bool

/-- The choices of the private gates: `true` for the second move. -/
@[ext]
structure GateShape where
  /-- Whether the private gates of lane `p` of block `A_i` take their second move. -/
  lane : Fin d → Bool → Bool
  /-- Whether the private gate of the head of block `A_i` takes its second move. -/
  head : Fin d → Bool

/-- The shape of a positional strategy: a shape on each ring and the choices of the private
gates. -/
@[ext]
structure Shape where
  /-- The shape on each ring. -/
  ring : (r : Side) → RingShape d r
  /-- The choices of the private gates. -/
  gate : GateShape d

variable {d}

/-- The move a shape chooses at a vertex.  A lane with suffix length `s` advances at position
`j` exactly when `5 ≤ j + s`. -/
def Shape.move (σ : Shape d) : Vertex d → Move d
  | .lane r k p j =>
    match (σ.ring r).lane k p with
    | none => .exit r k p j
    | some s => if 5 ≤ (j : ℕ) + s then .advance r k p j else .reset r k p j
  | .head r k =>
    match (σ.ring r).head k with
    | none => .headExit r k
    | some p => .enter r k p
  | .laneGate i p j => .laneGateMove i p j (σ.gate.lane i p)
  | .headGate i => .headGateMove i (σ.gate.head i)

/-- A shape chooses a move out of every vertex. -/
theorem Shape.source_move (σ : Shape d) (vertex : Vertex d) :
    (graph d).source (σ.move vertex) = vertex := by
  cases vertex with
  | lane r k p j =>
    simp only [Shape.move]
    split
    · rfl
    · split <;> rfl
  | head r k =>
    simp only [Shape.move]
    split <;> rfl
  | laneGate i p j => rfl
  | headGate i => rfl

/-- The positional strategy of a shape. -/
def Shape.strategy (σ : Shape d) : (graph d).PositionalStrategy :=
  fun vertex => ⟨σ.move vertex, σ.source_move vertex⟩

/-- The move of the strategy of a shape. -/
@[simp]
theorem Shape.strategy_apply (σ : Shape d) (vertex : Vertex d) :
    (σ.strategy vertex : Move d) = σ.move vertex := rfl

/-- The successor of a vertex under the strategy of a shape. -/
theorem Shape.next_strategy (σ : Shape d) (vertex : Vertex d) :
    σ.strategy.next vertex = (σ.move vertex).target := rfl

/-! ### Laps and private gates -/

variable (d) in
/-- The number of zeros among the bits `b_0, …, b_(i-1)` of a word. -/
def zerosBelow (b : ℕ → Bool) (i : ℕ) : ℕ :=
  ((range i).filter fun m => b m = false).card

/-- The lap of a word `b` on a ring: the lane `b (bitPos k)` of block `k` advances throughout,
the opposite lane has suffix length `s`, and each head enters the selected root of the next
block, except that the last head exits when the lap is open (`closed = false`). -/
def RingShape.lap {r : Side} (b : ℕ → Bool) (s : ℕ) (closed : Bool) : RingShape d r where
  lane k p := if p = b (bitPos d r k) then some 5 else some s
  head k :=
    if closed = true ∨ (k : ℕ) + 1 < r.size d then some (b (bitPos d r (cyclicSucc k)))
    else none

/-- Every lane vertex and head of a ring exits. -/
def RingShape.exits {r : Side} : RingShape d r where
  lane _ _ := none
  head _ := none

/-- Every private gate takes its first move. -/
def GateShape.first : GateShape d where
  lane _ _ := false
  head _ := false

/-- The private gates of the lane vertices take their first move, and those of the heads their
first move except at block `A_0`. -/
def GateShape.opening : GateShape d where
  lane _ _ := false
  head i := decide ((i : ℕ) = 0)

/-- The private gates of a word `b`: the gate of the lane vertex `(p, j)` of `A_i` takes its
second move exactly when `p ≠ b_i` and at most one of `b_0, …, b_i` is zero, and the gate of the
head of `A_i` exactly when none of `b_0, …, b_(i-1)` is zero. -/
def GateShape.ofWord (b : ℕ → Bool) : GateShape d where
  lane i p := decide (p ≠ b i ∧ zerosBelow b (i + 1) ≤ 1)
  head i := decide (zerosBelow b i = 0)

/-- Every private gate takes its second move. -/
def GateShape.second : GateShape d where
  lane _ _ := true
  head _ := true

variable (d) in
/-- The private gates at the end of the run: the gates of lane one and of the heads take their
first move, and those of lane zero their second move exactly when `d ≤ 4`. -/
def GateShape.final : GateShape d where
  lane _ p := !p && decide (d ≤ 4)
  head _ := false

/-- The strategy with one closed lap: the closed lap of the word `b` with opposite suffix length
`s` on ring `R`, every lane vertex and head of the other ring exits, and the private gates follow
`g`. -/
def lapShape (R : Side) (b : ℕ → Bool) (s : ℕ) (g : GateShape d) : Shape d where
  ring r := if r = R then .lap b s true else .exits
  gate := g

/-! ### The start strategy -/

variable (d) in
/-- The shape of the start strategy: the heads of `A` enter lane zero, lane zero of `A` advances
and lane one of `A` resets, every lane vertex and head of `B` exits, and every private gate takes
its first move. -/
def startShape : Shape d where
  ring
    | .a => ⟨fun _ p => some (if p then 0 else 5), fun _ => some false⟩
    | .b => .exits
  gate := .first

variable (d) in
/-- The start strategy. -/
def startStrategy : (graph d).PositionalStrategy :=
  (startShape d).strategy

/-! ### The strategies of the run -/

/-- The ring holding the encoded closed walk after `3n` steps: `A` for even `n`, `B` for odd
`n`. -/
def activeSide (n : ℕ) : Side :=
  if n % 2 = 0 then .a else .b

/-- The word encoded after `3n` steps: the bits of `⌊n / 2⌋`. -/
def word (n : ℕ) : ℕ → Bool :=
  (n / 2).testBit

/-- The opposite suffix length in the active ring after `3n` steps: `0` at the start and `2`
afterwards. -/
def baseSuffix (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2

variable (d) in
/-- The private gates after `3n` steps: the first moves at the start, and afterwards the gates of
the word `⌊(n - 1) / 2⌋`. -/
def baseGate (n : ℕ) : GateShape d :=
  if n = 0 then .first else .ofWord ((n - 1) / 2).testBit

variable (d) in
/-- The shape after `3n` steps: the closed lap of `word n` on `activeSide n` with opposite suffix
length `baseSuffix n`, the other ring exiting, and the private gates `baseGate d n`. -/
def baseShape (n : ℕ) : Shape d :=
  lapShape (activeSide n) (word n) (baseSuffix n) (baseGate d n)

variable (d) in
/-- The shape after `3n + φ` steps for `φ = 1, 2`: on the active ring the closed lap of `word n`
with opposite suffix length `baseSuffix n + φ`; on the other ring the lap of `word (n + 1)` with
opposite suffix length `φ`, open for `φ = 1` and closed for `φ = 2`.  While ring `B` is built the
private gates are `GateShape.opening` and then those of `word n`; while ring `A` is built they
are unchanged. -/
def passageShape (n φ : ℕ) : Shape d where
  ring r :=
    if r = activeSide n then .lap (word n) (baseSuffix n + φ) true
    else .lap (word (n + 1)) φ (decide (φ = 2))
  gate :=
    if n % 2 = 0 then (if φ = 1 then .opening else .ofWord (word n)) else baseGate d n

variable (d) in
/-- The shape after `3 (2^(d+1) - 1) + s` steps for `1 ≤ s ≤ 6`.  In ring `B` lane one advances
throughout and lane zero has suffix length `min (s + 2) 5`; its heads enter lane one, except that
for `s ≥ 4` the heads of `B_(2d-1), …, B_(3d-2)` enter lane zero.  In ring `A` lane zero advances
throughout and lane one has suffix length `min s 5`; the last head exits, and the other heads
enter lane zero for `s ≤ 5` and lane one for `s = 6`.  The private gates are those of the word of
ones for `s ≤ 3`, all second for `s = 4`, and `GateShape.final` afterwards. -/
def finalShape (s : ℕ) : Shape d where
  ring
    | .a =>
      ⟨fun _ p => some (if p then min s 5 else 5),
        fun k => if (k : ℕ) + 1 < d then some (decide (s = 6)) else none⟩
    | .b =>
      ⟨fun _ p => some (if p then 5 else min (s + 2) 5),
        fun k => some (decide (s ≤ 3 ∨ (k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d))⟩
  gate :=
    if s ≤ 3 then .ofWord (word (2 ^ (d + 1) - 1)) else if s = 4 then .second else .final d

variable (d) in
/-- The number of passages between the two rings, `2^(d+1) - 1`. -/
def passages : ℕ :=
  2 ^ (d + 1) - 1

variable (d) in
/-- The shape of the run after `t` steps. -/
def runShape (t : ℕ) : Shape d :=
  if t < 3 * passages d then
    if t % 3 = 0 then baseShape d (t / 3) else passageShape d (t / 3) (t % 3)
  else if t = 3 * passages d then baseShape d (passages d)
  else finalShape d (t - 3 * passages d)

variable (d) in
/-- The positional strategy of the run after `t` steps. -/
def runStrategy (t : ℕ) : (graph d).PositionalStrategy :=
  (runShape d t).strategy

variable (d) in
/-- The number of steps of the run, `3 (2^(d+1) - 1) + 6`. -/
def runLength : ℕ :=
  3 * passages d + 6

/-! ### The run by position -/

/-- The run's length is `6 · 2^d + 3`. -/
theorem runLength_eq : runLength d = 6 * 2 ^ d + 3 := by
  have h : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  simp only [runLength, passages, pow_succ] at h ⊢
  omega

/-- After `3n` steps, `n ≤ 2^(d+1) - 1`, the run is at the base shape. -/
theorem runShape_three_mul {n : ℕ} (hn : n ≤ passages d) :
    runShape d (3 * n) = baseShape d n := by
  unfold runShape
  split_ifs with h1 h2 h3 <;> first | omega | (congr 1; omega)

/-- After `3n + 1` steps, `n < 2^(d+1) - 1`, the run has opened the next lap. -/
theorem runShape_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    runShape d (3 * n + 1) = passageShape d n 1 := by
  unfold runShape
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1 <;> omega

/-- After `3n + 2` steps, `n < 2^(d+1) - 1`, the run has closed the next lap. -/
theorem runShape_three_mul_add_two {n : ℕ} (hn : n < passages d) :
    runShape d (3 * n + 2) = passageShape d n 2 := by
  unfold runShape
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1 <;> omega

/-- After `3 (2^(d+1) - 1) + s` steps, `1 ≤ s`, the run is at the final shapes. -/
theorem runShape_final {s : ℕ} (hs : 1 ≤ s) :
    runShape d (3 * passages d + s) = finalShape d s := by
  unfold runShape
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-- The run starts at the start strategy. -/
theorem runStrategy_zero : runStrategy d 0 = startStrategy d := by
  have hshape : runShape d 0 = startShape d := by
    rw [show (0 : ℕ) = 3 * 0 from rfl, runShape_three_mul (Nat.zero_le _)]
    refine Shape.ext (funext fun r => ?_) rfl
    cases r with
    | a =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · cases p <;> simp [baseShape, lapShape, activeSide, RingShape.lap, word, startShape,
          baseSuffix]
      · simp [baseShape, lapShape, activeSide, RingShape.lap, word, startShape]
    | b => rfl
  rw [runStrategy, hshape, startStrategy]

end Maths.HowardGated
