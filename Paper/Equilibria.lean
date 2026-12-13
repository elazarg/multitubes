/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundarySynthesis
public import Maths.Multitubes.EquilibriumInformation
import Paper.Audit

/-!
# How many hidden vertices does a max-network need?

The declarations follow the order of the formalized statements of the paper. Definition
checks unfold the mathematical objects used in those statements. The paper gives the
arguments using Dilworth's theorem, the algorithm, and the hardness result.

## Main results

* `Maths.EquilibriaPaper.raise_floors`: Lemma 2.1.
* `Maths.EquilibriaPaper.projected_response`, `Maths.EquilibriaPaper.response_in_context`,
  `Maths.EquilibriaPaper.context_equivalence`, and `Maths.EquilibriaPaper.least_unforced_tuple`:
  Theorem 2.2.
* `Maths.EquilibriaPaper.single_port_decomposition`: Lemma 2.3.
* `Maths.EquilibriaPaper.strict_closure` and `Maths.EquilibriaPaper.strict_equilibria_forced`:
  Theorem 3.1.
* `Maths.EquilibriaPaper.port_generator_majorant`: Lemma 4.1.
* `Maths.EquilibriaPaper.hidden_assignment` and `Maths.EquilibriaPaper.hidden_antichain_bound`:
  Lemma 4.2.
* `Maths.EquilibriaPaper.summary_necessary` and `Maths.EquilibriaPaper.realize_from_chains`:
  Theorem 5.1.
* `Maths.EquilibriaPaper.layer_identity_closure`, `Maths.EquilibriaPaper.layer_member_equilibrium`,
  `Maths.EquilibriaPaper.layer_information_bound`, and
  `Maths.EquilibriaPaper.middle_layer_information_bound`: Proposition 7.1.
-/

@[expose] public section

namespace Maths.EquilibriaPaper

open Transport

universe u

variable {V E P : Type*} {G : EdgeGraph V E} {F : V → Type*}
  [∀ v, CompleteLinearOrder (F v)] {T : Transport G F}

/-- The Bellman operator joins the lower data with the incoming join. -/
theorem def_bellman (lower x : ∀ v, F v) :
    T.bellman lower x = lower ⊔ T.incomingSup x :=
  rfl

/-- **Lemma 2.1** (`lem:raise`). Raising the floors joins each original equilibrium with the
new least equilibrium, and every raised equilibrium arises in this way. -/
theorem raise_floors (hm : T.IsMonotone) (lower request x : ∀ v, F v) :
    T.bellman (lower ⊔ request) x = x ↔
      ∃ y, T.bellman lower y = y ∧ x = T.leastLaxMajorant (lower ⊔ request) ⊔ y :=
  bellman_sup_eq_iff_exists_fixed hm lower request x

section Response

variable [DecidableEq V]

/-- The least response restricts the least lax majorant after imposing all port requests. -/
theorem def_boundary_closure (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V)
    (z : ∀ p, F (port p)) (q : P) :
    boundaryClosure hm lower port z q = T.leastLaxMajorant
      (lower ⊔ ⨆ p, Function.update (⊥ : ∀ v, F v) (port p) (z p)) (port q) :=
  rfl

omit [DecidableEq V] in
/-- The unforced port tuples are the restrictions of equilibria at the original lower data. -/
theorem def_port_equilibria (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    z ∈ T.portEquilibria lower port ↔
      ∃ x, T.bellman lower x = x ∧ ∀ p, x (port p) = z p :=
  Iff.rfl

/-- A response joins the least response to the request with an unforced tuple. -/
theorem def_equilibrium_response {A : Type*} [CompleteLattice A]
    (C : ClosureOperator A) (S : Set A) (request z : A) :
    z ∈ equilibriumResponse C S request ↔ ∃ s ∈ S, z = C request ⊔ s :=
  Iff.rfl

/-- A context imposes port requests and equations on its own variables. -/
theorem def_equilibrium_feedback {A X : Type*} [CompleteLattice A]
    (C : ClosureOperator A) (S : Set A) (request : A → X → A) (external : A → X → X)
    (z : A) (y : X) :
    (z, y) ∈ equilibriumFeedback C S request external ↔
      z ∈ equilibriumResponse C S (request z y) ∧ external z y = y :=
  Iff.rfl

/-- **Theorem 2.2** (`thm:response`), the response at the ports after raising their floors. -/
theorem projected_response (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V)
    (request : ∀ p, F (port p)) :
    equilibriumResponse (boundaryClosure hm lower port) (T.portEquilibria lower port) request =
      T.portEquilibria
        (lower ⊔ ⨆ p, Function.update (⊥ : ∀ v, F v) (port p) (request p)) port :=
  equilibriumResponse_eq_portEquilibria hm lower port request

/-- **Theorem 2.2** (`thm:response`), elimination of the private variables of the piece. -/
theorem response_in_context {X : Type*} (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V)
    (request : (∀ p, F (port p)) → X → ∀ p, F (port p))
    (external : (∀ p, F (port p)) → X → X) (z : ∀ p, F (port p)) (y : X) :
    (z, y) ∈ equilibriumFeedback (boundaryClosure hm lower port) (T.portEquilibria lower port)
      request external ↔
      (∃ x, T.bellman (lower ⊔ ⨆ p, Function.update (⊥ : ∀ v, F v) (port p)
        (request z y p)) x = x ∧ ∀ p, x (port p) = z p) ∧ external z y = y :=
  mem_equilibriumFeedback_iff hm lower port request external z y

/-- **Theorem 2.2** (`thm:response`), equality of the two summaries is equivalent to agreement
in all contexts. The least tuple assumption holds for the summaries of transports. -/
theorem context_equivalence {A : Type*} [CompleteLattice A]
    {C D : ClosureOperator A} {S R : Set A} (hC : IsLeast S (C ⊥)) (hD : IsLeast R (D ⊥)) :
    (∀ (X : Type*) (request : A → X → A) (external : A → X → X),
      equilibriumFeedback C S request external = equilibriumFeedback D R request external) ↔
      C = D ∧ S = R :=
  equilibriumFeedback_eq_iff hC hD

/-- **Theorem 2.2** (`thm:response`), the unforced port tuples have the baseline as least
element. -/
theorem least_unforced_tuple (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) :
    IsLeast (T.portEquilibria lower port) (boundaryClosure hm lower port ⊥) :=
  isLeast_portEquilibria hm lower port

/-- **Lemma 2.3** (`lem:single`). On complete chains with finitely many ports, the least
response is the join of the single-port responses. -/
theorem single_port_decomposition [Finite P] [DecidableEq P] (hm : T.IsMonotone)
    (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    boundaryClosure hm lower port z =
      ⨆ p, boundaryClosure hm lower port (Function.update ⊥ p (z p)) :=
  boundaryClosure_eq_iSup_of_chain hm lower port z

end Response

section Strict

variable {B : P → Type u} [∀ p, CompleteLinearOrder (B p)] [DecidableEq P]

/-- The strict presentation keeps a response at its target when it strictly exceeds the
request there. -/
theorem def_strict_presentation (C : ClosureOperator (∀ p, B p)) (p q : P) (x : B p) :
    (strictPresentation C).edgeMap (p, q) x =
      ⨆ (a : B p) (_ : a ≤ x)
        (_ : Function.update (⊥ : ∀ p, B p) p a q < C (Function.update ⊥ p a) q),
          C (Function.update ⊥ p a) q :=
  rfl

/-- **Theorem 3.1** (`thm:strict`), the strict presentation has the original least response. -/
theorem strict_closure (C : ClosureOperator (∀ p, B p))
    (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))) :
    boundaryClosure (strictPresentation_isMonotone C) ⊥ id = C :=
  boundaryClosure_strictPresentation C hC

/-- **Theorem 3.1** (`thm:strict`), every strict equilibrium occurs in the original piece.
Distinct ports and single-port decomposition suffice. -/
theorem strict_equilibria_forced [DecidableEq V] (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (hi : Function.Injective port)
    (hC : ∀ z, boundaryClosure hm lower port z =
      ⨆ p, boundaryClosure hm lower port (Function.update ⊥ p (z p))) :
    (strictPresentation (boundaryClosure hm lower port)).portEquilibria ⊥ id ⊆
      T.portEquilibria lower port :=
  portEquilibria_strictPresentation_subset hm lower port hi hC

end Strict

/-- A port generator is a nonminimal member irreducible under binary joins of members. -/
theorem def_port_generator {A : Type*} [SemilatticeSup A] (S : Set A) (z : A) :
    IsPortGenerator S z ↔
      z ∈ S ∧ (∃ y ∈ S, y < z) ∧ ∀ a ∈ S, ∀ b ∈ S, z = a ⊔ b → z = a ∨ z = b :=
  Iff.rfl

/-- A hidden generator is a port generator distinct from every single-port response. -/
theorem def_hidden_generator {B : P → Type u} [∀ p, CompleteLattice (B p)] [DecidableEq P]
    (C : ClosureOperator (∀ p, B p)) (S : Set (∀ p, B p)) (z : ∀ p, B p) :
    IsHiddenGenerator C S z ↔
      IsPortGenerator S z ∧ ∀ (p : P) (a : B p), C (Function.update ⊥ p a) ≠ z :=
  Iff.rfl

/-- **Lemma 4.1** (`lem:generator`). A port generator is the restriction of one raised
majorant at a tight cycle vertex. -/
theorem port_generator_majorant [Finite V] [Finite E] [DecidableEq V]
    (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) {z : ∀ p, F (port p)}
    (hz : IsPortGenerator (T.portEquilibria lower port) z) :
    ∃ g ∈ T.tightRaisedMajorants lower, ∀ p, g (port p) = z p :=
  exists_tightRaisedMajorant_of_isPortGenerator hm lower port hz

/-- **Lemma 4.2** (`lem:assignment`), realization of each hidden generator at a hidden base,
with comparable tuples assigned to the same base. -/
theorem hidden_assignment [Finite V] [Finite E] [DecidableEq V] [DecidableEq P]
    (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) :
    ∃ base : {z // IsHiddenGenerator (boundaryClosure hm lower port)
        (T.portEquilibria lower port) z} → {v // v ∉ Set.range port},
      (∀ z, ∃ a : F (base z).val,
        ∀ p, T.leastLaxMajorant (lower ⊔ Function.update ⊥ (base z).val a) (port p) = z.val p) ∧
      ∀ z w, base z = base w → z.val ≤ w.val ∨ w.val ≤ z.val :=
  exists_hiddenGenerator_assignment hm lower port

/-- **Lemma 4.2** (`lem:assignment`), the hidden vertices bound the size of any antichain of
hidden generators. -/
theorem hidden_antichain_bound [Finite V] [Finite E] [DecidableEq V] [DecidableEq P]
    (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) {A : Set (∀ p, F (port p))}
    (hA : IsAntichain (· ≤ ·) A) (hh : ∀ z ∈ A,
      IsHiddenGenerator (boundaryClosure hm lower port) (T.portEquilibria lower port) z) :
    A.Finite ∧ A.ncard ≤ {v | v ∉ Set.range port}.ncard :=
  finite_ncard_le_hiddenVertices_of_isAntichain_hiddenGenerators hm lower port hA hh

section Synthesis

variable {B : P → Type u} [∀ p, CompleteLinearOrder (B p)] [DecidableEq P]

/-- The conditions on the closure and the unforced equilibrium set in Theorem 5.1
(`thm:realize`). -/
theorem def_summary (C : ClosureOperator (∀ p, B p)) (S : Set (∀ p, B p)) :
    IsEquilibriumSummary C S ↔
      (∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))) ∧ C ⊥ ∈ S ∧
      (∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) ∧ (∀ a ∈ S, C.IsClosed a) ∧
      (strictPresentation C).portEquilibria ⊥ id ⊆ S :=
  ⟨fun h => ⟨h.decompose, h.baseline, h.join, h.closed, h.forced⟩,
    fun ⟨hd, hb, hj, hc, hf⟩ => ⟨hd, hb, hj, hc, hf⟩⟩

/-- The visible presentation keeps strict contributions and also gives support to responses
which belong to the prescribed equilibrium set. -/
theorem def_equilibrium_presentation (C : ClosureOperator (∀ p, B p)) (S : Set (∀ p, B p))
    (p q : P) (x : B p) :
    (equilibriumPresentation C S).edgeMap (p, q) x = (strictPresentation C).edgeMap (p, q) x ⊔
      ⨆ (a : B p) (_ : a ≤ x) (_ : C (Function.update ⊥ p a) ∈ S),
        C (Function.update ⊥ p a) q :=
  rfl

/-- **Theorem 5.1** (`thm:realize`), necessity of the summary conditions at finitely many
distinct ports. The internal graph may be infinite. -/
theorem summary_necessary [Finite P] [DecidableEq V] (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (hi : Function.Injective port) :
    IsEquilibriumSummary (boundaryClosure hm lower port) (T.portEquilibria lower port) :=
  Transport.isEquilibriumSummary hm lower port hi

omit [DecidableEq P] in
/-- The hidden vertices carry identity loops and send the coordinates of the chosen tuple
to the ports. -/
theorem def_optional_chains {H : Type*} {K : H → Type u} [∀ h, CompleteLinearOrder (K h)]
    {R : EdgeGraph P E} (S : Transport R B) (emit : ∀ h, K h →o (∀ p, B p)) :
    (∀ e : E, (S.withOptionalChains emit).edgeMap (.inl e) = S.edgeMap e) ∧
    (∀ h : H, (S.withOptionalChains emit).edgeMap (.inr (.inl h)) = id) ∧
    (∀ (h : H) (p : P) (a : K h),
      (S.withOptionalChains emit).edgeMap (.inr (.inr (h, p))) a = emit h a p) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Theorem 5.1** (`thm:realize`), realization of both parts of the summary with one hidden
vertex per supplied chain. The finite chains emit tuples in the prescribed set, begin at the
baseline, and cover every hidden generator. -/
theorem realize_from_chains {H : Type*} [DecidableEq H] {K : H → Type u}
    [∀ h, CompleteLinearOrder (K h)] [∀ h, Finite (K h)]
    (C : ClosureOperator (∀ p, B p)) (S : Set (∀ p, B p)) (emit : ∀ h, K h →o (∀ p, B p))
    (h : IsEquilibriumSummary C S) (hs : S.Finite) (he : ∀ i a, emit i a ∈ S)
    (hzero : ∀ i, emit i ⊥ = C ⊥)
    (hcover : ∀ j, IsHiddenGenerator C S j → ∃ i a, emit i a = j) :
    let T := equilibriumPresentation C S
    let lower := optionalChainFamily (C ⊥) (⊥ : ∀ i, K i)
    boundaryClosure (T.isMonotone_withOptionalChains emit
      (equilibriumPresentation_isMonotone C S)) lower Sum.inl = C ∧
      (T.withOptionalChains emit).portEquilibria lower Sum.inl = S :=
  h.realize C S emit hs he hzero hcover

end Synthesis

open EquilibriumInformation BoundaryInformation

/-- The Boolean construction has identity loops and emits each enabled set's incidence
tuple. -/
theorem def_layer_transport {n k : ℕ} (bits : Layer n k → Bool) (s : Layer n k) (i : Fin n)
    (a : Bool) :
    (layerTransport bits).edgeMap (.inl s) a = a ∧
      (layerTransport bits).edgeMap (.inr (s, i)) a =
        (if bits s = true ∧ i ∈ s.val then a else false) :=
  ⟨rfl, rfl⟩

/-- **Proposition 7.1** (`prop:bits`), the Boolean family has identity boundary closure. -/
theorem layer_identity_closure {n k : ℕ} (bits : Layer n k → Bool) :
    (layerTransport bits).boundaryClosure (isMonotone_layerTransport bits) ⊥ Sum.inl =
      ClosureOperator.id (Fin n → Bool) :=
  ClosureOperator.ext _ _ (boundaryClosure_layerTransport bits)

/-- **Proposition 7.1** (`prop:bits`), the equilibrium set recovers the bit for each nonempty
member of the layer. -/
theorem layer_member_equilibrium {n k : ℕ} (hk : 0 < k) (bits : Layer n k → Bool) (s : Layer n k) :
    EquilibriumInformation.portTuple s.val ∈ projectedFixedPoints bits ↔ bits s = true :=
  portTuple_mem_projectedFixedPoints_iff hk bits s

/-- **Proposition 7.1** (`prop:bits`), a fixed-width encoding that preserves equilibrium sets
needs at least one bit per member of the layer. The result applies to every positive layer
size `k`. -/
theorem layer_information_bound {n k : ℕ} (hk : 0 < k) {b : ℕ}
    (encode : (Layer n k → Bool) → Fin b → Bool)
    (h : ∀ ⦃a c⦄, encode a = encode c → projectedFixedPoints a = projectedFixedPoints c) :
    n.choose k ≤ b :=
  choose_le_of_encoding hk encode h

/-- **Proposition 7.1** (`prop:bits`), specialization to the middle layer. -/
theorem middle_layer_information_bound {n b : ℕ} (hn : 2 ≤ n)
    (encode : (Layer n (n / 2) → Bool) → Fin b → Bool)
    (h : ∀ ⦃a c⦄, encode a = encode c → projectedFixedPoints a = projectedFixedPoints c) :
    n.choose (n / 2) ≤ b :=
  choose_le_of_encoding (by omega) encode h

end Maths.EquilibriaPaper

/-- info: every declaration below Maths.EquilibriaPaper depends only on propext, Classical.choice
and Quot.sound -/
#guard_msgs (whitespace := lax) in
#audit_namespace Maths.EquilibriaPaper
