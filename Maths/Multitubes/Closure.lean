/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Morphism
public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Complete-lattice closure for lax transport

Over complete-lattice fibers, the lax sections of a transport with monotone edge maps are closed
under arbitrary infima: they form a Moore family.  So every prescribed lower data has a least lax
section above it, the infimum of all of them, and the corresponding closure operator.  Two
further descriptions of it follow.

* It is the least fixed point of the Bellman operator, which adjoins the lower data to the
  incoming join `Maths.Transport.incomingSup`, the join of the one-edge transports into each
  vertex.  Lax sections are exactly the pre-fixed points of the incoming join.
* For edge maps preserving the suprema of nonempty sets it is given by an explicit formula: the
  join over all directed walks of the transported lower data.  The walks into a vertex include
  its empty walk, so the empty supremum never occurs, and the edge maps need not send `⊥` to `⊥`.

The synchronized closure theorem shows why one common pre-fixed witness at a root is sufficient
even when separate witnesses for individual closed walks are not.

## Main definitions

* `Maths.Transport.incomingSup` and `Maths.Transport.incomingInf`: the join and the meet of the
  values transported into each vertex.
* `Maths.Transport.leastLaxMajorant` and `Maths.Transport.laxMajorantInfClosure`: the infimum of
  the lax sections above lower data and its closure operator for arbitrary edge maps.
* `Maths.Transport.leastLaxMajorantClosure`: the closure operator of the Moore family of lax
  sections.
* `Maths.Transport.bellman` and `Maths.Transport.bellmanOrderHom`: the Bellman operator of a
  monotone transport, as a function and as an order homomorphism.
* `Maths.Transport.PreservesSSup`: every edge map preserves arbitrary suprema.
* `Maths.Transport.PreservesNonemptySSup`: every edge map preserves suprema of nonempty sets.
* `Maths.Transport.pathClosure`: the join over all directed walks of the transported values of
  a given lower bound.

## Main results

* `Maths.Transport.forall_isLaxSection_leastLaxMajorant_iff`: infima of lax majorants are
  solutions for all lower data exactly when lax sections are closed under arbitrary infima.
* `Maths.Transport.leastLaxMajorant_eq_lfp_of_monotone`: monotonicity of the assembled Bellman
  operator suffices for its least fixed point characterization.

* `Maths.Transport.exists_bellman_eq_between_iff_of_le_incomingSup` characterizes fixed points
  between supported seeds and upper bounds.
* `Maths.Transport.exists_bellman_eq_prescribed_iff` tests simultaneous realization of
  prescribed values with incoming support.

* `Maths.Transport.isLaxSection_iff_incomingSup_le` and
  `Maths.Transport.isOplaxSection_iff_le_incomingInf`: lax and oplax sections are the pre- and
  post-fixed points of the incoming operators.
* `Maths.Transport.isLaxSection_sInf`: lax sections form a Moore family.
* `Maths.Transport.leastLaxMajorant_isLeast`: monotone edge maps admit a least lax majorant.
* `Maths.Transport.exists_isLaxSection_between_iff_leastLaxMajorant_le`: a lax section between
  lower data and an upper bound exists exactly when the least lax majorant lies below the bound.
* `Maths.Transport.leastLaxMajorant_eq_self_iff`: the closed points of the least-majorant
  operator are exactly the lax sections.
* `Maths.Transport.bellman_le_iff`: lax sections above the lower data are exactly the
  pre-fixed points of the Bellman operator.
* `Maths.Transport.leastLaxMajorant_eq_lfp`: the least lax majorant is the least fixed point of
  the Bellman operator.
* `Maths.Transport.pathClosure_isLeast`: for edge maps preserving nonempty suprema, the path
  closure is the least lax section above the lower data.
* `Maths.Transport.pathClosure_eq_leastLaxMajorant`: so it is the explicit formula for the least
  lax majorant.
* `Maths.Transport.pathClosure_eq_iSup_iterate_incomingSup`: Kleene iteration, the path closure
  as the join of the iterates of the incoming join.
* `Maths.Transport.pathClosure_update_bot_self` and
  `Maths.Transport.rooted_pathClosure_isLeast`: the rooted form, where one pre-fixed witness at
  the root suffices.  The first uses that the edge maps send `⊥` to `⊥`.
* `Maths.Transport.LaxHom.leastLaxMajorant_le_map`: soundness of abstract closure,
  bounding concrete closure by the concretization of abstract closure.

## Implementation notes

The closure and Bellman constructions require complete-lattice fibers, whereas
the real-valued walk-supremum potentials have suprema only under the
pointwise boundedness of the arriving values.
`Maths.AdditiveTransport.maxIncomingWeight` and
`Maths.AdditiveTransport.supIncomingWeight` are the conditionally complete
counterparts of `Maths.Transport.pathClosure`, and their least-solution theorems
follow from attained maxima and bounded suprema, respectively.

## References

* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific J. Math. 5
  (1955), 285-309, for least fixed points of monotone maps on complete lattices.
* P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static analysis of
  programs by construction or approximation of fixpoints*, POPL 1977, 238-252, for inductive
  invariants as pre-fixed points and the soundness of abstraction.
* R. Ghrist and H. Riess, *Cellular sheaves of lattices and the Tarski Laplacian*, Homology
  Homotopy Appl. 24 (2022), 325-345, Theorem 3.1, for lattice-valued sections as the
  post-fixed points of an order-preserving Laplacian.
* H. Riess, *Lattice Theory in Multi-Agent Systems*, PhD dissertation, University of Pennsylvania
  (2022), arXiv:2304.02568, Section 7.2, for order-preserving parallel transport on the free
  category and its ordered holonomy monoid.
* I. Karafyllis and Z.-P. Jiang, *A vector small-gain theorem for general non-linear control
  systems*, IMA J. Math. Control Inform. 28 (2011), 309-344, Proposition 2.7 and Remark 2.8, for the
  finite closure of max-preserving maps under strictly contracting closed walks as a least lax
  section above floors.
* B. S. Rüffer, *Nonlinear left and right eigenvectors for max-preserving maps*, arXiv:1609.06217
  (2016), Lemma 2, for the closure in the semiring of max-preserving maps as a supremum over walks.

## Tags

Moore family, closure operator, least fixed point, Knaster-Tarski, Kleene iteration,
Bellman operator, complete lattice, path closure, inductive invariant
-/

@[expose] public section

noncomputable section

namespace Maths
namespace Transport

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
variable {Fiber : V → Type uF} (T : Transport G Fiber)

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

/-! ### The incoming operators -/

/-- Edges entering one selected vertex. -/
abbrev IncomingAt (vertex : V) := {edge : E // G.target edge = vertex}

/-- The join, at each vertex, of the values transported into it along its incoming edges.  A lax
section is a pre-fixed point (`Maths.Transport.isLaxSection_iff_incomingSup_le`). -/
def incomingSup (family : ∀ vertex, Fiber vertex) (vertex : V) : Fiber vertex :=
  ⨆ edge : IncomingAt (G := G) vertex,
    fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1)))

/-- The meet, at each vertex, of the values transported into it along its incoming edges.  An
oplax section is a post-fixed point (`Maths.Transport.isOplaxSection_iff_le_incomingInf`). -/
def incomingInf (family : ∀ vertex, Fiber vertex) (vertex : V) : Fiber vertex :=
  ⨅ edge : IncomingAt (G := G) vertex,
    fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1)))

variable {T}

/-- An incoming edge contributes to the incoming join at its target. -/
theorem edgeMap_le_incomingSup (family : ∀ vertex, Fiber vertex) (edge : E) :
    T.edgeMap edge (family (G.source edge)) ≤ T.incomingSup family (G.target edge) :=
  le_iSup_of_le (⟨edge, rfl⟩ : IncomingAt (G := G) (G.target edge)) le_rfl

/-- The incoming meet at its target is below the contribution of an incoming edge. -/
theorem incomingInf_le_edgeMap (family : ∀ vertex, Fiber vertex) (edge : E) :
    T.incomingInf family (G.target edge) ≤ T.edgeMap edge (family (G.source edge)) :=
  iInf_le_of_le (⟨edge, rfl⟩ : IncomingAt (G := G) (G.target edge)) le_rfl

/-- The incoming join is below a family exactly when every edge transports below it. -/
theorem incomingSup_le_iff {family other : ∀ vertex, Fiber vertex} :
    T.incomingSup family ≤ other ↔
      ∀ edge, T.edgeMap edge (family (G.source edge)) ≤ other (G.target edge) := by
  refine ⟨fun h edge => (edgeMap_le_incomingSup family edge).trans (h _), fun h vertex => ?_⟩
  refine iSup_le fun ⟨edge, hedge⟩ => ?_
  subst hedge
  exact h edge

/-- The incoming meet is above a family exactly when every edge transports above it. -/
theorem le_incomingInf_iff {family other : ∀ vertex, Fiber vertex} :
    other ≤ T.incomingInf family ↔
      ∀ edge, other (G.target edge) ≤ T.edgeMap edge (family (G.source edge)) := by
  refine ⟨fun h edge => (h _).trans (incomingInf_le_edgeMap family edge), fun h vertex => ?_⟩
  refine le_iInf fun ⟨edge, hedge⟩ => ?_
  subst hedge
  exact h edge

/-- Lax sections are the pre-fixed points of the incoming join. -/
theorem isLaxSection_iff_incomingSup_le {family : ∀ vertex, Fiber vertex} :
    T.IsLaxSection family ↔ T.incomingSup family ≤ family :=
  incomingSup_le_iff.symm

/-- Oplax sections are the post-fixed points of the incoming meet. -/
theorem isOplaxSection_iff_le_incomingInf {family : ∀ vertex, Fiber vertex} :
    T.IsOplaxSection family ↔ family ≤ T.incomingInf family :=
  le_incomingInf_iff.symm

/-- The incoming join is monotone when the edge maps are. -/
theorem IsMonotone.monotone_incomingSup (hmono : T.IsMonotone) : Monotone T.incomingSup :=
  fun _ _ hle _ => iSup_mono fun edge =>
    fiberCast_le_fiberCast edge.property (hmono edge.1 (hle _))

/-- The incoming meet is monotone when the edge maps are. -/
theorem IsMonotone.monotone_incomingInf (hmono : T.IsMonotone) : Monotone T.incomingInf :=
  fun _ _ hle _ => iInf_mono fun edge =>
    fiberCast_le_fiberCast edge.property (hmono edge.1 (hle _))

/-! ### The least lax majorant -/

/-- **Lax sections form a Moore family.**  Under monotone edge maps an arbitrary infimum of lax
sections is a lax section. -/
theorem isLaxSection_sInf (hmono : T.IsMonotone) {families : Set (∀ vertex, Fiber vertex)}
    (hfamilies : ∀ family ∈ families, T.IsLaxSection family) :
    T.IsLaxSection (sInf families) := fun edge => by
  simp only [sInf_apply]
  exact le_iInf fun family =>
    (hmono edge (iInf_le _ family)).trans (hfamilies family family.2 edge)

variable (T)

/-- The least lax section dominating prescribed lower data: the infimum of all of them.  No
hypothesis is needed to state it; under monotone edge maps it is itself a lax section
(`Maths.Transport.leastLaxMajorant_isLeast`). -/
def leastLaxMajorant (lower : ∀ vertex, Fiber vertex) : ∀ vertex, Fiber vertex :=
  sInf {family | lower ≤ family ∧ T.IsLaxSection family}

variable {T}

/-- The least lax majorant dominates the lower data. -/
theorem le_leastLaxMajorant (lower : ∀ vertex, Fiber vertex) :
    lower ≤ T.leastLaxMajorant lower :=
  le_sInf fun _ hfamily => hfamily.1

/-- The least lax majorant is below every lax section dominating the lower data. -/
theorem leastLaxMajorant_le {lower family : ∀ vertex, Fiber vertex} (hlower : lower ≤ family)
    (hfamily : T.IsLaxSection family) : T.leastLaxMajorant lower ≤ family :=
  sInf_le ⟨hlower, hfamily⟩

/-- Raising lower data raises the infimum of their lax majorants. -/
theorem monotone_leastLaxMajorant : Monotone T.leastLaxMajorant := by
  intro x y h
  exact le_sInf fun z hz => leastLaxMajorant_le (h.trans hz.1) hz.2

/-- Every lax section is fixed by the infimum of lax majorants. -/
theorem IsLaxSection.leastLaxMajorant_eq {x : ∀ v, Fiber v} (hx : T.IsLaxSection x) :
    T.leastLaxMajorant x = x :=
  le_antisymm (leastLaxMajorant_le le_rfl hx) (le_leastLaxMajorant x)

/-- Taking the infimum of the lax majorants twice gives the same family. -/
@[simp] theorem leastLaxMajorant_idem (x : ∀ v, Fiber v) :
    T.leastLaxMajorant (T.leastLaxMajorant x) = T.leastLaxMajorant x := by
  apply le_antisymm _ (le_leastLaxMajorant _)
  exact le_sInf fun z hz => leastLaxMajorant_le (leastLaxMajorant_le hz.1 hz.2) hz.2

/-- Infima of lax majorants define a closure operator for arbitrary edge maps. -/
def laxMajorantInfClosure (T : Transport G Fiber) : ClosureOperator (∀ v, Fiber v) where
  toFun := T.leastLaxMajorant
  monotone' := monotone_leastLaxMajorant
  le_closure' := le_leastLaxMajorant
  idempotent' := leastLaxMajorant_idem

/-- Applying the infimum closure takes the infimum of the lax majorants of the input. -/
@[simp] theorem laxMajorantInfClosure_apply (x : ∀ v, Fiber v) :
    T.laxMajorantInfClosure x = T.leastLaxMajorant x := rfl

/-- The infimum is a least lax majorant of the given data exactly when it is lax. -/
theorem leastLaxMajorant_isLeast_iff (lower : ∀ v, Fiber v) :
    IsLeast {x | lower ≤ x ∧ T.IsLaxSection x} (T.leastLaxMajorant lower) ↔
      T.IsLaxSection (T.leastLaxMajorant lower) :=
  ⟨fun h => h.1.2, fun h => ⟨⟨le_leastLaxMajorant lower, h⟩,
    fun _ hx => leastLaxMajorant_le hx.1 hx.2⟩⟩

/-- The infimum of lax majorants is lax for all lower data exactly when lax sections are
closed under arbitrary infima. -/
theorem forall_isLaxSection_leastLaxMajorant_iff :
    (∀ x, T.IsLaxSection (T.leastLaxMajorant x)) ↔
      ∀ S : Set (∀ v, Fiber v), (∀ x ∈ S, T.IsLaxSection x) → T.IsLaxSection (sInf S) := by
  constructor
  · intro h S hS
    have heq : T.leastLaxMajorant (sInf S) = sInf S := by
      exact (le_sInf fun z hz => leastLaxMajorant_le (sInf_le hz) (hS z hz)).antisymm
        (le_leastLaxMajorant _)
    exact heq ▸ h (sInf S)
  · intro h x
    exact h _ fun z hz => hz.2

/-- The least lax majorant is a lax section. -/
theorem isLaxSection_leastLaxMajorant (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) : T.IsLaxSection (T.leastLaxMajorant lower) :=
  isLaxSection_sInf hmono fun _ hfamily => hfamily.2

/-- Monotone edge maps admit a least lax section dominating any prescribed lower data. -/
theorem leastLaxMajorant_isLeast (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    IsLeast {family | lower ≤ family ∧ T.IsLaxSection family} (T.leastLaxMajorant lower) :=
  (leastLaxMajorant_isLeast_iff lower).2 (isLaxSection_leastLaxMajorant hmono lower)

/-- If the infimum above given lower data is lax, it tests feasibility below every cap. -/
theorem exists_isLaxSection_between_iff_of_isLaxSection_leastLaxMajorant
    {lower : ∀ v, Fiber v} (hlax : T.IsLaxSection (T.leastLaxMajorant lower))
    (upper : ∀ v, Fiber v) :
    (∃ x, T.IsLaxSection x ∧ lower ≤ x ∧ x ≤ upper) ↔ T.leastLaxMajorant lower ≤ upper :=
  ⟨fun ⟨_, hx, hl, hu⟩ => (leastLaxMajorant_le hl hx).trans hu,
    fun hu => ⟨_, hlax, le_leastLaxMajorant lower, hu⟩⟩

/-- A lax section between lower data and an upper bound exists exactly when the least lax
majorant of the lower data lies below the upper bound. -/
theorem exists_isLaxSection_between_iff_leastLaxMajorant_le (hmono : T.IsMonotone)
    (lower upper : ∀ vertex, Fiber vertex) :
    (∃ family, T.IsLaxSection family ∧ lower ≤ family ∧ family ≤ upper) ↔
      T.leastLaxMajorant lower ≤ upper :=
  exists_isLaxSection_between_iff_of_isLaxSection_leastLaxMajorant
    (isLaxSection_leastLaxMajorant hmono lower) upper

/-- The least lax majorant as the closure operator of the Moore family of lax sections.  The
closure-operator API supplies monotonicity, extensivity, and idempotence. -/
def leastLaxMajorantClosure (hmono : T.IsMonotone) :
    ClosureOperator (∀ vertex : V, Fiber vertex) :=
  ClosureOperator.ofPred T.leastLaxMajorant T.IsLaxSection le_leastLaxMajorant
    (isLaxSection_leastLaxMajorant hmono) fun _ _ => leastLaxMajorant_le

/-- Applying the bundled closure operator computes the least lax majorant. -/
@[simp] theorem leastLaxMajorantClosure_apply (hmono : T.IsMonotone)
    (lower : ∀ vertex : V, Fiber vertex) :
    leastLaxMajorantClosure hmono lower = T.leastLaxMajorant lower := rfl

/-- A family is fixed by least-majorant closure exactly when it is a lax section. -/
theorem leastLaxMajorant_eq_self_iff (hmono : T.IsMonotone)
    (family : ∀ vertex : V, Fiber vertex) :
    T.leastLaxMajorant family = family ↔ T.IsLaxSection family := by
  rw [← leastLaxMajorantClosure_apply hmono]
  exact (leastLaxMajorantClosure hmono).isClosed_iff.symm

/-! ### The Bellman operator -/

variable (T)

/-- The Bellman operator, adjoining prescribed lower data to the incoming join. -/
def bellman (lower family : ∀ vertex, Fiber vertex) : ∀ vertex, Fiber vertex :=
  lower ⊔ T.incomingSup family

variable {T}

/-- The Bellman operator is monotone when the edge maps are. -/
theorem IsMonotone.monotone_bellman (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    Monotone (T.bellman lower) :=
  fun _ _ hle => sup_le_sup le_rfl (hmono.monotone_incomingSup hle)

/-- The Bellman operator bundled as an order homomorphism. -/
def bellmanOrderHom (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) where
  toFun := T.bellman lower
  monotone' := hmono.monotone_bellman lower

/-- Bellman pre-fixed points are exactly lax sections dominating the lower data. -/
theorem bellman_le_iff {lower family : ∀ vertex, Fiber vertex} :
    T.bellman lower family ≤ family ↔ lower ≤ family ∧ T.IsLaxSection family := by
  rw [bellman, sup_le_iff, isLaxSection_iff_incomingSup_le]

/-- For fixed lower data, monotonicity of the Bellman operator gives the least fixed point. -/
theorem leastLaxMajorant_eq_lfp_of_monotone {lower : ∀ v, Fiber v}
    (hm : Monotone (T.bellman lower)) :
    T.leastLaxMajorant lower = OrderHom.lfp ⟨T.bellman lower, hm⟩ :=
  congrArg sInf <| Set.ext fun _ => bellman_le_iff.symm

/-- The infimum of lax majorants is fixed whenever the Bellman operator for these data is
monotone. -/
theorem bellman_leastLaxMajorant_of_monotone {lower : ∀ v, Fiber v}
    (hm : Monotone (T.bellman lower)) :
    T.bellman lower (T.leastLaxMajorant lower) = T.leastLaxMajorant lower := by
  rw [leastLaxMajorant_eq_lfp_of_monotone hm]
  exact (⟨T.bellman lower, hm⟩ : _ →o _).map_lfp

/-- **Knaster--Tarski.**  The least lax majorant is the least fixed point of the Bellman
operator. -/
theorem leastLaxMajorant_eq_lfp (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    T.leastLaxMajorant lower = OrderHom.lfp (bellmanOrderHom hmono lower) :=
  leastLaxMajorant_eq_lfp_of_monotone (hmono.monotone_bellman lower)

/-- The least lax majorant is a fixed point of the Bellman operator. -/
theorem bellman_leastLaxMajorant (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    T.bellman lower (T.leastLaxMajorant lower) = T.leastLaxMajorant lower :=
  bellman_leastLaxMajorant_of_monotone (hmono.monotone_bellman lower)

/-- If each seed value is supported by incoming values of the seed, closing above it
gives a fixed point for the original lower data. -/
theorem bellman_leastLaxMajorant_sup_of_le_incomingSup (hmono : T.IsMonotone)
    (lower seed : ∀ vertex, Fiber vertex) (hs : seed ≤ T.incomingSup seed) :
    T.bellman lower (T.leastLaxMajorant (lower ⊔ seed)) = T.leastLaxMajorant (lower ⊔ seed) := by
  let x := T.leastLaxMajorant (lower ⊔ seed)
  have h := bellman_leastLaxMajorant hmono (lower ⊔ seed)
  change (lower ⊔ seed) ⊔ T.incomingSup x = x at h
  have hseed : seed ≤ x := le_sup_right.trans (le_leastLaxMajorant _)
  have hi := hs.trans (hmono.monotone_incomingSup hseed)
  simpa only [bellman, sup_assoc, sup_of_le_right hi] using h

/-- A fixed point between supported seeds and prescribed upper bounds exists exactly when
the least lax majorant of the combined lower data meets those bounds. -/
theorem exists_bellman_eq_between_iff_of_le_incomingSup (hmono : T.IsMonotone)
    (lower seed upper : ∀ vertex, Fiber vertex) (hs : seed ≤ T.incomingSup seed) :
    (∃ x, T.bellman lower x = x ∧ seed ≤ x ∧ x ≤ upper) ↔
      T.leastLaxMajorant (lower ⊔ seed) ≤ upper := by
  constructor
  · rintro ⟨x, hx, hseed, hu⟩
    obtain ⟨hl, hlax⟩ := bellman_le_iff.mp hx.le
    exact (leastLaxMajorant_le (sup_le hl hseed) hlax).trans hu
  · intro hu
    exact ⟨_, bellman_leastLaxMajorant_sup_of_le_incomingSup hmono _ _ hs,
      le_sup_right.trans (le_leastLaxMajorant _), hu⟩

/-- Prescribed values with incoming support are realized simultaneously by a Bellman fixed
point exactly when closing above their joins respects every prescribed upper bound. Values
propagated around nonempty closed walks have this support at every occurrence. -/
theorem exists_bellman_eq_prescribed_iff (hmono : T.IsMonotone)
    (lower : ∀ v, Fiber v) (values : ∀ v, Set (Fiber v))
    (hs : ∀ v, ∀ q ∈ values v, ∃ (e : IncomingAt (G := G) v) (r : Fiber (G.source e)),
      r ∈ values (G.source e) ∧ q ≤ fiberCast Fiber e.property (T.edgeMap e r)) :
    (∃ x, T.bellman lower x = x ∧ ∀ v, ∀ q ∈ values v, x v = q) ↔
      ∀ v, ∀ q ∈ values v, T.leastLaxMajorant (fun u => lower u ⊔ sSup (values u)) v ≤ q := by
  let seed (v : V) := sSup (values v)
  let upper (v : V) := sInf (values v)
  have hseed : seed ≤ T.incomingSup seed := by
    intro v
    apply sSup_le
    intro q hq
    obtain ⟨e, r, hr, hqr⟩ := hs v q hq
    exact hqr.trans ((fiberCast_le_fiberCast e.property (hmono e (le_sSup hr))).trans
      (le_iSup (fun e : IncomingAt (G := G) v =>
        fiberCast Fiber e.property (T.edgeMap e (seed (G.source e)))) e))
  have h := exists_bellman_eq_between_iff_of_le_incomingSup hmono lower seed upper hseed
  constructor
  · rintro ⟨x, hx, hq⟩ v q hmem
    exact (h.mp ⟨x, hx, (fun u => sSup_le fun r hr => (hq u r hr).ge),
      fun u => le_sInf fun r hr => (hq u r hr).le⟩ v).trans (sInf_le hmem)
  · intro hu
    obtain ⟨x, hx, hl, hb⟩ := h.mpr fun v => le_sInf (hu v)
    exact ⟨x, hx, fun v q hq => le_antisymm ((hb v).trans (sInf_le hq))
      ((le_sSup hq).trans (hl v))⟩

/-- **Closure soundness.**  Concrete closure is bounded by the concretization of abstract
closure.  Here `T` is the abstract transport, `S` is the concrete transport, and `f` is
concretization.  The edge inequality of a lax morphism is the local soundness condition;
leastness of concrete closure turns it into the global comparison. -/
theorem LaxHom.leastLaxMajorant_le_map {Other : V → Type*}
    [∀ vertex : V, CompleteLattice (Other vertex)] {S : Transport G Other}
    (f : LaxHom T S) (hfmono : ∀ vertex, Monotone (f.app vertex)) (hTmono : T.IsMonotone)
    (lowerT : ∀ vertex, Fiber vertex) (lowerS : ∀ vertex, Other vertex)
    (hlower : lowerS ≤ f.mapFamily lowerT) :
    S.leastLaxMajorant lowerS ≤ f.mapFamily (T.leastLaxMajorant lowerT) :=
  leastLaxMajorant_le
    (fun vertex ↦ (hlower vertex).trans <| hfmono vertex (le_leastLaxMajorant lowerT vertex))
    (f.map_isLaxSection hfmono (isLaxSection_leastLaxMajorant hTmono lowerT))

/-! ### Path closure for supremum-preserving maps -/

variable (T)

/-- Every edge map preserves arbitrary suprema. -/
def PreservesSSup : Prop :=
  ∀ (edge : E) (points : Set (Fiber (G.source edge))),
    T.edgeMap edge (sSup points) = sSup (T.edgeMap edge '' points)

variable {T}

/-- Edge maps given by a family of supremum homomorphisms preserve suprema. -/
theorem preservesSSup_of_sSupHom
    (edgeHom : ∀ edge : E, sSupHom (Fiber (G.source edge)) (Fiber (G.target edge)))
    (hedge : ∀ edge : E, ⇑(edgeHom edge) = T.edgeMap edge) : T.PreservesSSup := by
  intro edge points
  rw [← hedge, map_sSup]

/-- A supremum-preserving edge map preserves indexed suprema over any index type. -/
theorem PreservesSSup.map_iSup (hsup : T.PreservesSSup) (edge : E) {ι : Sort*}
    (family : ι → Fiber (G.source edge)) :
    T.edgeMap edge (⨆ index, family index) = ⨆ index, T.edgeMap edge (family index) := by
  rw [iSup, hsup, ← Set.range_comp, iSup]
  rfl

/-- A supremum-preserving edge map preserves bottom. -/
theorem PreservesSSup.map_bot (hsup : T.PreservesSSup) (edge : E) :
    T.edgeMap edge ⊥ = ⊥ := by
  rw [← sSup_empty, hsup, Set.image_empty, sSup_empty]

variable (T) in
/-- Every edge map preserves the suprema of nonempty sets.  On complete linear orders this holds
for edge maps that are monotone and continuous from below; unlike
`Maths.Transport.PreservesSSup` it does not force `⊥` to be sent to `⊥`. -/
def PreservesNonemptySSup : Prop :=
  ∀ (edge : E) (points : Set (Fiber (G.source edge))), points.Nonempty →
    T.edgeMap edge (sSup points) = sSup (T.edgeMap edge '' points)

/-- Supremum-preserving edge maps preserve the suprema of nonempty sets. -/
theorem PreservesSSup.preservesNonemptySSup (hsup : T.PreservesSSup) :
    T.PreservesNonemptySSup :=
  fun edge points _ => hsup edge points

/-- Edge maps preserving nonempty suprema preserve binary joins. -/
theorem PreservesNonemptySSup.map_sup (hsup : T.PreservesNonemptySSup) (edge : E)
    (first second : Fiber (G.source edge)) :
    T.edgeMap edge (first ⊔ second) = T.edgeMap edge first ⊔ T.edgeMap edge second := by
  have h := hsup edge {first, second} (Set.insert_nonempty _ _)
  rwa [sSup_pair, Set.image_pair, sSup_pair] at h

/-- Edge maps preserving nonempty suprema are monotone. -/
theorem PreservesNonemptySSup.isMonotone (hsup : T.PreservesNonemptySSup) : T.IsMonotone :=
  fun edge first second hle => by
    have h := hsup.map_sup edge first second
    rw [sup_eq_right.2 hle] at h
    exact h ▸ le_sup_left

/-- Edge maps preserving nonempty suprema preserve indexed suprema over a nonempty index type. -/
theorem PreservesNonemptySSup.map_iSup (hsup : T.PreservesNonemptySSup) (edge : E)
    {ι : Sort*} [Nonempty ι] (family : ι → Fiber (G.source edge)) :
    T.edgeMap edge (⨆ index, family index) = ⨆ index, T.edgeMap edge (family index) := by
  rw [iSup, hsup edge _ (Set.range_nonempty family), ← Set.range_comp, iSup]
  rfl

/-- Supremum-preserving edge maps are monotone. -/
theorem PreservesSSup.isMonotone (hsup : T.PreservesSSup) : T.IsMonotone := by
  intro edge first second hle
  have hpair := hsup edge {first, second}
  rw [sSup_pair, sup_eq_right.mpr hle, Set.image_pair, sSup_pair] at hpair
  exact hpair ▸ le_sup_left

variable (T)

/-- The join of the lower data transported along every directed walk ending at
the selected vertex.  Empty walks are included. -/
def pathClosure (lower : ∀ vertex, Fiber vertex) (vertex : V) : Fiber vertex :=
  ⨆ (source : V) (walk : G.Walk source vertex), T.walkMap walk (lower source)

/-- The path closure dominates the lower data, through the empty walks. -/
theorem le_pathClosure (lower : ∀ vertex, Fiber vertex) : lower ≤ T.pathClosure lower :=
  fun vertex ↦ le_iSup_of_le vertex <|
    le_iSup_of_le (EdgeGraph.Walk.nil : G.Walk vertex vertex) le_rfl

variable {T}

/-- The path closure is a lax section when every edge map preserves nonempty suprema.  The
walks into a vertex include its empty walk, so the join defining the path closure there is taken
over a nonempty family. -/
theorem isLaxSection_pathClosure (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) : T.IsLaxSection (T.pathClosure lower) := by
  intro edge
  have : Nonempty (Σ source, G.Walk source (G.source edge)) := ⟨⟨G.source edge, .nil⟩⟩
  have hsigma : T.pathClosure lower (G.source edge) =
      ⨆ walk : Σ source, G.Walk source (G.source edge), T.walkMap walk.2 (lower walk.1) :=
    iSup_sigma' _
  rw [hsigma, hsup.map_iSup]
  exact iSup_le fun walk ↦ le_iSup_of_le walk.1 <| le_iSup_of_le (walk.2.concat edge) le_rfl

/-- The path closure stays below a bound if each edge preserves its lower interval. -/
theorem pathClosure_le_of_mapsTo_Iic {lower bound : ∀ v, Fiber v} (hl : lower ≤ bound)
    (hstep : ∀ e, Set.MapsTo (T.edgeMap e) (Set.Iic (bound (G.source e)))
      (Set.Iic (bound (G.target e)))) : T.pathClosure lower ≤ bound :=
  fun _ => iSup_le fun u => iSup_le fun p =>
    walkMap_mem_of_forall_mem_edges (P := fun v => Set.Iic (bound v)) p (fun e _ => hstep e) (hl u)

/-- The path closure is below every lax section that dominates the lower
data.  Only monotonicity is needed for this half. -/
theorem pathClosure_le_of_isLaxSection (hmono : T.IsMonotone)
    {lower family : ∀ vertex, Fiber vertex} (hlower : lower ≤ family)
    (hfamily : T.IsLaxSection family) : T.pathClosure lower ≤ family :=
  pathClosure_le_of_mapsTo_Iic hlower fun e _ hx => (hmono e hx).trans (hfamily e)

/-- **Path-closure theorem.**  For edge maps preserving nonempty suprema, the explicit join over
all forward walks is the least lax section dominating the prescribed lower data. -/
theorem pathClosure_isLeast (hsup : T.PreservesNonemptySSup) (lower : ∀ vertex, Fiber vertex) :
    IsLeast {family | lower ≤ family ∧ T.IsLaxSection family} (T.pathClosure lower) :=
  ⟨⟨T.le_pathClosure lower, isLaxSection_pathClosure hsup lower⟩,
    fun _ hfamily ↦ pathClosure_le_of_isLaxSection hsup.isMonotone hfamily.1 hfamily.2⟩

/-- **The path closure computes the least lax majorant.**  For edge maps preserving nonempty
suprema the least fixed point of the Bellman operator is the join of the lower data transported
along all walks. -/
theorem pathClosure_eq_leastLaxMajorant (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) :
    T.pathClosure lower = T.leastLaxMajorant lower :=
  (pathClosure_isLeast hsup lower).unique (leastLaxMajorant_isLeast hsup.isMonotone lower)

/-- Transport of lower data along a walk of length `n` is below the `n`-th iterate of the
incoming join on that data. -/
theorem walkMap_le_iterate_incomingSup (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex)
    {start finish : V} (walk : G.Walk start finish) :
    T.walkMap walk (lower start) ≤ T.incomingSup^[walk.length] lower finish := by
  induction walk with
  | nil => exact le_rfl
  | concat edge walk ih =>
      rw [walkMap_concat, EdgeGraph.Walk.length_concat, Function.iterate_succ_apply']
      exact (hmono edge ih).trans (edgeMap_le_incomingSup _ edge)

/-- **Kleene iteration.**  For edge maps preserving nonempty suprema, the path closure is the
join of the iterates of the incoming join on the lower data: its `n`-th iterate collects the
walks of length `n`. -/
theorem pathClosure_eq_iSup_iterate_incomingSup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) :
    T.pathClosure lower = ⨆ n : ℕ, T.incomingSup^[n] lower := by
  refine le_antisymm (fun vertex ↦ iSup_le fun source ↦ iSup_le fun walk ↦ ?_) (iSup_le ?_)
  · rw [iSup_apply]
    exact le_iSup_of_le walk.length (walkMap_le_iterate_incomingSup hsup.isMonotone lower walk)
  · intro n
    induction n with
    | zero => exact T.le_pathClosure lower
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hsup.isMonotone.monotone_incomingSup ih).trans
          (isLaxSection_iff_incomingSup_le.1 (isLaxSection_pathClosure hsup lower))

/-- Every walk preserves bottom when all edge maps do. -/
theorem walkMap_bot (hbot : ∀ edge : E, T.edgeMap edge ⊥ = ⊥)
    {start finish : V} (walk : G.Walk start finish) :
    T.walkMap walk ⊥ = ⊥ := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      rw [walkMap_concat, ih]
      exact hbot edge

/-- **Synchronized closure.**  If one point is pre-fixed by the holonomy of every closed walk
at the root, path closure of the lower data concentrated at the root,
`Function.update ⊥ base point`, returns exactly that point at the root.  Separate witnesses for
individual closed walks would not suffice for this argument. -/
theorem pathClosure_update_bot_self
    [DecidableEq V] (hsup : T.PreservesSSup)
    (base : V) (point : Fiber base)
    (hcycle : ∀ cycle : G.Walk base base, T.holonomy cycle point ≤ point) :
    T.pathClosure (Function.update ⊥ base point) base = point := by
  apply le_antisymm
  · refine iSup_le fun source ↦ iSup_le fun walk ↦ ?_
    by_cases hsource : source = base
    · subst source
      rw [Function.update_self]
      exact hcycle walk
    · rw [Function.update_of_ne hsource, Pi.bot_apply, T.walkMap_bot hsup.map_bot walk]
      exact bot_le
  · simpa using T.le_pathClosure (Function.update ⊥ base point) base

/-- The synchronized closure is the least lax section whose base value dominates the selected
common cycle witness. -/
theorem rooted_pathClosure_isLeast
    [DecidableEq V] (hsup : T.PreservesNonemptySSup) (base : V) (point : Fiber base) :
    IsLeast {family | point ≤ family base ∧ T.IsLaxSection family}
      (T.pathClosure (Function.update ⊥ base point)) := by
  simpa only [update_le_iff, Pi.bot_apply, bot_le, implies_true, and_true] using
    pathClosure_isLeast hsup (Function.update ⊥ base point)

end CompleteLattice

end Transport
end Maths

end
