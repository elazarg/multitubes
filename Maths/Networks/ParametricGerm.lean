/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Maths.Recursion.GermComposition

import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Right germs of parametric path closures

Let every edge `e` of a directed multigraph carry a map `F e : ℝ × ℝ → ℝ`, read as
`x ↦ F e (x, θ)` depending on a parameter `θ`, and let every vertex `s` of a set `S` of seeded
vertices carry a seed `σ s : ℝ → ℝ`.  At each `θ` the edge maps form a transport
(`Maths.parametricTransport`), and a walk `P` from a seeded vertex `s` has the *walk value*
`g_P θ`, the walk map of `P` at `θ` applied to `σ s θ` (`Maths.walkValue`).  The path closure
`z_v θ` is the supremum of the walk values of the seeded walks into `v`
(`Maths.closureValue`).

Fix a base point `θ₀`.  The jet transports `jetTransport (F e) θ₀` of the edges form a transport
on jets (`Maths.jetTransportGraph`), and the *walk jet* of a seeded walk is its walk map applied
to the jet of the seed (`Maths.walkJet`).

**Chain rule along a walk.**  If the seed has right `k`-germ `c` and each edge map is `C^k` at
`(a 0, θ₀)` for the jet `a` arriving at its source, the walk value has as right germ the walk
jet (`Maths.hasRightGerm_walkMap`, `Maths.hasRightGerm_walkValue`).

**Finite support.**  Suppose a nonempty finite set `W` of seeded walks into `v` attains the
supremum of all walk values into `v` at every `θ` of a right neighbourhood of `θ₀`.  Then the
right germ of `z_v` is the germ of any walk of `W` whose germ is lexicographically largest
(`Maths.hasRightGerm_closureValue_of_finite`), and the germ of every seeded walk into `v` is
lexicographically at most it (`Maths.toLex_le_of_hasRightGerm_closureValue`).  With the chain
rule this says that the right germ of `z_v` is the lexicographically greatest walk jet, and that
this supremum over all walks is attained in `W`
(`Maths.isGreatest_walkJet_of_hasRightGerm_closureValue`,
`Maths.exists_hasRightGerm_closureValue`).  Monotonicity of the edge maps is not used.

**Labelling.**  If moreover each edge map is nondecreasing in the state, on a set containing the
walk values arriving at its source, then each jet transport is monotone on the walk jets
arriving at its source (`Maths.jetTransport_walkJet_le_jetTransport_walkJet`).  A labelling by
walk jets that is stable under every jet transport and lies above the seed jets is then the
lexicographically greatest walk jet at every reached vertex
(`Maths.isGreatest_walkJet_of_stable`), hence the right germ of the path closure
(`Maths.hasRightGerm_closureValue_of_stable`).  A label-correcting pass on jets that stops with
no strict improvement, or a Dijkstra pass popping the lexicographically largest jet, returns
such a labelling.

## Main definitions

* `Maths.parametricTransport`: the transport of the edge maps at a parameter value.
* `Maths.jetTransportGraph`: the transport of the jet transports at a base point.
* `Maths.SeededWalk`: the walks into a vertex from a seeded vertex.
* `Maths.walkValue`: the value of a seeded walk at a parameter value.
* `Maths.walkJet`: the walk jet of a seeded walk.
* `Maths.closureValue`: the supremum of the walk values into a vertex.

## Main results

* `Maths.hasRightGerm_walkMap`, `Maths.hasRightGerm_walkValue`: the right germ of a walk value
  is its walk jet.
* `Maths.closureValue_eventually_eq_sup'`: under finite support the path closure is the maximum
  over the finite set of walks.
* `Maths.hasRightGerm_closureValue_of_finite`,
  `Maths.toLex_le_of_hasRightGerm_closureValue`: the right germ of the path closure is the
  largest germ of the finite set of walks, and dominates the germ of every walk.
* `Maths.exists_hasRightGerm_closureValue`,
  `Maths.isGreatest_walkJet_of_hasRightGerm_closureValue`: the right germ of the path closure is
  the lexicographically greatest walk jet.
* `Maths.jetTransport_walkJet_le_jetTransport_walkJet`: monotonicity of jet transport on walk
  jets.
* `Maths.isGreatest_walkJet_of_stable`, `Maths.hasRightGerm_closureValue_of_stable`: a stable
  labelling by walk jets is the right germ of the path closure.

## Implementation notes

The regularity hypothesis is stated at the constant coefficient of the arriving walk jet, which
is the right limit of the walk value at `θ₀`.  For continuous seeds and edge maps it is the walk
value at `θ₀` itself.  Left germs follow by the substitution `θ ↦ 2 θ₀ - θ`
(`Maths.hasLeftGerm_iff_hasRightGerm_reflect`), which replaces the lexicographic order by the
order of alternating jets.

## Tags

right germ, jet transport, Taylor mode, path closure, label-correcting algorithm, Dijkstra,
Danskin's theorem, parametric sensitivity
-/

@[expose] public section

open Filter Topology Set

namespace Maths

variable {V E : Type*} (G : EdgeGraph V E)

/-! ### Parametric transports and walk values -/

/-- The transport of the edge maps `x ↦ F e (x, θ)` at the parameter value `θ`. -/
def parametricTransport (F : E → ℝ × ℝ → ℝ) (θ : ℝ) : Transport G fun _ => ℝ where
  edgeMap e x := F e (x, θ)

/-- The transport of the jet transports `jetTransport (F e) θ₀` of the edge maps at the base
point `θ₀`. -/
noncomputable def jetTransportGraph (k : ℕ) (F : E → ℝ × ℝ → ℝ) (θ₀ : ℝ) :
    Transport G fun _ => Fin (k + 1) → ℝ where
  edgeMap e c := jetTransport (F e) θ₀ c

/-- The walks into `v` from a vertex of the set `S` of seeded vertices. -/
abbrev SeededWalk (S : Set V) (v : V) : Type _ := {P : Σ s, G.Walk s v // P.1 ∈ S}

variable {G}

/-- The value at the parameter value `θ` of a seeded walk: its walk map at `θ` applied to the
seed `σ s θ` of its start `s`. -/
def walkValue (F : E → ℝ × ℝ → ℝ) (σ : V → ℝ → ℝ) {S : Set V} {v : V}
    (P : SeededWalk G S v) (θ : ℝ) : ℝ :=
  (parametricTransport G F θ).walkMap P.1.2 (σ P.1.1 θ)

/-- The walk jet of a seeded walk at the base point `θ₀`: the walk map of the jet transports
applied to the seed jet `J s` of its start `s`. -/
noncomputable def walkJet {k : ℕ} (F : E → ℝ × ℝ → ℝ) (θ₀ : ℝ) (J : V → Fin (k + 1) → ℝ)
    {S : Set V} {v : V} (P : SeededWalk G S v) : Fin (k + 1) → ℝ :=
  (jetTransportGraph G k F θ₀).walkMap P.1.2 (J P.1.1)

variable (G) in
/-- The path closure at the parameter value `θ`: the supremum of the walk values of the seeded
walks into `v`.  It is the real supremum whenever these values are bounded above. -/
noncomputable def closureValue (F : E → ℝ × ℝ → ℝ) (σ : V → ℝ → ℝ) (S : Set V) (v : V)
    (θ : ℝ) : ℝ :=
  ⨆ P : SeededWalk G S v, walkValue F σ P θ

variable {k : ℕ} {θ₀ : ℝ} {F : E → ℝ × ℝ → ℝ}

/-! ### The chain rule along a walk -/

/-- **Chain rule along a walk.**  If `φ` has right germ `c` at `θ₀` and each edge map `F e` is
`C^k` at `(a 0, θ₀)` for the jet `a` that the jet transports carry from `c` along any walk from
`s` to the source of `e`, then `θ ↦ walkMap P (φ θ)` at `θ` has as right germ the walk map of
the jet transports applied to `c`. -/
theorem hasRightGerm_walkMap {s v : V} (P : G.Walk s v) {φ : ℝ → ℝ} {c : Fin (k + 1) → ℝ}
    (hφ : HasRightGerm φ θ₀ c)
    (hF : ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q c 0, θ₀)) :
    HasRightGerm (fun θ => (parametricTransport G F θ).walkMap P (φ θ)) θ₀
      ((jetTransportGraph G k F θ₀).walkMap P c) := by
  induction P with
  | nil => exact hφ
  | concat e Q ih => exact ih.comp_contDiffAt (hF e Q)

/-- The right germ of a walk value is its walk jet, when the seed `σ s` has right germ `J s` and
the edge maps are `C^k` at the jets arriving at their sources. -/
theorem hasRightGerm_walkValue {σ : V → ℝ → ℝ} {J : V → Fin (k + 1) → ℝ} {S : Set V}
    (hσ : ∀ s ∈ S, HasRightGerm (σ s) θ₀ (J s))
    (hF : ∀ s ∈ S, ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q (J s) 0, θ₀))
    {v : V} (P : SeededWalk G S v) :
    HasRightGerm (walkValue F σ P) θ₀ (walkJet F θ₀ J P) :=
  hasRightGerm_walkMap P.1.2 (hσ _ P.2) (hF _ P.2)

/-! ### Finite support -/

variable {σ : V → ℝ → ℝ} {S : Set V} {v : V}

/-- Under finite support, the path closure agrees with the maximum over the finite set of walks
on a right neighbourhood of `θ₀`. -/
theorem closureValue_eventually_eq_sup' {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ) :
    ∀ᶠ θ in 𝓝[>] θ₀, closureValue G F σ S v θ = W.sup' hW fun Q => walkValue F σ Q θ := by
  have : Nonempty (SeededWalk G S v) := ⟨hW.choose⟩
  filter_upwards [hfin] with θ hθ
  have hbdd : BddAbove (range fun P : SeededWalk G S v => walkValue F σ P θ) :=
    ⟨_, forall_mem_range.2 hθ⟩
  exact le_antisymm (ciSup_le hθ) (Finset.sup'_le hW _ fun Q _ => le_ciSup hbdd Q)

/-- Under finite support, every walk value lies below the path closure on a right
neighbourhood of `θ₀`. -/
theorem walkValue_eventually_le_closureValue {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ) (P : SeededWalk G S v) :
    ∀ᶠ θ in 𝓝[>] θ₀, walkValue F σ P θ ≤ closureValue G F σ S v θ := by
  filter_upwards [hfin, closureValue_eventually_eq_sup' hW hfin] with θ hθ heq
  exact heq ▸ hθ P

/-- **Germ of a path closure with finite support.**  Suppose a nonempty finite set `W` of seeded
walks into `v` attains the supremum of all walk values into `v` on a right neighbourhood of
`θ₀`, and the walks of `W` have right germs `c P`.  Then the right germ of the path closure at
`v` is `c P₀` for any `P₀ ∈ W` whose germ is lexicographically largest over `W`. -/
theorem hasRightGerm_closureValue_of_finite {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ)
    {c : SeededWalk G S v → Fin (k + 1) → ℝ} (hc : ∀ P ∈ W, HasRightGerm (walkValue F σ P) θ₀ (c P))
    {P₀ : SeededWalk G S v} (hP₀ : P₀ ∈ W) (hmax : ∀ P ∈ W, toLex (c P) ≤ toLex (c P₀)) :
    HasRightGerm (closureValue G F σ S v) θ₀ (c P₀) :=
  hasRightGerm_of_eventually_eq_sup' hW hc (closureValue_eventually_eq_sup' hW hfin) hP₀ hmax

/-- Under finite support, the right germ of every seeded walk into `v` is lexicographically at
most the right germ of the path closure at `v`. -/
theorem toLex_le_of_hasRightGerm_closureValue {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ)
    {c d : Fin (k + 1) → ℝ} (hz : HasRightGerm (closureValue G F σ S v) θ₀ c)
    {P : SeededWalk G S v} (hP : HasRightGerm (walkValue F σ P) θ₀ d) : toLex d ≤ toLex c :=
  hP.toLex_le_of_eventually_le hz (walkValue_eventually_le_closureValue hW hfin P)

/-- **The germ of a path closure is the greatest walk jet.**  Let the seeds `σ s` have right
germs `J s`, let the edge maps be `C^k` at the jets arriving at their sources, and let a
nonempty finite set `W` of seeded walks into `v` attain the supremum of all walk values into `v`
on a right neighbourhood of `θ₀`.  Then some `P₀ ∈ W` has as walk jet the right germ of the path
closure at `v`, and this walk jet is the lexicographically greatest walk jet of all seeded walks
into `v`.  Every `P₀ ∈ W` whose walk jet is largest over `W` will do
(`Maths.hasRightGerm_closureValue_of_finite`). -/
theorem exists_hasRightGerm_closureValue {J : V → Fin (k + 1) → ℝ}
    (hσ : ∀ s ∈ S, HasRightGerm (σ s) θ₀ (J s))
    (hF : ∀ s ∈ S, ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q (J s) 0, θ₀))
    {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ) :
    ∃ P₀ ∈ W, HasRightGerm (closureValue G F σ S v) θ₀ (walkJet F θ₀ J P₀) ∧
      IsGreatest (range fun P : SeededWalk G S v => toLex (walkJet F θ₀ J P))
        (toLex (walkJet F θ₀ J P₀)) := by
  obtain ⟨P₀, hP₀, hmax⟩ := W.exists_max_image (fun P => toLex (walkJet F θ₀ J P)) hW
  have hz := hasRightGerm_closureValue_of_finite hW hfin
    (fun P _ => hasRightGerm_walkValue hσ hF P) hP₀ hmax
  refine ⟨P₀, hP₀, hz, ⟨P₀, rfl⟩, forall_mem_range.2 fun P => ?_⟩
  exact toLex_le_of_hasRightGerm_closureValue hW hfin hz (hasRightGerm_walkValue hσ hF P)

/-- Under the hypotheses of `Maths.exists_hasRightGerm_closureValue`, any right germ of the path
closure at `v` is the lexicographically greatest walk jet of the seeded walks into `v`. -/
theorem isGreatest_walkJet_of_hasRightGerm_closureValue {J : V → Fin (k + 1) → ℝ}
    (hσ : ∀ s ∈ S, HasRightGerm (σ s) θ₀ (J s))
    (hF : ∀ s ∈ S, ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q (J s) 0, θ₀))
    {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ)
    {c : Fin (k + 1) → ℝ} (hz : HasRightGerm (closureValue G F σ S v) θ₀ c) :
    IsGreatest (range fun P : SeededWalk G S v => toLex (walkJet F θ₀ J P)) (toLex c) := by
  obtain ⟨P₀, -, hz₀, hgreat⟩ := exists_hasRightGerm_closureValue hσ hF hW hfin
  rwa [hz.unique hz₀]

/-! ### Stable labellings -/

/-- **Monotonicity of jet transport on walk jets.**  Let the seeds have right germs `J s`, let
the edge maps be `C^k` at the jets arriving at their sources, and let `x ↦ F e (x, θ)` be
nondecreasing on a set `domain e θ` that contains every walk value arriving at the source of
`e`, for all `θ` on a right neighbourhood of `θ₀`.  Then the jet transport of `e` is monotone
on the walk jets arriving at its source. -/
theorem jetTransport_walkJet_le_jetTransport_walkJet {J : V → Fin (k + 1) → ℝ}
    (hσ : ∀ s ∈ S, HasRightGerm (σ s) θ₀ (J s))
    (hF : ∀ s ∈ S, ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q (J s) 0, θ₀))
    {domain : E → ℝ → Set ℝ}
    (hmono : ∀ e, ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => F e (x, θ)) (domain e θ))
    (hdomain : ∀ e (Q : SeededWalk G S (G.source e)),
      ∀ᶠ θ in 𝓝[>] θ₀, walkValue F σ Q θ ∈ domain e θ)
    (e : E) {Q Q' : SeededWalk G S (G.source e)}
    (hQQ' : toLex (walkJet F θ₀ J Q) ≤ toLex (walkJet F θ₀ J Q')) :
    toLex (jetTransport (F e) θ₀ (walkJet F θ₀ J Q)) ≤
      toLex (jetTransport (F e) θ₀ (walkJet F θ₀ J Q')) :=
  jetTransport_le_jetTransport (hasRightGerm_walkValue hσ hF Q)
    (hasRightGerm_walkValue hσ hF Q') hQQ' (hF _ Q.2 e Q.1.2) (hF _ Q'.2 e Q'.1.2) (hmono e)
    (hdomain e Q) (hdomain e Q')

/-- **A stable labelling by walk jets is the greatest walk jet.**  Let each jet transport be
monotone on the walk jets arriving at its source.  Let a labelling `L` lie above the seed jet at
every seeded vertex and above the jet transport of the label at the source of every edge whose
source is reached by a seeded walk, and let the label at each reached vertex be a walk jet.
Then at every vertex `v` the label dominates every walk jet into `v`, and is the greatest one
when `v` is reached. -/
theorem isGreatest_walkJet_of_stable {J : V → Fin (k + 1) → ℝ}
    (hmono : ∀ e (Q Q' : SeededWalk G S (G.source e)),
      toLex (walkJet F θ₀ J Q) ≤ toLex (walkJet F θ₀ J Q') →
        toLex (jetTransport (F e) θ₀ (walkJet F θ₀ J Q)) ≤
          toLex (jetTransport (F e) θ₀ (walkJet F θ₀ J Q')))
    {L : V → Fin (k + 1) → ℝ} (hseed : ∀ s ∈ S, toLex (J s) ≤ toLex (L s))
    (hstable : ∀ e, Nonempty (SeededWalk G S (G.source e)) →
      toLex (jetTransport (F e) θ₀ (L (G.source e))) ≤ toLex (L (G.target e)))
    (hreal : ∀ u, Nonempty (SeededWalk G S u) → ∃ P : SeededWalk G S u, L u = walkJet F θ₀ J P)
    {v : V} (P : SeededWalk G S v) :
    IsGreatest (range fun P : SeededWalk G S v => toLex (walkJet F θ₀ J P)) (toLex (L v)) := by
  have key : ∀ {s : V} (hs : s ∈ S) {u : V} (Q : G.Walk s u),
      toLex (walkJet F θ₀ J ⟨⟨s, Q⟩, hs⟩) ≤ toLex (L u) := by
    intro s hs u Q
    induction Q with
    | nil => exact hseed s hs
    | concat e Q ih =>
      obtain ⟨R, hR⟩ := hreal (G.source e) ⟨⟨⟨s, Q⟩, hs⟩⟩
      rw [hR] at ih
      refine (hmono e ⟨⟨s, Q⟩, hs⟩ R ih).trans ?_
      rw [← hR]
      exact hstable e ⟨⟨⟨s, Q⟩, hs⟩⟩
  obtain ⟨P₀, hP₀⟩ := hreal v ⟨P⟩
  exact ⟨⟨P₀, by rw [hP₀]⟩, forall_mem_range.2 fun Q => key Q.2 Q.1.2⟩

/-- **A stable labelling by walk jets is the germ of the path closure.**  Under regularity of
the seeds and edge maps, monotonicity of the edge maps in the state on sets containing the
arriving walk values, and finite support at `v`, a labelling by walk jets that lies above the
seed jets and is stable under every jet transport has at every reached vertex `v` the right germ
of the path closure at `v` as its label. -/
theorem hasRightGerm_closureValue_of_stable {J : V → Fin (k + 1) → ℝ}
    (hσ : ∀ s ∈ S, HasRightGerm (σ s) θ₀ (J s))
    (hF : ∀ s ∈ S, ∀ (e : E) (Q : G.Walk s (G.source e)),
      ContDiffAt ℝ k (F e) ((jetTransportGraph G k F θ₀).walkMap Q (J s) 0, θ₀))
    {domain : E → ℝ → Set ℝ}
    (hmono : ∀ e, ∀ᶠ θ in 𝓝[>] θ₀, MonotoneOn (fun x => F e (x, θ)) (domain e θ))
    (hdomain : ∀ e (Q : SeededWalk G S (G.source e)),
      ∀ᶠ θ in 𝓝[>] θ₀, walkValue F σ Q θ ∈ domain e θ)
    {L : V → Fin (k + 1) → ℝ} (hseed : ∀ s ∈ S, toLex (J s) ≤ toLex (L s))
    (hstable : ∀ e, Nonempty (SeededWalk G S (G.source e)) →
      toLex (jetTransport (F e) θ₀ (L (G.source e))) ≤ toLex (L (G.target e)))
    (hreal : ∀ u, Nonempty (SeededWalk G S u) → ∃ P : SeededWalk G S u, L u = walkJet F θ₀ J P)
    {W : Finset (SeededWalk G S v)} (hW : W.Nonempty)
    (hfin : ∀ᶠ θ in 𝓝[>] θ₀, ∀ P : SeededWalk G S v,
      walkValue F σ P θ ≤ W.sup' hW fun Q => walkValue F σ Q θ) :
    HasRightGerm (closureValue G F σ S v) θ₀ (L v) := by
  have hL := isGreatest_walkJet_of_stable
    (fun e _ _ => jetTransport_walkJet_le_jetTransport_walkJet hσ hF hmono hdomain e)
    hseed hstable hreal hW.choose
  obtain ⟨P₀, -, hz, hgreat⟩ := exists_hasRightGerm_closureValue hσ hF hW hfin
  rwa [toLex_inj.1 (hL.unique hgreat)]

end Maths
