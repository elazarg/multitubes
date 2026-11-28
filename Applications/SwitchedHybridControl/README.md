# Switched and hybrid control

Transport can model switched and hybrid certificates by taking fibers to candidate
Lyapunov or storage functions and edges to pullbacks along mode dynamics or resets. With the
orientation chosen for pullback, lax conditions express decrease. Dependent fibers cover
mode-dependent state spaces and noninvertible resets.

Stability, positivity, regularity, and finite certificate templates are supplied by control
theory; transport provides the compositional graph structure.

`ErrorBounds.lean` compares concrete and approximate executions with a local affine error law.
Compatible mode-dependent radii bound every shared finite execution. On finite graphs, bounded
radius synthesis is exactly a finite linear-inequality problem, and infeasibility has a
normalized certificate supported on at most the number of modes plus one rows. The worked
example uses heterogeneous state spaces and a noninjective reset, and also rejects an
incompatible upper budget. This rejection concerns the affine comparison model; it does not by
itself prove that the physical system is unsafe.

`WeightedError.lean` strengthens the finite-execution bound when a positive mode gauge makes
all normalized edge gains contractive. Excess over an invariant radius then decays geometrically
along every walk, even when an individual transition amplifies error. Its concrete affine example
uses real states, unit approximate states, the transitions `x ↦ 1 + 2x` and
`x ↦ 1 + x / 8`, invariant radii `3 / 2` and `4`, and gauge values `1` and `4`; the
machine-checked rate is `1 / 2` for every typed execution. The displayed invariant radii are
also proved pointwise least for this two-edge comparison.

`LeastRadius.lean` constructs the least radius mathematically. For finite comparison graphs, a
positive gauge with normalized rate below one defines a Bellman contraction even when a mode has
no incoming physical transition. Its unique fixed point is the pointwise least invariant radius
above arbitrary lower data. An upper budget is feasible exactly when it contains this radius,
ordinary Bellman iteration converges to it, and normalized sup-distance has a geometric bound.
The construction is noncomputable and identifies its result with `3 / 2` and `4` for the weighted
example.

`RationalRadius.lean` provides executable exact-arithmetic checking for supplied witnesses over
finite rational data; the checkers validate witnesses but do not search for them.
A checked rational radius yields the real all-walk error bound, while a checked rational Farkas
certificate rules out every real radius satisfying the stated lower bounds, upper budgets, and
affine transition constraints. The checker validates the weighted two-mode radii and a sparse
certificate for an incompatible tighter budget.

## Simultaneous margins for new transitions

Several proposed transitions can enter the same mode. Under an explicit test on their gains,
one assignment of radii attains the largest feasible offset for each transition simultaneously.
Starting from a least feasible radius and a suitable gauge, one backward graph pass and one
forward pass per destination compute the limits and supply paths certifying rejected offsets.
[Derivation, Python implementation and two-mode example](algorithms/README.md)

The least invariant radius itself is computed exactly, with a worst-case switching execution
attaining it: one switching path from a floor, or a periodic switching cycle at its threshold.
Its one-sided derivatives in a parameter follow even when the worst case is only a limit along a
contracting cycle, and a static choice of design law per mode can be optimized against
adversarial switching. [Least radius](algorithms/least-radius.md) ·
[Radius sensitivity](algorithms/radius-germs.md) ·
[Design against switching](algorithms/design-switching.md)
