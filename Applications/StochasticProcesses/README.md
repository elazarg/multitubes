# Stochastic processes and decision models

This client treats a probability kernel as a contravariant transport of
nonnegative extended-real observables. Harmonic observables are exact
sections, while superharmonic and subharmonic observables are lax and oplax
sections. The one-loop specialization proves the corresponding upper and
lower bounds for every finite iterate of the kernel. More generally, a typed
forward walk composes heterogeneous kernels, and its reversed pullback gives
the corresponding path expectation and section bounds.

Using `ℝ≥0∞` makes expectation unconditional, without finiteness or
integrability hypotheses.

`HittingBarrier` adds recursive probabilities for visiting a target by a finite
horizon and their supremum over all finite horizons. A superharmonic observable
that dominates one on the target is a machine-checked upper certificate for both.
The included fair three-state trial verifies a sharp, nontrivial bound of `1 / 2`.
Finite-horizon semantics are certified by identifying the recursion with the target
endpoint probability under the kernel stopped on the target; both finite values and
their supremum are proved at most one. No infinite-trajectory measure is constructed.

With compatible vertex laws, each edge kernel sends the source law to the
target law. The mean of a lax section then decreases along forward walks.
On an edge with a return walk and finite source mean, the section is harmonic
at every state in the source support. For one kernel, stationarity gives
harmonicity on the support of the stationary law. For a finite irreducible
kernel, every superharmonic observable is constant. [Stationary sections](StochasticProcesses/StationarySections.lean)

Measure-preserving edge maps also pull back observables modulo almost-everywhere
equality. Suppose a closed walk based at `b` has ergodic holonomy and every
vertex can reach `b`. For observables with values in a nonempty metrizable
space, the exact sections are precisely the families equal almost everywhere
to one common constant. [Ergodic sections](StochasticProcesses/ErgodicSections.lean)
