# Research programme

The central question is how much of a system of graph equations can be recovered from
its cycles. There are three different inputs to this question. A **solution** supplies
tight edges and cycle values. A **partial observation** only bounds a few coordinates.
An **algorithm** has to discover its own witnesses from the edge data. The distinction
matters whenever an existence theorem is used to make a complexity claim.

## Current results

| Question | Main consequence | Where to start |
| --- | --- | --- |
| Can approximate choices recover an exact policy? | One pinned solve suffices even for clamped edges. The precision lower bound for direct ranking survives diagonal scaling and pruning by all one-sided inequalities | [Result 5](RESULTS.md#result-5) |
| How many states can feedback sustain? | A sharp finite bound or an interval, including two players | [Result 20](RESULTS.md#result-20) |
| How much evidence can exclude all states? | A sharp bound from disjoint cycles | [Result 21](RESULTS.md#result-21) |
| What do readings at different times imply? | Time expansion reduces prescribed periods to equilibrium observations | [Result 22](RESULTS.md#result-22) |
| What must a replaceable component remember? | Weighted port distances can be recovered by a two-record experiment | [Result 23](RESULTS.md#result-23) |
| How many hidden vertices preserve every visible equilibrium? | The width of the hidden generators is both necessary and sufficient on finite chains | [Result 25](RESULTS.md#result-25) |
| When do separate port tests suffice? | Finite sets of ports on complete chains admit a graph on the ports alone. A hidden product lattice permits every closure | [Result 24](RESULTS.md#result-24) |

## Publication plan

1. **Closed walks and partial observations.** Pair the reconstruction theorem in
   [the paper formalization](Paper.lean) with the distributive lattice and observation
   bound. A useful test case for the exposition is the two-input Boolean maximum.
   It shows why the meet is not generally pointwise and why three observations may
   be indispensable. The [threshold solver](Applications/Networks/algorithms/finite-observations.md)
   supplies a constructive finite-chain case. For the dynamics extension, separate
   periods dividing a given integer from exact least periods and orbits up to rotation.
2. **Exact nonlinear optimization.** The highest priority for verification is the
   [one-player search](Applications/Networks/algorithms/strongly-polynomial-networks.md).
   First specify the symbolic comparisons and prove that every branch agrees with the
   decision oracle on its surviving parameter interval. Then count oracle calls, and
   bound the heights of intermediate Möbius coefficients independently of the final
   value bound. The [forward search](Applications/Networks/algorithms/lasso-selection.md)
   needs its own comparison count. Use [exact interval analysis](RESULTS.md#result-8)
   as the end-to-end test. Keep the oracle model and the rational bit model separate.
3. **Policy iteration.** The [Howard lower bound](RESULTS.md#result-7) stands on its own.
   Report the update rule and initialization with each run length. For the nested
   two-player extension, the next formal target is a correspondence between outer
   improvements and the forced one-player run, including the stopping evaluation.
4. **Multiplicity, stability and sensitivity.** Use the sharp feedback count to organize
   [equilibrium selection](RESULTS.md#result-10) and [germs](RESULTS.md#result-13).
   A test for the next theorem is whether a tight identity cycle can give a continuum
   without a stable branch. Retain the counterexamples in
   [min-max sensitivity](Applications/Networks/algorithms/minmax-sensitivity.md) when
   changing the tight-cycle contraction assumption.

## Dependencies and open checks

* The [two-player recovery note](Applications/Networks/algorithms/minmax-recovery.md)
  derives the residual tolerance from integer matrix bounds. Connect the support
  restriction and the logarithmic cube conversion to this theorem. In the
  doubled example even all one-sided inequalities plus one tight equation
  leave every choice possible. Determine the minimum number of simultaneous
  row equations needed to eliminate a choice. Test whether this number can
  grow with the graph. Keep the oracle assumption separate from
  [conditional strong polynomiality](RESULTS.md#result-6).

* [Equilibrium summaries](RESULTS.md#result-25) preserve the existence of
  internal extensions. The solver minimizes hidden vertices using chains of
  arbitrary finite sizes. A fixed bound of three or more levels above bottom
  already gives an NP-complete problem. Next ask what extra information
  determines the number of internal extensions at each visible equilibrium.
  As a first check, two independent hidden identity loops feeding the same
  Boolean port give three extensions of the active state, while a single
  such loop gives one.

* Before making a priority claim, compare the exact statements and hypotheses with
  the sources in [the ledger](PRIOR_ART.md#candidate-new-results). Proof checking
  establishes validity. Priority requires a separate literature review.
