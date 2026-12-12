# Networks

The algorithms here compute with networks directly: finite directed graphs in which every vertex
takes the maximum, or for a second player the minimum, of monotone maps of single predecessors.
They are the computational side of [`Maths/Networks`](../../Maths/Networks/), and other dossiers
use them as a library: [exact intervals](../ProgramSemantics/algorithms/exact-intervals.md),
[least error radii](../SwitchedHybridControl/algorithms/least-radius.md),
[trust states](../WebOfTrust/algorithms/trust-states.md) and
[Howard iterations](../DiscreteEventSystems/algorithms/howard-iterations.md). Most examples are
nonnegative Möbius maps: the scalar Kalman–Riccati step, Beverton–Holt maps, and Bayes updates in
odds.

| Algorithm | Computation |
| --- | --- |
| [Equilibrium observations](algorithms/finite-observations.md) | Return the greatest finite-chain solution meeting partial observations or an inclusion-minimal conflict. |
| [Periodic observations](algorithms/periodic-observations.md) | Recover the greatest trajectory repeating after a prescribed number of rounds, or exhibit conflicting readings. |
| [Max-coupled Möbius networks](algorithms/max-coupled-networks.md) | Compute the exact least fixed point when each vertex takes the worst of its incoming Riccati or Beverton–Holt predictions, and decide whether it is the only finite fixed point. |
| [All operating points of Möbius networks](algorithms/mobius-fixed-levels.md) | List every fixed point of a max-coupled network of increasing Möbius maps on bounded or unbounded intervals, as joins of finitely many generators, including saturated and dormant states and continua. |
| [Min-max Möbius networks](algorithms/min-max-networks.md) | Compute the unique finite equilibrium when some vertices take the worst and others the best of their incoming Riccati or Beverton–Holt predictions, or prove none exists. |
| [Equilibrium sensitivity](algorithms/equilibrium-sensitivity.md) | Compute exact one-sided derivatives, to any order, of a worst-case Riccati or interference equilibrium in a parameter, and where it is not differentiable. |
| [The stable equilibrium](algorithms/stable-equilibrium.md) | Among all operating points of a max-coupled Möbius network, find the only one that can be stable, and classify every other one. |
| [Stable equilibrium of concave networks](algorithms/concave-selection.md) | For max-coupled networks of arbitrary concave maps (√, exponential, log, Hill, Möbius, piecewise linear), find the only operating point that can be stable, without enumeration, and classify it by its zero set. |
| [Strongly polynomial worst-case equilibria](algorithms/strongly-polynomial-networks.md) | Compute the exact least fixed point of a max-coupled Möbius or clamped network with a number of operations polynomial in its size alone. |
| [Least fixed points from closed-walk thresholds](algorithms/lasso-selection.md) | Compute the least fixed point of a clamped Möbius network by forward search for the largest closed-walk threshold at each vertex, in $O(n^3(n+m)\log(2+n+m))$ operations, with a floor or simple cycle and a simple path attaining each positive value. |
| [Affine charts for Möbius networks](algorithms/projective-charts.md) | Decide whether one projective change of coordinates per vertex makes every edge of a Möbius network affine, and with a second such section solve it in two blocks of Bellman–Ford sweeps. |
| [Piecewise-affine feasibility on the real line](algorithms/piecewise-affine-feasibility.md) | Find a rational lax section for continuous nondecreasing maps with rational pieces, or decide infeasibility, in a polynomial number of two-variable linear feasibility tests. |
| [Piecewise-linear networks](algorithms/piecewise-linear-networks.md) | Compute exact rational least fixed points of max-coupled networks of concave piecewise-linear maps (spill, leak, several clamps) in strongly polynomial time, and locate the line where a second minimizing input makes the problem mean-payoff hard. |
| [Two-player recovery](algorithms/minmax-recovery.md) | Certify a two-player Riccati or interference equilibrium by substitution, and recover it exactly from any sufficiently accurate approximation; with a claimed polynomial fixed-point solver, compute it in polynomial time. |
| [Two-player strong polynomiality](algorithms/minmax-strong-polynomiality.md) | Given a polynomial-time mean-payoff game solver, compute a two-player Riccati or interference equilibrium exactly, infinite values included, with a number of operations polynomial in the network's size alone (a written proof, checked computationally; its lemmas are in Lean). |
| [Min-max sensitivity](algorithms/minmax-sensitivity.md) | Compute exact one-sided derivatives, to any order, of a two-player Riccati or interference equilibrium in a parameter. |
| [New edges under a cap](algorithms/edge-retuning.md) | Decide which new edges into one vertex keep a cap on the least fixed point, all candidates at once with one shared witness, for monotone subhomogeneous maps such as Möbius maps. |

Each note gives the commands that run its Python implementation and its checks from the
[`algorithms`](algorithms/) directory. [RESULTS.md](../../RESULTS.md) states the results these
notes prove and their status.
