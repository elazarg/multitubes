# Musical tuning

A musician asks for several intervals at once. Some sets of requests can be tuned exactly, as
with the ratios 5:4, 6:5 and 3:2 in a major triad. Others close with a discrepancy called a
*comma*. On a keyboard with twelve pitch classes and exact octaves, twelve pure fifths exceed
seven octaves by the Pythagorean comma. Which intervals force a compromise, and how small can
the largest error be?

[Minimax interval tuning](algorithms/README.md) computes an optimal tuning from rational target
ratios and specified octave displacements. It returns frequencies up to a common reference and
a simple cycle of requested intervals that certifies every tuning must incur at least the
reported error. With twelve fifths, it recovers twelve-tone equal temperament and the unavoidable
error of approximately 1.955 cents per fifth.

The model measures every interval error in cents with equal weight. Each note has one shared
pitch across all requests. Different occurrences can have independent pitches if given different
names. Adaptive just-intonation systems also optimize compromises among intervals, including
weighted least-squares objectives. [Stange, Wick and Hinrichsen](https://arxiv.org/abs/1706.04338)

[The Lean package](MusicalTuning.lean) proves the frequency-to-cents equivalence, the
simple-cycle feasibility criterion, and optimality from a tuning and a saturating cycle.
Run `lake build` in this directory to check it.
