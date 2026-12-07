/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Automata.Examples
public import Automata.Residuals
public import Automata.SharpReturns

/-!
# Deterministic automaton quotients

Sections choose a transition-closed system of representatives above the quotient states.

## Main results

* `Automata.existsUnique_section_iff_wordPairs` identifies the obstruction from competing runs.
* `Automata.no_section_iff_short_conflict` bounds the lengths of two incompatible words.
* `Automata.existsUnique_section_iff_fixed_and_separated` characterizes splitting by returns.
* `Automata.isLeast_recoveryBits_of_returns` computes the fixed-length budget from the root orbit.
* `Automata.Examples.counter_sharp` attains the word-length bounds on unary counters.
-/
