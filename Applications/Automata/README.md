# When does a deterministic automaton quotient split?

Suppose an implementation $B$ maps onto a specification $A$. Reading a letter and then
projecting gives the same state as projecting first and then reading the letter. Choose an
implementation state $p$ over the initial specification state. Can we choose one representative
of every specification state, starting with $p$, so that reading any letter stays inside the
chosen copy? Such a choice is a **rooted section**. The answer has short, checkable witnesses.

## Two words decide the question

Write $A(u)$ for the state after reading $u$ in the specification and $B_p(u)$ for the
state reached from $p$ in the implementation. Assume every specification state is accessible.
A rooted section exists exactly when

$$
 A(u)=A(v) \quad\Longrightarrow\quad B_p(u)=B_p(v) \qquad\text{for all words }u,v.
$$

Indeed, the representative of $q$ must be $B_p(u)$ for any access word $u$ ending at $q$.
The implication makes that definition independent of the word. Appending a letter proves it
commutes with transitions. Equivalently, projection is injective on the forward orbit of $p$.
That orbit is the image of the unique section. Even for an arbitrary state map, the only extra
condition needed is that each $B_p(u)$ project to $A(u)$. Its behavior outside the orbit is
irrelevant. The criterion allows infinite state sets and alphabets. A finite accessible quotient of size $n$ gives two sharp bounds.

| Certificate of failure | Hypotheses beyond accessible quotient and specified representative | Worst-case word lengths |
| --- | --- | --- |
| Two words ending together downstairs and apart upstairs | None | One at most $n$, one at most $n-1$ |
| A word returning to the initial quotient state and moving $p$ | Every state can return to the start and each upper letter acts injectively | At most $2n-1$ |

For the first lower bound, take two unary counters, one saturating at $n-1$ and one at $n$.
Clipping gives the projection. A conflict requires one length exactly $n-1$ and the other at
least $n$. For the second, take a line of $n$ quotient states, with a letter swapping each
adjacent pair. Upstairs there are two copies of the line. One extra letter interchanges the two
copies only at the far end. A moving return from the near end must travel $n-1$ steps, change
copies, and travel $n-1$ steps back. All letters in this example are permutations.

## What return words can forget

In the quotient let both letters toggle between states 0 and 1. Upstairs let the two letters
send the root to different states over 1, with every next letter sending both states back to
the root. Every return word fixes the root. Nevertheless the one-letter words already disagree
on the representative of state 1. The quotient is strongly connected and all states can be
accepting, so even agreement on every accepted word leaves this obstruction intact.

There is an exact condition. Consider any two reachable lifts of the same quotient state.
Return continuations *jointly separate* these lifts if equality after every continuation back
to the initial quotient state implies the two lifts were equal. Splitting is equivalent to
joint separation together with fixedness of every return word. In particular, one chosen return
per state suffices if it acts injectively on the reachable lifts over that state. If the chosen
returns have length at most $k$, it suffices to test return words of length at most $n+k$.
Append the chosen return to each member of a conflicting word pair. Injectivity forces at
least one of the resulting words to move the seed. The $2n-1$ bound uses shortest returns
when each upper letter is injective. [Return criteria](Automata/ReturnWords.lean)

## The minimal automaton inside an implementation

For an accessible implementation, send each state to its **right language**, the set of
suffixes it accepts. This is the canonical projection onto the residual automaton of its
language. A seed $p$ supports a copy of the residual automaton exactly when it recognizes
the full initial language and every two distinct states reachable from $p$ can be
distinguished by an accepting suffix. This also applies to languages with infinitely many
residuals. [Residual automata](Automata/Residuals.lean)

If the seed is the implementation's initial state, the condition says the accessible
implementation is already minimal. More generally, any rooted section whose seed generates
the entire upper automaton forces the projection to be bijective. Allowing a different seed
makes proper copies possible. For instance, the unary two-state machine that moves to an
accepting sink on its first letter, with both states accepting, realizes its one-state
minimal automaton inside the sink. Its initial state cannot serve as that representative.
If every quotient state can return to the root, copies through different seeds are disjoint.
[Sections and their images](Automata/QuotientSplitting.lean) · [Examples](Automata/Examples.lean)

## How much hidden state can closed walks reveal?

Suppose the observable state is $q$. Write $F_q$ for the set of hidden states attainable there
from the chosen seed. At the initial observable state, $F_{q_0}$ is exactly the **return orbit**,
the set of images of the seed under all closed-walk holonomies. Reading a word
from $q$ to $r$ sends $F_q$ into $F_r$. If one word in each direction is injective on the
reachable states at its source, the two sets have equal cardinality by Schröder–Bernstein.
This includes infinite fibers. When the source fiber is finite, reading the forward word itself
is a bijection. For an infinite example, observe a unary counter on the naturals through a one-state
quotient. Reading the successor letter misses zero. The comparison with fiber transport
in a covering space is classical. [Orbit theorems](Automata/Orbits.lean) ·
[Hatcher, *Algebraic Topology*, §1.3](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=39)

Now give the decoder both $q$ and a message of exactly $k$ bits. It must recover the hidden
state for every finite input word. This is possible exactly when each $F_q$ embeds into the
message alphabet. Different states over the same observation must get different messages.
The encoder may reuse messages across observations. Thus zero bits suffice exactly when the
prescribed seed extends to a section of an accessible quotient.

For the exact budget, **injective returns alone suffice**. If each nonempty $F_q$ has a return
word injective on it, that word embeds $F_q$ in the root orbit. A decoder must also handle the
root itself. If the orbit has finite size $d$, the minimum is therefore $\lceil\log_2 d\rceil$
bits, even for infinite ambient automata. The two-state reset example shows how far the answer
can change when returns merge states. Give it one letter per $m$-bit string. Each odd step
remembers the latest string, and the next step erases it. The root orbit has one element, yet
exact recovery needs $m$ bits, for every $m$. [Recovery theorems](Automata/Recovery.lean) ·
[Reset family](Automata/Examples.lean) ·
[Hartley, *Transmission of Information*](https://doi.org/10.1002/j.1538-7305.1928.tb01236.x)

Two related information measures have different inputs. For finite state spaces and a random
input word, let $X$ be the hidden endpoint and $Y$ the observation. The maximum of $H(X\mid Y)$
over input laws is $\log_2\max_q |F_q|$. Conditioning on $q$ bounds the entropy by the
logarithm of its fiber size. A uniform choice of one access word per lift in a largest fiber
attains the bound. For a computably presented finite model, a reachable lift can likewise be
described by its index in the fiber given the model and $q$. These are mathematical
interpretations. The Lean results establish equipotence and fixed-length, zero-error recovery.
[Geiger and Kubin on deterministic information loss](https://arxiv.org/abs/1303.6409) ·
[Shen on conditional description complexity](https://arxiv.org/abs/1504.04955)

## Finding a section or a shortest conflict

Breadth-first search stores one upper representative for each reachable quotient state.
An edge either discovers a state, confirms its representative, or gives two words that reach
it with different representatives. The first failure minimizes the greater of the two word
lengths. A successful search returns the representative table. For a finite alphabet this
takes at most $n|Σ|$ transition comparisons and works even when upper states are generated
on demand. [Algorithm, proof and runnable example](algorithms/README.md)

## Formalization

Build this independent Lake package with `lake build` in this directory.

| File | Kernel-checked results |
| --- | --- |
| [QuotientSplitting](Automata/QuotientSplitting.lean) | `isSection_iff_respectsStep` identifies exact sections of the fiber transport. `existsUnique_section_iff_wordPairs` and `existsUnique_section_iff_injOn_orbit` give the two equivalent criteria. |
| [Certificates](Automata/Certificates.lean) | `existsUnique_section_iff_access` checks one equality per transition. `no_section_iff_short_conflict` gives the two length bounds. `bounded_wordPairs_iff_access` characterizes the earliest possible conflict depth. |
| [ReturnWords](Automata/ReturnWords.lean) | `existsUnique_section_iff_fixed_and_separated` gives the exact return criterion. `existsUnique_section_iff_bounded_returns` and `existsUnique_section_iff_short_returns` give the return-word bounds. |
| [Orbits](Automata/Orbits.lean) | `returnOrbit_eq_range_holonomy` identifies the root fiber with the closed-walk orbit. `reachableFiber_equiv_of_words` compares fibers using local injections and `bijective_reachableFiberMap_of_return` gives the finite word-map bijection. |
| [Recovery](Automata/Recovery.lean) | `canRecoverWith_bits_iff` characterizes feasible bit budgets, `isLeast_recoveryBits_of_returns` gives the exact root-orbit formula, and `canRecoverWith_zeroBits_iff_section` identifies its zero-bit case. |
| [Examples](Automata/Examples.lean) | `resetOn_returnOrbit` and `resetOn_isLeast_recoveryBits` give the arbitrary gap for erasing returns. `reset_fixed_without_section`, `counter_sharp` and `terminal_splits_initial_fails` verify the reset, unary sharpness and sink examples. |
| [SharpReturns](Automata/SharpReturns.lean) | `shortest_moving_return` gives the exact minimum in the two-sheet example for every positive quotient size. |
| [Residuals](Automata/Residuals.lean) | `residual_section_iff` and `pointed_residual_section_iff` specialize the orbit test to mathlib's Myhill–Nerode automaton. |

## Sources and related work

Jean-Éric Pin develops accessible automata, minimization, and actions of words in
*Finite automata*, §§2.3–2.4 and 4.1–4.2. The word-pair proof is the usual factorization
through the equivalence relation on words with equal endpoints. The Lean development uses the
DFA interface by Fox Thomson, Chris Wong and Rudy Peterson and the residual automaton by Chris
Wong. [Pin](https://www.irif.fr/~jep/PDF/Automata.pdf) ·
[mathlib DFA](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/DFA.html) ·
[mathlib Myhill–Nerode](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/MyhillNerode.html)

The access-word construction has a classical graph analogue in the closed walks formed from a
maximal tree and one extra edge. Hatcher uses these as generators of the fundamental group.
For directed automata an access word need not have an inverse, which is why the return
criterion needs a separation hypothesis. The proofs here specialize the rooted-section
criterion and use walk pruning for the finite bounds. [Hatcher, *Algebraic Topology*, §1.A](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=47) ·
[Rooted sections](../../Maths/Multitubes/Exact.lean) · [Walk pruning](../../Maths/Graph/EdgeGraph.lean)

Two other automata questions already have their own results. Comparing observations on every
word is a deterministic simulation theorem. Finding one cheapest word on which two rational
weighted automata give different outputs uses a cost-filtered linear span. [Deterministic
simulation](../CoalgebraicRefinement/) · [Cheapest distinguishing word](../CoalgebraicRefinement/algorithms/cheapest-distinguishing-word.md)
