# Find a rooted section or a shortest conflicting pair

`rooted_section` takes an alphabet, a quotient start, an upper seed, two deterministic step
functions and a state projection. It works on the part of the quotient reachable from the
start. Each upper transition must project to the corresponding quotient transition. The search
checks this equation on examined transitions. A successful result is a dictionary mapping
each reachable quotient state to its unique representative through the seed. [Python implementation](quotient_splitting.py)

For example, let both letters toggle a Boolean quotient state. Upstairs, either letter from the
root selects a state named by that letter, and the next letter resets. Running
`python3 quotient_splitting.py` in this directory returns the words `a` and `b`, their common
quotient state `True`, and their respective upper states `a` and `b`.

## Search and certificate

Process quotient states in breadth-first order. On first reaching $q$, save the upper
state reached by the same word and its predecessor edge. When an examined edge lands at a
known state with a different upper value, recover the access word of its target and the access
word of its source followed by the letter. Replaying them verifies the conflict. If the queue
empties, every outgoing edge preserves the representative table, which directly verifies the
section. The empty alphabet returns the single root entry.

Let $w_q$ be a shortest access word for $q$, choosing the empty word at the root.
For a depth $d$, consider the equations on edges from states with $|w_q|<d$.
They all hold exactly when every pair of words of length at most $d$ ending at a common
quotient state agree upstairs. For sufficiency, induct on word length, dropping the last letter.
The shorter prefix already lifts to its canonical representative, and its quotient state has
access length less than $d$. Its outgoing equation gives the representative for the full
word. For necessity, compare $w_q a$ with the shortest access word of its target. Both have
length at most $d$.

Consequently the first breadth-first conflict minimizes the larger word length. Ties depend on
alphabet order. With $n$ reachable quotient states it uses at most $n|Σ|$ transition
comparisons, plus $O(n)$ time to reconstruct a conflict. The dictionaries and queue take
$O(n)$ entries and the input alphabet is materialized once in $O(|Σ|)$ space. These counts
treat a transition, projection, state comparison and dictionary lookup as constant-cost. Upper
states only need equality. [Formal depth criterion](../Automata/Certificates.lean)

## Formalization

Lean proves the access-table equivalence, the exact depth criterion and the worst-case witness
lengths. The breadth-first queue and the reconstruction code are Python. An independent
exhaustive comparison enumerated every upper transition table for projections with fiber
sizes $(3)$, $(1,2)$ and $(2,2)$, all alphabets of size zero through two, every quotient
transition table and every seed. Of 19,638 instances, 16,452 had a conflict. In each instance
the returned section agreed with exhaustive representative search, or the reported words
replayed to distinct lifts and attained the minimum depth found by enumerating word pairs.
Run `python3 check_quotient_splitting.py` to reproduce the comparison.
[Exhaustive checker](check_quotient_splitting.py) ·
[Bound and sharp examples](../README.md#formalization)
