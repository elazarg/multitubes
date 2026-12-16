# What has to cross a single shared vertex?

A collection of graphs can have complicated cycles inside its pieces
while the incidence graph of pieces and vertices is a forest.
One scalar per incidence suffices to allocate prime factors when
checking equality in the pinned count bound.

## A budget lemma

Give each vertex a nonnegative budget. A block accepts a set of
vectors of nonnegative expenditures, one coordinate per incident
vertex. Assume that increasing expenditures preserves acceptance
and that every nonempty one-coordinate section has a least element.
Accept globally if each block can be satisfied and no vertex overspends.

Root each incidence tree at a vertex. A vertex sends its parent
block the budget remaining after paying its child blocks. A block
gives its children their full remaining budgets and sends its parent
vertex the least payment still needed. Reject at an empty section
or an overdraft. The root need only pay its children.

**Lemma.** This decides feasibility. Indeed, a vertex can pay any
amount up to its residual to its parent, since child subtrees are
disjoint and the child minima are attained. At a block, using all
child residuals gives the lowest possible parent payment by
monotonicity, and the child witnesses can be used together. Induction
proves both statements. The [traversal](separator_budget.py) takes
linear overhead beyond the local calculations.

This is elementary tree dynamic programming. The substantive question
is whether the original problem really reduces to such expenditures.

## Pinned counts

[Equality in the graph product bound](pinned-equality.md) requires
placing the prime factors of each edge deficit at its endpoints.
Work in one coprime base at a time. A vertex's budget is its exponent
in the multiplier. Within a block, acceptance means a matching can
place all tokens with the stated slot limits. More slots never hurt.
Binary search in the parent budget using local augmenting paths gives
the least payment. This is `equality_by_blocks` in
[pinned_equality.py](pinned_equality.py). A block of $s$ vertices,
$r$ edges and maximum budget $b$ uses at most
$O(1+\log(b+1))$ local matching calls, each on at most $rb$ tokens.
No augmenting path crosses a block boundary. For bounded block sizes
and fixed multiplier the matching work is linear in graph size.

The global matching solver also works when the proposed incidence
graph has cycles. In that case the scalar traversal itself would
double-count resources.

## Related applications

For [two or more terminals](token-boundary.md), joint payments can matter.
A [second application of the budget lemma](https://github.com/elazarg/quantum/blob/main/algorithms/separator-budget.md)
uses the negative logarithm of a positive coherence capacity. Multiplication
of capacities then becomes addition of costs.

## Formalization

The budget lemma and its application to pinned counts are written proofs.
The block traversal is checked against the global matching solver.

## Checks

```sh
python3 -B Applications/Networks/algorithms/pinned_equality_check.py
```
