# Exact terminal budgets for edge assignments

In the [product equality problem](pinned-equality.md) each coprime
base leads to a graph whose edges must distribute integer demands
between their endpoints. Suppose part of the network is to be replaced.
How much of the matching problem must be retained at its boundary?

For a single terminal we needed just the least payment. At two we
need the two individual minima and the joint minimum. A single edge
with one token already has individual minima zero and joint minimum one.

## Statement

Let $B$ be $k$ terminals and $I$ the remaining vertices. Each interior
vertex $i$ has an integer slot budget $b_i\ge0$. Edge $e$ has $d_e\ge0$
identical tokens, each assignable to either endpoint. Let $d(W)$ sum
the demands internal to $W$ and $b(W)$ the interior budgets in $W$.
For $A\subseteq B$ put

$$
          f(A)=\max_{W\subseteq I}\bigl(d(A\cup W)-b(W)\bigr).
$$

Failure at $A=\varnothing$, meaning $f(\varnothing)>0$, rules out
all assignments. Otherwise a vector of nonnegative integer terminal
budgets $x$ suffices exactly when
$$
                       \sum_{i\in A}x_i\ge f(A)
                           \qquad(A\subseteq B).
$$

Indeed, the endpoint matching criterion requires each induced demand
to fit the slots of its vertices. Group these inequalities by the
intersection with $B$. When pieces share the same terminals, with
disjoint interiors and separate demands, the maxima separate and
their profiles **add**. Count a demand on a shared edge only in the
piece that supplies it.

## Recovering every entry

The demand function is supermodular, since each edge contributes a
nonnegative weight when both endpoints are present. Subtracting
interior budgets preserves this property. Taking maximizing sets
for $A,C$ and using their intersection and union as candidates gives

$$
        f(A)+f(C)\le f(A\cap C)+f(A\cup C).
$$

Also $f$ is increasing. For any terminal ordering let $A_j$ be its
first $j$ terminals and give the $j$th one
$f(A_j)-f(A_{j-1})$ slots. These increments are nonnegative.
They satisfy every subset constraint since restricting the preceding
terminals to that subset can only decrease each increment by
supermodularity. Summing the restricted increments telescopes.
Every prefix attains its own minimum.

Thus $f(A)$ is exactly the least total budget on $A$ consistent with
some assignment. Listing $A$ first gives a witness. If two profiles
differ, list a differing set first and take these budgets for the
profile with the smaller entry. The resulting experiment separates
the pieces. Agreement on all budgets therefore coincides with agreement
after arbitrary attachments of the stated type.

## How large must a summary be?

For each nonempty $S\subseteq B$ add a separate interior center
adjacent exactly to $S$. Give every incident edge demand $w_S$ and
the center budget $(|S|-1)w_S$. This contributes $w_S$ to $f(A)$
if $S\subseteq A$ and zero otherwise. The weights are recovered
recursively by subtracting the contributions of proper subsets.
Choosing each weight from $M$ integers therefore gives $M^{2^k-1}$
different acceptance regions on one graph. An exact fixed-length
binary summary needs at least $(2^k-1)\log_2 M$ bits in general.

This lower bound concerns arbitrary integer demands and interior
budgets. A uniform pinned instance can impose additional arithmetic
restrictions. The analogous [quantum boundary](../../QuantumChannels/algorithms/ppt-boundary.md)
has the same count of observable subset parameters. Its profiles
multiply, and parity of intersections takes the place of containment.

## Algorithm

For each $A$ discard edges payable by terminals outside $A$. Merge
$A$ into one vertex, including both endpoints of demands internal
to $A$. Binary search its minimum slot count using endpoint matching.
After checking interior feasibility, the total outstanding demand
is an upper bound. This takes $O(2^k\log(2+\sum_e d_e))$ matching
calls. The implementation uses explicit tokens, polynomial in the
input bit length for the exponents in the product equality problem.
Use a separate profile per coprime base. For $k=1$ this recovers
the [single-vertex message](separator-budget.md).

## Formalization

The proof is by Codex, without Lean verification. The subset
inequalities and greedy construction use standard capacitated
matching and supermodular optimization.

## Checks

[Profiles](token_boundary.py) · [Tests](token_boundary_check.py)

```sh
python3 -B Applications/Networks/algorithms/token_boundary_check.py
```

The checker compares the solver to the defining maxima, exercises
composition, checks the prefix witnesses and compares terminal queries
to direct matching.
