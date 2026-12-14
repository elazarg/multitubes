# One signed sum can mislead. A tree gives all prefixes.

For a controlled-Z graph state under independent local Z dephasing
consider positivity of the partial transpose (PPT) on a chosen cut.
Retain just the crossing edges. A single signed partition sum can
be positive even when the state fails PPT. The fully coherent
eight-cycle is one example. How many sums do we really need?

**Theorem.** Given a binary rank decomposition of width $r$, PPT
can be decided with $O(n4^r)$ rational arithmetic operations and
$O(n2^r)$ table entries on $n$ sites. The test uses two passes
on the tree. It computes a sufficient list of induced sums for
the same asymptotic cost as the full sum by this method.

This complements the [bucket algorithm](ring-dephasing.md#one-pass-for-an-arbitrary-crossing-graph).
A dense adjacency matrix can have blocks of very small binary rank.
For example every cut of a complete bipartite graph has binary rank
at most two, since there are at most two distinct nonzero row types.
On that family a [direct formula](complete-bipartite.md) also gives
a full separability test and a product-state sampler.

When the matrix of the specified crossing edges itself has small
binary rank, the [single-cut algorithm](cut-ppt.md) can be used
instead. It uses no decomposition tree and decides separability
across the cut at [every rank](cut-preparation.md). At decomposition
width one the [product construction](rank-one.md) proves full
separability of the crossing graph itself.

## Why prefixes suffice

Delete sites with zero coherence and work independently on each
remaining connected component. Write $Z(X)=\sum_{S\subseteq X} h_S t_S$
where $h_S=(-1)^{|S|+e(S)}$ and $t_S$ is the product of the retained
coherences on $S$. Use any order of the component vertices. Require
$Z$ strictly positive for every proper prefix and nonnegative for
the complete component.

Necessity follows from [strictness on proper induced subgraphs](ring-dephasing.md#the-signed-partition-sum).
For sufficiency, suppose the preceding prefix has strictly positive
spectrum. Add the next site with coherence initially zero and increase
it to its target. Every eigenvalue is affine along this segment and
at first contact with zero the all-minus value is minimal. Thus
the new prefix passes if its $Z$ is nonnegative and passes strictly
if $Z$ is positive. Start with the empty prefix. Intermediate
prefixes need not be connected. The final connected component is
what justifies strictness.

## The two passes

The leaves of an ordered binary tree are the vertices. At a tree node
with leaves $X$, the cut rank is the rank over the field of two
elements of the adjacency matrix from $X$ to its complement.
Take $r$ to be the largest such rank. Restricting the tree to one
component and suppressing unary nodes cannot increase that maximum.

For $S\subseteq X$ let $a_X(S)$ be the mask of exterior vertices
having an odd number of neighbors in $S$. There are at most $2^r$
possible masks. In the upward pass store
$$
              W_X(a)=\sum_{S:\ a_X(S)=a} h_S t_S
$$
and one representative $S$ of each attainable mask. Keep the
representatives even for sums that cancel. At a leaf use the two
choices with weights $1,-t_i$, combining equal masks.

If $X$ has children $L,R$, combine masks $a,b$ into
$c=(a\triangle b)\setminus X$. Add
$$
          (-1)^{|a\cap T_b|}W_L(a)W_R(b)
$$
to $W_X(c)$, where $T_b$ is any right representative. Indeed
$|a\cap T_b|$ modulo two is the crossing edge count between
the selected child sets. Either representative may be changed,
since the same count can be read using the opposite mask and
representative. Use the union of representatives for $c$.

The downward pass stores a linear functional $D_X$ on each node's
table. Outside $X$, earlier leaves may be selected and later leaves
are fixed off. At the root $D(0)=1$. Propagate by
$$
 \begin{aligned}
 D_L(a)&=D_X(a\setminus X),\\
 D_R(b)&=\sum_a (-1)^{|a\cap T_b|} W_L(a)
                 D_X((a\triangle b)\setminus X).
 \end{aligned}
$$
For $L$ the right choice must be the actual empty set with weight
one. The entry $W_R(0)$ might also contain other sets.
For $R$ the left subtree is fully available. These identities follow
by inserting the upward combination into the functional. At a leaf,
$\sum_a D_X(a)W_X(a)$ is exactly the signed sum on the prefix ending
there. The prefix criterion finishes the proof.

Both passes examine at most $4^r$ pairs per node. The arithmetic
count excludes reading the edge list, tree construction, mask and
dictionary operations, and rational bit costs. In particular the
implementation still reads all $m$ edges of an explicitly supplied
graph. Finding an optimal decomposition is a separate problem.

## Formalization

Written proof by Codex, without Lean verification. The relation between
cut ranks and efficient tree representations of graph states is
classical. See [Van den Nest, Dür, Vidal and Briegel](https://arxiv.org/abs/quant-ph/0608060).
Here the downward sweep supplies the signed prefix tests required
to decide PPT. This does not establish PPT sufficiency for separability
on arbitrary bipartite graphs.

## Checks

[Solver](rank_ppt.py) · [Tests](rank_ppt_check.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/rank_ppt_check.py
```

The optional tree consists of nested ordered pairs with vertex indices
as leaves. The default is balanced in index order. The tests compare
arbitrary orders and trees against bucket elimination, check singular
inputs and the misleading eight-cycle, use dense complete bipartite
graphs, and exercise a tree of depth 1099.
