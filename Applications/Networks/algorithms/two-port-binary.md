# Exact counts when an incomparable port is cyclic

Suppose both mixed displays occur and at least one of the two Boolean
ports was cyclic before the identity loops were added. The [status
histogram](two-port-multiplicity.md#one-lattice-for-every-display) has an
empty deficient row or column. Every such histogram is realizable if it
has nonnegative entries, nonnegative two-by-two minors, positive top
display count, and satisfies the cellwise deletion bounds. The active
port in a mixed display is acyclic exactly when a deficient state
occurs in that display. If both are cyclic, this is the pinned
matrix theorem. The remaining case has one cyclic and one acyclic port.

Put the cyclic port first, omit its empty deficient row, and write the
histogram as
$$
H=\begin{pmatrix}A&B&C\\D&E&F\end{pmatrix}.
$$
In the mixed cyclic and acyclic case, the listed tests force $B,E>0$.
If $E=0$, the minor $AE\ge BD$ and $D>0$ force $B=0$. If $B=0$,
the minor $BF\ge CE$ forces $C=0$ or $E=0$. The first option would
remove a mixed display, and $B=E=0$ would make both ports cyclic.
The principal upset of the acyclic
port witnesses a deficit with the cyclic port off, and the union with
the principal upset of the cyclic port witnesses a deficit with it on.
Incomparability ensures that neither principal upset activates a
predecessor of the acyclic port. The full upset gives $F>0$ when the
acyclic port has a strict predecessor. A port with no predecessor can
also occur. In that case both $C$ and $F$ vanish.

## Removing the acyclic mark

Delete the acyclic mark from the order. For a remaining upset, read the
following three levels.

| Level | Condition in the remaining upset | Possible acyclic port statuses |
| --- | --- | --- |
| 0 | Some strict successor is absent | Off |
| 1 | Every strict successor is present and no strict predecessor is present | Off or deficient |
| 2 | Some strict predecessor is present | Supplied |

A strict predecessor activates every strict successor by transitivity.
The three levels paired with the cyclic display therefore have counts

$$
K=\begin{pmatrix} A-B&B&C\\D-E&E&F\end{pmatrix}.
$$

Deletion gives $A\ge B$ and $D\ge E$. The minor on the first two
columns is the same in $H$ and $K$. The last two columns are
unchanged. Since $B,E>0$, the remaining minor of $K$ is nonnegative
by multiplying the two slope inequalities. Conversely, adding the
middle column of $K$ to its first preserves all the minors.

To recover $H$, it suffices to realize $K$ with a binary chain and
a ternary chain whose variables all retain their values through
identity loops. Add the acyclic Boolean port $q$ with no identity
loop. Wire level two of the ternary chain to $q$, and wire $q$
back to level one. At a pinned display, level zero now allows only
$q=0$. Level one allows either bit with original supply zero. Level
two allows only $q=1$, with original supply one. There can be no
implication path from level one to level two of the ternary chain
since its middle level occurs. Thus the inserted port is acyclic in the
threshold graph. The middle level occurs with both values of the cyclic
port, which shows that the two port marks are incomparable.

## Realizing a binary chain against a ternary chain

Take any nonzero nonnegative integer matrix with two rows and at most
three columns. Assume all its two-by-two minors are nonnegative.
We construct a network with identity loops whose counts equal this
matrix, using implication wires between chain thresholds. A temporary
constraint may forbid an upper level. To eliminate such levels,
propagate each forbidden target backwards across its implications,
truncate the affected chains, then encode the surviving implications
as wires. Every retained implication has an output within the
truncated chain. The construction has an extension because the target
matrix is nonzero.

Given levels $j$ of an observed chain, we can require a hidden
coordinate to lie in $[l_j,u_j]$ as long as both endpoint
sequences are weakly increasing. For each $j$, use
`observed ≥ j` to imply `hidden ≥ l_j`, and `hidden ≥ u_j + 1`
to imply `observed ≥ j + 1`. At fixed $j$ the other implications
are redundant. Identifying chains that carry a shared variable makes
counts multiply and sum over that variable. Once it is fixed, the
constraints in the two pieces involve independent remaining choices.

First drop empty columns. To reinsert them, use equal lower and upper
bounds requiring the old coordinate to equal the occupied column
index corresponding to the compressed coordinate. If one row is empty,
force the surviving bit and partition one hidden chain into blocks
with the surviving column sizes.

Otherwise apply any of these reductions as long as possible.

- If either row dominates the other, subtract the smaller row from
  it. This preserves all minors. To reverse the step, introduce a new
  observed bit and one implication between it and the old bit. In the
  row receiving the addition it allows either old bit. In the other
  row it allows only the unchanged bit.
- If subtracting an adjacent column from a column leaves a
  nonnegative matrix with nonnegative minors, do so. To reverse the
  step, introduce a new observed column variable. At the column
  receiving the addition it allows the two adjacent old levels. At
  every other column it allows its original old level only. These
  are intervals with weakly increasing endpoints.

Every subtraction decreases the sum of the entries. Suppose the
reduction stops with both rows and all columns nonzero. Write an
ordered column as $(x_j,y_j)$. Since neither row dominates, the
minor inequalities give $x_0>y_0$ and $x_k<y_k$ for the last
column $k$.

With three columns, first suppose $y_1<x_1$. If $y_0>y_1$, then
$x_0\ge x_1$ by the minor inequality. Subtracting column one from
column zero would preserve the minors, since the difference has a
weakly smaller slope than column zero. Thus $y_0\le y_1$.
If $x_0-y_0<x_1-y_1$, then column one dominates column zero.
Their difference makes a nonnegative minor with column zero by the
original inequality, and with column two because its slope is at most
one. This again contradicts the stopping rule. Consequently
$x_0-y_0\ge x_1-y_1$. Reversing both orders gives the corresponding
inequalities when $y_1>x_1$. If $y_1=x_1$, endpoint subtraction
gives $y_0\le y_1$ and $x_2\le x_1$. With two columns there is
only the strict crossing at the endpoints.

Set $t=x_0-y_0$, $L=\max_j\min(x_j,y_j)$, $s=t+L$, and
$M=s+y_k-x_k$. Use a hidden chain with integer levels $0\le h<M$.
Constrain its range to $[0,s)$ at bit zero and $[t,M)$ at bit
one. Use the following bounds for each column of the observed chain.

| Column | Hidden interval |
| --- | --- |
| $x_j>y_j$ | $[t-(x_j-y_j),t+y_j)$ |
| $x_j=y_j$ | $[t,t+x_j)$ |
| $x_j<y_j$ | $[s-x_j,s+(y_j-x_j))$ |

The inequalities proved at the stopping point give weakly increasing
endpoint sequences on either side of the crossing. Across a strict
crossing they are ordered because $L$ dominates the overlap size of
each column. If the middle column is tied, its interval is the whole
overlap $[t,s)$ and its endpoints are ordered with both neighbors.
Intersecting each interval with the two bit ranges gives precisely
$x_j,y_j$ choices. The reduction and reconstruction use unit weight
per extension.

## Checks

From the repository root, run

```sh
python3 -B Applications/Networks/algorithms/two_port_binary.py
```

[`realize_binary`](two_port_binary.py) accepts the nine counts in the
order used by the multiplicity note. The check replays all
requests in both port orders on feasible histograms with entries from
zero to three and on three larger examples that reach the interval
construction. It uses the original
Bellman equations. The classification and synthesis here are written
proofs with executable checks.
