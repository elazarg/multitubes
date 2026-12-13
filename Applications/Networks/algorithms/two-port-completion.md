# The missing divisibility condition in two-port counts

Consider two Boolean ports and group their extension counts by
[status](two-port-multiplicity.md#one-lattice-for-every-display), in the
order off, deficient, supplied. Can this be the table?

$$
 H=\begin{pmatrix}6&3&1\\4&2&1\\3&2&1\end{pmatrix}.
$$

Every two-by-two minor is nonnegative. Both mixed displays occur and
every deficient row or column is bounded by its off counterpart. Even
so, **no network realizes this table**. An internal choice counted once
would have to occur an even number of times. This is the smallest such
failure measured by the number of unforced equilibria, up to exchanging
the two ports.

We give the obstruction, an infinite family with an exact divisibility
test, and a way to decide all nine counts by matching two smaller
problems. Its search bound depends on five entries of a transformed
table. The divisibility test also rules out a fixed finite description
by polynomial inequalities, even with fixed-modulus congruences.

## Three cases with direct tests

Write $N(u,z)$ for the number of equilibria with display $z$ when the
outside world supplies $u$. We use the nine entries and inversion
formula from the [counting note](two-port-multiplicity.md). Put
$b=N(01,01)$, $c=N(10,10)$ and $d=N(11,11)$. All entries of $H$ must
be nonnegative integers and $d$ must be positive.

* If $b=0$ or $c=0$, [one hidden chain](two-port-comparable.md)
  suffices whenever the two deficit bounds and the stated equalities hold.
* Suppose $b,c>0$. The two port marks are incomparable in the order of
  optional components. A mark was originally cyclic exactly when its
  deficient row or column is zero. If either was cyclic, nonnegative
  minors and cellwise deletion suffice. The
  [binary and ternary construction](two-port-binary.md) proves this even
  when several entries vanish.
* Suppose $b,c>0$ and both marks are acyclic. The number of states in
  which both are deficient is $m=H_{11}$. If $m=1$, the very same
  inequalities suffice, by the construction below.

The [mixed singleton test](two-port-singleton.md) also applies directly
whenever $b=1$ or $c=1$. The rest of this note concerns incomparable
acyclic marks.

## Remove both marks

Delete the two marks $p,q$ from the reachability order, keeping every
comparison between the remaining points. Each hidden upset gives one
of three possibilities at each mark.

| Category | What the hidden upset does | Possible statuses |
| --- | --- | --- |
| 0, blocked | Omits some strict successor | Off |
| 1, free | Includes all strict successors and no strict predecessor | Off or deficient |
| 2, supplied | Includes some strict predecessor | Supplied |

A predecessor forces all successors. The two reinsertion choices are
independent because the marks are incomparable. Only a free mark gives
two choices, and at zero request it must be off. Consequently the table
$K$ counting hidden upsets by category satisfies

$$
 H=TKT^{\mathsf T},\qquad
 T=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix}.
$$

To recover $K$, subtract row one from row zero and then column one from
column zero, using zero-based indices. Write

$$
 K=\begin{pmatrix}r&f&i\\g&m&k\\j&h&s\end{pmatrix}.
$$

Here $\sum K_{ab}$ is the number of unforced equilibria. There is always
a hidden upset in which both marks are free. Take all their strict
successors and nothing else. Thus $m>0$.

For the opening example
$$
 K=\begin{pmatrix}1&1&0\\2&2&1\\1&2&1\end{pmatrix}.
$$
The count at issue is $j=1$ in the lower left.

## A common set of central states

Divide the hidden order into three regions. Let $L$ be the union of
the strict predecessor sets of the marks and $R$ the union of their
strict successor sets. Incomparability makes $L$ and $R$ disjoint.
The remaining points form the central order $C$. Since $L$ is a downset
and $R$ an upset, every upset $t$ of $C$ extends to $t\cup R$ with
both marks free. These are precisely the $m$ central states.

Fix $t$. Start with $t\cup R$. Consider four families of **nonempty**
changes that leave an upset. Each row describes one change made alone.

| Family | Change | New categories | Total over $t$ |
| --- | --- | --- | --- |
| $F_t$ | Omit successors exclusive to $p$ | blocked, free | $f$ |
| $G_t$ | Omit successors exclusive to $q$ | free, blocked | $g$ |
| $P_t$ | Add predecessors exclusive to $p$ | supplied, free | $h$ |
| $Q_t$ | Add predecessors exclusive to $q$ | free, supplied | $k$ |

Exclusive means a predecessor or successor of one mark and not of the
other. Growing $t$ can only restrict omissions and enable additions.
The first two families are largest at $t=\varnothing$ and the last
two at $t=C$.

A pair of omissions yields the intersection of two upsets. A pair of
additions yields their union. The two choices are recoverable because
the changed regions are disjoint. In particular

$$
 r\ge\sum_t |F_t||G_t|,\qquad s\ge\sum_t|P_t||Q_t|. \tag{1}
$$

For a mixed pair, one addition and one omission, there is just one
further test. **No added point can precede an omitted point.**
Call such a pair compatible. This test is independent of $t$.
Every upset in category $(2,0)$ is uniquely such a pair from $G_t,P_t$.
Indeed it contains all successors of $p$ and no predecessor of $q$,
and the two separate changes are legal by restoring all successors
or removing all predecessors. The same argument applies at $(0,2)$.
Thus

$$
 i=\sum_t\#\{\text{compatible pairs in }F_t\times Q_t\},\qquad
 j=\sum_t\#\{\text{compatible pairs in }G_t\times P_t\}. \tag{2}
$$

## Why one entry has to be even

In the example, $f=1$, so there is an omission in $F_\varnothing$.
Since $r=1$, (1) allows at most one choice in $G_\varnothing$.
All other $G_t$ are subsets of this one. The total $g=2$ across
$m=2$ states forces both sets to contain the same single choice.
Dually $k=s=1$ and $h=2$ force an identical addition in every $P_t$.
Their compatibility is fixed. Hence $j$ equals zero or two.

More generally, if $f,k>0$, then

$$
 g=mr,\quad h=ms\quad\Longrightarrow\quad m\mid j. \tag{3}
$$

Indeed $|G_\varnothing|\le r$ and $|P_C|\le s$ by (1), so the two
equalities force equality of the sets at all central states. Each
compatible pair is counted $m$ times. Exchanging the ports gives a
second test.

### An exact family

For integers $m\ge2$ and $r,s\ge1$, the tables

$$
 K=\begin{pmatrix}r&1&0\\mr&m&1\\j&ms&s\end{pmatrix},
 \qquad 0\le j\le mrs,
$$

are realizable **exactly for $j$ divisible by $m$**. All values in this
range pass the minor and deletion tests on $H$. Indeed $K$ has
nonnegative minors by substitution, so the same holds after the two
adjacent additions forming $H$. Deletion follows from $K\ge0$.

Take a central chain with $m$ upsets. Give $p$ a single successor
forced by every central point, and give $q$ a single predecessor
forcing every central point. These changes occur only at the empty and
full central states, respectively, so they never combine. Give $q$
a chain of $r$ successors and $p$ a chain of $s$ predecessors, independent
of the center. They have $r$ nonempty omissions and $s$ nonempty additions
at every central state. Permit exactly $j/m$ pairs by the staircase
construction below. Equations (1) hold with equality. This supplies
all nine counts.

## Why no fixed list of polynomial inequalities suffices

There is no finite Boolean combination of polynomial sign tests on
the nine counts that decides realizability. The statement still holds
if we allow congruence tests on integer polynomials with fixed positive
moduli.

In the exact family take $r=1$ and $s=m$. For each fixed $m$, vary
$j$ from zero through $m^2$. Every one of the nine request counts is an
integer polynomial in $m,j$, because both the conversion to $H$ and
the recovery of request counts are linear. The accepted values of $j$
are exactly $0,m,2m,\ldots,m^2$.

Suppose a fixed list of tests worked. Let $D$ be the sum of the degrees
in $j$ of the substituted sign polynomials and let $M$ be a common
multiple of the fixed moduli, taking $M=1$ if there are none. Choose
$m$ a multiple of $M$ with $m>M$ and $m>D$. Restrict to
$j=0,M,2M,\ldots,m^2$. Every congruence test is constant along this
progression. A polynomial of degree at most $d$ can change sign,
counting zero as a separate sign, at most $2d$ times along it. Each
change requires a real root in the closed interval between consecutive
samples, and a root lies in at most two such intervals. An identically
zero specialization makes no changes.

The vector of test results therefore changes at most $2D$ times.
But each gap between successive multiples of $m$ contains a rejected
sample. The decision changes at least $2m$ times, a contradiction.

This leaves open tests involving a modulus computed from the counts,
such as (3), or an unbounded number of arithmetic steps. In particular
the argument gives no hardness result for polynomial-time algorithms.

## Completing the four corners

For each fixed choice of the five entries $(f,g,m,h,k)$ there is a
finite list of quadruples $(r_0,i_0,j_0,s_0)$. The **exact arithmetic
test after forming that list** is

$$
 i=i_0,\qquad j=j_0,\qquad r\ge r_0,\qquad s\ge s_0
$$

for at least one quadruple. In particular the two diagonal corners
can increase independently. The following procedure produces the list
and a witness for every match.

1. Enumerate central orders with $m$ upsets. They have at most $m-1$
   points by counting the principal upsets and the empty upset.
2. First extend $C$ by points above or incomparable to its points,
   for the exclusive successors of $p$. Then adjoin points below or
   incomparable to all existing points, for the exclusive predecessors
   of $q$. Each new maximal point has a downset of predecessors and
   each new minimal point has an upset of successors. These choices
   enumerate every possible extension by taking the first group in
   topological order and the second group in reverse topological order.
   Count the resulting upsets by their restriction $t$ to $C$, by
   whether they omit any of the first group, and by whether they include
   any of the second group. Keep extensions giving totals $f,k$ for
   omissions alone and additions alone. Record their mixed total $i_0$.
3. Independently extend the **same** $C$ with the roles of $p,q$
   exchanged, targeting $g,h$ and recording $j_0$. Match the two
   extensions on $C$. Let $r_0,s_0$ be the two sums on the right of (1).

Each new maximal point creates at least one new omission, since it can
be omitted along with all the older added maxima. Each new minimal point
creates at least one new addition with all successor points present,
by taking the whole enlarged order. Thus the two extension steps use
at most $f+k$ and $g+h$ additional points. The size bound involves
only the five entries above. The algorithm can still be expensive when
these entries are large.

**Why the list is complete.** From an original order retain $C$ and
the four exclusive groups. The common successors are present and the
common predecessors absent in each of the five central cells and the
two mixed corners. Restricting to either of the two extensions in
steps 2 and 3 loses no comparison needed there. A selected predecessor
can force a central point or a successor, and a selected central point
can force a successor. All successors outside the extension are already
present and all predecessors outside it absent. Thus (2) is exact,
while (1) gives the required lower bounds on $r,s$.

**Why every entry works.** Glue the two extensions along $C$ and insert
each mark between its own predecessors and successors. Use identity
loops on the hidden points and implication wires for the comparisons.
The marks have no loops. A path through a mark only forces its own
successors. A path through $C$ stays within one extension or goes from
a predecessor to a successor of its own mark. Thus neither extension
acquires any further mixed restriction. With no shared predecessors
or successors, both inequalities in (1) are equalities.

To increase $r$ by $e$, add an identity-looped chain with levels
$0,\ldots,e$ forced to the top by any active old vertex, including
either port. The $e$ extra levels occur only over the all-zero state,
with both ports blocked. Dually, to increase $s$ by $e'$, let any
positive level of a fresh chain force all older vertices to the top.
This gives exactly $e'$ extra states with both ports supplied. These
operations do not change the other seven entries.

### The one-state center

When $m=1$, the completion criterion reduces to

$$
 r\ge fg,\quad s\ge hk,\quad 0\le i\le fk,\quad 0\le j\le gh.
$$

These are necessary by (1) and (2). For sufficiency use one chain for
each exclusive group. For $i$, the $f$ possible nonempty omissions
are initial segments of the successor chain, and the $k$ possible
nonempty additions are final segments of the predecessor chain.
Pick a nonincreasing list of $k$ integers in $[0,f]$ summing to $i$
by filling from the start. For addition size $a$, require at least
$f$ minus the $a$-th entry of the list to be active on the successor
chain. This monotone wire permits exactly that many nonempty omissions.
Do the same for $j$ and use the two extra chains for the diagonal slack.
A zero-length group has no nonempty choices and needs no wire.

For a nonnegative $H$ passing the minor and deletion tests, $K$ is
nonnegative. Indeed deletion handles the differences on either side of
the middle, and $H_{00}m\ge H_{01}H_{10}$ gives
$r m\ge (H_{01}-m)(H_{10}-m)$. The four displayed bounds for $m=1$
are just the four adjacent minors after subtraction. This proves the
third direct test.

## Formalization

[TwoPortDivisibility.lean](../../../Maths/Multitubes/TwoPortDivisibility.lean)
proves `Maths.TwoPortDivisibility.constant_of_saturation` and
`Maths.TwoPortDivisibility.dvd_mixed_count` for finite families under
the inclusion, pair-count and total-count hypotheses above.
[ComparableCounts.lean](../../../Maths/Multitubes/ComparableCounts.lean)
proves `Maths.ComparableCounts.exists_interval_counts_iff` for the
one-chain intervals when a mixed display is missing.
The reduction from networks to these hypotheses, minimality by
enumeration, the binary and ternary construction and the completion
criterion are written proofs with executable checks. The impossibility
of fixed polynomial tests is a written proof. The proofs and
implementations in these notes were developed by Codex.

## Checks

[`realize_counts`](two_port_completion.py) accepts the nine counts
$(a,x,b,y,c,z,u,v,d)$ in the [usual order](two-port-multiplicity.md#one-lattice-for-every-display).
It returns a witness or `None`. It filters extensions by the requested
mixed counts as it enumerates, so it need not store the whole list.
Use [the optimization search](two_port_search.py) when minimum size is
required.

```sh
python3 -B Applications/Networks/algorithms/two_port_binary.py
python3 -B Applications/Networks/algorithms/two_port_obstruction_check.py
python3 -B Applications/Networks/algorithms/two_port_completion_check.py
```

[Independent enumeration](two_port_obstruction_check.py) inserts all
possible incomparable marks into hidden orders with at most eleven
upsets, allowing each mark to have an original cycle or to be acyclic.
This covers the stated range because every hidden upset extends at
zero request. Every candidate passing the minor and deletion tests with
positive mixed counts through ten unforced equilibria is realizable.
At eleven, exactly two of the 7,128 candidates fail. They are the opening
example and its transpose. [The witness check](two_port_completion_check.py)
compares the decisions with this enumeration and replays the original
Bellman equations for all 17,919 accepted tables in that range. It
also checks 1,080 instances of the divisibility family and 614 tables
with a missing mixed display.
