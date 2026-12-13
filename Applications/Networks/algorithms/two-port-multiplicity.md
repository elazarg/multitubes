# Counting extensions at two Boolean ports

Can a component have one internal state at each of $00,01,11$ and two
at $10$? Suppose the outside world supplies exactly the displayed bits.
Each port separately looks harmless. Yet the extra choice at $10$ has
nowhere to go. The counts at opposite corners have to satisfy

$$
 N(01,01)N(10,10)\ \le\ N(00,00)N(11,11).
$$

This inequality and $N(11,11)>0$ are the **entire test for the four
pinned counts**. Every admissible integer matrix is realized exactly,
with unit weight per state. Keeping the other five counts asks a different
question. We give a finite decision and minimization procedure for all
nine counts, and a [direct arithmetic test](two-port-singleton.md) when
either mixed pinned count is one. For all nine counts, the
[completion theorem](two-port-completion.md) gives a smaller feasibility
search and explains why no fixed list of polynomial inequalities can
settle the problem.

## One lattice for every display

A finite network has finite chains at its vertices. The original supply
$B_v(x)$ is the maximum of a fixed floor and the incoming monotone unary
signals. At the two Boolean ports $p,q$ the equations are
$x_v=B_v(x)\vee u_v$. Elsewhere they are $x_v=B_v(x)$. Count solutions
with display $z=(x_p,x_q)$ by $N(u,z)$. Write

$$
 F=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad F_{ij}=N(ij,ij).
$$

Add an identity loop at each port and put the requests at zero. A state
now solves the port equations precisely when $B_v(x)\le x_v$. These
are exactly the solutions counted by all four entries of $F$, each taken
once. In this enlarged network read **the original supply** at each port.

| Status | Display bit | Original supply | Allowed request bits |
| --- | --- | --- | --- |
| 0, off | 0 | 0 | 0 |
| 1, deficient | 1 | 0 | 1 |
| 2, supplied | 1 | 1 | 0 or 1 |

Let $H_{ij}$ count states with status $i$ at $p$ and $j$ at $q$. Thus
$H$ collects the [deficit histograms](boundary-multiplicity.md) in one
matrix. In the order used by the solvers the nine counts are

$$
 (a,x,b,y,c,z,u,v,d)
 =(N(00,00),N(00,01),N(01,01),N(00,10),N(10,10),
 N(00,11),N(01,11),N(10,11),N(11,11)).
$$

Here the letters in the tuple stand for counts. The inverse is

$$
 H=\begin{pmatrix}
 a & b-x & x\\
 c-y & d-u-v+z & v-z\\
 y & u-z & z
 \end{pmatrix}.
$$

We will use a concrete picture of the enlarged network. Expand each
chain into threshold bits, propagate the floors and constant signals,
and discard the bits they force. Retain the cyclic strongly connected
components of the remaining graph, ordered by reachability. A component
precedes the components it can activate. Every upset of this order gives
one solution by propagation, and all solutions arise uniquely this way.
The [threshold proof](boundary-multiplicity.md#counting-at-the-request-equal-to-the-display)
also explains why removing acyclic vertices loses no choices.

Mark each unforced port's component. The added loops guarantee that it
is retained. An originally forced port is always supplied. An optional
port is off outside the upset. Inside it, the port is supplied if its
component was cyclic before adding the loops, or if a strict predecessor
is in the upset. In the remaining case the port is deficient. Indeed,
an original cycle supplies an active port from within. Otherwise trace
an active input backwards until it reaches a retained component.
It cannot come from the same component without an original cycle.
Two marks in one component necessarily lie on original cycles.

## All nine minors

**Every two-by-two minor of $H$ is nonnegative.** Pick $i<k$ and $j<l$.
Let $S$ and $T$ be the sets of upsets in cells $(i,l)$ and $(k,j)$.
For $s\in S,t\in T$ their intersection belongs to $(i,j)$ and their union
belongs to $(k,l)$.

To see this, consider one port with two distinct statuses. If the lower
one is off, the port is absent from the intersection. If it is deficient,
both states contain the port and the intersection cannot supply it.
The higher status is present in the union. Supply persists under taking
a union, and a union of two states lacking supply still lacks it, since
an incoming signal comes from one source. This proves both cell claims.
In particular we need no assumption that the meet of two original
network states is their pointwise minimum at every hidden vertex.

The [Daykin inequality](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/30.pdf)
on a finite distributive lattice gives

$$
 H_{il}H_{kj}=|S||T|
 \le |\{s\cap t\}|\ |\{s\cup t\}|
 \le H_{ij}H_{kl},
$$

where both sets range over $S\times T$. Summing over $k,l\in\{1,2\}$
with $i=j=0$ gives $bc\le ad$. The full upset gives $d>0$.

The opening example $(a,b,c,d)=(1,1,2,1)$ refutes sufficiency of the
earlier inversion and lower-set tests. Set $N(u,z)=F_z$ for every $u\le z$
and zero otherwise. All deficits are empty. Raising a request just
discards some displays, so the count with original supply in any lower
set can only fall. The opposite-corner inequality fails.

### A restriction that the minors miss

Delete a deficient port from its upset. This is legal because the mark
is minimal there, and it is reversible by reinsertion. The other port's
display stays fixed and its supply can only decrease. Thus
$H_{10}\le H_{00}$, $H_{11}\le H_{01}$ and
$H_{11}+H_{12}\le H_{01}+H_{02}$, and likewise after transposition.

If $b,c>0$, neither port can reach the other. Deletion then preserves
the other port's entire status, so **$H_{1j}\le H_{0j}$ for every $j$**,
also after transposition. For example,

$$
 \begin{pmatrix}4&2&1\\1&1&2\\1&1&2\end{pmatrix}
$$

passes all the minor and cumulative tests above. Both mixed displays
occur, yet $H_{12}=2>1=H_{02}$. It is impossible.

## Constructing every pinned matrix

All the vertices in this construction have identity loops. The two
ports therefore need no outside support at any permitted request.
A wire $s\to t$ between bits expresses $s\le t$. We also use threshold
wires, such as a bit imposing a lower bound on a chain when the bit is on.

**The chain construction.** Suppose $a,d>0$ and

$$
 \min(b,c)\le\min(a,d),\qquad b+c\le a+d. \tag{1}
$$

Use one hidden chain $0\le h<M$, where $M=a+d-\min(b,c)$.
An active $p$ requires $h\ge(a-c)_+$ and an active $q$ requires
$h\ge(a-b)_+$. Send a signal to $p$ at $h\ge\max(a,b)$ and to $q$
at $h\ge\max(a,c)$. Here $s_+=\max(0,s)$. Both signal thresholds
are at most $M$ by (1). The count at $00$ is the smaller threshold,
$a$. At $01$ the interval has length $\max(a,b)-(a-b)_+=b$,
and symmetrically at $10$ it has length $c$. At $11$ the count is
$M-\max((a-c)_+,(a-b)_+)=d$. A threshold equal to $M$ never fires.

**Rank one.** A free bit can have any positive pair of counts $(r,s)$.
Give it a private chain of size $\max(r,s)$, let the chain turn on the
bit at level $r$, and let the bit impose the lower bound $(r-s)_+$.
For $ad=bc$ with $a,d>0$, write $(a,b)=r(m,n)$ with $m,n$ coprime.
Then $(c,d)=s(m,n)$ for a positive integer $s$. Independent counts
$(r,s)$ at $p$ and $(m,n)$ at $q$ multiply to give the matrix.
If $a=0$ then $bc=0$. Force $q$ when $b>0$ and realize $(b,d)$
at $p$, or exchange the ports when $c>0$. If only $d$ is positive,
force both bits and take a free chain of size $d$.

**Reduction.** For positive determinant both diagonal entries are positive.
If both dominate both off-diagonal entries, (1) applies. Otherwise
two rows or two columns are comparable. For instance, $a<b$ implies
$c<d$, so subtract the first column from the second. The other cases
follow by transposition or interchanging both row and column orders.
Subtraction preserves the determinant and decreases the sum of entries.
Neither diagonal can vanish while the determinant is positive.

To undo a step, compose two networks by identifying the right bit of
the first with the left bit of the second. Conditioned on this shared bit
the choices are independent, because the shared equation enforces all
incoming bounds by its identity loop. Summing over it gives ordinary
matrix multiplication. A single wire from left to right has matrix
$\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$.
Multiplication by this matrix or its transpose on the appropriate side
implements each row or column addition. The solver batches $k$ equal
steps by inserting a chain of size $k$ that is forced to the top by
the left bit and forces the right bit above level zero. This leaves
$k$ choices only at $01$.

This proves the pinned characterization. The Euclidean reduction is
classical in work on [continued fractions](https://doi.org/10.1007/BF01355980)
and [nonnegative integer matrices](https://arxiv.org/html/2606.14914v1#S3).
[Boolean counting CSPs](https://arxiv.org/pdf/1108.5288#page=16)
allow implication and arbitrary unary weights to express binary
log-supermodular functions. The construction here implements the integer
counts by actual extensions, without a common scaling factor.

## When is one hidden chain enough?

For **four positive pinned counts**, (1) is necessary as well as sufficient.
Moreover $M=a+d-\min(b,c)$ is the minimum number of hidden configurations
whenever (1) holds. Size one means the hidden vertex can be omitted.

Indeed, both marks are optional and incomparable. In any realization,
a hidden tuple valid at both $00$ and $11$ works at both mixed displays.
Its hidden equations hold by monotonicity between the two endpoints,
and a direct port-to-port signal that could invalidate an off bit
would rule out a mixed display entirely. The two endpoint sets thus have
intersection of size at most $\min(b,c)$. Their union gives the lower
bound $M$.

For necessity with one chain, its hidden unmarked components are linearly
ordered by the descending threshold arcs. Let $m$ be their number plus
one. Every selection of hidden components is a final segment of size
$h\in\{0,\ldots,m-1\}$. An active mark imposes a lower bound $t_p$ or
$t_q$ on $h$. An absent mark imposes a strict upper bound $s_p$ or $s_q$.
These are all the restrictions, since the two marks are incomparable.
Consequently

$$
 a=\min(s_p,s_q),\quad b=s_p-t_q,\quad c=s_q-t_p,\quad
 d=m-\max(t_p,t_q).
$$

The smaller upper bound gives $\min(b,c)\le a$, and the larger lower
bound gives $\min(b,c)\le d$. Finally
$a+d-b-c=m-\max(s_p,s_q)+\min(t_p,t_q)\ge0$.

For example, $(a,b,c,d)=(1,2,2,4)$ needs at least two hidden vertices. Two
independent private switches with counts $(1,2)$ attain this bound and
the product bound four. If one mixed count equals one, the
[singleton construction](two-port-singleton.md) uses at most two hidden
chains even when all nine counts are prescribed.

## Deciding all nine counts and minimizing the hidden state

Let $A=\sum_z N(00,z)$ be the number of unforced equilibria. There is
a finite search over marked orders with **at most $A-1$ unmarked points**.
For each order with the required counts, partition the unmarked points
into chains $C_1,\ldots,C_m$. The two minima over all matches are

$$
 \min m,\qquad \min\prod_{i=1}^m (1+|C_i|).
$$

The minimizers may be sought independently. An empty search means the
table is infeasible.

1. **Bound.** Before adding the port loops, each optional cyclic
   component generates a different principal upset and the empty upset
   is another choice. Thus there are at most $A-1$ such components.
   Adding loops changes no reachability between distinct vertices.
   The only newly cyclic components are marked. In fact each originally
   cyclic marked component uses one place in the same bound.
2. **Search.** A port is forced exactly when it never appears off.
   Two optional marks coincide exactly when neither mixed display occurs.
   Otherwise their comparisons are read from the missing mixed displays.
   A separate optional mark was cyclic exactly when it never appears
   deficient, since its principal upset otherwise witnesses a deficit.
   Enumerate the possible orders and compute $H$ by the rule for marked
   upsets. Keep precisely the matches. The search can stop extending an
   order when the target $a+b+c+d$ upsets are out of reach. Each new
   maximal point adds at least one upset and at most doubles their number.
3. **Realize.** Give forced ports floor one. For distinct optional marks
   add identity loops exactly at the originally cyclic ones. Coincident
   marks get two mutual wires. Give each hidden point an identity loop.
   Wire every strict comparison forward. With added port loops the choices
   are exactly the prescribed upsets, and removing the added loops gives
   precisely the prescribed supply tests. Now encode a chain of $k$
   hidden points by one identity-looped vertex with $k+1$ levels, recording
   the size of its active final segment. Each comparison between different
   vertices becomes a threshold wire. Comparisons inside a chain hold by
   construction. This preserves every counted extension bijectively.
4. **Optimality.** In the order of any original network, choose one
   representative threshold for each unmarked point. Representatives on
   the same hidden vertex form a chain, since thresholds of that vertex
   are comparable. A vertex with $s$ levels contributes at most $s-1$
   representatives. This partition costs no more than the original network
   in either measure. The preceding construction attains the costs of
   every partition considered.

The order search is exhaustive and can be very expensive. Its bound uses
the numerical count $A$, which may be exponential in the input length.
The argument for the bound and chain partitions works for any finite
number of Boolean ports, with one mark per optional port and possibly
several marks per component. The implementation treats two ports.

## Formalization

[TwoPortCounts.lean](../../../Maths/Multitubes/TwoPortCounts.lean) proves
`Maths.PortObservation.card_mul_card_le` for any two observations on a
finite distributive lattice. `Maths.Transport.portObservation` constructs
the observation on Bellman fixed points when the operator retains the
port coordinate and the signal preserves binary joins and is bounded by
the Bellman coordinate. Adding identity loops ensures retention, and
`Maths.Transport.bellman_sup` applies to the original supply. The binary
pinned test also follows by using the retained coordinate as its own
signal. [TwoPortReduction.lean](../../../Maths/Multitubes/TwoPortReduction.lean)
proves `Maths.TwoPortReduction.generated_iff` for the two base cases and
four additions. The identification with the nine counts, the network
constructions, the one-chain and singleton classifications, and the
marked-order optimization are written proofs with executable checks.

## Checks

From the repository root run

```sh
python3 -B Applications/Networks/algorithms/two_port_pinned.py
python3 -B Applications/Networks/algorithms/two_port_multiplicity_check.py
```

[`realize_pinned`](two_port_pinned.py) checks feasibility and builds a
network for the four entries of $F$. [`realize_singleton`](two_port_singleton.py)
handles all nine counts when $b=1$ or $c=1$.
[`minimum_realizations`](two_port_search.py) takes all nine counts in
the order above and returns both optimal networks or `None`.
[The independent checker](two_port_multiplicity_check.py) uses the original
Bellman equations to replay the returned witnesses.

The proofs and implementations in these two notes were developed by Codex.
The pinned check replays all 667 admissible matrices with entries zero
through five. The second check enumerates 219,001 normalized networks,
including all systems with at most two hidden bits and all systems with
one hidden chain of three or four levels. It also constructs 1,810
mixed singleton targets and checks the parameter choices by enumeration.

For $A\le3$ the bound leaves at most two unmarked points, so the direct
enumeration includes a cost-minimizing realization whenever one exists.
Raising floors is a surjective image of the unforced solution set by
joining with the new least solution. Hence every request has at most
$A$ solutions. Among 6,756 nonnegative tables with $1\le A\le3$,
$d>0$ and request totals bounded by $A$, both methods find exactly
152 feasible tables and agree on both minima.
