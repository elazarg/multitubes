# Two Boolean ports with a unique extension at a mixed display

This is the mixed singleton case of the
[two-port counting problem](two-port-multiplicity.md).

Let the two ports be $p,q$, in that order, and write $N(u,z)$ for the
number of extensions of display $z$ at request $u$. Assume
$N(01,01)=1$. The case $N(10,10)=1$ follows by exchanging the ports.
Define

$$
a=N(00,00),\qquad c=N(10,10),\qquad d=N(11,11).
$$

The tables below characterize all realizable responses under this assumption.
Rows are requests and columns are displays. The port equations give zero
whenever $u\not\le z$. Request $11$ has a least equilibrium and forces
display $11$, so $d\ge 1$. The parameters $\epsilon_p,\epsilon_q\in\{0,1\}$
are given by

$$
\epsilon_p=1-d+N(01,11),\qquad \epsilon_q=N(00,01).
$$

## When the display $10$ is feasible

For $c>0$, choose integers $\ell,r$ such that

$$
1\le \ell\le d,\qquad 1\le r\le a,\qquad \ell+r-1\le c\le \ell r.
$$

| $u\backslash z$ | $00$ | $01$ | $10$ | $11$ |
|---|---:|---:|---:|---:|
| $00$ | $a$ | $\epsilon_q$ | $c-(1-\epsilon_p)r$ | $k$ |
| $01$ | 0 | 1 | 0 | $d-1+\epsilon_p$ |
| $10$ | 0 | 0 | $c$ | $d-(1-\epsilon_q)\ell$ |
| $11$ | 0 | 0 | 0 | $d$ |

Here $k=d-\ell$ if $\epsilon_q=0$, and $k=d-1+\epsilon_p$ if
$\epsilon_q=1$. When $\epsilon_q=0$, the entry $N(10,11)$ determines
$\ell$. When $\epsilon_p=0$, the entry $N(00,10)$ determines $r$.
The range for $c$ after eliminating any undetermined parameter is

| $(\epsilon_p,\epsilon_q)$ | Range for $c$ |
|---|---|
| $(0,0)$ | $\ell+r-1\le c\le \ell r$ |
| $(1,0)$ | $\ell\le c\le \ell a$ |
| $(0,1)$ | $r\le c\le dr$ |
| $(1,1)$ | $1\le c\le ad$ |

For fixed $\ell$, the intervals $[\ell+r-1,\ell r]$ for consecutive $r$
overlap or are adjacent as integer intervals. The same holds with $\ell$
and $r$ exchanged. This gives the stated ranges.

### Necessity

Feasibility of $01$ and $10$ rules out a path from either port to the other,
and rules out either port being reachable from the original floors or
constant signals. In the threshold graph, discard all bits already reachable
from those floors and signals. These bits are active in every extension
by the [threshold description][threshold].

[threshold]: boundary-multiplicity.md#counting-at-the-request-equal-to-the-display

Let $L$ be the cyclic components that can reach $p$, and $R$ the cyclic
components reachable from $q$. Include a port's own component if it is
cyclic. These sets are disjoint, and the cyclic components outside their
union are exactly the optional components at pinned display $01$. Since
a nonempty poset has at least two upsets, $N(01,01)=1$ forces every
remaining cyclic component into $L$ or $R$. There is no path from
$R$ to $L$, since it would give a path from $q$ to $p$.

Write $L_0$ and $R_0$ for $L$ and $R$ with the components of $p$
and $q$, respectively, removed if cyclic. At pinned display $00$ the
optional poset is $R_0$, since $L$ would turn on $p$ and a component
in $R$ can reach $q$ only if it is $q$'s own component. At pinned
display $11$ the optional poset is $L_0$, since the request forces
all of $R$, and the only component of $L$ it can force lies in
$p$'s component. Thus $R_0$ has $a$ upsets and $L_0$ has $d$.

At pinned display $10$, the optional components are the union of

- $L'\subseteq L_0$, the components that cannot reach $q$, and
- $R'\subseteq R_0$, the components that are outside the reach of $p$.

Here $L'$ is an upset of $L_0$, and $R'$ is a downset of $R_0$.
Let $\ell$ and $r$ count their respective upsets. The upsets of $L'$
are the upsets of $L_0$ contained in $L'$. Each upset of $R'$ is the
restriction of an upset of $R_0$, by adjoining $R_0\setminus R'$.
Thus $\ell\le d$ and $r\le a$. An upset of the optional poset at $10$
restricts to a pair of upsets of $L'$ and $R'$, with at most $\ell r$
pairs. Any pair with its $L'$ part empty or its $R'$ part full works,
since all comparisons between the two parts point from $L'$ to $R'$.
These two families overlap in one pair, so at least $\ell+r-1$ work.

A Boolean port has original supply one if an original floor or constant
signal forces it, or if it has an active incoming neighbor. The unique
pinned extension at $01$ consists of the bits forced by $q$ and the
original floors and signals. Its supply at $q$ equals one exactly when
$q$ lies on a directed cycle. This gives $\epsilon_q$. At pinned display
$11$, the supply at $p$ equals one exactly when $p$ lies on a cycle or
some component of $L_0$ is active. The empty upset is the only choice
giving zero supply at $p$ when $p$ lies on no cycle, so
$N(01,11)=d-1+\epsilon_p$. At pinned display $10$, the same reasoning
uses $L'$ in place of $L_0$. If $p$ lies on no cycle, exactly the $r$
upsets having empty $L'$ part give zero supply at $p$.

At pinned display $11$, the supply at $q$ equals one if $q$ lies
on a cycle or a component in $L_0\setminus L'$ is active. If $q$
lies on no cycle, the $\ell$ upsets contained in $L'$ give zero
supply at $q$. Every extension supplying $q$ then also supplies
$p$, since every component of $L_0\setminus L'$ can reach $p$.
If $q$ lies on a cycle, every extension supplies $q$, so $k$
equals the count supplying $p$. These supply tests give the table.

### Construction

Take two chains of hidden Boolean vertices, $L_0$ and $R_0$, with
$d-1$ and $a-1$ vertices, respectively. Use zero floors and identity
edges from each vertex to its successor in each chain. Give all hidden
vertices identity loops, and give $p$ and $q$ identity loops according
to their respective indicators. Feed every vertex of $L_0$ into $p$
and feed $q$ into every vertex of $R_0$.

Designate the last $\ell-1$ vertices of $L_0$ as $L'$ and the first
$r-1$ vertices of $R_0$ as $R'$. Feed all of $L_0\setminus L'$
into $q$, and feed $p$ into all of $R_0\setminus R'$.
These produce the optional components above. Edges from $L'$ to
$R'$ can now set their number of compatible pairs at display $10$.

Choose nondecreasing integers $m_1,\ldots,m_{\ell-1}$ in $[0,r-1]$
with sum $\ell r-c$. Since $0\le \ell r-c\le(\ell-1)(r-1)$, one can
obtain the list by filling entries from the end up to $r-1$. Index
the vertices of $L'$ and $R'$ increasingly from one.
For each $s$ with $m_s>0$, feed vertex $\ell-s$ of $L'$ into vertex
$r-m_s$ of $R'$. If the $L'$ upset has size $s$, it consists of the
last $s$ vertices and requires the $R'$ upset to have size at least
$m_s$. With $m_0=0$, the number of compatible pairs is
$\sum_{s=0}^{\ell-1}(r-m_s)=c$. At display $00$ all of $L_0$
is inactive, at $01$ all of $L_0$ is inactive and all of $R_0$
is active, and at $11$ all of $R_0$ is active. Thus the new edges
impose no further constraint at these displays. The supply tests give
the remaining entries.

## When the display $10$ is infeasible

For $c=0$, the condition on $a$ is $a\ge 1-\epsilon_q$, and the
table is

| $u\backslash z$ | $00$ | $01$ | $10$ | $11$ |
|---|---:|---:|---:|---:|
| $00$ | $a$ | $\epsilon_q$ | 0 | $d-1+\epsilon_p$ |
| $01$ | 0 | 1 | 0 | $d-1+\epsilon_p$ |
| $10$ | 0 | 0 | 0 | $d$ |
| $11$ | 0 | 0 | 0 | $d$ |

If $a>0$, neither port is originally forced. Infeasibility of $10$
means there is a path from $p$ to $q$. If $a=0$, at least
one port is originally forced and feasibility of $01$ singles out
$q$. Thus in both cases $q$ has supply one throughout display $11$.
If $a=0$, it also has supply one at $01$, giving $\epsilon_q=1$.

When $a>0$, the same partition into $L$ and $R$ holds because there
is no path from $q$ to $p$, and $N(01,01)=1$. At $11$ the only
optional components are $L_0$. When $a=0$, the original floors
already force $q$ and everything reachable from it. After discarding
these forced bits, $N(01,01)=1$ means every cyclic component can reach
$p$. At $11$ all of these components are optional except $p$'s own
if cyclic, so the same $L_0$ description applies. In either case
$p$ supplies itself if cyclic, and otherwise exactly the empty upset
of $L_0$ gives zero supply at $p$. This proves the table.

For $a>0$, build the two chains as above with the edges $L_0\to p$
and $q\to R_0$ and the loops given by the indicators. Add $p\to q$
and use no further edges. For $a=0$, build only $L_0$ feeding $p$,
give $p$ an identity loop if $\epsilon_p=1$, and set the floor at
$q$ to one.

The Python construction represents each chain by one coordinate counting
its active vertices. The cross-chain edges become a single monotone edge
map. [Python construction](two_port_singleton.py) ·
[Enumeration checks](two_port_multiplicity_check.py)
