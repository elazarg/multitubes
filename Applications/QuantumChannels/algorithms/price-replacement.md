# Keeping the price when replacing other edges

A price is a weight on the relative order of two sites in an
ordered partition. This interpretation lets us change a different
edge, even one incident to the first, while keeping the same
price. The key is to impose one more strict comparison.

Fix an edge $fi$ of a bipartite graph. For $H$ the remaining
sites, let $r,s,c$ be the sign ratios on $H$ at the neighbours
of $f$, of $i$ and of both together. Write $F_H=V_H/Z_H$ as
usual, using dressed generators. Fix $\lambda,\mu\ge0$. Require
Pauli product preparations of ordinary $Q$ on every induced
subgraph and of the [priced table](flip-components.md)
$$
 [z_H]\big(c+K_f K_i+\lambda s(r+K_f)+\mu r(s+K_i)\big) F_H   \tag{1}
$$
on every induced subgraph retaining $fi$, updating $H$ and
the masks on restriction.

**Theorem.** Choose opposite-colour sites $u,v$ with
$\{u,v\}\ne\{f,i\}$. Suppose both choices of the bit of
$uv$ satisfy these requirements. Attach a branch at $u,v$
passing the [five-table test](edge-replacement.md) on
every induced restriction. For restrictions with at most
one endpoint require ordinary preparations on that side.
Then the enlarged graph with either bit satisfies the
same requirements at the same prices.

In particular start with an even cycle of length $n$ and protect
one edge $fi$. Repeatedly attach bipartite pieces of order at
most eight along any other existing edge. Take arbitrary subgraphs
retaining $fi$. The [cycle price](cycle-price.md) still suffices
in either orientation, independently of the number of added sites.
This holds also for the physical version of (1) at every strictly
passing positive background. The bound is sharp for the whole
family of squarefree tables since it includes the initial cycle.

## Reading the reciprocal in order

Write $h_T=(-1)^{|T|+e(T)}$. Expand $Q$ as a sum over ordered
partitions $S_0,S_1,\ldots,S_d$ of the sites, allowing only
$S_0$ to be empty. A partition contributes
$$
                         K_{S_0}\prod_{j=1}^d(-h_{S_j}) .      \tag{2}
$$
Indeed $S_0$ comes from the numerator and the remaining
layers from expanding $1/Z$ in powers of $1-Z$.
Weight (2) by one when $f,i$ are tied, by $\lambda$ when
$f$ is earlier and by $\mu$ when $i$ is earlier. This gives (1).

To see this, record the subset of the two tags $f,i$ already
read. In the order $\varnothing,f,i,fi$ the series of partial
sums is
$$
 \mathbf F=M^{-1}\begin{pmatrix}1\\K_f\\K_i\\K_f K_i\end{pmatrix}V_H,
 \qquad M=Z_H
 \begin{pmatrix}
 1&0&0&0\\
 -r&1&0&0\\
 -s&0&1&0\\
 -c&-\lambda s&-\mu r&1
 \end{pmatrix}.                                                \tag{3}
$$
An entry of $I-M$ appends a nonempty denominator layer.
The column is the old subset and the row is the new one.
Tags in the difference reverse signs at their neighbours.
Apply a strict-order weight when the second tag arrives
alone after the first. The numerator starts the process
and the geometric series gives (3). Its first three rows
are $F_H,(r+K_f)F_H,(s+K_i)F_H$. Its last gives (1)
after extraction. In particular $\lambda=\mu=1$ gives
the ordinary table.

## Any number of strict comparisons

Here is a useful asymmetry between strict comparisons and
comparisons allowing ties. Draw arrows between arbitrary
sites, independently of the edges of the graph. An arrow
requires its tail to occur strictly earlier than its head.
Let $D$ consist of sites with no incoming arrow.

**Lemma.** Sum the priced terms (2) obeying all arrows.
The result is a nonnegative combination of dressed tables
on subsets of $D$. Use (1) at the original prices on subsets
containing both tags and ordinary $Q$ elsewhere, including
the identity on the empty subset.

In particular a single comparison $u$ earlier than $v$
needs only proper induced preparations, all omitting $v$.
No product hypothesis enters the identity. Taking both
prices one gives the ordinary version for any graph with
an edge. For an edgeless graph just omit the tags in the
proof.

**Proof.** Work modulo squares. The edge $fi$ gives
$$
 Z_G=\exp\left(-\sum_{\varnothing\ne A\subseteq H}
                      g_A z_A\right)
                  (1-z_f r-z_i s-z_f z_i c),
 \qquad g_A=[z_A] (-\log Z_H).
$$
Thus $h_T$ is a sum over partitions of $T$ into blocks,
at most one block meeting the tags. Each block gives a
minus sign times a nonnegative weight. The weight is $g_A$
on an unmarked block $A$, and the coefficient on its
ordinary sites in $r,s,c$ for a block meeting just $f$,
just $i$, or both, respectively. Positivity follows from
the [signed logarithm](signed-log.md).

Fix the numerator $S_0\subseteq D$. Expand all positive
layers in blocks. For a fixed partition of the remaining
sites, contract the arrows to the blocks, dropping arrows
out of the numerator. If two distinct blocks contain tags,
choose their strict order by adding the corresponding
arrow. Pay the indicated price, including when just one
tag is in the numerator. Tags in the same block or both
in the numerator are tied and cost one.

For each choice the only remaining multiplier is one if
the contracted arrows are acyclic, zero otherwise. Indeed a
loop or cycle prevents every layering. On $q$ blocks the
sign for $d$ nonempty layers is $(-1)^{q+d}$. In an acyclic
graph the first layer can be any nonempty set of sources.
Induct on $q$, using that the sum of $(-1)^{|A|+1}$ over
nonempty subsets $A$ of the sources is one. The empty
partition has multiplier one.

Fix just the blocks meeting the complement of $D$.
Call these the exterior blocks and let $U$ be the remaining
sites, all in $D$. The numerator and any further blocks
partition $U$. Arrows of the original comparison graph
can leave these sites but never enter them. Hence cycles
within the exterior blocks disqualify the choice, and the
only possible new cycle uses a price arrow entering $U$.

If both tags lie in $U$, summing inside gives exactly
the priced table on $U$. If neither does, count the allowed
exterior orders with their prices and use ordinary $Q_U$.
Suppose just $f$ lies in $U$. Putting $f$ earlier than $i$
gives $\lambda Q_U$, whether $f$ is in the numerator or
in a block. To put $i$ earlier than $f$, fix the block
$A\subseteq U$ containing $f$. Keep it if adding the arrow
from the block of $i$ to $A$ creates no cycle. This check
is independent of everything left in $U-A$, since those
blocks have no incoming arrows. We obtain $\mu Q_{U-A}$
times the weight of $A$. In every case multiply also by
the exterior block weights. Interchanging the two tags
finishes the proof. $\square$

## A matrix formula for one comparison

Keep just the partitions with $u$ strictly earlier than $v$.
We show that their weighted sum has a Pauli preparation
using only the hypotheses on proper induced subgraphs.
The bit of $uv$ no longer matters for the weights. In
every use of an induced preparation the omitted sites
carry only computational letters.

First suppose $v$ is an ordinary site. Use (3) on the
graph with $v$ deleted, thus omitting $v$ also from $H$.
A superscript minus reverses the signs at the neighbours of
$v$, including the tags. For a matrix entry include a minus
for each neighbouring tag in the row minus the column.
The sum with $v$ in a denominator layer is given by the last
row of
$$
                     W\mathbf F,\qquad W=M^{-1}M^- .            \tag{4}
$$
Indeed the layers before that of $v$ give $\mathbf F$.
The layer containing $v$ gives $M^-$ since inserting $v$
in a set $T$ gives $-h_{T\cup\{v\}}=
h_T(-1)^{|N(v)\cap T|}$. The layers
after it give $M^{-1}$.

Here the positivity calculation for [copies](edge-copy.md)
has a direct use. Put $w=Z_H^-/Z_H$. The diagonal of $W$ is
$w$. Write $\delta a=w(a-a^-)$ for $a=r,s,c$, with tag
signs included. The lower entries in positions
$10,20,31,32,30$, numbering from zero, are
$$
 \delta r,\quad\delta s,\quad\lambda\delta s,\quad
 \mu\delta r,\quad
 \delta c+\lambda s\delta r+\mu r\delta s .
$$
All are nonnegative coefficientwise. Without a tag sign
this follows from $R_J R_L\ge R_{J\triangle L}$ by the
[signed logarithm](signed-log.md). With a negative sign
the difference becomes a sum of nonnegative series.

To force $u$ into the earlier layers, set $z_u=0$ in $W$
alone if $u$ is ordinary. If it is a tag, retain just the
columns of $W$ that already contain it. Extract the full
coefficient in $H$. This gives a nonnegative combination
of the required preparations by (3).

Now suppose $v=i$, so $u$ is ordinary. Use $H$ as in (1)
and put $H'=H-u$. Use primes for ratios on $H'$. The answer is
$$
 [z_H]\left(\lambda s'[z_f]F_{H\cup\{f\}}
                   +(c'+\mu s'r')F_H\right).                 \tag{5}
$$
In the first term $i$ is strictly later than both $u,f$.
All earlier layers sum to the ordinary quotient including
$f$. The layer at $i$ and subsequent layers use only $H'$
apart from $i$, giving $s'$. In the remaining cases the
tags are tied after $u$ or occur in the strict order $u,i,f$.
These give $c'$ and $\mu s'r'$ respectively. Again all
multipliers are nonnegative. Exchange the tags for $v=f$.

## The attachment

Fix the layers of the exterior sites and sum over the
internal sites $B$ of the branch. Use local ratios $a,b,d$
on $B$ for the contacts of $u,v$ and their union. The
multipliers, with selection of internal sites recorded in
the stabilizer basis, are
$$
 \begin{array}{c|ccccc}
 &\text{distinct positive}&\text{same positive}&
     u\text{ alone at }0&v\text{ alone at }0&\text{both at }0\\ \hline
 &ab&d&b&a&1
 \end{array}                                                   \tag{6}
$$
with each entry multiplied by $F_B$ and extracted on $B$. Indeed the
numerator and the following internal-only layers give
$F_B$. Each exterior denominator layer gives a signed
$Z_B$ according to which endpoints it contains. The
internal-only layers immediately after it divide by $Z_B$.
The price on $fi$ is unchanged throughout.

For clarity recall both ways the five-table test supplies (6).
A local Pauli column $(m,x,y,z)$ in endpoint sectors
$00,10,01,11$ with local edge bit $j$ supplies
$(m,(-1)^j m,x,y,z)$. Pair it with the exterior preparation
at edge bit $e\oplus j$ for the desired bit $e$. Only a tie in
a positive layer sees the extra sign in (2). Keep matching
endpoint selections and multiply the characters. Neighbour
parities add at the two sites, so the joined column commutes
locally and has the required edge bit.

The other contribution is $(m,0,x,y,0)$, given preparations
of $(m,x,0,0)$ and $(m,0,y,0)$ with the same $m$. Pair the
first with the strict exterior sum for $u$ earlier than $v$,
the second with the reverse sum. Restrict each preparation
to labels omitting the later endpoint, which leaves its sum
unchanged. Thus the edge bit is immaterial. This supplies
exactly the missing contribution for the distinct layers.
These pairings also prove the ordinary assertion by taking
both prices one or using the ordinary replacement rule.

With just one endpoint left, (6) reduces to the two sectors
of the ordinary branch table including that endpoint. Glue
by the same matching rule. With neither left take a disjoint
product. This proves the theorem on all restrictions.

For the cycle application a broken cycle is a forest. At
the protected edge both prices may be zero there. The edge
itself gives $I+K_f K_i$, and all other edges attach at
single sites. The ordinary cycle has a Pauli preparation
by taking both prices one. For the induction remove the
last piece first. Each of its surviving components with
both contacts passes the five-table test by the finite
check through six internal sites. One contact needs only
an ordinary preparation through seven sites. Both edge
choices are available on the old graph by subgraph closure.
Finally [averaging](physical-transfer.md) gives the physical
bound as for the cycle, since the prices are common to
all restrictions.

## Why strictness matters

Keeping a second weak order can fail even when the two
edges are disjoint. On the square $0,1,2,3$ in cyclic order
keep the layers with $0$ no later than $1$ and $3$ no later
than $2$. These are two copies of the prescription
$(\lambda,\mu)=(1,0)$. By (2) the coefficients in increasing
binary mask order, site zero least significant, are
$$
             (20,6,0,2,0,0,0,0,6,3,0,1,2,1,0,1).
$$
Transpose at site $3$. The graph label with generator signs
all minus except site $1$ has eigenvalue $-2$. Thus the
two weak orders together can destroy positivity under
partial transpose even though each alone admits a Pauli
preparation.

## Formalization

Written proof without Lean verification. The [checker](price_replacement_check.py)
compares direct layer sums with (4) and (5) on 12,288
ordered cases on six sites. It verifies 663,552 matrix
entries and 104,448 coefficients after attaching a path.
It also checks the square obstruction. A [second checker](strict_layers_check.py)
verifies the expansion into induced tables for 18,496
systems of comparisons, including directed cycles.

Run `python3 -B price_replacement_check.py` and `python3 -B strict_layers_check.py` in this directory.
