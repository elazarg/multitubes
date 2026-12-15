# A stabilizer retains its bias after distant measurements

How many individual generators must a product preparation
handle at once? The [four-terminal construction](mixed-four.md)
uses at most two independent left generators at a time.
One might try to go further by allowing its two children to
overlap. Even on cycles, any fixed dimension bound on either
side eventually fails. In fact almost all the weight must be
on columns containing many individual generators on both sides.

We prove this via a local comparison that also gives a
positive expansion on smaller graphs.

## Conditioning away from the neighbours

Take a bipartite graph $G$ with stabilizers $K_j$. Use
one of the following two tables $P_G$, with the associated
constant $k$, denominator $H$ and reciprocal $C$.

* For the [squarefree operator](squarefree.md) $Q_G$ take
  $k=2$, $H=Z$ and $C=b$.
* For the [zero replica](replica.md) $R_0$ take $k=1$,
  $H=Z(z/2)^2$ and $C=c_0$.

In squarefree variables a selection $S$ has coefficient
$C(G-S)$ at $K_S$ in $P_G$ if allowed and zero otherwise.
All selections are allowed in the first case and only
induced even selections in the second.

**Theorem.** Fix $i$ with neighbourhood $N$ of size $d$
and put $U=V-(N\cup\{i\})$. Normalize $P_G$ to trace one,
optionally after any partial transpose. Measure any subset
of the commuting generators indexed by $U$. For every
outcome of positive probability,
$$
      (1+k)^{-d}\le \mathbb E[K_i\mid\text{outcome}]
                      \le (1+kd)^{-1}.                         \tag{1}
$$
The same bounds hold after any measurement confined to the
qubits in $U$, conditional on an outcome of positive probability. Both constants are sharp uniformly in graphs
of the given degree.

More precisely before transposition keep just the terms
not selecting any vertex of $N$, and write the result as
$D+K_i E$, separating terms without and with $i$.
Both differences
$$
             (1+k)^d E-D,\qquad D-(1+kd)E                     \tag{2}
$$
are nonnegative combinations of $P_T$ on $T\subseteq U$,
using the ambient generators. In particular any product
preparations of these smaller tables give product
preparations of both differences.

**Proof.** For $F\subseteq U$ let $w(F)$ count partitions
of $N\cup F$ into parts meeting $N$, with weight
$$
                 g(S)=[z_S](-\log H)
$$
on a nonempty part $S$. Let $v(F)$ count the analogous
partitions of $N\cup F\cup\{i\}$ into parts meeting
$N\cup\{i\}$. Then
$$
     D=\sum_{T\subseteq U}v(U-T)P_T,\qquad
     E=\sum_{T\subseteq U}w(U-T)P_T .                          \tag{3}
$$
Indeed for a selected set in $U$ the denominator reciprocal
partitions the remaining vertices. Take all parts avoiding
the required sites into $T$, along with the selection itself.
The remaining parts give the displayed weights. Selecting
$i$ does not change which subsets of $U$ are allowed.

We claim
$$
                  (1+kd)w(F)\le v(F)\le (1+k)^d w(F).         \tag{4}
$$
For the upper bound, remove $i$ from its part. The weight
of a part $S\cup\{i\}$ is the sum over partitions of $S$
into parts meeting $N$ oddly, each new part $B$ having
weight $k g(B)$. This includes the empty partition. Indeed
write $p=2/k$, so $H=Z(z/p)^p$. The coefficient of $z_i$
in $-\log H$ is the ratio of $Z(z/p)$ with signs reversed
on $N$ to the original $Z(z/p)$ on the deletion.
Its logarithm keeps exactly $k g(B)$ on those odd parts.
Consequently $v(F)$ counts the partitions in $w(F)$ with
extra factor $(1+k)^o$ where $o$ is the number of parts
meeting $N$ oddly. Since $o\le d$ this gives the upper bound.

For the lower bound start with $i$ isolated and add its
edges one at a time. The initial contribution is $w(F)$.
Every added edge $ij$ contributes $k$ times the count on
the contracted graph, with $i,j$ merged at $j$.
Indeed the [edge recurrence](degree-growth.md) also holds
for $g$ by the same substitution in the logarithm. Only
a part containing both endpoints can change, and the
condition of meeting the required sites passes to the
merged vertex. The contracted graph is the graph on
$N\cup F$ with extra edges between neighbours of $i$,
since these neighbours are independent. The connected
weights increase weakly on adding edges, by that recurrence
and nonnegativity on all simple graphs. Each new edge thus
contributes at least $k w(F)$. This proves (4) and (2).

Products of the ambient generators on $T$ use only $Z$
or identity outside $T$. Conditioning on those computational
bits implements the ambient version by local sign changes.
Thus each $P_T$ remains positive under all partial transposes
and product preparations lift. On the retained terms $K_i$
commutes locally with all generators indexed by $U$, so
transposition leaves the factor $K_i$ unchanged. Only retained
terms contribute to the joint law of $K_i$ and the generators
in $U$, by Pauli orthogonality. The conditional mean is the
ratio of the corresponding traces against $E$ and $D$ after
transposition. This proves (1).

For a measurement on the physical qubits in $U$, expand its
positive effect in Pauli strings. Only strings equal up to
sign to stabilizers contribute to its expectation or to its
expectation multiplied by $K_i$. Equivalently, average the
effect under stabilizer conjugations. It remains positive
and supported on $U$, hence depends only on generators with
indices there. This reduces the claim to the preceding one.
A star attains the lower end without conditioning. The
[complete bipartite limit](degree-growth.md) approaches the
upper end in the same way.

For the zero replica a [bound with observed neighbours](joint-bias.md)
holds even when all other generators are measured.

## Most columns must be large on both sides

For a decomposition into normalized states $\rho_j$ with
probabilities $p_j$, write $s_j(I)=\sum_{i\in I}
\operatorname{tr}(K_i\rho_j)$ for any nonempty independent
set $I$. No assumption on the states in the decomposition
is needed here.

**Corollary.** Put $m=|I|$ and
$\mu=\sum_{i\in I}(1+k)^{-\deg i}$. For every $r\le\mu$,
$$
      \Pr_j\{s_j(I)\le r\}
            \le \exp\left(-\frac{(\mu-r)^2}{2m}\right).      \tag{5}
$$
For the original independent-noise state the same conclusion
holds with $\mu=\sum_{i\in I}t_i$, even for arbitrary sets $I$.

**Proof.** Measure the commuting generators in any order on
$I$. Every conditional mean has the lower bound in (1).
For independent noise the generator signs are independent
with means $t_i$. A random sign $Y$ satisfies
$\log\mathbb E e^{-uY}\le-u\mathbb E Y+u^2/2$ since the
second derivative is the variance under exponential tilting,
at most one. Iterating the conditional estimate for $u\ge0$
bounds the exponential moment of the negative sum by
$\exp(-u\mu+mu^2/2)$. Conditioning instead on $j$ and using
convexity bounds $\sum_j p_j e^{-u s_j(I)}$ by the same
quantity. Take $u=(\mu-r)/m$ in the exponential Markov bound.

In a normalized Pauli subgroup column each generator has
expectation zero unless the subgroup contains its individual
word, in which case the expectation is $1$ or $-1$.
Consequently $s_j(I)$ is at most the number of individual
words from $I$ in the subgroup. Hence $s_j(I)>r$
requires more than $r$ independent directions from $I$.

Apply (5) to both colours and take a union bound. If the
maximum degree is bounded and both sides grow, take $r=\mu/2$ separately
on each side. Columns containing linearly many individual
words from both sides simultaneously then carry all but
an exponentially small fraction of the weight, with the
exponent proportional to the smaller side size. In a [mixed preparation](mixed-colours.md)
this counts unit vectors in its two spaces separately.
The extra one-colour columns are included in the probability
measure, with weight proportional to their trace like all
other columns. Each such column has zero count on one side.

## A family where preparations exist

On $C_{2m}$ each colour has $m$ sites. For the zero replica,
the total weight on columns with at most $r$ individual
words on at least one side is at most
$$
                  2\exp(-(m/4-r)^2/(2m)),\qquad r\le m/4 .
$$
At $m=40$ and $r=2$ this is already below one.
Thus even allowing overlapping children on either side
of each split cannot suffice if every column is restricted
to dimension two on at least one side.

To check that the mixed criterion itself works here, the
only induced even selections are independent sets and the
whole cycle. The latter has positive mixed entry one and
uses just the two full colour words with negative characters.
On every nonempty independent set $S$ the reciprocal on
the complement is $2^{2m-2|S|}$ by removing leaves from
the remaining forest. Use products $\prod_{i\in S}(I+K_i)$
on mixed independent sets. By inclusion-exclusion their
weights are $2^{2m-2|S|}$ times the independence polynomial
at $-1/4$ on the sites outside the closed neighbourhood of
$S$. These sites induce a forest of paths. On a path of
length $l$ in vertices the value is $(l+2)/2^{l+1}$, by
the recurrence $f_l=f_{l-1}-f_{l-2}/4$ with $f_0=1$,
$f_1=3/4$. Thus the weights are positive, and the prescribed
one-colour completion finishes the preparation.

## Formalization

Written proofs and exact checks without Lean formalization.
Run `python3 -B conditional_bias_check.py` with assertions enabled.
The [checker](conditional_bias_check.py) verifies (4) for
14,968 coefficients and (1) for 74,104 marginal entries on
two-connected bipartite representatives through eight sites.
It checks every distinct transpose sign pattern on the remote
generators and all their joint outcomes. It also checks the
cycle weights on 1,354 independent supports through length 14.
