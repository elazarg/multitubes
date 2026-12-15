# Counting distinct neighbourhoods instead of neighbours

At a vertex $v$ group its neighbours by their open neighbourhoods.
A group consists of twins. For example, $v$ can have a thousand
neighbours, with two hundred of each of five types. The five sets
of contacts beyond $v$ may be large, may overlap arbitrarily and
may belong to a single connected component after deleting $v$.

**Theorem.** Assume the [squarefree Pauli certificates](squarefree.md)
on all induced subgraphs of a bipartite core. In the
[simultaneous substitution theorem](joint-substitution.md) we can
also substitute at any site seeing **at most five types**. This
allows arbitrary marked expressions, in particular arbitrary numbers
of independent copies, throughout the same construction. Thus the
colour partial transpose decides full separability for independent
dephasing, with the local conclusion at connected positive singular
thresholds with an edge.

For the squarefree problem itself, if the neighbours of a vertex
fall into at most five twin classes, keeping **two** members of
its own class suffices whenever it has more than two. The rule applies repeatedly on either side,
recomputing the condition each time. It extends the
[degree-seven reduction](joint-substitution.md#two-representatives).
In particular all squarefree certificates through binary rank three
reduce to induced subgraphs of the dot product graph on the seven
nonzero triples per side with **two copies of each label**. Each
label sees only four opposite labels. The [28-site verification](double-triples.md)
completes that proof. This also covers correlated phase errors in
the squarefree simplex.

The main distinction from counting degree is that the groups can
be arbitrarily large on the side opposite a substitution. The proof
combines a sign average on one representative of each odd group
with a separate estimate on the even groups. An elementary change
of variables then reduces a comparison of infinite series to seven
small rational identities.

The [cost splitting argument](type-payments.md) reaches six types,
three for the stronger bound, and eight when the columns at the
vertex have binary rank at most four.

## The inequality

Use the [coefficient induction](substitution.md#a-coefficient-proof).
Write $H=G-v$, $N=N_G(v)$, $B=H-N$, $F=L_H/Z_H$ and
$F_0=F|_{z_N=0}$. For ordinary qubits the numerator is the product
of $I+z_iK_i$ with the generators of $H$ throughout. For simultaneous
substitution use the formal local letters and product cone of (2)
there. A sign change $\tau_J$ negates transverse letters on $J$.
All comparisons are coefficientwise, up to the caps of that induction.
We prove
$$
 R(1+l)F_0\ \ge_P
 \begin{cases}
 F & \text{at most two types},\\
 (F+\tau_N F)/2 & \text{at most five types},
 \end{cases}
 \qquad R=Z_H(-_N z)/Z_H.                                  \tag{1}
$$
Here $l$ is the part of $c=Z_B/Z_H$ linear in the variables of $N$.
The [linear coefficient argument](joint-substitution.md#the-additional-terms)
supplies $P_X\ge_P(1+l)F_0$. Thus the second line pays the quadratic
correction and the first gives the stronger condition (I) in the
[branch construction](copy-branches.md). For the squarefree conclusion
use the [odd-copy rule](squarefree-twins.md#separating-the-copies)
at one of the two representatives, retaining the other for an even
target size. Neither duplication nor restriction splits an old
neighbour type. In simultaneous substitution handle sites using
the five-type rule before any sites that need the special
ten-terminal case of the earlier theorem.

As in [the proof of (13)](joint-substitution.md#two-bounds-from-one-calculation)
we need only work modulo squares in $N$. The reduction of a quadratic
neighbour uses no degree hypothesis. Deleting a neighbour leaves the
same or fewer types. Background variables may still have exponent two.
Every use of positivity for $F$ or a restriction of it below is at
lower total degree, since the repeated $v$ has been removed.

Index the groups by $1,\ldots,k$, let $C_i\subseteq B$ be the contacts
of a site of type $i$, and put
$$
 r_S=Z_B(-_{\triangle_{i\in S}C_i}z)/Z_B,\qquad
 Q(x)=\sum_S(-1)^{|S|}r_S x_S,\qquad c_S=[x_S]1/Q(x).
$$
Thus $r_\varnothing=c_\varnothing=1$ and $r_i=c_{\{i\}}$.
Write $h_i$ for the sum of variables of group $i$ and use
$$
 a_i=\cosh h_i,\quad b_i=\sinh h_i,\quad x_i=b_i/a_i,
 \quad a_S=\prod_{i\in S}a_i,\quad b_S=\prod_{i\in S}b_i .
$$
By separating selections according to parity in each group,
$$
 c=1/(a_{[k]}Q(x)),\qquad R=c a_{[k]}Q(-x),\qquad
 l=\sum_i r_i h_i.                                           \tag{2}
$$
We will not infer positivity by substituting $\tanh h_i$ into
a series with positive coefficients.

## What an even group costs

For a selection $U\subseteq N$ put $L_U=[z_U](L_H/Z_B)$,
extracting only on $N$. Let $O$ list the groups used oddly and
$D$ those used a positive even number of times. We claim
$$
            c_O\prod_{i\in D}r_i^2\ F_0\ge_P\pm L_U .         \tag{3}
$$
This also works with no bound on $k$.

Reduce each odd group to one selected vertex and each positive
even group to two. Restoring an odd string in place of a transverse
site sends $X,Z,Y$ to $X_S,Z_S,(-1)^{(|S|-1)/2}Y_S$. This respects
products of the local letters and takes a signed Pauli projector to
a Pauli string projector. Unselected sites are retained by conditioning
on their computational bits, which just changes generator signs.
For an even group partition its selection into two odd strings.
At these degrees in $N$ all sites can use ordinary Pauli axes.
The images in the substitution cone are positive by $p\pm d=(p-b\pm d)+b$.

The following detail is important. We must retain the odd selections
when paying for the contacts of the even ones. Let $P$ consist of
one representative for each $i\in O$, let $C=\bigcup_{i\in D}C_i$,
$W=B-C$, $a=Z_W/Z_B$, and $F_{00}=F_0|_{z_C=0}$. By the
[signed logarithm](signed-log.md),
$$
        \prod_{i\in D}r_i^2\ge a^2,\qquad F_0\ge_P F_{00}.
$$
Indeed $r_i\ge Z_{B-C_i}/Z_B$ by expanding the flipped independent
set, and the logarithms of the deletion quotients count every term
meeting $C$ at least once.

Use $Z_W$ temporarily as denominator. For $J\subseteq C$ at
degree one, average the coefficient on $P\cup J$ in $F_{B+P}$
over sign changes of prescribed parity there. The only numerator
selections left on those sites are the empty and full selections.
The identity cost multiplying $F_{00}$ is exactly
$$
       [z_P z_J] Z_W/Z_{B+P}=[z_J](a c_O).
$$
The full selection has denominator $Z_W$ because all sites of
$P\cup J$ have already been used. At empty support use $F_{00}$
directly. Insert the pairs from the even groups. They give no
net sign at any exterior vertex. Their own letters are determined
by $J$, since they meet only $C$. Condition the omitted pair bits
on computational sign plus and reinsert the indicated Pauli
strings by correlating signs. The upper bound is unchanged since
$F_{00}$ is identity on the pairs. This proves the comparison at
squarefree background degrees on $C$.

For clarity, if $D'\subseteq C-J$ has degree two, use the
[quadratic step of the double-contact proof](double-contacts.md#where-overlap-enters).
At those sites extract $p$ and replace it by $-b$. On the upper
bound this averages over computational signs and reinserts $b$,
which can be enlarged to $p$. The average of $F_{00}$ is bounded
by $\prod_{j\in D'}s_j$ times $F_{00}$ by sign comparison, with
$s_j=Z_W(-_{N_W(j)}z)/Z_W$. This is paid for since
$$
 [z_J z_{D'}^2](a c_O)\ge [z_J](a c_O)\prod_{j\in D'}s_j^2 .
$$
In the logarithm of $Z_W/Z_{B+P}$ retain the restriction to
$J\cup P$ in the extracted sites and the separate singletons of
$D'$. All omitted logarithm terms are nonnegative, and each
singleton contributes $(1-z_j s_j)^{-1}$ after exponentiation.
This proves the bound $a c_O F_{00}$ with denominator $Z_W$.
Restoring $Z_B$ costs the second factor $a$, proving (3).

## Two scalar estimates

Let $\delta_i=(r_i^2-1)(a_i-1)$. We will use
$$
 c\delta_i\le \tfrac12 c r_i b_i,\qquad
 c\, c_S b_S\le c\, a_S .                                  \tag{4}
$$
For the first, set $L=(a_i-r_i b_i)^{-1}$. The quotient $c/L$
has nonnegative logarithm, by deleting all other groups from
$\log c$. Also
$$
 2 L\delta_i\le L(r_i^2-1)b_i^2=L-a_i-r_i b_i\le Lr_i b_i,
$$
using $2(a_i-1)\le b_i^2$ and $La_i=1+Lr_i b_i$.

For the second, first absorb all groups outside $S$ into $B$.
The coefficient $c_S$ can only increase, by restricting the
nonnegative reciprocal with the enlarged background back to
zero on those groups. The remaining common multiplier is a
nonnegative deletion quotient. Thus it suffices to take
$S=[k]$. Set $u_i=e^{2h_i}-1$, so $x_i=u_i/(2+u_i)$ and
$$
 P(u)=\prod_i(1+u_i/2) Q(x),\qquad V=1/P,\qquad
 M=1/Q(x)=V\prod_i(1+u_i/2).
$$
The polynomial $P$ is multiaffine and $V$ has nonnegative
coefficients. Indeed deleting group $i$ gives
$$
 P=P_{-i}(1-u_i D_i),\qquad
 D_i=\tfrac12\left(\frac{(Z_B P_{-i})^*}{Z_B P_{-i}}-1\right),
$$
where the star negates the variables of $C_i$ in the background. Inductively $-\log(Z_B P_{-i})\ge0$, so $D_i\ge0$,
and the induction starts with $Z_B$.

There is a useful general fact here. Writing subscripts for
ordinary coefficients in $u$, one has
$$
 V_{p+q}\ge V_p V_q .
$$
Induct on $|p|$. For $p_i>0$, expand $V_{p+q}$ by
$V=1/P_{-i}+u_iD_i V$. Retain just the terms with the index of
$D_i$ at most $p-e_i$, apply induction and sum back. Consequently
$M_n\ge M_{\mathbf1} V_{n-\mathbf1}$ for $n\ge\mathbf1$ by expanding
the product in $M$. But $M_{\mathbf1}=c_S/2^k$ and
$M c_S x_S=c_S u_S V/2^k$. Hence $M\ge M c_S x_S$. Substituting
$u_i=e^{2h_i}-1$ is now legitimate. This proves (4).

## A finite comparison on representatives

For the even line of (1) let $\mathcal O$ contain the even
subsets of $[k]$. For the full line use all subsets. By (3)
the operator to be covered is bounded by $F_0$ times
$$
        c\sum_{O\in\mathcal O} c_O b_O
                 \prod_{j\notin O}(a_j+\delta_j).              \tag{5}
$$
Indeed $a_j+\delta_j=1+r_j^2(a_j-1)$. Expand this product.
For each $i$ pay the term with only $\delta_i$ and $O$ empty,
and also the term with only $\delta_i$ and $|O|=4$ (full line,
$|O|=1$ instead). For a fixed $i$ there is at most one such
nonempty $O$ by the type bound. By the second estimate of (4)
these two terms cost at most $2c\delta_i a_{[k]-i}$. Use the
part $c r_i^2 h_i b_i a_{[k]-i}$ of $Rl$, sufficient since
$h_i b_i\ge2(a_i-1)$.

In every other term replace each $\delta_i$ by $r_i b_i/2$,
using the first inequality of (4) successively. In the remaining
budget keep $R$ and the terms of $Rl$ in which $h_i$ multiplies
$a_i$, using $h_i a_i\ge b_i$. Thus it suffices to prove
$M J(x)\ge0$, where the following polynomial is multiaffine.
$$
\begin{aligned}
 J(x)={}& Q(-x)+\sum_i r_i x_i Q(-x)|_{x_i=0}\\
 &-\sum_{O\in\mathcal O} c_O x_O
      \sum_{D\subseteq[k]-O}^{\prime}
                     2^{-|D|}\prod_{i\in D} r_i x_i .
\end{aligned}                                                   \tag{6}
$$
The prime excludes exactly the terms just paid. The numerator
$\prod_i(1+u_i/2)J(x)$ is multiaffine in $u$. At exponent two
or higher in $u_i$ the coefficient of $MJ$ is therefore $D_i$
times the preceding coefficient by the deletion formula. It
suffices to check squarefree $u$ degrees, equivalently squarefree
$x$ degrees since the substitution scales them by $2^{-|S|}$.

For a reproducible short proof, use the [brackets](six-terminal.md#the-scalar-calculation).
A digit $j$ stands for the coefficient of $\log(1/Q)$ on a
$j$-set. A letter in alphabetical position $j$ stands for $r_S$
on a $j$-set. Each word is the product on disjoint blocks of the
indicated sizes, averaged over permutations of the labels. Both
kinds of factors are nonnegative by the signed logarithm. Here
are the full coefficients of $J/Q$ by size, first for even
selections, then for all selections.

```text
1   2 [1]
2   15/4 [11] + 2 [b]
3   65/8 [111] + 9/2 [1b] + [c]
4   87/16 [1111] + 15 [11b] + 8 [1c] + 18 [2b] + 2 [d]
5   693/32 [11111] + 40 [11c] + 45/8 [1d] + 35 [2c]
      + 185/4 [b3] + 1/8 [5] + 7/8 [e]

1   [1]
2   7/4 [11] + 2 [b]
```

To verify them expand each letter block into partitions, with
sign $(-1)^{j+\#\text{parts}}$ from $Q=\exp(-\log(1/Q))$.
For a partition into $k'$ blocks with $j$ singletons, the first
line of (6) divided by $Q$ gives multiplier $(2+j)2^{k'-1}$
if all blocks are odd, zero otherwise. In the second line choose
the singletons of $D$ with weight $2^{-|D|}$ and choose the
blocks of $O$ among those left. Enforce the parity condition
and the prime. This gives the identities above and proves (1).

## Why the calculation stops at five

At six types the rule of paying each exceptional term from
$2c\delta_i a_{[k]-i}$ would already require a new estimate, since
there are five choices of $O$ of size four outside $i$. Even granting
all those terms for free, (6) fails. To see this, give all six
representatives the same contacts, a set of $m$ independent sites.
Use an additional private contact per type at degree zero to
distinguish the types if desired. Write $r$ for the ratio on the
common set. Then $r_S$ is $r$ on odd sets and one on even sets.
On a block of size $j$ the leading term of $\log(1/Q)$ is
$(j-1)!r^j$ by expanding the logarithm using only singleton terms
of $Q-1$. The multiplier calculation above gives leading coefficient
$-42493/64$ on $r^6$ in $[x_{[6]}]J/Q$. Since $[z_{[m]}]r^j=(2j)^m$,
the tested coefficient is negative for sufficiently large $m$.
This is a failure of the scalar majorization. For six actual
neighbours the [degree-seven bound](joint-substitution.md) works.

The proof uses the induced certificates before copying. For example,
a terminal seeing two repeated exceptional neighbourhoods and no
ordinary sites now satisfies (I) if the starting graph is certified.
This alone does not construct the simultaneous split at that terminal
required by the [incidence reduction](incidence-masks.md).

## Formalization

Written proof without Lean formalization. Run
`python3 -B neighbour_types_check.py` with assertions enabled for
the seven bracket identities, the leading coefficient at six,
64,000 reciprocal products and 32,768 checks of the Pauli phases
in the mixed insertion of (3).
