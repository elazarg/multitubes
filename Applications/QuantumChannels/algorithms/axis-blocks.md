# Arbitrary local bases on a noisy path

**Theorem.** On the [uniform trees](probe-witness.md#actual-entangled-trees)
with $n$ interior path sites, every detecting witness needs
$\Omega(3^{n/2})$ product bases, even with arbitrary qubit axes
and unrestricted processing of the joint outcomes. For any
smaller list (below a fixed constant times $3^{n/2}$), **one
fully separable state matches all the probability tables**.
The same proof works with the other fixed attachments in that
note. Those with a positive colour margin are conditional. The
trees are unconditional and fail the colour test.

The rate for [Pauli bases](dominating-settings.md) is
$\Theta(1.83928\ldots^n)$. Whether changing axes can improve
that exponential rate is open.

## A local test for a small coefficient

Use the [pullback and path weights](probe-witness.md#repairing-one-coefficient).
The reduced path has vertices $0,\ldots,n,N=n+1$, with $N$
the probe. A pulled-back detecting functional $W$ is nonnegative
on products and normalized by $W(I)=1$. We have $|W(P)|\le1$
for every Hermitian Pauli word since $I\pm P$ are separable.
For any selection $S$ omitting the probe,
$$
 |W(K_S)-h_S|\le C\max_{1\le l\le N}\lambda^l\alpha^{-k_l},
 \qquad k_l=|S\cap\{N-l,\ldots,N-1\}|.                         \tag{1}
$$
Indeed take $l=N-\min U$ for each nonempty $U\subseteq S$
in the weight estimate. Here $h_S$ is a sign, $C<1/4$,
$\lambda<1/4$, $1<\lambda/\alpha<3$ and $\lambda^8<\alpha^5$.
The last inequality follows from
$256\alpha^3<(1-a)^8$ for $a<0.117$, $\alpha<0.105$.

Consider an interval $B$ of $k$ interior sites followed by $u$
sites before the probe. For every $S\subseteq B$ the error in
(1) is at most
$$
                 \epsilon=C\lambda^u(\lambda/\alpha)^k,
$$
since $k_l\le\min(k,\max(0,l-u))$.

**Lemma.** Suppose $P$ has only $I$ or $Z$ at the two sites
just outside $B$. If its restriction to $B$ is not a stabilizer
of the induced path up to sign, then
$$
                 |W(P)|\le k\epsilon+\sqrt{2\epsilon}.       \tag{2}
$$

If two words $P,Q$ conflict at exactly one site then
$W(P)^2+W(Q)^2\le1$. Diagonalizing the common axes elsewhere
shows $I+sP+tQ$ is separable for $s^2+t^2\le1$. If they
commute site by site, $(I\pm P)(I-hQ)$ is separable for either
sign $h$, so $|W(P)-hW(PQ)|\le1-hW(Q)$.

Map the selection bits in $B$ linearly over the binary field
to the conflict bits of the corresponding stabilizer with $P$
at its nonidentity sites in $B$. If the rows are independent,
prescribe exactly one conflict. The full path stabilizer has
no other conflict because its only additional letters are
possible $Z$'s on the two neighbours. This gives the square
root term (the case $\epsilon\ge1$ is automatic).

Otherwise a dependence gives a nonempty subword of $P$ in $B$
commuting globally with every induced generator. Such a word
is a signed induced stabilizer. Indeed its binary $X$ bits
determine its $Z$ bits by the adjacency matrix. Multiply $P$
by the corresponding full path stabilizer. This clears that
subword, changes only $I,Z$ outside the interval at the two
neighbours, and costs at most $\epsilon$ in absolute value
by local commutation. The restriction stays outside the
stabilizer group up to sign. At most $k$ removals prove (2).

## Choosing the rows

Fix a sufficiently large constant $L$. Put $m=\lfloor(n-L)/2\rfloor$
and use the first $2m$ interior sites in consecutive pairs.
Write $R$ for the odd sites of these pairs. Choose independently
one of $X,Y,Z$ at each site of $R$, uniformly. These letters
specify a unique selection $S$ on the paired sites, with zero
bits elsewhere. For pair $j$ the prescribed binary letter
$(x,z)$ determines
$$
                 s_{2j-1}=x,\qquad s_{2j}=s_{2j-2}+z\pmod2
$$
starting at $s_0=0$. Write $K_S=P_S\otimes Q_S$ across $R$
and its complement, placing the sign on the complement.

We retain a constant fraction of the $3^m$ words subject to
two requirements.

1. Every suffix has $k_l\le5l/8$. Thus $|W(K_S)|\ge3/4$ by (1).
2. For each odd $i\in R$ with $i\ge3$, put $r=n-i+1$, $d=\lfloor r/16\rfloor$.
   Require a zero selection bit at some **even** site in each
   of $[i-d,i-2]$ and $[i+1,i+d]$. Allow site zero on the left
   whenever $i-d\le0$.

For the first requirement, weight a pair by $q$ to the power
of its number of ones, $q=11/10$. The transition matrix from
the preceding even bit to the new one, with these weights, is
$$
 A=\tfrac13\begin{pmatrix} q&q+q^2\\1+q&q^2\end{pmatrix},
 \qquad Av\le(9/8)v,\qquad v=(1,39/40)^{\mathsf T}.
$$
This follows by listing the three letters. Thus conditional
on either starting bit, a stretch of $j$ pairs has expected
weight at most $(40/39)(9/8)^j$. A suffix has at most one
partial pair and an unselected tail. The probability that it
violates the first requirement is at most
$$
            (40q/39)\left((9/8)^{1/2}q^{-5/8}\right)^l .
$$
The base is below one since $(9/8)^4<q^5$, and lengths at
most $L$ cannot fail. For the second requirement, each next
even bit has conditional probability at most $2/3$ of being
one. A window containing the fixed zero at site zero or any
even site in the tail cannot fail. Each other window contains
at least $\lfloor d/2\rfloor-1$ even sites. The failure bounds
are summable over $r\ge L$, uniformly in $n$. Choose $L$
so the two sums together are below $1/2$. By keeping a most
frequent first letter as well we retain at least $3^m/6$ words.

## High rank from the first disagreement

On these words form $M_{S,T}=W(P_S\otimes Q_T)$. Suppose the
first differing letter in $R$ is at $i$. Then $i\ge3$. Choose
the two even zeros specified above for **$T$** and let $B$
consist of the sites strictly between them. Both exterior
letters of the mixed word are $I$ or $Z$. Its restriction to
$B$ fails the induced stabilizer equations. If the $Z$ bit
differs at $i$, the two neighbouring $X$ bits from $T$
prescribe the wrong parity there. Otherwise the $X$ bit
differs at $i$, so parity fails at $i-1$ because the preceding
odd letter agrees. This argument uses zero exterior bits also
when a neighbour is outside $B$.

Now $k\le2d$ and $u\ge r-d$, so
$$
          \epsilon\le4^{-r}36^{r/16}\le3^{-r}.
$$
By (2) the squared entry is at most $(2r^2+4)3^{-r}$.
For a fixed row there are at most $3^{\lceil r/2\rceil}$
columns first differing here. Thus the sum of squares in
each row is bounded by an absolute constant. With $D$ retained
words, changing row signs to make the diagonal positive gives
$$
 \operatorname{rank}M\ge
    \frac{|\operatorname{tr}M|^2}{\|M\|_F^2}=\Omega(D)
$$
by the singular value inequality.

Every setting contributes **rank at most one**. Each row word
uses traceless letters everywhere on $R$. At one site the two
outcome projectors have opposite traceless parts, both on the
chosen axis. Thus all joint outcomes give proportional row
vectors, even after arbitrary linear scoring. Pullback acts
only on the complement. This proves the witness bound and
[convex separation](probe-witness.md#one-separable-state-matches-all-the-data)
gives the data statement. More generally for local effects
spanning at most $h$ real dimensions, $2\le h\le4$, the
traceless parts span at most $h-1$ dimensions because the
effects sum to identity. Each setting contributes rank at most
$(h-1)^m$, giving $\Omega((3/(h-1))^{n/2})$ settings.

## An explicit bound at short lengths

For $n\ge5$ the same rank argument gives more than
$3^{\lfloor(n+1)/6\rfloor}/2$ settings. Take $j=\lfloor N/6\rfloor$
separated pairs $(1,2),(4,5),\ldots,(3j-2,3j-1)$ and prescribe
one of $(X,Z),(Z,X),(Y,Y)$ on each by a nonempty selection.
Use no other selected sites. On the $D=3^j$ words the diagonal
error is at most $\epsilon=C\lambda^N\alpha^{-3j}$ by (1).
Then $D\epsilon<1/4$ since
$3\lambda^6/\alpha^3=192\alpha^3/(1-a)^6<1$. For an
off-diagonal entry choose any differing pair and the stabilizer
on it matching the second letter. There is exactly one conflict
since the intervening sites carry only $I$ or $Z$. Its squared
entry is at most $2\epsilon$. Taking first endpoints for $R$
gives rank at least $D(1-\epsilon)^2/(1+2D\epsilon)>D/2$.

## Formalization

Written proof without Lean formalization. Run
`python3 -B axis_blocks_check.py` for exact checks of the
local lemma, the first disagreement and the probability bounds.
