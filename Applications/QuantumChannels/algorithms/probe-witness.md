# Exponentially many local settings on a noisy tree

On a family of trees of maximum degree three, at one fixed
common coherence, every linear entanglement witness needs
exponentially many product basis settings, even with arbitrary
local axes. The states fail the colour test, which is easy to
evaluate if the graph and noise are known. The lower bound
concerns certification from measurement data alone.

**Stronger bounds.** On the same trees the number of settings
required is at least [a constant times $3^{n/2}$](axis-blocks.md)
for arbitrary bases and [of tribonacci order](dominating-settings.md)
for Pauli bases. Both statements concern the exact distributions
in all the chosen bases together.

Suppose we have the rooted graph $D$ of the
[distant threshold construction](remote-threshold.md), at common
coherence $0<t<1/16$. Thus the full-separability threshold at its
root is $c=t/b$, where $a<b$ are the roots of
$x^2-(1-t)x+t=0$. The colour margin in that construction is not
needed below. Set
$$
 r(y)=\frac{1+y}{1-y},\quad g(y)=t r(y),\quad
 \lambda=\frac{1-b}{1-a},\quad \alpha=\frac{t}{1-a}.
$$
Index a path $P$ from the root $0$ through $n$ interior sites to
a probe $n+1$. Put common coherence $t$ everywhere, including on
two extra leaves at the probe.

**Theorem.** Every entanglement witness detecting this input has
at least $2^n$ nonzero nonidentity stabilizer coefficients. More
precisely, project the labels of its stabilizer terms onto sites
$0,\ldots,n$. They must include more than half of all binary words,
counting the identity. Moreover every word on an initial interval
of length $m\le n+1$ must occur with zeros on the remaining path sites
including the probe, provided
$$
       C\lambda^{n+1}\le\alpha^m,\qquad
       e=t r(t)^2,\qquad C=\frac{e/a-1}{1-e/b}.             \tag{1}
$$
Thus the fraction of the path covered by this second assertion
can approach one as $t$ tends to zero.

By extending the path beyond the probe, still ending with two
leaves, one can force **all** $2^{n+2}$ words on $0,\ldots,n+1$.
Alternatively one can omit the two leaves and give only the
probe a separate coherence just above $a$.

The result applies to witnesses nonnegative on all one-qubit
products. The hypothesis on $D$ together with the colour margin
is conditional on a failure of the conjecture. Counting stabilizer terms
alone does not exclude efficient measurement protocols. The
rank argument below bounds the number of bases directly.

## Remove the attachments

Use unnormalized tables with identity coefficient one. The
[one-qubit join](marked-capacity.md) attaches $D$ at root
coherence $c$ to a bare path with root coherence $b$, giving $t$
at the shared site. Attach the two leaf edges at their thresholds
to the probe, whose bare coherence is $e$, again giving $t$.
All attached tables are fully separable. The same holds for any
extra tail of $L$ sites beyond the probe, ending in the two leaves,
by replacing $e$ at the bare probe by $g^L(e)$. This follows by
leaf elimination since $a<e<b$ and $g$ preserves this interval.

These attachments send separable path tables to separable tables.
On a path stabilizer $K_S$ the linear map only produces global
stabilizers whose selection restricts to $S$ on the path. Indeed
at a shared site the two selection bits must agree for the
computational flips to survive the join, and their neighbour
signs multiply. This includes the case of several joins at one
site. Consequently a detecting functional pulls back to a witness
$W$ on the bare path, without introducing any missing path patterns.

## Repairing one coefficient

Use any bare probe coherence $a<q<b$. Write $N=n+1$ for the
probe index and $V$ for the bare-path table with coherences
$u=(b,t,\ldots,t,q)$. Define $h_J=(-1)^{|J|+|E(J)|}$ and
$Z(H)=\sum_{J\subseteq H}h_J u_J$ for an induced path subgraph.
The [squarefree simplex](squarefree.md#a-change-of-basis) weights are
$$
        w_U=u_U Z(P-U),\qquad w_\varnothing=-\Delta,
        \qquad \Delta=(1-b)^N(q/a-1).
$$
The last identity follows by eliminating from the root, since
$g(b)=b$ and $1/r(b)=a$. If all weights are nonnegative the
table is fully separable by the tree certificates. This works
for unnormalized tables too.

For a nonempty $U$ let $j=\min U$ and
$k=|U\cap\{0,\ldots,N-1\}|$. Then
$$
 w_U\ge(1-a)^N\lambda^j\alpha^k
 \begin{cases}
  1-q/b & N\notin U,\\
  q & N\in U .
 \end{cases}                                                 \tag{2}
$$
Indeed the prefix before $j$ contributes $(1-b)^j$. All
remaining ordinary path segments start from message zero and
have messages at most $a$, so each surviving site before the
probe contributes at least $1-a$. Each removed such site
contributes at least $t$. A surviving probe contributes at
least $1-q r(a)=1-q/b$.

For any label $S$ with $w_U\ge\Delta$ on all nonempty
$U\subseteq S$, the table
$$
                         V+\Delta h_S K_S
$$
is separable. Indeed the change of basis sends coefficients $p_J$
to weights $\sum_{J\supseteq U}h_{J-U}p_J$ by linearity. Its empty weight is zero and the only other changes
are $\Delta h_S h_{S-U}$ on nonempty subsets of $S$. Hence
$h_S W(K_S)\ge-W(V)/\Delta>0$. This proves the forced pattern
and fixes the sign of the pulled-back coefficient. For nonempty
$S$ the repair even preserves the trace. Restoring the attachments
gives one fully separable state matching *all* global coefficients
outside the missing path pattern.

For $S\subseteq\{0,\ldots,m-1\}$ we have $j+k\le m$ and
$0<\alpha<\lambda<1$. Thus (2) proves (1) at $q=e$.
For all patterns including the probe it suffices that
$$
             q/a-1\le (\alpha/\lambda)^N\min(q,1-q/b).
$$
This holds sufficiently close to $a$. For a common temperature,
$g^L(e)-a=O(\lambda^L)$ by the fixed point formula, so one can
take $L=N\log(\lambda/\alpha)/\log(1/\lambda)+O_t(1)$,
rounding up with a sufficiently large additive constant.

## Counting patterns at the original common temperature

Choose $S$ uniformly from the subsets of $0,\ldots,N-1$.
Read the bits backwards. Let $k_l$ count the ones among the
last $l$ bits. If $C\lambda^l\alpha^{-k_l}\le1$ for all
$l\le N$, (2) gives the required inequality for every nonempty
$U\subseteq S$ by taking $l=N-\min U$.

The square roots of these quantities start at $\sqrt C$ and
form a nonnegative supermartingale. Indeed $a=t/b<1/12$,
$b=(1-a)/(1+a)$, $\alpha=a/(1+a)$ and the conditional mean
multiplier is
$$
      \sqrt\lambda\frac{1+1/\sqrt\alpha}{2}
       =\frac{1+\sqrt\alpha}{\sqrt{2(1-a)}}<1.
$$
Stopping at the first value above one or at the end, the mean
cannot increase. Thus failure has probability at most $\sqrt C$.
Here $b<1/r(t)$ implies $e/a=b r(t)^2<17/15$ and
$e/b=a r(t)^2<(17/15)^2/12$, giving $C<1/4$.
More than half the words are forced, as claimed.

## How many local Pauli settings?

Suppose the witness is a sum of operators, each diagonal in a
single product of local Pauli bases. Arbitrary functions of the
outcomes are allowed in each setting. More than
$2^{\lceil n/2\rceil-1}$ settings are necessary.

Indeed the forced words above have the probe bit $s_{n+1}=0$.
For a stabilizer to occur in one setting, each odd interior site
$i=1,3,\ldots$ imposes
$$
      u_i s_i+v_i(s_{i-1}+s_{i+1})=0
$$
over the binary field, with $(u_i,v_i)\ne(0,0)$ prescribed
by the local axis. These rows are independent. On even columns,
the rows with $v_i=1$ have distinct leftmost positions $i-1$.
The other rows read distinct odd bits. Thus only
$2^{n+1-\lceil n/2\rceil}$ words with probe bit zero can occur
in a setting. The claimed bound follows since more than $2^n$
are required. This counts local Pauli settings for linear
witnesses and leaves other measurement strategies open.

## Arbitrary product bases

A setting fixes one orthonormal basis per qubit, with arbitrary
classical processing of the joint outcome. Consider exact linear
witnesses, so the witness is a sum of operators diagonal in such
bases. **Every detecting witness needs more than**
$2^{\lfloor(n+1)/6\rfloor-1}$ **settings**, even when each local
basis is arbitrary and the witness need not be graph diagonal.

We use the pullback $W$ before any stabilizer averaging. Scale
it to $W(I)=1$, possible since identity is interior to the
separable cone. For every Hermitian Pauli word $P$,
$|W(P)|\le1$ by the separability of $I\pm P$. If two such
words $P,Q$ anticommute at exactly one site, then
$$
                       W(P)^2+W(Q)^2\le1 .                       \tag{3}
$$
Indeed $I+uP+vQ$ is separable for $u^2+v^2\le1$. Diagonalize
the common local axes on all other sites. Each conditional
one-qubit block is positive by anticommutation.

Here is a quantitative strengthening of the repair argument.
For $S$ on the first $l\le N$ sites, with probe unselected,
$$
         |W(K_S)-h_S|\le C\lambda^N\alpha^{-l}.                 \tag{4}
$$
Write $\widehat Q_U$ for the squarefree operators on the path,
including $\widehat Q_\varnothing=I$. Since $W(V)<0$,
$\sum_{U\ne\varnothing} w_U W(\widehat Q_U)<\Delta$ with
nonnegative summands. Invert the simplex expansion on $K_S$.
The empty coefficient is $h_S$, and the others are signs
$h_{S-U}$ on nonempty subsets $U$ of $S$. Each such $w_U$ is
at least $(1-a)^N(1-e/b)\alpha^l$ by (2). This proves (4).

Put $m=\lfloor N/6\rfloor$, $d=4^m$ and assume $m\ge1$.
Select the $m$ edges
$$
                 (1,2),(4,5),\ldots,(3m-2,3m-1)
$$
and let $R$ consist of their first endpoints. For each choice
of a subset of the $2m$ endpoints take the corresponding
stabilizer $K_S=P_S\otimes Q_S$ across $R$ and its complement.
Put its sign in $Q_S$. At each pair, the letters of $P_S$
and of $Q_S$ on the two endpoints respectively are
$$
                    (I,I),\quad(X,Z),\quad(Z,X),\quad(Y,Y).
$$
Between pairs there can be additional $Z$ letters. Form the
$d$ by $d$ matrix $M_{S,T}=W(P_S\otimes Q_T)$. By (4)
its diagonal has magnitude at least $1-\epsilon$, where
$\epsilon=C\lambda^N\alpha^{-3m}$.

For $S\ne T$ choose a pair where they differ. If the second
endpoint in $Q_T$ carries a nonidentity letter, use the stabilizer
on this pair with that same second letter. It conflicts at the
first endpoint alone when the first letter in $P_S$ is nonidentity.
If the first letter is identity, choose a stabilizer conflicting
at the second endpoint instead. If the second letter is identity,
choose one conflicting at the first. Every extra letter of the
chosen stabilizer is $Z$ on a separator, so it creates no other
conflict. By (3) and (4), $|M_{S,T}|^2\le2\epsilon$.

Flip row signs to make the diagonal positive. The squared trace
is at most the rank times the squared Frobenius norm by the
singular value inequality. Consequently
$$
 \operatorname{rank} M\ge
 \frac{d(1-\epsilon)^2}{1+2d\epsilon}>d/2.
$$
Indeed $d\epsilon\le C(4\lambda^6/\alpha^3)^m<1/4$, since
$4\lambda^6/\alpha^3=256\alpha^3/(1-a)^6<1$ in the stated range,
and $\epsilon<1/16$.

A setting contributes a matrix of rank at most $2^m$. Expand its
diagonal operator by conditioning on the $2^m$ basis words on
$R$. Each summand factors across the cut. All attachments in
the pullback act on the complement of $R$, preserving this
factorization. Dividing the rank bound by $2^m$ proves the claim.
This argument would be invalid if we first twirled the witness,
since twirling can increase the number of settings.

## One separable state matches all the data

There is no need to assume linear postprocessing. For *every*
choice of at most $2^{m-1}$ product bases, there is a single
fully separable state matching all joint outcome probabilities
of every one of those bases. The image of the fully separable
states under this finite measurement map is compact and convex.
If the data lay outside, strict separation would give a linear
witness in those same settings. A constant offset is implemented
by identity in any setting. This also covers a deterministic
choice of successive bases from the exact preceding probability
tables. A matching state for the realized list induces the same
sequence of choices.

More generally each setting may use local measurements with
effects spanning at most $h$ real dimensions per qubit of $R$.
The rank per setting is at most $h^m$ by expansion in a local
basis of effects there. For $h=3$ this still requires more than
$(4/3)^m/2$ settings. With four independent effects on every
qubit one setting already permits tomography given exact
statistics. The bounds concern distinct settings on single
copies, with no state promise. They do not address the sample
cost of randomized protocols or collective measurements.
If the graph and independent noise model are trusted, the tree
decision uses only the noise parameters.

For context, [Tóth and Gühne](https://arxiv.org/abs/quant-ph/0405165)
give two-setting witnesses for states close to graph states.
The family here approaches the fully separable set exponentially
fast. Its lower bound applies to every detecting witness.

## Actual entangled trees

For an unconditional example take $D$ to be a star with $k\ge23$
leaves. There is a unique $t\in(0,1/16)$ satisfying
$t r(t)^k=b(t)$. The left side increases from zero to more than
one since $(17/15)^{23}>16$, while the right side decreases from
one. Leaf elimination gives exactly $c=r(t)^{-k}=t/b$.
The resulting trees are entangled since $e>a$ and fail the colour
test as well. With $k$ fixed they have $n+k+4$ sites. As $k$
increases the common coherence tends to zero.

Even **maximum degree three** suffices. In the preceding proofs
one may take $0<t\le23/250$. In this range $a<117/1000$ and
$\alpha<105/1000$, so $(1+\sqrt\alpha)^2<2(1-a)$ and
$256\alpha^3/(1-a)^6<1$. Also $e/a=b r(t)^2<r(t)$ and
$e/b=a r(t)^2$, hence
$$
 C<\frac{2t/(1-t)}{1-a r(t)^2}<1/4 .
$$
As before $e>a$ since $a=t/b<2t/(1+t^2)$.

Let $D$ be a full binary tree of finite depth, rooted at the top.
Eliminating the descendants gives the root message
$y_0=t$, $y_{j+1}=t r(y_j)^2$. At $t=23/250$ this iteration
must reach or exceed $b$. Otherwise it would increase to a fixed
point below one, impossible since the maximum of $y/r(y)^2$
on $[0,1]$ occurs at $\sqrt5-2$ and is
$(5\sqrt5-11)/2<23/250$. Stop at the first such depth. All
earlier iterates remain below $b(t)$ as $t$ decreases. By continuity
there is a unique smaller or equal positive $t$ giving equality
at this depth. The root threshold is then $t/b$ as required.

In both examples every proper induced subgraph is fully separable
for sufficiently long paths. Removing a nonroot vertex of $D$
strictly decreases the root message by the strictly increasing
leaf recursion, and separated branches are feasible. The other
deletions follow the [path argument](remote-threshold.md#a-minimal-failure-of-arbitrary-length).
There is no claim of PPT entanglement on these trees.

## Exact support at a join

There is also an exact rule at the boundary. It applies to
attachments of arbitrary shape. In a graph $A$ choose a qubit $v$.
Keep all other coherences fixed. Suppose the full-separability
threshold $c$ at $v$ is positive, and setting $v$ to zero gives
an interior state. Denote the threshold table by $X$. Write
$m(X)$ for the minimum number of nonzero stabilizer coefficients
of a nonzero supporting functional, including identity. That is,
the functional is nonnegative on products and zero on $X$.
Stabilizer averaging preserves these properties and the counted
coefficients. We can always normalize by the value on identity.

Take a connected bipartite graph $B$ meeting $A$ just at $v$.
Let $Y$ be a positive-coherence singular colour pass on $B$
which is interior in the separable graph-diagonal face of zero
all-minus evaluation. This holds for every tree by the
[local theorem](local-separability.md). Let $J$ denote the
[one-site join](marked-capacity.md), so the coherence at $v$
in the joined graph is the product of its two coherences.

**Theorem.** At the joined state,
$$
                       m(J(X,Y))=2^{|B|-1}m(X).
$$
The same count is the minimum for detection at all sufficiently
small positive increases in the shared coherence, whenever such
an increase is physical. The neighbourhood may depend on the
attached graph. The path estimate above instead works at a
specified probe setting for every length.

**Proof.** Put $h_S=(-1)^{|S|+|E_B(S)|}$ on $B$. For every
nonempty $S$ in $B$, the operator $Y_S=I-h_S K_S^B$ is separable
in the face. We can subtract a small positive multiple of $Y_S$
from $Y$ and remain separable by interiority. Hence any supporting
functional $W$ on the join normalized at identity satisfies
$W(J(X,Y_S))=0$ separately. Each map
$X'\mapsto W(J(X',Y_S))$ is nonnegative on products.

For $v\notin S$, this map ignores all off-diagonal blocks at $v$
because $Y_S$ never flips $v$. Thus it also vanishes on the
interior zero-coherence input and must be identically zero.
For any selection $T$ of $A$ omitting $v$ we conclude
$$
                      W(K_{T\cup S})=h_S W(K_T).
$$
For $v\in S$, the map is a normalized supporting functional on
$X$. Its values on $K_T^A$ are $W(K_T)$ if $v\notin T$ and
$-h_S W(K_{T\cup S})$ if $v\in T$. These identities use the
computational joining map, which keeps exactly matching flip
bits. Thus for each fixed selection on $B-v$ we count at least
$m(X)$ terms, proving the lower bound.

Conversely take a graph-diagonal minimizer $U$ on $A$ and the
colour witness $L$ on $B$ with coefficients $h_S$ in the Pauli
expansion. Use $J(U,Z_v L Z_v)$ as witness, identifying
functionals with their Hermitian matrices up to overall scale.
For each product on the sites outside $v$, contraction gives the
entrywise product of two positive two-by-two matrices, hence a
positive matrix. In the sector omitting $v$ the coefficients are
those of $U$ times $h_S$, and in the other sector times $-h_S$.
Since $L(Y)=0$, the two sectors on $B$ after the sign change
have equal total evaluation on $Y$. The joined evaluation is
therefore proportional to $U(X)=0$. This attains the bound.

The zero-coherence state on the join is interior. Indeed the
deletions are interior on each piece, on $B$ by subtracting a small
multiple of $I+K_v^B$ from $Y$ within its face and dephasing $v$.
Join the two zero-coherence
states, each dominating a positive multiple of identity in the
separable order, and use $J(I,I)=I$. Thus every support detects
a positive increase, by affinity. Conversely if fewer terms
sufficed arbitrarily close from above, normalize at identity and
pass to a convergent subsequence after twirling. All coefficients
are bounded by one since $I\pm K_T$ are separable. The limit
would be a supporting functional with fewer terms. This proves
the detection assertion.

## Formalization

Written proof without Lean formalization. Run
`python3 -B probe_witness_check.py` for rational checks of the
10,200 path weights, 7,478 forced labels and the counting argument.
The checker also tests 69,904 matrix entries for the arbitrary-axis
bound and the constants used in the degree-three construction.
