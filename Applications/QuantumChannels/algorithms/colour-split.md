# Keeping just one colour whole

The two colours play different roles in a root comparison.
Keeping the root colour together gives a cheap charge. On
the other colour we can split the correction into single
sites. This makes the removal argument work at every size.

**Theorem.** Assume every connected induced set of at least two
vertices with even internal degrees in a bipartite graph has
positive sign. Fix a pattern for which all positive connected
allowed sets are unmarked. This includes the zero pattern.
Choose a colour, say the left, and any one right vertex if
there is one. On every induced subgraph there is a single
Pauli preparation with both of the following properties.

* Every root satisfies the [replica merge](replica-merge.md)
  comparison for every shift in the opposite colour.
* All left roots and the chosen right root satisfy the stronger
  [vertex join](vertex-join.md) comparison for shifts in either
  colour and arbitrary projections avoiding sites of the root
  colour other than the root.

The preparation is chosen before the root, projection or shift.
The graph has no degree or size bound. The theorem leaves open
whether the original symmetric basis always has nonnegative
coefficients under the sign hypothesis.

## A triangular basis with fewer possible survivors

Use the notation of the [transfer theorem](common-blocks.md).
First take zero marks. At isolates use $D(i)=I+K_i$ as before.
At a nontrivial connected even component $C$ with left and
right parts $X,Y$ use
$$
 A_C=D(X)D(Y)+\sum_{i\in Y}D(i)-D(Y),\qquad
 D(S)=I-(-1)^{|S|}K_S.
$$
The first product is a character column by evenness. Choose
any binary tree with leaves $Y$. For every split into children
$U,V$, use the column $D(U)D(V)$. These columns sum to the
correction since $D(U)D(V)=D(U)+D(V)-D(U\cup V)$.
If the chosen right vertex lies in $Y$, split it off first.

The inverse rule is
$$
 K_C=A_C+I-D(X)-\sum_{i\in Y}D(i).                         \tag{1}
$$
Indeed $|C|$ is even by the sign hypothesis. Expand $-D(X)$
as the sum over nonempty $S\subseteq X$ of
$(-1)^{|S|}\prod_{i\in S}D(i)$. Thus any number of left
sites may survive as isolates, or exactly one right site.
Products over distinct components use compatible axes.

As in the [tag removal proof](tag-removal.md), fix an output.
Keep its nontrivial components intact and exclude their neighbours
from the exterior numerator, paying the nonnegative restriction
ratio. Denote the remaining exterior by $U$ and the left and
right output isolates by $A,B$. The remaining weight series is
$$
 R'(A,B;U)=\frac{1}{H_U}\sum_T h_T z_T.
$$
Here $H_U=Z_U(z/2)^2$ with $Z_U$ the signed polynomial at
unscaled arguments. Sum over $T\subseteq U$ such that
$A\cup B\cup T$ induces even degrees and any component
meeting $B$ contains exactly one tag in total. The latter
condition is precisely the change in (1). The signs are
$h_T$ since each removed tag has even degree and the tags
are independent.

Now remove right tags one at a time. For $b\in B$ and
$N=N(b)\cap U$, the same removal inequality gives
$$
 R'(A,B;U)\ge r_N^U R'(A,B-\{b\};U-N).                      \tag{2}
$$
For clarity, induct on $|B|$ on all restrictions. An isolated
$b$ gives the smaller series times $H_{U-N}/H_U$. Every other
component $C$ at $b$ contributes with a minus sign, leaving
that smaller series restricted to $U-N[C]$. Replace the
restriction by the whole smaller series, nonnegative by
induction, and include all missing nontrivial connected even
sets through $b$ in $U\cup\{b\}$. These changes only decrease
the expression since each multiplier $z_{C-b}H_{U-N[C]}/H_U$
is nonnegative. The resulting scalar is
$-([z_b]H_{U\cup\{b\}})/H_U=r_N^U$, proving (2).

At $B=\emptyset$ the one-colour sign average of the
[contact argument](chain-contacts.md) gives nonnegativity.
Thus all basis weights are nonnegative. Restore the negative
marked components with $I+K_C$ by the insertion identity
of the [overlapping cycle proof](common-cycles.md). The
identity appends a separate component or discards some
supports, so the new weights are still nonnegative.

## The charge along a branch

Use the cost notation of the overlapping cycle proof.
A negative component at $x$ contributes $M_C$. A positive
component through $x$ contributes
$$
       \left(D(O)+\sum_{S\in\mathcal S_x}D(S)-I\right) M_C,  \tag{3}
$$
where $O$ is its colour opposite $x$. At a left root
$\mathcal S_x=\{X-\{x\}\}$. At a right root take the
siblings along the branch from $x$ to the top of the tree.
These disjoint sets partition $Y-\{x\}$.

Indeed $D(X)D(Y)$ leaves $D(O)$. At a left root the
signed subset expansion of $-D(X)$ contributes $D(X-\{x\})-I$
and no correction column is charged. At a right root
each split above $x$ leaves its sibling factor, and the
subtraction at $x$ in (1) costs $-I$. Other components
expand back to their original words.

For an opposite-colour shift only $D(O)$ can change sign
in the sense that its nonconstant term changes sign.
Thus the shifted cost proof applies verbatim with the sum
of sibling factors. In detail, the $-I$ terms are paid by
the singleton as before. Each positive factor unchanged
by the shift uses the same two-sided exterior bound.
If a factor changes, $\tau_T D(O)=2I-D(O)$ costs two
copies of the exterior bound in addition. The total
extra scalar for this sign change is still
$1-(-1)^{|T\cap(C-x)|}$. This gives exactly the same
remainder and payment as in the overlapping cycle proof.

At a left root or the chosen right root the sibling family
has one member, so the argument also works for shifts on
the root colour. For projection avoiding sites of this
colour the original cancellation at a left root is unchanged.
At the chosen right root, if an avoided site lies in
$Y-\{x\}$, the whole-colour product loses its charged word
and the first split leaves just $I$ after charging. This
cancels the subtraction at $x$. No lower split uses $x$.
Thus the projected cost is the cost on the restricted graph
times the denominator ratio, exactly as in the transfer theorem.

## Formalization

Written proof without Lean formalization. Run
`python3 -B colour_split_check.py` with assertions enabled.
The [construction](colour_split.py) peels the least remaining
bit at each split. The [checker](colour_split_check.py)
reconstructs the coefficients, character signs and axes for
both choices of colour on all 575 two-connected bipartite
graphs through ten vertices satisfying the sign hypothesis.
It takes zero marks throughout and adds all qualifying even
mark patterns through seven sites. There are 1,162 graph and
pattern pairs, 174,648 direct checks of (3) including projections,
and 342,464 scalar coefficient checks through six sites.
