# Which signs does an incidence graph actually need?

Start with the incidence graph of any loopless multigraph. Its left
vertices are the original terminals. On the right we allow sites of
degree at most two, including leaves and isolates. Add exceptional
right sites with prescribed neighbourhoods on the left.

**Theorem.** Each of the following choices gives squarefree Pauli
certificates on every induced subgraph.

* Add one site with neighbourhood $A$, one with neighbourhood $D$,
  and arbitrarily many with neighbourhood $A\triangle D$. Either
  singleton may be dropped. In particular one can repeat one of two
  arbitrary neighbourhoods as often as desired.
* Add four sites with neighbourhoods $A,D,A\triangle D,H$, with
  $H$ arbitrary. One may drop any sites.

There are no degree, overlap or noise restrictions. By the
[simplex expansion](squarefree.md) the colour partial transpose decides
full separability under independent phase flips. The
[local theorem](local-separability.md) applies at a connected positive
singular threshold. The proof works block by block.

The [terminal copying theorem](terminal-reserve.md) permits
arbitrarily many copies of one original terminal in either family.

For example, take all pairs on $n$ terminals, add the whole terminal
set $m$ times, and add two complementary subsets once each. Both
colours, the binary rank and the number of high-degree sites on each
side can grow without bound. The three large neighbourhoods need
only satisfy the displayed parity relation.

The [incidence argument](incidence-split.md) pays for every possible
way of splitting a merged terminal. Most of those splits need never
occur. If a hundred sites had the same neighbourhood at the start,
an old terminal cannot distinguish the first fifty from the rest.
Even after a sequence of merges it still cannot distinguish them.

## Keeping the original space of masks

Write $+$ for symmetric difference. Fix a binary linear space $V$
on the exceptional sites containing all terminal rows restricted to
those sites. Allow every mask on the ordinary sites and only masks
in $V$ on the exceptional ones. Under deletion project $V$ to
surviving coordinates. **Keep this projection** even if the surviving
rows span a smaller space. Merging two terminals adds their rows.
We will still need the rows from before the merge.

For $b=0,1$ impose
$$
 \min(|A\setminus D|,|D\setminus A|)\le b
                 \qquad(A,D\in V).                            \tag{1}
$$
Projection preserves (1). We prove certification together with a
bound at every marked terminal $f$. Use the notation of
[the simultaneous bound](incidence-split.md#one-preparation-for-all-splits).
Thus $L=G-f$, $N=N_G(f)$, $F_L=\prod_j(I+z_j K_j^L)/Z_L$ in
squarefree variables, $R_T=Z_L(-_T z)/Z_L(z)$ and $\tau_T$ conjugates
by Pauli $Z$ on $T$. The order is coefficientwise in the cone of
positive combinations of product Pauli eigenprojectors. In one
preparation of $[z_f]F_G$ let $C$ be the zero-bit diagonal of the
terms using $X_f$ or $Y_f$. Put $\lambda=1+b$. We claim
$$
 \tau_N C=C,\qquad
 \tau_T C\le_P\lambda R_T R_{N+T} F_L
                       \quad(T\text{ allowed}).               \tag{2}
$$
In particular the stronger factor one holds with one neighbourhood
repeated arbitrarily often. This matters for
[copying a terminal](copy-branches.md).

## Classification and the case without ordinary sites

Discard zero columns in a generator matrix of full row rank $k$.
For $b=0$ all pairs of words are comparable, so $k\le1$ by looking
at independent columns. For $b=1$ the following list is exhaustive.

* $k\le1$ gives a single type of active column.
* $k=2$ gives at most three types, at most one of them repeated.
  Indeed two distinct columns are independent, so we can set them
  to $10$ and $01$ in two words. Two repetitions of each would
  violate (1). Conversely a nonzero word uses at most two types,
  so its support cannot be split into two parts of size at least
  two by a second word.
* $k=3$ gives three independent columns and possibly the sum of two
  of them. A repeated column could be extended to a basis. Taking
  the words $100$ and $011$ on this basis would violate (1).
  Thus all columns are distinct. On the support of a word of
  weight $s\ge4$, the restricted space contains the all-ones word
  and only weights $0,1,s-1,s$ by (1) applied to a word and its
  sum with the given word. Two distinct singletons would give
  weight two. Hence the restricted dimension is at most two,
  incompatible with four distinct nonzero columns. Every word
  therefore has weight at most three. In systematic form the word
  $111$ forces every extra column to have even weight, hence
  weight two. Two distinct such columns would both be hit by
  the word supported on their two noncommon indices, giving
  weight four. Conversely the listed matrices have maximum weight
  three, which suffices by applying this to $A+D$.
* At rank four or higher the words $1100$ and $0011$ on four
  independent columns already violate (1).

This gives exactly the families above, including deletions. For
rank two choose the two singleton types as basis when all three
are present. With only two types the repeated type can still be
written as a sum by supplying a missing singleton and then deleting
it. Conversely the indicated neighbourhood relations place the rows
in the corresponding spaces, even when the actual rank is smaller.

With no ordinary sites, rank three is covered by the
[four-site theorem](squarefree-four.md). At smaller rank retain
one site of each active type and exchange colours. Every old terminal
now has degree at most two since among three types the bits are
$a,d,a+d$ modulo two. The [one-terminal theorem](terminal-copies.md)
restores all repetitions of the one repeated type. Isolates tensor
on directly.

## Induction with the restricted masks

Induct on the number of vertices, working at full degree. Lower
coefficients are lifted from deletions by conditioning on the omitted
computational bits, as in the incidence proof.

1. At any mark incident to an ordinary leaf use the
   [edge step](incidence-split.md#two-leaf-cases). Exactly one
   ratio flips the leaf, and the old mask is its restriction.
   At an ordinary degree-two neighbour $i$ with other end $w$ use
   the [path step](incidence-split.md#the-step-at-a-degree-two-neighbour).
   Write $R=N_G(w)-i$, $S=N-i$ and $B=G-\{f,i,w\}$. The merged
   row is $R+S$. Its transverse terms cost at most
   $\lambda R_R^B R_S^B F_B$ after shifting by $R$, within the
   allowance $2R_R^B R_S^B F_B$. For the other estimates replace
   $T$ by $T+N$ if needed to write $T=\{i\}+J$. The smaller
   preparations on $G-i$ and $B+f$ use $J$, and the merged
   preparation uses $J+R$ and $J$. All these masks are allowed,
   including $R$ itself. This checks every use of the induction
   hypothesis in [the cost calculation](incidence-split.md#paying-all-masks-from-the-same-preparation).
   The three upper bounds and target all scale by $\lambda$,
   leaving $\lambda$ times the positive remainder (5) there.
   Invariance uses only the merged row and is unchanged.
2. This gives a certificate whenever an ordinary edge exists.
   Otherwise use the preceding classification after dropping
   isolated ordinary vertices. Thus certification is available
   before treating any remaining mark.
3. Such a mark sees only exceptional sites. Average the preparation
   with its conjugate by $K_f$ for invariance. Its whole zero-bit
   diagonal is $R_N F_L$, so sign comparison gives
   $\tau_A C\le_P R_N R_A F_L$. Order $T,T+N$ as $A,D$ so
   $|A\setminus D|\le b$. This is possible by (1) because their
   ordinary parts agree. Now $N=A+D$. For $b=0$ monotonicity
   gives $R_N\le R_D$. For $b=1$ use the
   [one-private-site inequality](three-extra.md#a-comparison-for-two-masks)
   $R_A R_N\le2R_A R_D$. Invariance gives (2) for both masks.
   No choice of preparation depends on $T$.

The classification limits this particular use of the sign comparison.
It gives no obstruction to separability for any other space of masks.

## Formalization

Written proof without Lean formalization. Run
`python3 -B incidence_masks_check.py` for the finite classification and
mask checks, and `python3 -B incidence_split_check.py` and
`python3 -B three_extra_check.py` for the path and scalar identities.
