# Three sign changes always allow thermal mixtures and four can fail

On a star let $c$ be the centre coherence and $x_i$ the leaf
coherences. Write $V=\prod_i(I+t_iK_i)$ with identity coefficient
one, including the centre. Let $\mathcal I$ be the convex hull of
all independently dephased inputs passing the colour test on this
star. Allow **signed** parameters throughout the hull, so each
summand can also apply any local Pauli $Z$ flips.

Start at a strict pass with all coherences positive. Reverse the
signs of a nonempty set $A$ of leaves by $\tau_A$ and put
$$
  Z=\prod_i(1-x_i)-c\prod_i(1+x_i),\qquad
  r=Z(A)/Z,\qquad W=(rV-\tau_A V)/(r-1),
$$
where $Z(A)$ evaluates $Z$ after the reversals.

**Theorem.** Three is the largest number of sign changes for
which membership in the thermal hull always holds. With four
changes $W$ can lie outside $\mathcal I$, even allowing
every site to vary in every summand. This happens with centre
$9/11$ and four leaves at $1/10000$. It also happens at every
common coherence $0<t\le1/600$ on a sufficiently large star,
still reversing just four sites. For every fixed $m\ge4$ there
are examples with $m$ changes at every common coherence
$0<t\le1/(500m^2)$. All these $W$ have Pauli product
preparations by the [squarefree sign comparison](independent-split.md#paying-less-than-twice-as-much-for-one-more-contact)
and the tree theorem.

For at most three changes the
[interpolation proof](independent-split.md#paying-for-a-change-of-signs)
already gives membership, even on an arbitrary bipartite graph
with an independent mask. Indeed the recursion there writes each
corrected box corner as a positive combination of independent
passing tables. At a first threshold the subtraction is zero.
Before threshold one interpolates between the threshold and the
erasure, where the subtraction recurses. No separability assumption
is needed for this hull statement.

Thus the [four-leaf obstruction](independent-split.md#why-three-contacts-matter)
persists with no fixed background. The limitation concerns
interpolation. It does not give an entangled state.

## Why the untouched sites cannot vary

Evaluate any multiaffine polynomial linearly on a table by reading
its monomials as stabilizer coefficients. On $W$, the all-minus
functional $Z$ vanishes. In any proposed mixture, every summand
therefore has $Z=0$. Write $c_0$ for the starting centre.
Every coefficient containing the centre in $W$ is $c_0$ times
the corresponding coefficient omitting it.

Use the [threshold exposure argument](merged-copies.md#why-mixtures-of-independent-inputs-fall-short)
on just this coordinate. Put $D=\prod_i(1-x_i)$ and
$B=\prod_i(1+x_i)$. The linear functional
$$
             (c-c_0)(D-c_0 B)
$$
vanishes on $W$ by the coefficient identity. On each summand it
equals $(c-c_0)^2B$ since $D=cB$. Thus $c=c_0$ unless $B=0$.
In that case some leaf has magnitude one, forcing $c=0$ by the
edge test. Since the mean centre is $c_0>0$, every summand
has $c=c_0$. All leaf magnitudes are now strictly below one,
and all leaf signs are nonnegative. Indeed a negative leaf made
positive would decrease $D-c_0B$ strictly below zero, contrary
to the signed colour test.

Repeat the argument for any unflipped leaf $j$, writing
$Z=D_j-x_j B_j$. Here
$$
       B_j=\prod_{i\ne j}(1-x_i)+c_0\prod_{i\ne j}(1+x_i)>0 .
$$
Since the same coefficient identity holds for this leaf at its
original coherence, it too is fixed in every summand. This
rigidity holds for any number of flipped leaves.

## A uniform input

Let the four flipped leaves have common coherence $t$. Put
$$
 C=c_0\prod_{i\notin A}\frac{1+x_i}{1-x_i},\qquad
 a=\frac{1-C}{1+C},
$$
where the product ranges over unflipped leaves. It suffices that
$t\le1/600$ and $59/600\le a\le1/10$. The initial input
passes strictly since $\tanh(4\operatorname{arctanh}t)\le4t<a$.
In every proposed summand the four variable leaves must obey
$\sum_{i\in A}\operatorname{arctanh}x_i=\operatorname{arctanh}a$.
Consequently, for the elementary symmetric functions $e_j$ on
the four numbers $10x_i$, the
[fixed-centre inequality](independent-split.md#why-three-contacts-matter)
gives $e_2-7e_3+2800e_4\ge0$. Its proof uses only
$e_1\le100/99$ and nonnegativity.

On $W$ put $w=10t$. Even selections are unchanged and odd ones
are multiplied by $(r+1)/(r-1)=a(1+6t^2+t^4)/(4t+4t^3)$.
Hence the same functional divided by $w^2$ is
$$
 6-70a\frac{1+6t^2+t^4}{1+t^2}+2800w^2
 \le 6-70\frac{59}{600}+\frac{2800}{60^2}<0 .
$$
This proves the first example. For a common input $c_0=t$,
add the least number $k$ of unflipped leaves for which
$C=t((1+t)/(1-t))^k\ge9/11$. Minimality gives
$a>(1/10-t)/(1-t/10)\ge59/600$. At $t=1/600$ one needs
$k=1859$, for a total of 1,864 sites.

## Any larger number of changes

Use the same rule for $k$ unflipped leaves at common coherence
$t\le1/(500m^2)$ and now reverse $m\ge4$ leaves. The original
input is strict since $mt<a$. In a proposed mixture use $e_j$
on all $m$ scaled variable leaves. We claim
$$
                  e_2-7e_3+2800m e_4\ge0 .
$$
If the fourth largest scaled leaf is below $1/(100m)$, the
triples involving leaves beyond the first three total at most
$e_2/100$. The triple of the largest three is at most
$(100/891)e_2$ by the arithmetic-harmonic mean inequality and
$e_1\le100/99$. Otherwise every triple can be extended by a
fourth leaf of size at least $1/(100m)$, giving $e_3\le400m e_4$
since a quadruple has only four triples.

On $W$ the odd multiplier is $a/\tanh(m\operatorname{arctanh}t)
\ge a/(mt)$. Dividing the functional by $\binom m2(10t)^2$
gives at most
$$
 1-\frac{70a(m-2)}{3m}
   +\frac{2800m(m-2)(m-3)}{12}(10t)^2
 \le 1-\frac{70}{6}\frac{59}{600}
   +\frac{280000}{12\cdot500^2 m}<0 .
$$

## Formalization

Written proof without Lean formalization. Run
`python3 -B star_gap_check.py` for exact signed boundary checks,
both examples and the uniform inequalities.
