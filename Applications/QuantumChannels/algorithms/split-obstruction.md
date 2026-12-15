# Two incompatible ways to split a seven-site selection

Can the [packing proof](cycle-packing.md) reach unit weights
by treating overlapping requests together? Suppose we grant
it every possible preparation within each final partition.
Even allow the splitting trees to be random and allow
connected negative sets to split too. Eleven sites suffice
to defeat this approach. The obstruction occurs in the full
coefficient, with no consistency assumption across different
input graphs.

Keeping the [whole partition class](branch-packets.md) gives a
Pauli preparation for the class itself and works with arbitrarily
many stars.

## What may vary

For each connected set choose a tree of splits by cuts with
even crossing degrees, ending in connected negative pieces.
A negative set may stop immediately. The choice may depend
on the full graph. Apply the same choice to each occurrence
of the set, splitting disconnected selections component by
component. Allow any joint distribution over all these
choices. Group the geometric expansion of the unit-weight
squarefree operator by its final partition and average each
group over this distribution. Thus two groups may exchange
weight by changing the trees.

**Theorem.** There is an eleven-site bipartite graph with
two partitions such that for every distribution at least
one of the two averaged groups has a negative eigenvalue
after colour transpose. Even their sum never admits a Pauli
product preparation. For a particular distribution this sum
passes every partial transpose. The full squarefree operator
on the same graph has a Pauli product preparation.

## The graph

Use left sites $a,b,c_0,c_1$. Specify the right sites by
their neighbourhoods, for $i=0,1$.
$$
 r_i: \{a,b,c_i\},\qquad y:\{a,b\},\qquad
 u_i:\{a,c_i\},\qquad v_i:\{b,c_i\}.
$$
Fix $i$ and write $j=1-i$. Our partition $\pi_i$ has
seven pieces, listed in this order.
$$
 B=\{a,b,c_i,r_i\},\quad X=\{c_j,r_j\},\quad
 Y=\{y\},\quad U=\{u_i\},\quad V=\{v_i\},\quad
 S=\{u_j\},\quad T=\{v_j\}.
$$
Write $b_*,x,y,u,v,s,t$ for their squarefree variables.
Let $p_i$ be the probability that the seven original sites
of $B\cup X\cup Y$ split into exactly $B,X,Y$.
This union is independent of $i$ and the two outcomes
are distinct. Hence $p_0+p_1\le1$. Let $q_i$ be the
probability that the full connected set splits into $\pi_i$.

We compute the denominator for the averaged group in the
piece variables. Write $p=p_i$ and $q=q_i$. It is
$$
\begin{aligned}
 H&=D+b_*R,\\
 D&=((1-s)(1-t)-x)(1-y)(1-u)(1-v),\\
 R&=-1-pxy+xuv+yuv-qxyuvst .
\end{aligned}                                                  \tag{1}
$$
The numerator assigns the corresponding stabilizer to each
selection and takes the absolute values of these coefficients.
As in the packing proof the desired group is the full
coefficient of the quotient. The averaging here is exact
since all terms involving a choice contain $b_*$, so products
of two such terms vanish.

## Why these are all the terms

Each piece is a tree and cannot itself split. In a union
that splits to prescribed leaves every vertex must see
other leaves evenly, by summing the crossing degrees at
all splits. Without $B$ the only possible contacts are
between $X$ and $S,T$, and an included singleton there
cannot touch $X$. This gives $D$.

With $B$ present, the parities at $a,b,c_i,c_j$ force
$U,V$ to have equal bits, $S,T$ to have equal bits, and
the sum of the bits of $X,Y,U,S$ to be even. Selecting
$S,T$ requires $X$ as well, by parity at $u_j,v_j$.
The list is therefore
$$
            B,\ BXY,\ BXUV,\ BYUV,\ BXST,\ BXYUVST .
$$
Here juxtaposition denotes union. In $BXUV$ the three
leaves of the star $B$ are joined in pairs by three
two-edge paths, with a pendant edge at one middle site.
In $BYUV$ there is no pendant edge. Every even cut keeps
a pendant edge intact. The three star leaves must be on
the same side by parity at the middle sites. The star
centre must join them since it has degree three. Parity
at the leaves now forces all three middle sites to move
together. The unique nontrivial cut thus splits off the
three paths' middle sites with any pendant, leaving $B$.
All the resulting connected pieces are trees. This forces
the terms $xuv,yuv$.

The set $BXST$ has the same description with the roles
of $i,j$ exchanged. It forces the other star, so cannot
contribute here. The two remaining choices have the
probabilities stated above. The sign of a union is the
product of its leaf signs, giving (1).

## A spectral contradiction

After the colour transpose flip the all-minus label at
$a$ and $u_j$. This reverses $b_*$ and $s$. Use primes
for reversing $s$ alone. The coefficient at $b_*$ of
the evaluated quotient is
$$
                     -R'/D-D'R/D^2 .
$$
The terms with $q$ cancel at full degree. For the rest
replace $R'$ by $R$ and use
$$
 \frac{D+D'}{D^2}=
 \frac{2(1-t-x)}
      {((1-s)(1-t)-x)^2(1-y)(1-u)(1-v)} .
$$
The coefficient of $yuv$ in
$(-1-pxy+xuv+yuv)/((1-y)(1-u)(1-v))$ is $x(1-p)$.
Extracting $xst$ therefore gives the eigenvalue
$$
                 -2(1-p)[st]\frac{1}{(1-s)^2(1-t)}
                  =4(p-1).
$$
At least one of the two values is at most $-2$.
The contradiction persists even if the preparation of
each group could use arbitrary local axes.

## What happens when the two groups are combined

Here are details of a finite integer certificate. Use bit
order $a,b,c_0,c_1,r_0,r_1,y,u_0,v_0,u_1,v_1$, starting
at the low bit. Let $A$ be the first six sites, mask $63$.
Every stabilizer selection $M$ in the two groups satisfies
$M\cap\partial M=M\cap A$, where $\partial$ is the odd
neighbourhood. Indeed the leaves have odd induced degrees
precisely on their sites in $A$, and merges preserve these
parities. Thus the only transverse letters are $Y$ on $A$
and $X$ elsewhere. Any change of partial transpose acts
by local $Z$ conjugations.

For an attainable example set $p_i=q_i=1/2$ for both
indices. On the core $BXY$ split off $X,Y$ from $B$.
On the full graph first split off the four sites
$u_0,v_0,u_1,v_1$ together. They are independent and
every crossing degree is even. Use the same core split
as before, with a fair choice of which star to keep.
The [checker](split_obstruction_check.py) expands (1)
directly and sums the two spectra at all 2,048 labels.
The minimum is zero, attained at 136 labels. This proves
positivity under all partial transposes, including the
empty one.

For arbitrary choices use a linear functional on stabilizer
coefficients. On selections satisfying the displayed parity
condition its entry is $100 h_M+w_M$, and it is zero
elsewhere. The finite list of nonzero $w_M$ is the integer
table `WITNESS` in the checker. For each $i$ the value on
its group is $8(p_i-1)$. Affinity in (1) makes it enough
to check the four corners $p,q\in\{0,1\}$. The sum is at
most $-8$.

To verify nonnegativity on all Pauli products, fix the sites
$L$ using the specified transverse axes and take $Z$
elsewhere. The contributing words are the binary space
$$
       M\subseteq L,\qquad
       L\cap\partial M=M\cap A .
$$
Local commutation makes their signs a character. An unused
transverse axis in place of $Z$ can be replaced by a
uniform mixture of $Z$ signs, since only identity contributes
at that site. The checker enumerates every $L$, retaining
242 distinct spaces, and tests all 1,223 characters in
integer arithmetic. This proves the Pauli obstruction.
It does not determine full separability of the combined
operator with arbitrary axes.

## Formalization

Written proof and finite integer certificates without Lean
formalization. Run `python3 -B split_obstruction_check.py`
with assertions enabled. The checker also enumerates all
even cuts recursively to verify the allowed unions and
checks a 2,041-column Pauli preparation of the full
squarefree operator. Thus the obstruction is to separating
the contributions by their final partitions. It leaves
the unrestricted independent-noise question open.
