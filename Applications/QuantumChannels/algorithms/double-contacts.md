# A double contact suffices

Consider a bipartite core with a [squarefree Pauli certificate](squarefree.md)
on every induced subgraph. The [linear coefficient argument](joint-substitution.md)
permits simultaneous substitutions at all sites of degree at most seven.
Here is a way to go further without bounding either colour class.

**Theorem.** At any number of sites $v$ substitute arbitrary
[marked expressions](rank-one.md), joining along the edges of the core.
Each such site must have degree at most seven or satisfy both conditions

* its degree is at most ten,
* each other site on the same side which shares a neighbour with $v$
  misses at most four neighbours of $v$.

Under independent phase noise, positivity after transposing one colour
decides full separability. Pauli products suffice. At connected positive
singular thresholds with an edge the same test decides full separability
for all density matrices in a neighbourhood.

For example one may substitute at **every** site of the eleven-by-eleven
[crown](crowns.md). Here each degree is ten and the overlap is nine.
The important example is the binary dot product graph $D_4$.
Each side consists of the fifteen nonzero binary vectors of length four.
A dot product of one gives an edge. Two distinct vectors on one side
are linearly independent, so their neighbourhoods have sizes eight
and intersection size four. Deletion preserves the bound on missed
neighbours.

**Consequence.** Squarefree Pauli certificates for the induced subgraphs
of $D_4$ suffice to prove the full independent-noise conjecture through
binary rank four. Indeed, write the matrix between the colours as
$XY^{\mathsf T}$ with four columns in each factor over $\mathbb F_2$.
Zero labels give isolates. The other labels give an induced subgraph
of $D_4$ with arbitrary multiplicities, which the theorem restores
on both sides. This is a sufficient finite test. Failure to find a
certificate would not imply entanglement. The [finite
calculation](dot-four.md) supplies all the certificates.

The [contact moment argument](contact-moments.md) removes the
degree bound for substitution at one vertex under the same
missed-neighbour condition. It works at the physical rates.

## Where overlap enters

We use the [coefficient induction and local cone](substitution.md#a-coefficient-proof).
Recall that the formal letters $p,x,d,y$ represent $I,Z,X,Y$ at an
ordinary site. At a marked site the generators are
$b,p-b\pm d,p\pm x,p\pm y$. In particular $p\pm d$ and $p-b$
are positive. The tensor numerator $L$ sums the stabilizer strings
with one variable per selected site, replacing $p$ at unselected
sites by $p-z_i^2 b$ when their selected neighbour parity is even.
Write $F=L/Z$, with $Z$ the all-minus scalar sum.
All comparisons below are coefficientwise through the prescribed caps
in the cone of products of the generators. In particular exterior
variables may carry quadratic corrections.

Choose a quadratic variable $v$, put $H=G-v$, $N=N_G(v)$ and
$B=H-N$. In the following notation $F$ refers to $H$. Put
$$
 c=Z_B/Z_H,\quad R=Z_H(-_N z)/Z_H(z),\quad F_0=F|_{z_N=0},
 \quad L_U=[z_U](L_H/Z_B),\quad c_U=[z_U]c .
$$
Extract only on $N$, setting unlisted variables there to zero.
For $i\in N$ put $C_i=N_B(i)$, $r_i=Z_B(-_{C_i}z)/Z_B(z)$
and $l=\sum_{i\in N}r_i z_i$. A minus subscript means reversal of the
indicated variables. Equations (12) and (13) of the linear coefficient
argument reduce the induction to
$$
              R(1+l) F_0\ \ge\ E_N F,                         \tag{1}
$$
where $E_N$ keeps selections of even size on $N$. That argument
eliminates quadratic powers on $N$ and settles all supports there
of size at most seven. For squarefree support $S\subseteq N$,
the right side has coefficient
$\sum_{U\subseteq S,\ |U|\text{ even}} c_{S-U}L_U$.
The ordinary sign average gives $c_U F_0\pm L_U\ge0$.
We will need a different bound for large $U$.

**Lemma.** For nonempty $U\subseteq N$ let $C=\bigcup_{i\in U}C_i$.
If every site of $C$ belongs to at least two of the $C_i$ with
$i\in U$, then
$$
              \Big(\prod_{i\in U}r_i\Big) F_0\pm L_U\ge0.    \tag{2}
$$
There is no bound on $|U|$ or $|C|$ in this lemma.

**Proof.** Write $W=B-C$, $a=Z_W/Z_B$ and $F_{00}=F_0|_{z_C=0}$.
The omitted sites are retained as tensor factors. First,
$$
       \prod_{i\in U}r_i\ \ge\
       \prod_{i\in U} Z_{B-C_i}/Z_B\ \ge\ a^2.               \tag{3}
$$
For the first inequality, expand $Z_B(-_{C_i}z)/Z_{B-C_i}$
on the independent set $C_i$. The constant is one and every
other coefficient is a sign quotient on $B-C_i$. For the second,
$\log(Z_{B-C_i}/Z_B)$ keeps precisely the monomials in $-\log Z_B$
meeting $C_i$. Each monomial meeting $C$ is counted at least twice.
These arguments use the [signed logarithm](signed-log.md).
By lower degree induction $F_0\ge F_{00}\ge0$. Since
$L_U=a[z_U](L_H/Z_W)$, it suffices to bound the latter extraction
with either sign by $a F_{00}$.

Only powers zero, one and two on $C$ occur in that extraction.
Take disjoint $J,D\subseteq C$ for powers one and two, respectively.
Write $a_J=[z_J]a$ and $a_{J+2D}=[z_J z_D^2]a$, extracting on $C$
only. Start with the tensor
$$
       B_J=[z_J]\big(L_H|_{z_N=0}/Z_W\big).
$$
Sign averaging $[z_J]F_0$ gives $a_J F_{00}\pm B_J\ge0$.
Indeed reversing the transverse letters $d,y$ on subsets of $J$
of fixed parity kills all selections except the empty and full ones.
For $J=\varnothing$ the claim follows from $B_J=F_{00}$.
At sites of $J$ we can use the ordinary cone since the exponent
is one. All coefficients used here have smaller total degree
than the original one with $v$ repeated.

First insert the selection $U$ with $D=\varnothing$. We explain why
the same upper bound works.

* On $U$ the old letters are diagonal and depend only on $J$.
  Condition these sites on computational sign $+1$, sending both
  $p,x$ to one. The upper bound has only $p$ there.
* On $J$ multiply on the right by $Z$ at each site seeing $U$ oddly.
  On transverse letters this is $X\mapsto-iY$, $Y\mapsto iX$.
  Apart from the common phase it is a signed interchange, preserving
  the ordinary cone and fixing the diagonal upper bound.
* On $C-J$ the same multiplication interchanges $p,x$ at sites
  seeing $U$ oddly. Resolve these sites into computational sectors
  $(p\pm x)/2$. In each sector this operation is just a sign, so
  choose the corresponding sign in the bound.
* Reinsert the new transverse letters on $U$, which depend only on
  $J$. This is allowed by correlating signs using $p\pm d,p\pm y$.
  In detail, $P\pm Q\ge0$ gives $pP\pm dQ\ge0$ by averaging
  $(p+d)(P\pm Q)$ and $(p-d)(P\mp Q)$, and likewise for $y$.

These are exactly the changes from multiplying the old string on
the right by $K_U$. The phases at the transverse sites on $U$ and
$J$ give a real sign depending only on the two sets, since the two
counts of odd incidences agree modulo two. Nothing on $W$ changes.
Thus the new term is bounded with either sign by $a_J F_{00}$.

For $D\ne\varnothing$ the required tensor is obtained from this last
term by keeping only the $p$ letter on each site in $D$ and replacing
it by $-b$. This extraction is the uniform average over computational
signs at these sites, followed by insertion of $b$ with a fixed overall
sign. We may enlarge the inserted factors to $p$ in the upper bound.
The resulting average on $F_{00}$ is
$$
        2^{-|D|}\sum_{E\subseteq D}\tau_{O(E)}F_{00},
$$
where $O(E)$ consists of sites in $W$ seeing $E$ oddly, and $\tau$
reverses transverse letters. Indeed this kills exactly the strings
with an $x$ on $D$. Put $s_j=Z_W(-_{N_W(j)}z)/Z_W(z)$.
For each summand
$$
 \tau_{O(E)}F_{00}\le
 \frac{Z_W(-_{O(E)}z)}{Z_W(z)}F_{00}
 \le\Big(\prod_{j\in D}s_j\Big)F_{00}.
$$
The first difference is the sign quotient times
$F_{00}(z)-F_{00}(-_{O(E)}z)$, positive by induction since the
quadratic letters are even in their variables. The second follows
by comparing logarithms, as odd total incidence requires at least
one odd incidence. Finally
$$
          a_{J+2D}\ge a_J\prod_{j\in D}s_j^2 .
$$
In $\log a$ keep the terms supported on $J$ in the contact variables
and those supported on each singleton of $D$ separately. The discarded
terms are nonnegative, and on a singleton $a$ restricts to
$(1-z_j s_j)^{-1}$. Since $s_j\ge1$, this covers the cost of the
average and proves (2).

## Finishing the scalar calculation

For $|U|\ge6$ the missed-neighbour hypothesis gives at least two
contacts whenever there is one. Apply (2) to those selections and
the old sign bound to the others. On supports of size eight through
ten we need the corresponding coefficients of
$$
 R(1+l)-c\left(1+\sum_{|U|=2,4} c_U z_U+
         \sum_{|U|\ge6,\ |U|\text{ even}} z_U\prod_{i\in U} r_i\right)
                                                               \tag{4}
$$
to be nonnegative. Work modulo squares on $N$. For a partition
with block sizes $p_1,\ldots,p_k$ and $j$ singletons the multiplier
of the product of the block coefficients of $\log c$ is
$$
 (2+j)2^{k-1}\mathbf1_{\text{all blocks odd}}
 -\#\{I\subseteq[k]:\sum_{i\in I}p_i\in\{0,2,4\}\}
 -\sum_{m\ge6,\ m\text{ even}}\binom jm .
$$
Indeed $\log R$ keeps twice the odd blocks and $l$ distinguishes
one singleton. In the last term only singletons can be chosen.

The [table](double-partitions.txt) expresses these multipliers as
positive mixtures of the [brackets of (7)](six-terminal.md#the-scalar-calculation).
A digit denotes the corresponding positive block and k denotes
positive ten. Letters a through j denote negative sizes one through
ten. A positive block uses the corresponding coefficient of $\log c$.
A negative block uses the nonnegative sign quotient coefficient
of $1/c(-_N z)$, so a refinement of size $m$ into $t$ blocks
has sign $(-1)^{m+t}$. Each bracket averages uniformly over the
labellings. Therefore summing the expansions by sorted partition
shape verifies the identity. This proves (4), hence (1).
The [finite identity and fixed-support argument](substitution.md)
give the state and neighbourhood assertions.

## Why selections of size six matter

One cannot simply start applying (2) at size eight. Even on
$K_{41,8}$, choose $v$ on the larger side and let $B$ be its
forty companions. Put $t=\sum_{i\in N}z_i$ and
$f=\prod_{j\in B}(1+z_j)/(1-z_j)$. Modulo squares on $N$,
$$
 c(t)=1/(\cosh t-f\sinh t),\qquad
 R=c(t)(\cosh t+f\sinh t),\qquad l=ft .
$$
Indeed every even subset of $N$ has sign quotient one and
every odd subset has sign quotient $f$. Use the old bound
through size six and (2) at size eight. Writing $c_j=[t^j]c(t)$,
the difference at full neighbour support would be
$$
 8![t^8]\left(R(1+ft)-c(t)
 \big(1+c_2t^2+c_4t^4+c_6t^6+f^8 t^8/8!\big)\right)
 =-f^8+87360 f^6-147504 f^4+67848 f^2-6551.
$$
At full squarefree exterior support $[z_B]f^k=(2k)^{40}$.
The resulting coefficient is strictly negative, since even
$87360(3/4)^{40}+67848(1/4)^{40}<1$.
Thus an extension of this particular scalar argument has to
save something already on smaller selections. The graph itself
is covered by the [complete bipartite theorem](complete-bipartite.md).

## Formalization

Written proof without Lean formalization. Run
`python3 -B double_contacts_check.py` with assertions enabled.
The [checker](double_contacts_check.py) verifies all 22, 29 and 42
positive rational weights at orders eight, nine and ten, respectively,
by exact set partition expansion.
It also checks 32,768 sign changes for all three-by-three incidence
patterns, choices of selected contacts and old contact parities.
