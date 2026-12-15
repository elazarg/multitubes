# One sign stays biased, several can count solutions

Fix every stabilizer sign except one. Even after seeing the
neighbours, the last sign in the zero replica favours plus,
with a sharp bound depending only on its degree. Leave
several signs unseen and ask whether their product favours
plus. This question can encode a Boolean circuit, even on
graphs where a product preparation is already known.

## The last sign

Use the [zero replica](replica.md) $R_0$ on a bipartite
graph $G$. In squarefree variables write
$H_P=Z(z/2)Z_P(z/2)$ and $g(C)=[z_C](-\log H_0)$ for
nonempty $C$. A sign label records the sites with eigenvalue
$+1$ for their generator $K_i$. The eigenvalue of $R_0$
at label $x$ is
$$
           \lambda_x=[z_V]H_0((-1)^x z)/H_0(z).
$$
Use these eigenvalues as probabilities after normalization.

**Theorem.** Let $v$ have $d$ neighbours, of which $h$ have
been observed. Leave $l$ sites besides $v$ unobserved.
For an outcome of positive probability let $x$ be the set
of observed plus signs and put $q=\min(h,|x|)$. Then
$$
  2^{-\min(l,d-q)}3^{-q}
          \le {\mathbb E}[K_v\mid\text{outcome}]\le 1.       \tag{1}
$$
For a star with centre $v$, observing any $h$ leaves gives
equality on the left. With every other site observed the
upper endpoint is attained when $x$ is empty.

**Proof.** Let $U=V-\{v\}$, $N$ be the neighbours and
$J\subseteq U$ the observed sites. On $U$ use a superscript
$J$ to set all other variables to zero, and write
$\sigma=(-1)^x$. The marginal eigenvalues with $K_v=\pm1$,
averaged over unobserved sites of $U$, are $D\pm E$ with
$$
 D=[z_U]\frac{H_0^J(\sigma z)H_N(z)}{H_0(z)^2},\qquad
 E=[z_U]\frac{H_N^J(\sigma z)}{H_0(z)} .
$$
Indeed $H_0$ on $G$ is $H_0-z_v H_N$ on the deletion,
by squaring the deletion formula for $Z(z/2)$.

Expand the two quotients as sums over partitions of $U$
with weight $g(C)$ per part. Put $s_C=(-1)^{|C\cap x|}$
if $C\subseteq J$, and $s_C=0$ otherwise. The additional
factors on a part follow from $-\log H_N$, which retains
exactly the parts meeting $N$ evenly.
$$
\begin{array}{c|cc}
 |C\cap N|&D&E\\ \hline
 \text{even}&1-s_C&1-s_C\\
 \text{odd}&2-s_C&1
\end{array}
$$
In particular $E\le D$. Among odd parts let $a$ give
factor three and $b$ give factor two. Then
$a\le\min(h,|x|)$ and $a+b\le d$. Also $b\le l$, as a part
giving two must use an unobserved site, possibly far from
$v$. Hence $3^a2^b\le 3^q2^{\min(l,d-q)}$. Comparing term
by term proves the bound on $E/D$. For a star only singleton
parts contribute. With full observation and no plus signs,
all surviving factors agree. In particular the conditional
mean is always at least $3^{-d}$.

## The product of the unseen signs

For a nonempty selection $S$ inducing even degrees, put
$U=V-S$. Let $m_S(x)$ be the average of the eigenvalues
with signs on $U$ fixed at $x$, each multiplied by the
eigenvalue of $K_S=\prod_{i\in S}K_i$. Thus the conditional
mean of $K_S$ is $m_S(x)$ divided by the same average
without the multiplier, whenever defined. For $S$ in one
colour, $m_S(\varnothing)$ is exactly the weight forced
by the [mixed criterion](mixed-colours.md) on the column
$\prod_{i\in S}(I+K_i)$.

**Theorem.** Put $P=U\cap\partial S$, where $\partial$
denotes odd neighbourhood. Then $m_S(x)\ge0$. It is
strictly positive exactly when there exists $D\subseteq S$
such that
$$
       (x\mathbin{\triangle}\partial D)\cap C\ne\varnothing
       \quad\text{for every component } C
       \text{ of }G[U]\text{ disjoint from }P.                \tag{2}
$$

**Proof.** The conditioning identity of the mixed criterion gives
$$
 m_S(x)=2^{-|S|}\sum_{D\subseteq S}[z_U]
             \frac{H_P((-1)^{x\mathbin{\triangle}\partial D}z)}
                  {H_0(z)} .
$$
For fixed $D$, write $y=x\mathbin{\triangle}\partial D$.
Each part $B$ of a partition of $U$ has weight $g(B)$
times one if it meets $P$ oddly, and times
$1-(-1)^{|B\cap y|}$ otherwise. The weights are nonnegative
and $g(B)>0$ precisely on connected sets. Work separately
in each component $C$.

If $C$ meets $P$ oddly, take it as one part. If it contains
a positive even number of marks from $P$, cut a spanning tree at an edge
separating the marks into two odd sets. Such an edge exists
by rooting the tree at a mark and cutting above a deepest
other mark. If $C$ misses $P$, the same argument with
$y$ in place of $P$ works exactly when $C$ meets $y$.
This proves (2).

For example, if $G$ is connected and $U$ induces a
connected graph, every $x$ works. When $P$ is empty,
one can change a bit of $y$ by toggling a vertex of $S$
on the boundary. On a square take two opposite sites
as $S$. The two remaining sites require the same parity
of $D$ for equal signs and opposite parities for unequal
signs. In the latter case the product is unbiased although
each individual sign still favours plus.

## Leaving an independent set unseen

There is a unique classical mixture behind these tests.
For an independent set $I$ fix the outside label $y$.
For $x\subseteq I$ one has
$$
       \lambda_{x\cup y}=
       \sum_{S\subseteq x} 2^{|S|}m_S(y),
       \qquad m_\varnothing(y)=\lambda_y .
$$
Here $m_S(y)$ fixes all signs in $I-S$ at minus.
Indeed $2^{|S|}m_S(y)$ is the alternating sum of
$\lambda_{T\cup y}$ over $T\subseteq S$ with signs
$(-1)^{|S-T|}$. Subset inversion proves the formula
and uniqueness. Every subset of $I$ is even, so all
weights are nonnegative.

Thus given $y$ of positive probability, choose $S\subseteq I$
with weights proportional to $m_S(y)$. Set those signs to
plus and toss independent fair coins for the rest. This
samples the conditional signs exactly. Taking $I$ to be
one colour and $y$ empty recovers the forced weights above.
A physical preparation still has to account for the
dependence on $y$. Fixing a generator on one side can
require measuring a neighbour in a basis incompatible
with its own generator.

## Counting solutions in one column

**Theorem.** Deciding $m_S(\varnothing)>0$ is NP-complete.
Computing $m_S(\varnothing)$ is #P-complete under polynomial-time
reductions using one evaluation and polynomial-time postprocessing.
Both hold on two-connected bipartite graphs of maximum degree
three, with $S$ contained in one colour and $G-S$ a disjoint
union of singletons and three-vertex paths. On these instances
the mixed criterion holds.

**Proof.** Membership in NP follows from (2).
For the counting upper bound, guess a partition of $U$
once in canonical order. For each part $B$ meeting $P$
evenly, impose the binary linear equation
$|(x\mathbin{\triangle}\partial D)\cap B|=1\pmod 2$.
For $k$ equations of rank $r$ the average of the extra
factors is zero if inconsistent, and $2^{k-r}$ otherwise.
Generate that many accepting branches, multiplied by
$\prod_B g(B)$. Indeed $g$ itself counts branches by the
[edge recurrence](degree-growth.md) for the scaled logarithm.
On an edge delete or contract, cancelling parallel edges
in pairs, with weight one for each choice. At an edgeless
graph accept just a single vertex. The recurrence follows
by substituting the merged variable in $-2\log Z(z/2)$.
Each branch has polynomial length since contractions decrease
the order and between contractions the edge count decreases.
This also proves the counting upper bound for general $x$.

For hardness start with a NAND circuit and count its
accepting inputs. This suffices directly from the verifier
definitions of NP and #P. Unroll a polynomial-time verifier
on a fixed instance into a Boolean circuit with its witness
bits as inputs and implement the gates by NAND. The gate
values are uniquely determined. One may ensure every input
is used by conjoining tautologies, and ensure the output
is a gate by double negation.

Introduce a reference bit $o$ and interpret bits relative
to it. Use the constraint $N(a,b,c)$ saying that the three
bits are not all equal. A NAND gate with inputs $a,b$ and
output $z$ is exactly
$$
              N(a,z,o),\quad N(b,z,o),\quad N(a,b,z).
$$
Indeed relative to $o=0$ either zero input forces $z=1$,
and two ones force $z=0$. Require the final output to
differ from $o$. Every accepting input now has two assignments,
related by simultaneous complementation.

Realize the bits as membership in $D$. Use a fresh vertex
of $S$ for every occurrence in the following construction.
All components outside $S$ miss $P$. A singleton joined to
two occurrences has factor two when the bits differ and
zero otherwise. For a three-vertex path join each end to
two occurrences, leaving the middle vertex without contacts
in $S$. If the two pairwise differences are $u,v$, the
component contributes
$$
       f(0,0)=0,\quad f(0,1)=f(1,0)=2,\quad f(1,1)=8.
$$
Indeed with one marked end only the whole path can occur
in the partition. With two marked ends either edge can
be cut, giving two contributions of four. Each connected
subpath has $g=1$ by removing leaves.

For $N(a,b,c)$ take three such paths. Compare $a$ with
$b,c$ on the first, $b$ with $c,a$ on the second and $c$
with $a,b$ on the third. A constant triple gives zero.
Every other triple gives $8\cdot2\cdot2=32$. Use two
singleton comparisons for the final output against $o$.

For each bit arrange its occurrences in a cycle, inserting
one additional vertex of $S$ between consecutive occurrences.
Make each consecutive pair in this enlarged list differ
by using one singleton comparison. Thus all occurrences
agree and the intervening bits are uniquely determined.
There are $|S|$ cycle comparisons, cancelling the factor
$2^{-|S|}$ in the average. For $t$ triples the answer is
$$
         m_S(\varnothing)=8\cdot32^t\,
                       \#\{\text{accepting inputs}\}.          \tag{3}
$$

The path middles lie in the colour of $S$. Each occurrence
and path end has degree three and all remaining sites have
degree two. To see two-connectivity, the bit cycles are
linked by three separate paths per triple, with each path
attached to every bit in its triple. The incidence graph
of bits and triples is connected through the reference
and the gate constraints. Removing one vertex leaves
each cycle connected and at least two paths per triple
intact with all their contacts. Each fragment of a damaged
path still has a contact, and each output comparison has
a surviving contact unless deleted itself.

Finally, the [degree-three preparation](reconnecting-paths.md)
also gives the mixed criterion. Each cycle column there
is a mixed product plus two one-colour diagonal operators,
each nonnegative and zero at the all-minus label. Expand
the latter in joint generator projectors. Their characters
are nontrivial since they vanish at that label. The same
holds for the isolated-site factors. Multiplying over
disjoint components with no edges between them thus gives
allowed mixed columns whenever both colours occur. Terms
on just one colour need no mixed entries. The prescribed
one-colour completion now applies.

This hardness concerns the exact weights of that completion.
It leaves open a uniform existence proof, and gives no
sampling lower bound.

## Formalization

Written proof without Lean formalization. Run
`python3 -B joint_bias_check.py` with assertions enabled.
The [checker](joint_bias_check.py) compares (2) with direct
spectral sums for 19,847,891 choices of $S,x$ on all 1,159
two-connected bipartite representatives through order ten,
including 200,680 zeros and 5,278,768 single-site tests.
It checks (1) on 783,459 marginals through order eight
and 29,524 star outcomes through degree nine. For (3) it
builds the graphs of thirteen circuits, checks the degree
and connectivity claims, and evaluates the component spectra
by direct convolution after imposing the cycle equalities.
