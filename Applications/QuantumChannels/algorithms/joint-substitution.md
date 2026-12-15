# Using the linear coefficient jointly

This proof continues the notation of the [substitution theorem](substitution.md)
through (5), the [six-terminal calculation](six-terminal.md)
through (10) and the [witness on four-cycles](neighbourhood-obstruction.md)
in (11).

A cycle through $v$ already illustrates the issue. Equation (4)
requires subtracting $b_v A$ from $R M$. In the proof of the
degree-three theorem we used only the terms of $M$ that omit
every neighbour variable. We can also use terms containing a
single neighbour. When several cycles meet at $v$, we can do so
in each branch simultaneously.

**Theorem.** Assume the induced squarefree certificates of the
simultaneous substitution theorem. Replace any set of sites by
marked expressions. Each replaced site $v$ must satisfy at least
one of the following conditions.

* Its degree in the core is at most seven.
* Each component of the core with $v$ deleted contains at most
  three neighbours of $v$, except that one component may contain
  up to seven.
* The core has a designated left colour of size at most ten
  and $v$ is on the right.

Then PPT on one colour decides full separability, with the same
Pauli preparations and local stability at connected positive
singular thresholds as before.

In particular, for any $m\le10$ the independent-noise problem
on all subgraphs of $K_{m,n}$ reduces to induced squarefree
certificates on one graph. Use $m$ terminals and one opposite
site for each subset of size at least two, giving $2^m-1$ sites
in total. Restore multiplicities by unions, then attach leaves
and isolates. For $6\le m\le10$ the [pair argument](pair-cover.md)
certifies the full graph and every restriction retaining a
dedicated site for each surviving pair. The [orientation argument](missing-pair.md)
allows one pair to be missing. Other restrictions
remain open. The reduction does not require the full graph if
only certain neighbourhoods occur.

Every bipartite cactus qualifies at every vertex. Its blocks
are cycles, bridges or isolated sites, so the block rule in [the core theorem](squarefree.md)
supplies the certificates. After deleting a vertex, three of
its neighbours in a connected component would put one edge
on two cycles. For example, any number of even cycles may
meet at one vertex. Replacing just this vertex by two
nonadjacent copies removes the articulation and prevents
direct use of the block rule on the resulting graph.

The [terminal calculation](terminal-copies.md) gives another way
to handle a site of unbounded degree, even when all its neighbours
remain in a single component after deletion.

The [binary rank application](dot-extension.md) also permits
simultaneous substitutions on both colours of a certified core
with at most eight sites per colour.

The [double contact argument](double-contacts.md) covers degrees
eight through ten on both sides when every other site sharing a
neighbour misses at most four of the neighbours of the site in question.

The [neighbour type bound](neighbour-types.md) also permits sites
with at most five distinct neighbourhoods among their neighbours,
of arbitrary multiplicities. [Sharing the cost](type-payments.md)
extends this to six types or local rank at most four.

## The additional terms

Continue the induction in (4). Take $v$ ordinary when preparing
$M=[z_v]F_G$, which is independent of $b_v$. In a product
certificate for $M$ collect the terms with $p_v\pm d_v$.
Write $P$ for their total with the factor at $v$ erased.
Replacing these factors by $p_v-b_v\pm d_v$ leaves the correction
$b_v(RP-A)$. Thus it suffices to choose $P$ with $RP\ge A$.
All orders and preparations below refer to the necessary
coefficients in the other variables. Each expression $R$, $F$
or $P$ here belongs to the vertex being removed, independently
of the symbols in the earlier rank-width-one construction.

Write $c=Z_B/Z_H$ and $l=\sum_{i\in N}r_i z_i$. We claim that
the preparation can be chosen to satisfy
$$
                        P\ge (1+l)F_0 .                     \tag{12}
$$
To see this, restrict to total degree zero or one on $N$.
The $d_v$ component of $M$ on these degrees is exactly
$T(1+l)F_0$, where $T$ exchanges $p,x$ at each neighbour.
Indeed the $d_v$ term requires an even number of selected
neighbours, so none can be selected. The linear denominator
coefficient on site $i$ is $c_i=r_i$.

On these degrees $P$ can be made diagonal at $N$. At a neighbour
of exponent zero average the sign reversal of $d,y$, which
fixes $M$. At the unique neighbour of exponent one, if present,
couple that reversal to the reversal of $x_v,y_v$. This again
fixes $M$, since selection of that neighbour is exactly the
odd parity at $v$. These averages preserve the cone and the
$d_v$ group. We may work with ordinary axes at the neighbours
on these degrees because none has exponent two.

Resolve the resulting $d_v$ group into computational sectors
on $N$. In each sector its unsigned sum bounds either sign of
its signed sum, and $T$ acts by a sign. This gives (12).
Equivalently, in each sector the excess over the target is
twice the weight whose sign disagrees with the sector parity.
All higher degrees make nonnegative contributions to $P$.

## Two bounds from one calculation

We prove
$$
       R(1+l)F_0\ge
       \begin{cases}
          F & |N|\le3,\\
          A & |N|\le7 .
       \end{cases}                                          \tag{13}
$$
The first line is stronger, since $E_N$ fixes $F_0$. For the
third condition of the theorem we choose repetitions satisfying
one of the first two conditions before all others. Once only
the third kind remains, the left exponents are at most one.
In this case we prove the second line through $|N|=10$.

First eliminate exponents two in $N$ by the argument preceding (5).
In detail, put $J=H-i$, $D=N_H(i)$, $N'=N-i$ and
$r=Z_J(-_D z)/Z_J$. Multiply the difference in (13) by
$1-z_i r$. At degree two in $z_i$ the contribution from
the left side is now
$$
    r_i\,\frac{Z_J(-_{D\triangle N'}z)}{Z_J(z)} F_0\ge0.
$$
Here $r_i$ uses $B$, whereas $r$ uses $J$. The negative of
the right side contributes $b_i E_D F_J$, with a further
$E_{N'}$ for the second line. These contributions are
positive by sign comparison and induction. Thus the quadratic
coefficient is $r$ times the linear one plus positive terms.

Now work modulo squares on $N$. For a support $S\subseteq N$
of size $s$ the sign average preceding (5) bounds $L_U$ by
$c_U F_0$. Thus for the first line we need nonnegativity of
the coefficient of $z_S$ in $R(1+l)-c^2$. For the second,
only even selections occur. Through $s=7$ we use
$$
       R(1+l)-c\,(c+c^-)/2,\qquad c^-=c(-_N z).
$$
For $8\le s\le10$ in the ten-terminal case at most two
exterior terminals remain. The proof of (6) uses only this
fact for the factor $4/3$. In particular its contact estimates
do not bound $|U|$. Apply that factor to every nonempty
even selection, so the scalar to check, multiplied by three, is
$$
        3R(1+l)-c\left(3+4
          \sum_{\substack{\varnothing\ne U\subseteq N\\
                         |U|\ \mathrm{even}}}p_U z_U\right).
$$
All positive uses of smaller coefficients in (6) are available
here since the repeated vertex has been removed.

Here is the finite algebra for all three calculations. The
empty coefficient is zero. For each nonempty support use the
partition expansion of (7). In a partition with $k$ blocks,
$j$ singletons and $o$ odd blocks, set
$h=(2+j)2^{k-1}\mathbf1_{o=k}$. This is the multiplier in
$R(1+l)$, since a singleton may be distinguished. The required
multipliers in the differences are
$$
 \begin{array}{c|l}
 1\le s\le3& h-2^k\\
 4\le s\le7& h-2^{k-\mathbf1_{o>0}}\\
 8\le s\le10&3(h-1)-4(2^{\max(0,j-1)}-1).
 \end{array}                                                \tag{14}
$$
Indeed $c^2$ colours each block in two ways. Requiring that
the blocks of one colour have even total size halves this
count exactly when an odd block exists. In the last line
one chooses a nonempty even set of singletons instead.

The [certificate table](joint-partitions.txt) expresses (14) as positive mixtures
of the brackets of (7). For instance, at sizes one, two and
three the mixtures are $[1]$, $2[1,1]+2[-2]$ and $12[-2,1]$.
At size four the mixture is
$$
 24[1,1,1,1]+6[-2,1,1]+8[-3,1]+18[-2,2]+2[-4].
$$
For a reproducible exact check at all ten sizes, read a digit
as a positive block size and letters a through j as negative
sizes one through ten. For each weighted bracket expand every
negative block of size $a$ over partitions of its labels,
giving a refinement into $b$ blocks the sign $(-1)^{a+b}$.
Add by the sorted list of final block sizes. Compare with (14)
summed over the partitions of the same shape. Symmetry makes
equality of these totals sufficient. All 131 weights are
positive rationals. This proves (13).

## Combining branches

Index the components $H_j$ of $H$ so that $H_1$ meets $N$ in
at most seven sites and the others in at most three each.
Use a copy of $v$ with each component, and denote
the resulting quantities by subscripts $j$. In particular
$R=\prod_j R_j$ and $F=\prod_j F_j$. Glue the linear
coefficients $M_j$ at their ordinary copies of $v$ by the
computational copy map. The result is $M$. Indeed a term
omitting $v$ in the numerator takes the linear denominator
factor $R_j$ in every branch. A term selecting $v$ selects
it in every branch. Mixed choices vanish. The local phases
multiply, including the signs on the $y_v$ letters.

In this preparation $P\ge\prod_j P_j$. In fact when every
copy uses $p_v\pm d_v$, gluing produces $p_v\pm d_v$ with
the product sign and no change in weight. The other products
give additional positive terms or zero. Write
$J_j=R_j(1+l_j)F_{0,j}$. Each $J_j$ is invariant under
$\tau_{N_j}$. For $j>1$ use the stronger bound $J_j\ge F_j$
before averaging over the total parity. By (12) and (13),
$$
 A=E_N\Big(\prod_j F_j\Big)
 \le E_N\Big(F_1\prod_{j>1}J_j\Big)
 = A_1\prod_{j>1}J_j
 \le \prod_j J_j\le RP.
$$
Only the even part is needed on the first component.
All the branch linear coefficients have smaller total
degree than the target with $v$ repeated. Deletions preserve
the hypotheses. A deletion can only split a component or
reduce its contact with $N$. Even if the exceptional component
splits, at most one piece can contain four or more neighbours.
This completes the induction.
The finite identity (3) and its fixed-support argument give
the state and neighbourhood conclusions.

## Two representatives

**Corollary.** For a bipartite graph, consider the property that all induced
subgraphs have squarefree Pauli certificates. In each class
of three or more right sites with the same neighbourhood, keep
exactly two if the common degree is at most seven or there
are at most ten left sites. Leave all other classes unchanged.
The original graph has the property
if and only if the reduced graph does.

Work with ordinary sites and squarefree coefficients. The
odd-copy construction in [the two-copy proof](squarefree-twins.md#separating-the-copies) uses a decomposition of $M$
by Pauli axes at $v$. Its only additional requirement on the
$X$ group $I P+X T A$ is $RP\ge A$. Indeed the two diagonal
blocks $P\pm TA$ already have certificates, and the other two
groups supply all transverse terms. Equations (12) and (13)
give exactly the required inequality, also in the presence
of other copies. Hence one site can be expanded to any odd
number of copies. For an induced subgraph requiring a positive
even number, retain one copy and expand the other to an odd
number. Restore the classes one at a time. The right sites keep
their neighbourhoods and the number of left sites stays fixed.
Deletion gives the converse.

## How many branches must contribute?

On the four-cycle family in (11), any fixed bound on the number
of contributing branches is impossible for this method. More
precisely, write $P$ for any portion of the $d_v$ group used
to supply the correction, so $0\le P\le R A$ and $RP\ge A$.
The upper bound is the entire $p_v$ component of $M$. If
$k\ge300$, the portion must use a coefficient involving
neighbour variables from more than $k/300$ different branches.
This holds already for squarefree powers off $v$.

Apply the witness $W^{\otimes k}$ of (11) at full squarefree
degree. On one path, the values of $W$ on the full coefficients
of $R_j^2 F_j$ and $R_j^2\tau_{N_j}F_j$ are $3700$ and $1840$.
For example the former has diagonal $(160,128,128,100)$ and
antidiagonal $(36,24,24,16)$ in the same order as before.
When the inner factor $R_j F_j$ omits the neighbour variables
it reduces to $F_{0,j}$, giving $420$ after the outer $R_j$
in either calculation.

If only $m\le k/300$ branches at a time occur in $P$, truncate
the upper bound $R A$ to all supports using at most $m$
branches before multiplying by $R$. This is valid
coefficientwise. A branch with neighbour variables present
in the inner factor contributes at most
$3700-420=3280$ in either half of the parity average.
The total witness value on $RP$ is therefore at most
$$
 \sum_{j=0}^{m}\binom{k}{j}3280^j420^{k-j}
 \le 1024^{k/300}(420+3280/1024)^k
 <436^k/2 .
$$
For the strict inequality use
$2\cdot1024(420+3280/1024)^{300}<436^{300}$.
But the value on $A$ is $(436^k+64^k)/2$. This contradicts
$RP\ge A$. Thus no fixed number of branches suffices.

## Formalization

Written proof without Lean formalization. Run
`python3 -B joint_check.py` and `python3 -B substitution_check.py`
with assertions enabled. The [partition checker](joint_check.py)
expands the 131 rational weights, compares all ten identities
by partition shape and verifies the path values and numerical
inequality for the branch bound. The table was found by linear
programming. Verification uses only exact arithmetic.

The [reference implementation](substitution.py) uses the degree-seven
rule. It still requires a successful squarefree base search. It does
not implement the branch or ten-terminal variants. The [tensor
checks](substitution_check.py) include full quadratic coefficients
at degrees four to seven and a repeated adjacent site at degree four.
