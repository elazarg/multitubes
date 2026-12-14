# A conditional reduction at degree three

The [marked path proof](outerplanar.md) can remove a path even
when the distinguished vertex sees only neighbours of degree three.
Here we instead remove a vertex $v$ of degree three **directly**.
The calculation isolates a specific operator on the $Y_v$ axis.
Whether that operator always has a Pauli product preparation is open.

## The test

Use the [squarefree notation](squarefree.md). Write $N=\{1,2,3\}$
for the neighbours of $v$, $H=G-v$, $B=H-N$, and $F_0$ for $F_B$
with the generators of $G$ on $B$. Put $P=K_v$, and let $K_T$
be the product of the generators of $G$ indexed by $T\subseteq N$.
For $i\in N$ put $A_i=N_H(i)$. With $+$ denoting symmetric difference
set
$$
 r_T=R^B_{\sum_{i\in T}A_i},\quad
 b_T=[z_T](Z_B/Z_H),\quad p=r_1r_2r_3,\quad
 J=\tfrac12[z_N]R_N^H.
$$
These are scalar series in the background variables. In particular
$b_i=r_i$ and $b_{ij}=2r_i r_j-r_{ij}$.

**Conditional lemma.** The full coefficient $Q_G$ has a Pauli
product preparation under the following hypotheses.

1. $H$ and its induced subgraphs have certificates.
2. For each pair $i,j$ the graph formed from $B$ by adding a site
   with contacts $A_i+A_j$ has the [transverse bound](incidence-split.md)
   at that site for the split $A_i,A_j$, with factor $d_{ij}$.
   It suffices that $\sum_{i<j}d_{ij}\le4$. Thus two factor-one
   bounds and one [factor-two bound](three-extra.md) suffice.
3. The full background coefficient of the following series is in
   the Pauli product cone.
$$
 \mathcal Y=\left(J+P K_{123}
             +\sum_{k\in N} b_{N-\{k\}} P K_k\right) F_0.       \tag{1}
$$

Condition 2 needs no simultaneous choice across the three pairs.
Condition 3 is an exact test at the price required by the colour
partial transpose. In fact the all-minus functional on stabilizers
takes $K_S$ to $(-1)^{|S|+e(S)}$. On $P K_T F_0$ for $T$ odd
it gives $-r_T$, since the edges into $B$ reverse precisely the
signs on the symmetric difference of the contacts. On $F_0$
it gives one. Thus the functional vanishes on (1) by the identity
below, and decreasing any coefficient of $J$ while fixing the other
terms would violate PPT at that degree.

## Three groups of terms

Write $R=R_N^H$ and $b=Z_B/Z_H$. Summing first over the terminals gives
$$
 b^{-1}=\sum_{T\subseteq N}(-1)^{|T|}z_T r_T,
 \qquad R=b\sum_{T\subseteq N}z_T r_T .
$$
By the reciprocal identity the even and odd sums of
$r_T b_{N-T}$ coincide. In particular
$$
 J=b_N+\sum_{k\in N}r_k r_{N-\{k\}}
   =\sum_{k\in N}r_k b_{N-\{k\}}+r_N.
$$

The coefficient of $z_v z_N$ in $F_G$ is
$$
 [z_N](R+P)b\prod_{i\in N}(1+z_i K_i)F_0 .
$$
Let $w=R+(1-R^{-1})/2$. Since $R^{-1}=R(-_N z)$, the nonconstant
coefficients of $w$ have multipliers $3/2$ on odd and $1/2$ on
even terminal sets relative to $R$. Drop the $z_N$ term $3Jz_N$
of $w$ to get $w'$. Take as the first group
$$
 \mathcal Z=[z_N]w'b\prod_{i\in N}(1+z_i K_i)F_0 .
$$
Condition on the bit of $v$ and use hypothesis 1. Now
$wb=Rb+(b-b(-_N z))/2$. Hence after removing $\mathcal Z$
and (1) the remainder is exactly
$$
 \mathcal X=\left(2J-b_N+b_N P+
        \sum_{k\in N}r_k(P-1)K_{N-\{k\}}\right)F_0.             \tag{2}
$$

In an $X_v$ word the $P=-1$ sector of (2) is
$2\sum_k r_k(r_{ij}-K_{ij})F_0$, where $ij=N-\{k\}$.
The $P=1$ sector has $2JF_0$. For each summand condition on
the computational bit of $k$. This fixes the parity of $i,j$
in the negative sector and conjugates the background by the
corresponding contact signs. Apply the [two-site lift](hub-reduction.md#how-much-of-the-diagonal-must-be-copied)
to the merged site, with its generator sign reversed. Its
off-diagonal gives precisely $-K_{ij}$, and its diagonal gives
$r_{ij}$. By hypothesis 2 the cost on each positive-sector word
relative to its background is at most
$2r_k d_{ij}r_i r_j F_B=2d_{ij}p F_B$. The same bound works
for either parity by invariance under the merged contact mask.
Any excess in the positive sector is prepared on the computational
words using the certificates on $B$.
It remains to show $J\ge4p$.

## The scalar margin

We have $J=6p-\sum_k r_k r_{N-\{k\}}+r_N$.
In the exponential expansion of each product of ratios, fix a
partition of a background monomial into blocks from $-2\log Z_B$.
The underlying block weights are nonnegative. Record the subset of
$N$ whose contacts meet each block oddly. A block with record $U$
has multiplier $|U|$ in $p$, $|U|\bmod 2$ in $r_N$, and
$$
 \mathbf1_{k\in U}+(|U-\{k\}|\bmod 2)
$$
in $r_k r_{N-\{k\}}$. Empty records kill all products. If all
records are singletons, the three summands together equal the
contribution to $2p+r_N$. If a record has size two, one summand
vanishes and each other summand is at most the contribution to
$p$. A record of size three reduces each summand to at most a
third of that contribution. This proves the bound and the lemma.

The [edge-deletion comparison](odd-parity.md) proves that (1)
passes every partial transpose. The analogous operator at degree
four can fail to have a Pauli preparation, even on a seven-site
graph with certified simplex vertices.

## Formalization

Written conditional argument without Lean formalization. With SciPy
installed, run `python3 -B degree_three_check.py` with assertions
enabled. The [test](degree_three_check.py) compares the three groups
with the direct reciprocal, checks the scalar margin and searches
for (1) in products using the $Y$ axis at $v$. It reconstructs the
weights as rational numbers and checks nonnegativity, closure, local
commutation, character signs and all target coefficients exactly.

All 2,241 cases through four background vertices passed. For each
colour size the right vertices of $B$ are labelled. Enumerate the
remaining left vertices of $B$ and the three terminals as two
independent multisets of right neighbourhoods, allowing empty sets
and repetitions. Thus every background and contact pattern through
that order occurs up to relabelling. This finite check of (1)
does not establish hypothesis 2 or a general induction.
