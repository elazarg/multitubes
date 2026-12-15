# A sharp sign comparison for every pattern

There are two ways to reverse signs on a set of sites.
One changes the variables in the denominator of a replica.
The other changes the variables in the original graph
polynomial before forming the square. On the zero pattern
these give the same ratio. For arbitrary marks the second
choice lets us control a merge by counting its terms in
the unmarked polynomial.

Use the notation of the [replica merge](replica-merge.md).
Write $m$ for the marks, $H_m=Z(z/2)Z_m(z/2)$ and $F_G$
for the replica quotient with this denominator. Put
$r_A=Z_A(z/2)/Z(z/2)$, where $Z_A$ reverses signs on $A$,
and let $\tau_A$ denote conjugation by the Pauli $Z$
string on $A$. Work modulo the squares of the variables.
As before $[G]$ extracts full degree, and $\le_P$ uses
Pauli columns with the prescribed transverse axes.

**Theorem.** Let $G$ be bipartite with at most one right
degree above two. For every mark pattern and every
nonempty left set $A$,
$$
 [G]r_A^2 F_G\ \ge_P\ [G]\big((3+(-1)^{|A|})F_G+\tau_A F_G\big).
                                                               \tag{1}
$$
The constants two and four are sharp. On arbitrary graphs
the same assertion follows from preparations on proper
induced subgraphs and the simultaneous comparison at the
merged sites specified below, all on smaller graphs.

For sharpness use one or two isolated unmarked sites
forming $A$ and evaluate at all $X$ signs positive.
The left side gives $4^{|A|}$ and the shifted term vanishes,
while $[G]F_G$ gives $2^{|A|}$. For the zero pattern and
even $|A|$, (1) is exactly the [sharp product comparison](joint-merge.md).
For other patterns the square on the left is essential
to this argument.

## Keeping the marked words and changing the diagonal

Assume $|m|$ even. Otherwise $[G]F_G$ vanishes and the
left side uses only smaller preparations. Choose $i\in A$.
For each $S\subseteq A$ containing $i$ with $|S|\ge2$
merge $S$ to a site $f$ on the left. Its mark is the sum
of the old mark bits modulo two. Write $U=G-S$ and let
$P_D$ be the sites of $U$ seeing $D\subseteq S$ oddly.
The new neighbourhood is $P_S$. Put
$$
 b_S=2^{-|S|}\sum_{D\subseteq S} r_{P_D}^U r_{P_S+P_D}^U .
$$
Let $G_S$ denote the series with denominator $H_m$ on $U$
and numerator $\sum_T K_T z_T$ over $T\subseteq U$ with
$S\cup T$ allowed for the original marks. Define
$$
       J_S=[U]\big(b_S F_U-(-1)^{|S|} K_S G_S\big).          \tag{2}
$$
The scalar $b_S$ is independent of the marks. In particular
(2) need not coincide with a signed contribution from the
original marked partitions.

Assume the simultaneous comparison of the replica merge
at $f$. In each charged column write $x$ for the bit of
$f$ in a word and $Y$ for its remaining selection.
Restrict to the subspace satisfying
$$
          |Y\cap P_D|=x|m\cap D|\pmod 2
                         \quad(D\subseteq S).
$$
Copy $x$ to all of $S$ and multiply the character by
$(-1)^{(|S|+1)x}$. When $x=0$ every site of $S$ acts
trivially. When $x=1$ every site has its prescribed axis.
The conditions on $U$ agree with those at the merged site,
since the selection on $S$ has odd neighbourhood $P_S$.
Thus all required transverse words survive with the sign
in (2). The diagonal retained is the average of $\tau_{P_D}C$
over $D$, for the charged cost $C$ at $f$. Each shift is
paid from its own summand in $b_S F_U$ by the comparison.
This prepares (2).

## Summing the new diagonals

Now put $B=G-i$, $M=A-i$, $e=(-1)^{|M|}$. On $B$ a star
reverses the variable signs on $M$. Write
$$
 D=r_M^2,\qquad h=H_m^*/H_m,\qquad r=r_{N_G(i)},\qquad
 U=[z_i]F_G=uF_B+K_i V ,
$$
where $u$ retains from $r$ the supports of mark parity
equal to the bit at $i$. Both $F_B,V$ have denominator
$H_m$ on $B$. As in the replica merge, $0\le h\le D$
coefficientwise by comparing logarithms. Also $h^{-1}=h^*$.

We claim
$$
 \sum_{\varnothing\ne E\subseteq M}2^{|E|}J_{E\cup\{i\}}
    =[B]\big((D r^*-u)F_B+K_i(\tau_M V-V)\big).             \tag{3}
$$
For the diagonal use the unmarked denominator $H_0$.
Its coefficient selecting all of $S$ with the remaining
variables free is $(-1)^{|S|}b_S H_0^U$. Indeed these
are the parity projections of the two factors of $H_0$
as in the [joint formula](twin-filter.md). Equivalently,
extract $z_S$ from $Z(z/2)^2$ by choosing which members
go into the first factor. There are no edges inside $S$.
Expanding the sign change on $M$ by inclusion-exclusion
in the coefficient of $z_i$ therefore gives
$$
          D r^*=r+\sum_{\varnothing\ne E\subseteq M}
                           2^{|E|} z_E b_{E\cup\{i\}} .
$$
The factor $z_E$ permits restriction of all other factors
to $B-E$. At full degree in $r F_B$ only $u$ contributes.
For the transverse terms, expanding the sign change in
the numerator of $V$ gives $(-2)^{|E|}$ on selections
containing $E$. This proves (3).

Subtract twice (3) from the difference in (1).
The remaining operator is
$$
 [B]\left((D-e h^{-1}-1+e)U
       +\big(D(r-r^*)+e h^{-1}(u-u^*)\big)F_B\right).         \tag{4}
$$
Indeed $[z_i]r_A^2=D(r+r^*)$ by deletion. Also
$\tau_M V=hV^*$ and $\tau_M F_B=h F_B^*$. Taking the
star of an entire expression at full degree multiplies
its coefficient by $e$. Thus $[B]\tau_M V=[B]e h^{-1}V$
and $[B]u\tau_M F_B=[B]e h^{-1}u^*F_B$.

Both multipliers in (4) have zero constant and are
coefficientwise nonnegative. For positive degrees use
$|[z_T]h^{-1}|\le[z_T]D$ and $0\le u-u^*\le r-r^*$.
This proves (1), since all coefficients needed in (4)
use proper induced subgraphs. Merging on the left cannot
increase a right degree, so the stated family qualifies.

## A spectral bound without degree restrictions

**Spectral theorem.** On every bipartite graph, for every
mark pattern and every nonempty independent set $A$,
the difference in (1) is positive under every partial
transpose. The set may meet both colours.

Indeed the calculation (3)--(4) needs only independence
of $A$. All smaller replicas are positive under every
partial transpose, so we need only check (2). Write $m$
here for the marks on $U$ and $N=P_S$. At a graph label
$x$ on $U$ after colour transpose, the eigenvalue series
of $F_U$ is $q_x=H_m((-1)^x z)/H_m$. The transverse term
in (2), up to a common sign from $S$, is an average with
signs over $D\subseteq S$ of
$$
                  H_{m+N}((-1)^{x+T}z)/H_m(z),
                  \qquad T=P_D .
$$
Indeed the selected sites of $U$ require pattern $m+N$,
and averaging with signs $(-1)^{|D\cap m_G|}$ for the
original marks $m_G$ imposes the individual conditions
on $S$. The parity of the edges from $S$ to the selected
sites is then fixed by the marks on $S$.

The absolute coefficients of each quotient are bounded
by those of $r_T r_{T+N}q_x$. To see this, for a nonempty
support $C$ write $\chi_J=(-1)^{|J\cap C|}$ and
$g=[z_C](-\log H_0)\ge0$. The two logarithm coefficients
are respectively
$$
 g\big({\bf1}_{\chi_m=1}-\chi_x\chi_T{\bf1}_{\chi_{m+N}=1}\big),
 \qquad
 g\big(1-\chi_T{\bf1}_{\chi_N=1}
                  +(1-\chi_x){\bf1}_{\chi_m=1}\big).
$$
For $\chi_m=-1$ the first vanishes unless $\chi_N=-1$,
when its magnitude equals the second. For $\chi_m=1$
the comparison follows from
$1-\chi_x\chi_T\le(1-\chi_x)+(1-\chi_T)$ when
$\chi_N=1$ and is immediate otherwise. Exponentiate and
average to obtain the required bound by $b_S q_x$.
The original pattern fixes every transverse axis, so
changing the transpose acts by local sign changes.

Independence cannot simply be dropped. On a single edge
mark both sites and take both in $A$. The full replica is
$I+K_1 K_2$. The left side of (1) is $5I+K_1 K_2$, while
the right side is $5(I+K_1 K_2)$. Their difference has
an eigenvalue $-4$.

## A root with two marked twin neighbours

There is an application to the first degree-two case
left by the replica merge. Take an unmarked left root
$i$ with exactly two neighbours $a,b$. Suppose $a,b$
are marked and have identical neighbourhoods. Write
$H=G-i$, $B=H-\{a,b\}$ and $R=N_H(a)=N_H(b)$.

**Root reduction.** The simultaneous comparison at $i$
holds for arbitrary degrees at $a,b$, assuming preparations
for the smaller replicas used on $H$ and its induced
subgraphs and (1) on induced subgraphs of $B$ for the
nonempty restrictions of $R$. For example, the latter
condition is automatic with at most one right degree
above two in $B$.

We may take an even total number of marks. On $B$ put
$F=F_B$, $r=r_R$ and write $r_0,r_1$ for its even and
odd mark parts. Set
$$
 d=r^2,\qquad l=(d-1)/2,\qquad k=r_1^2+l,\qquad
 E=(F+\tau_R F)/2,\qquad O=(F-\tau_R F)/2 .
$$
Use $P=K_i$, $W=K_a K_b$. After taking out twice the
replica on $H$ the remaining operator on $G$ is
$$
        [B]\big(C+P(kF+WE)\big),\qquad C=(k+1)F-WO .          \tag{5}
$$
This is the two-neighbour identity in the replica merge
with mark bits $1,1$. Only even mark supports of $k$
are needed in (5). We keep the displayed extension to
all supports for the comparison below.

Here is a preparation charging exactly $[B]C$ at $i$.
In a column of $F$ append the bit $|Y\cap R|\bmod 2$
at $i$ to a word $Y$, changing its sign for an odd
intersection. Extend the resulting subgroup by $PW$
with positive sign. On odd words $P$ cancels both
computational letters at the twins. The new generator
has $Y$ axes at both twins and $X$ at $i$. This gives
$(I+PW)(E-PO)$. Add $(I+P)(kF+O)$, available since
$$
                kF+O=r_1^2 F+(dF-\tau_R F)/2 .
$$
The sign comparison of the replica merge gives the last
difference. All columns used here select $i$ in some word.

## Every shift of this cost

First note that $lF-WO$ has a preparation coefficientwise.
On a support meeting $R$, (1) gives $lF\ge_P E$.
The difference to add back is $E-WO$, obtained by multiplying
each odd word of $F$ by $-W$. This replaces the two
computational letters by the two prescribed $Y$ letters.
On supports missing $R$ both $lF$ and $O$ vanish.
Consequently $C=(lF-WO)+(1+r_1^2)F$ is also preparable.

Take a right mask $T$, put $J=T\cap B$,
$\epsilon=(-1)^{|T\cap\{a,b\}|}$ and let a star now
reverse signs on $J$. Write $X=r_J^2$, $h=H_m^*/H_m$
on $B$, and $l_1$ for the odd mark part of $l$.
Denote the coefficients on $H$, $B+a$, $B+b$ extracting
all sites outside $B$ by $Q,Q_a,Q_b$ respectively.
The target in the simultaneous comparison, before full
extraction on $B$, is
$$
         X\big(2Q+r_0(Q_a+Q_b)+l_1F
                         +C+(l-\epsilon l^*)F\big).            \tag{6}
$$
Indeed the product of the two ratios on $H$ has constant
$X$, single coefficients $Xr$ and joint coefficient
$X(d+l-\epsilon l^*)$ by the two-site scalar formula
of the replica merge. Also
$Q=(k-l_1)F+r_1(Q_a+Q_b-2r_1F)+WO$ by deletion.
Substitution gives (6). The terms with $r_0,l_1$ account
for odd mark supports among the variables supplied by $X$.

It remains to dominate $\tau_T C$ by
$X(C+(l-\epsilon l^*)F)$. Replacing $X$ here by $h$
leaves a preparable difference, since $X\ge h$ and
$l-\epsilon l^*\ge0$. Now
$\tau_T C=h((k+1)F^*-\epsilon W O^*)$.
After factoring out $h$, take the coefficient on a
support $V\subseteq B$ and put $s=\epsilon(-1)^{|J\cap V|}$.
The difference on this support is the coefficient of
$$
          (1-s)(lF-WO)+(k+1+s l)(F-F^*) .                     \tag{7}
$$
To see this use $[V]l^* F=(-1)^{|J\cap V|}[V]l F^*$.
Both terms are preparable since $k-l=r_1^2$ and
$F-F^*$ retains twice the odd coefficients on $J$.
This proves the root reduction.

The marked-neighbour condition matters in this calculation.
For two unmarked neighbours the term in place of $WO$
is $WE$. On a support missing $R$ the proposed payment
$lF-WE$ then has a nonzero flip with no diagonal even
on the empty support. The [parity argument](parity-cost.md) handles this issue
by omitting every column that never uses the root.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B marked_joint_check.py` with assertions enabled.
The [construction](marked_joint.py) uses exact rational
columns. The [checker](marked_joint_check.py) verifies
(1) on 2,624 choices of patterns and left sets. It takes
all even mark patterns and all nonempty left sets on
qualifying orientations of the two-connected bipartite
representatives through seven vertices. It checks each
character, local axis and coefficient. Independently it
tests 1,857,280 eigenvalues for all independent nonempty
sets and even patterns on every two-connected bipartite
representative through seven vertices. For (5) and the
remaining difference after the first three terms in
(6) it reconstructs the columns directly and checks the
full identity against division on the original graphs.
These tests use 964 choices of background, marks and
contacts and 6,224 shifts. They take labelled backgrounds
of orders two through four with both colours nonempty,
all nonempty left contact sets and all even background
mark patterns.
