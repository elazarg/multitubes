# Splitting one generator into two in the zero replica

A binary incidence matrix can have large kernels on both
sides. Here is a family for which we can coordinate them
without listing all possible kernels. Insert a site into
each edge of an arbitrary loopless multigraph. Add two
more sites, each joined to any subset of the original
vertices. The subsets may overlap.

**Theorem.** The [mixed criterion](mixed-colours.md) holds
for the zero replica on every bipartite graph with at most
two right vertices of degree above two. The left degrees
are unrestricted.

The earlier [incidence construction](incidence-split.md)
and its extension to [three exceptional sites](three-extra.md)
prepare the sum over all patterns. Here we isolate one
pattern and require nontrivial characters on both active
colours. We give a recursive construction. Its main step
applies at any degree-two site in any bipartite graph.

## Which columns to charge

Write $W_S=(-1)^{|S|}K_S$ and add sets by symmetric
difference. A column is the product of two character sums
in these coordinates, one on a left space and one on a
right space. Require the spaces to be compatible as in the
mixed criterion. Each right word sees every active left
site evenly and conversely. Call a column admissible if
the character of each nonzero space is nontrivial.
A zero space contributes the identity. Each character sum is
a positive multiple of a projector, diagonal in a common
product basis with the other sum. Admissible columns
suffice since those using both colours give precisely the
required mixed entries. For comparisons use the larger
cone $\mathcal L$ dropping just the nontriviality condition
on the right. It is preserved by $\tau_T$, conjugation by
$Z_T$ for any right set $T$.

Work in squarefree variables. For $Z$ the signed partition
sum and $Z_T$ its sign reversal on $T$, put
$$
 r_T=Z_T(z/2)/Z(z/2),\qquad
 F=\frac{\sum_{S\ {\rm even}}K_S z_S}{Z(z/2)^2}.
$$
Even means all induced degrees even. Write a graph subscript
on $F$ or superscript on $r$ when needed. The full coefficient
of $F$ is $R_0$. Its lower coefficients use the corresponding
induced graphs. We always embed these using the ambient
generators. Write $\partial T$ for the sites seeing $T$ oddly. The words still have common local axes, since
only computational letters are added on omitted sites.
We use $r_T\ge1$ and $r_{T+D}\le r_T r_D$ coefficientwise,
both immediate from the signed logarithm.

Mark a left vertex $b$ and write $L=G-b$, $N=N_G(b)$.
Take a preparation by admissible columns. Charge a column
if some word selects $b$ **or if its right space is zero**.
Its cost is its diagonal at computational bit zero of $b$.
This drops the words selecting $b$ and uses the generators
of $L$ for the rest. Let $C$ be the sum of these costs,
including the column weights. Then $\tau_N C=C$ by
compatibility. The diagonal of the entire coefficient
of $z_b$ in $F_G$ is $r_N F_L$, by deletion.

We prove for one preparation at each mark, simultaneously
for all indicated right masks $T$, that
$$
       \tau_T C\ \le_{\mathcal L}\ 3 r_T^L r_D^L F_L,
                 \qquad D=T+N .                              \tag{1}
$$
Both sides use full degree on $L$. The inequality means
the difference belongs to $\mathcal L$. We need it when
at most two right sites $j$ have
$$
    \deg_L j+{\bf1}_{j\in T}+{\bf1}_{j\in D}>2.               \tag{2}
$$
This is the degree after replacing $b$ by two vertices
with neighbourhoods $T,D$. The masks can be interchanged.
Charging the one-colour columns at the outset will prevent
a trivial right character from appearing in a mixed column.

## The merge

Let a right site $i$ have neighbours $a,b$. Set $H=G-i$,
$B=H-\{a,b\}$ and $R=N_H(a), S=N_H(b)$.
Merge $a,b$ to a left site $f$ with neighbourhood
$\Delta=R+S$ in $B$, giving a graph $M$. On $B$ put
$$
        r=r_R,\quad s=r_S,\quad c=r_\Delta,\quad F=F_B,
        \qquad P=K_i,\quad U=K_a,\quad V=K_b .
$$
The last three generators belong to $G$.

We first prepare $G$ from $H$ and the bound (1) on $M$
at $f$ for the split $R,S$. This split satisfies (2)
whenever $H$ has at most two large right sites. Write
$C_*$ for the charged diagonal on $M$ and $E$ for the
uncharged columns there, so $C_*+E=cF$. Here and below
we extract the full degree on the background after all
scalar multiplications.

Take twice the preparation of $H$. For the rest proceed
as follows.

* In every column using $f$, replace its bit in a left
  word by two equal bits at $a,b$. Extend each right word
  $Y$ by the bit $|Y\cap R|\bmod 2$ at $i$. Keep both
  characters in $W$ coordinates.
* Keep each charged column omitting $f$ unchanged.
* Use $(1-P)E/2$ and
  $(1+P)(3rsF-\tau_R C_*)/2$.

The maps on words are injective. In the first step
$Y$ meets $R,S$ with the same parity, so the new bit
makes both incidences even. Conversely a left word
has unchanged parity at every old right site and even
parity at $i$. In the second step the right space is
zero. In the third step $1-P=1+W_i$ extends an already
nontrivial right character. The factor $1+P=1-W_i$
makes the right character nontrivial on every column
of the difference, which belongs to $\mathcal L$ by (1).
All added products are compatible since neither $a$ nor
$b$ occurs in those columns.

## Checking the coefficients

Write $F_A$ here for the series on $B$ with the same
denominator as $F$ and numerator selections $T$ satisfying
$T\cap\partial T=T\cap A$. Thus $F_\varnothing=F$.
Selections of $F_\Delta$ meet $R,S$ with equal parity,
by the degree sum. Separate them as $F_{00},F_{11}$
by these two parities. Put $q=(3rs-c)/2$. Then
$$
 \begin{aligned}
 [z_a z_b]F_H&=qF+sUF_R+rVF_S+UV F_{00},\\
 [z_i z_a z_b]F_G
    &=\big((9rs-c)/2+qP\big)F+2sUF_R+2rVF_S\\
    &\qquad +UV(F_{00}+P F_{11}).
 \end{aligned}                                                \tag{3}
$$
Indeed after dividing by $Z_B(z/2)^2$ the denominator
on $G$ is
$$
 1-z_a r-z_b s+z_a z_b(rs+c)/2
                -z_i(1+z_a z_b(c-rs)/2).
$$
Invert and select the even terms. Selecting $i$ requires
both neighbours or neither. Selecting both neighbours
requires parity zero at both for $i$ absent and parity
one for $i$ present.

After subtracting twice the first line, the required
diagonal in the sectors $P=-1,+1$ is $cF,3rsF$ respectively.
The first two steps put $C_*$ on the negative sector
and $\tau_R C_*$ on the positive one, since $W_i=-P$.
The last step fills the two differences. The part selecting
$f$ in $[z_f]F_M$ is $K_f F_\Delta$. The word map takes
$K_f$ to $-UV$ and inserts $-P$ on the odd part. This
gives $UV(-F_{00}+P F_{11})$ as required.

## Paying for the next merge

We verify (1) at $b$ in this same preparation. Choose the
order of the masks so $T=\{i\}+J$, $D=J+S$. Put
$$
 X=r_J r_D,\qquad Y=r_{J+R}r_D,\qquad Z'=r_J r_{D+R}
$$
on $B$. In particular $Z'\le Xr$. The part from twice
$H$ costs at most twice the bound at $b$ there, with masks
$J,D$. The first two steps of the lift together cost
$$
       \frac{1-P}{2}\tau_{J+R}C_*
       +\frac{1+P}{2}\tau_J C_*                              \tag{4}
$$
after the shift. Indeed the shift at $i$ swaps the two
sectors. The unchanged charged columns are invariant under
all right shifts. Neither term of the third step is charged.
Here $P$ and $U$ are read on $L$, after setting the bit of
$b$ to zero.

By (1) on $M$, replace the shifted costs in (4) by $3YF$
and $3Z'F$, using the splits $(J+R,D)$ and $(J,D+R)$.
These splits satisfy (2). Each site in $R$ lost one
neighbour on deleting $a$ and gains at most one incidence
on changing one mask. The bound on $H$ just drops $i$.
Multiplication by either sector projector preserves
$\mathcal L$ here.

For the calculation divide all bounds by three.
Twice the bound from $H$ is
$$
             (4Xr-Y-Z')F+2XU F_R .
$$
The target $r_T^L r_D^L F_L$ at full degree in $i,a$ is
$$
    \big(6Xr-Y/2-3Z'/2+(2Xr-Y/2-Z'/2)P\big)F+2XU F_R .
$$
For example, with $u=z_i,t=z_a$ the three factors are
$$
\begin{aligned}
 r_T^L&=r_J+t(r_J r-r_{J+R})/2+u r_J+ut r_J r,\\
 r_D^L&=r_D+t(r_D r-r_{D+R})/2+ut(r_D r-r_{D+R})/2,\\
 F_L&=F+t(rF+U F_R)+u(1+P)F
                      +ut\big((2r+rP)F+U F_R\big).
\end{aligned}
$$
Subtracting both bounds leaves exactly
$$
                   (1+P)(2Xr-Z')F.                           \tag{5}
$$
Its scalar multiplier is nonnegative since $r_{D+R}\le r_D r_R$,
and $F$ uses smaller graphs. This proves the comparison for every requested
mask without changing the preparation.

## Leaves and the start of induction

For a right leaf $i$ at $b$, use $H=G-i$, $B=H-b$,
$S=N_H(b)$ and $s=r_S^B$. Take the preparation on $H$
and add $(1+K_i)sF_B$. Indeed relative to $Z_B(z/2)^2$
the denominator is $1-z_b s-z_i$. The leaf and its
neighbour cannot both be selected. Only the original preparation contributes
to the charge. For $T=\{i\}+J$, deleting the isolated
$i$ from $L$ multiplies the smaller target by $2+K_i$
when taking its coefficient. This covers the old bound
and leaves its product with $1+K_i$. An isolated site
simply gives a factor $1+K_i$. The preparation formulas
also apply with colours exchanged.

Induct on the graph order. The merge and leaf arguments
give a preparation and the bound at each left site with
a right neighbour of degree at most two. If no such site
exists, discard isolates. At most two right sites remain.
Remove left leaves as above. On a remaining complete
bipartite graph with two right sites, every mixed even
selection uses both right sites and an even number of
left sites. Its entry is positive and can be supplied
alone by the negative character on each of the two
individual words. The one-colour completion gives a
preparation. This proves existence in every case.

It remains to prove (1) at marks having only large neighbours,
including the case of no neighbours. Use any admissible
preparation just obtained. The uncharged columns remain
in $\mathcal L$ after a right shift. Therefore
$$
      \tau_T C\le_{\mathcal L} r_N\tau_T F_L
        =r_N r_T^2 F_L((-1)^T z)
        \le_{\mathcal L} r_N r_T^2 F_L .
$$
The last inequality uses smaller preparations coefficientwise.
It suffices to show $r_N r_T^2\le 3r_T r_D$ in one order
of the masks. If $N$ is empty the comparison is immediate.
For every other mark here $|N|\le 2$ by the degree hypothesis.

For $N=\{j\}$ take $j\notin T$. On $L-j$ put $h=r_T$,
$w=r_{N_L(j)}$ and $p=r_{T+N_L(j)}$. With $t=z_j$,
$$
  r_N=1+tw,\qquad r_T^L=h+t(hw-p)/2,\qquad
  r_D^L=h+t(hw+p)/2 .
$$
The two linear coefficients in the comparison are
$2h^2w-hp$ and $3h^2w$.

For $|N|=2$ every common site of $T,D$ is isolated in
$L$ by (2), since the two neighbours already use both
exceptions. Such sites supply the same factors on both
sides. After dropping them $T,D$ partition $N$. Take
$T$ empty or a singleton. The empty case is immediate.
For $T=\{j\}$ use the preceding notation on $L-j$
with $h=r_D$ and $p=r_{D+N_L(j)}$. Now
$$
  r_T^L=1+tw,\qquad r_N^L=h+t(hw+p)/2,\qquad
  r_D^L=h+t(hw-p)/2 .
$$
The two linear coefficients are $(5hw+p)/2$ and
$3(3hw-p)/2$. The comparison follows from $p\le hw$.
This closes the induction.

## What would suffice on arbitrary graphs

The merge identity, the charge calculation and the leaf
step did not bound degrees away from the eliminated site. One can ask for (1)
for all masks on every bipartite graph, omitting (2)
altogether. A smallest failure with no admissible
preparation would have minimum degree at least three.
If an admissible preparation exists, a failing mark
must have only neighbours of degree at least three and
at least two of them. With two or three neighbours the
last singleton calculation works for every split with
no nonisolated common site. Thus only splits with a common contact of positive
remaining degree can fail at such a mark.

Even a solution of this stronger comparison everywhere
would settle just the zero replica. Other patterns still
enter the unrestricted independent-noise conjecture.

The [common contact comparison](mixed-diagonal.md) shows
why the full diagonal can cost more than three at such a
split and computes the charged cost on every right label.

## Formalization

Written proof without Lean formalization. The
[construction](mixed_incidence.py) returns explicit signed
subgroups with rational weights. Run
`python3 -B mixed_incidence_check.py` with assertions enabled.
The [checker](mixed_incidence_check.py) reconstructs the
operators and the differences in (1) by direct convolution.
It tests each choice of left mark on the qualifying orientations
of all two-connected bipartite representatives through order
eight, counting both choices of colour even when isomorphic.
It also tests a nine-site example with two overlapping
exceptional neighbourhoods. Together these tests verify
15,961 weighted columns in the preparations and 2,680
comparisons, including all character and compatibility conditions.
