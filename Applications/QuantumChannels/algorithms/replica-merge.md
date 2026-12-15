# Every pattern on an incidence graph with one extra site

A mark fixes the transverse axis at a qubit. In a product
preparation of a [replica](replica.md) we may use $Y$ there
and $X$ at unmarked sites. The computational axis $Z$ remains
available everywhere. What happens if we insist on these
choices before we start merging sites?

**Theorem.** Insert a qubit in each edge of a loopless
multigraph and add one more qubit adjacent to any subset
of the original vertices. Every replica on every induced
subgraph has a Pauli product preparation with the prescribed
axes. More generally, allow any bipartite graph with at
most one right site of degree above two. At any specified
left site one preparation satisfies the simultaneous
comparison (1) below, with factor one.

The [ordinary incidence theorem](incidence-split.md)
prepares the sum over all patterns. The [joint merge](joint-merge.md)
achieves the comparison on the zero pattern. Here a marked
site of degree two uses one of its neighbours, while an
unmarked site uses both or neither. The same bound pays
for both choices. In particular neither colour has any
restriction on its marks.

## The comparison and its sum

Write $m$ for the set of marks, using binary addition on
sets and bits. In squarefree variables put
$$
 H_m=Z(z/2)Z_m(z/2),\qquad
 F_m=\frac{\sum_{S\ {\rm allowed}}K_S z_S}{H_m},
 \qquad r_T=Z_T(z/2)/Z(z/2).
$$
Here $Z_T$ reverses variable signs on $T$ in the signed
partition sum $Z$, and allowed means that each selected
site has induced degree of parity its mark bit. Use $F_G$
when the pattern on a graph is understood. Write $[G]$
for full extraction and $[z_i]$ for one variable. Use
ambient generators in smaller graphs, conditioning on
the omitted computational bits. In particular every
coefficient of $F_G$ on a set meeting $m$ oddly vanishes.
We need only treat even $|m|$.

A column is a character sum on a binary space of stabilizer
words using common local axes as above. It is a positive
multiple of a projector diagonal in a product basis.
Use $\le_P$ for the cone of these columns. At a left site
$b$ charge the columns containing a word selecting $b$.
Write $C$ for their total computational diagonal at bit
zero of $b$, with $b$ removed. Put $L=G-b$, $N=N_G(b)$
and let $\tau_T$ conjugate by the Pauli $Z$ string on $T$.
Our bound is
$$
     \tau_N C=C,\qquad
     \tau_T C\le_P [L] r_T^L r_{N+T}^L F_L
                 \quad\text{for every right set }T.           \tag{1}
$$
The first identity holds because every word omitting $b$
in a charged column must act trivially there.

There is no mark dependence in the scalar ratios in (1).
For $T=\varnothing$ the right side is the whole diagonal.
Indeed $[z_b](-\log H_m)$ is $r_N^L$ restricted to supports
whose mark parity is the bit at $b$, by the logarithm of
the replica. The other supports cannot contribute at full
degree because $F_L$ has even mark parity.

Summing (1) over all even patterns gives exactly the
[ordinary comparison](incidence-split.md), with $z$ in
place of $z/2$ in both ratios and the ordinary squarefree
quotient in place of $F_L$. On a support $U$ supplied by
the ratios, the $2^{|U|}$ free mark choices cancel their
scaling. The marks on $L-U$ sum the replicas to the ordinary
operator there, and the bit at $b$ is forced. The left
sides are the costs of the combined preparation. Thus a
proof of (1) on all graphs would also give the full
squarefree theorem and settle the independent-noise question.

## The two neighbours

Induct on the order, proving existence and (1) together.
We first treat a right neighbour $i$ of $b$ with exactly
two neighbours $a,b$. Put
$$
 H=G-i,\quad B=H-\{a,b\},\quad R=N_H(a),\quad S=N_H(b),
 \quad P=K_i,\quad U=K_a,\quad V=K_b .
$$
Write $\alpha,\beta$ for the mark bits at $a,b$.
On $B$ use $F=F_B$. For a scalar $w$ let $w_e$ retain
supports of mark parity $e$ in $B$. Put
$$
 r=(r_R)_\alpha,\quad r'=(r_R)_{1+\alpha},\quad
 s=(r_S)_\beta,\quad s'=(r_S)_{1+\beta}.
$$
In particular $r+r'=r_R$. A one-site addition to $B$
has the form
$$
        [z_a]F_{B+a}=rF+U A,\qquad [z_b]F_{B+b}=sF+V D .
$$
This defines $A,D$. Use $A',D'$ for the corresponding
series after toggling the added site's mark. In the
formulas below we extract full degree on $B$ after all
scalar multiplications.

Suppose first that $i$ is unmarked. Relative to $H_m$ on
$B$ the denominator on $G$ is
$$
 1-z_a r-z_b s+z_a z_b t-z_i(1+z_a z_b u),\qquad
 t+u=(r_{R+S})_{\alpha+\beta},\quad
 t-u=2rs-(r_R r_S)_{\alpha+\beta}.                           \tag{2}
$$
For verification write $w^*$ for sign changes at the
marks of $B$. Deletion in the two factors of $H_m$ gives
$$
 4t=r_{R+S}+(-1)^{\alpha+\beta}r_{R+S}^*
             +(-1)^\alpha r_R^* r_S+(-1)^\beta r_R r_S^* .
$$
For $4u$ the two mixed terms change sign. Selecting $i$
with just one neighbour is forbidden. This proves (2).

Put $k=2rs-t$. Write $G_0,G_1$ for the numerator sums on
$B$, divided by its denominator, allowed with $a,b$ both
selected and $i$ respectively absent or present. Thus the
parities on $R,S$ are $\alpha,\beta$ or their two opposites.
Inverting (2) gives
$$
 \begin{aligned}
 [z_a z_b]F_H &= kF+sUA+rVD+UVG_0,\\
 [z_i z_a z_b]F_G-2[z_a z_b]F_H
    &=(2rs+u+kP)F+UV(-G_0+P G_1).
 \end{aligned}                                               \tag{3}
$$
Use twice the preparation on $H$ at $b$.

Merge $a,b$ in $H$ to $f$ with neighbourhood $R+S$ and
mark $\alpha+\beta$. On the merged graph the transverse
term is $K_f(G_0+G_1)$. Indeed the parity on $R+S$ fixes
the sum of the two parities, and the conditions at all
other selected sites agree. Call the charged diagonal
$C_*$ and the uncharged sum $E$.

In each charged column replace the bit $x$ of $f$ by
equal bits $x$ at $a,b$. For a word with remaining
selection $Y$ append at $i$ the bit
$$
               e=|Y\cap R|+\alpha x\pmod 2
$$
and multiply the sign by $(-1)^{x+e}$. Both rules are
linear on bits, so characters are preserved by this
injective map. Since $|Y\cap(R+S)|=(\alpha+\beta)x$
modulo two, the new bit yields the prescribed parities
at both $a,b$ when selected and identity there otherwise.
The site $i$ uses only $X$ or identity. This gives the
transverse terms of (3).

In the sectors $P=-1,+1$ the lift uses $C_*,\tau_R C_*$
respectively. By (2) the required diagonals in (3) are
$(t+u)F$ and $(2rs+(r_Rr_S)_{\alpha+\beta})F$.
The parity restriction on the second product drops at
full degree. Complete the lift by adding
$$
      \frac{I-P}{2}E+
      \frac{I+P}{2}\big((2rs+r_R r_S)F-\tau_R C_*\big).
$$
The second difference is available by (1) at $f$. Neither
addition is charged at $b$.

## The same pair with a marked middle site

When $i$ is marked it must select exactly one neighbour
whenever selected. In (2) replace the entire term involving
$z_i$ by $-z_i(z_a r'+z_b s')$. The terms with $z_i$ in
the numerator relative to the same denominator on $B$
are $z_i(z_a P U A'+z_b P V D')$. Consequently
$$
 \begin{aligned}
 [z_i z_a z_b]F_G
     ={}& r'(sF+VD)+r(s'F+PV D')\\
        &+s'(rF+UA)+s(r'F+PU A').
 \end{aligned}                                               \tag{4}
$$
All four terms come from one-site additions. To get the
second term, for instance, toggle the mark on $b$ and
copy its selection bit to $i$. This changes $V$ to $PV$
with the new axes at $b,i$. Words omitting $b$ still use
only $Z$ or identity there if the column never selects it,
and identity otherwise. The fourth term works the same way.
Only the first two terms can be charged at $b$.

## Paying for the next merge

By invariance take $T=\{i\}+J$ in (1). Set $Q=J+S$ and
on $B$ put
$$
 X=r_J r_Q,\qquad Y=r_{J+R}r_Q,\qquad Z'=r_J r_{Q+R},
 \qquad W=Xr_R-(Y+Z')/2 .
$$
In particular $Z'\le Xr_R$ by the signed logarithm.
The two scalar ratios in (1) on $L$ have product
$$
 X+z_a W+z_i X+z_i z_a(2Xr_R-Z').                            \tag{5}
$$
This follows by deletion of the leaf $i$ at $a$ in $L$.
The scalar series here use no marks.

For unmarked $i$, $F_L$ is
$$
 F+z_a(rF+UA)+z_i(I+P)F+
 z_i z_a\big((2r+rP)F+UA\big).
$$
The twice-used preparation on $H$ costs at most
$2(WF+X(rF+UA))$ after shifting. The charged lift has
cost at most
$$
              \big((I-P)Y+(I+P)Z'\big)F/2
$$
by (1) at $f$ for $J+R,J$ respectively. The shift at $i$
swaps the two sectors. Here $P,U$ are read with $b$
erased. Subtracting both bounds from the $z_i z_a$
coefficient of (5) times $F_L$ leaves
$$
                    (I+P)(Xr+Xr_R-Z')F .
$$
This has a preparation by induction. The two occurrences
of $r$ and $r_R$ have different origins. The first comes
from the marked replica, the second from the scalar ratios.

For marked $i$ the shifted charges in (4) cost together
at most $(r'+r)XF$. In each application of (1) on $B+b$
the mark parity is forced by the support of the outside
factor $r'$ or $r$. Now $[z_i]F_L$ with $a$ absent vanishes.
Subtracting the bound from (5) times $F_L$ at $z_i z_a$
leaves
$$
         X[z_i z_a]F_L+X[z_a]F_{B+a}+(Xr_R-Z')F .
$$
All three terms are available. This proves the comparison
in both cases.

## Leaves and the remaining obstacle

If $i$ is a right leaf at $b$, remove it. For marked $i$
toggle the mark at $b$ and copy its selection bit to $i$,
as in (4). The cost is unchanged. For unmarked $i$ take
the old preparation and add $(I+P)$ times the diagonal
of the old preparation at $b$, with $b$ erased. Indeed
relative to the denominator on $G-\{i,b\}$ the two-site
denominator is $1-z_i-z_b s$, where $s$ is the restricted
ratio at $b$. The added term is uncharged. In $L$ the
site $i$ is isolated. Upon extraction, the target in (1)
therefore gains a factor one for marked $i$, or $2I+P$
for unmarked $i$. Both suffice.

If $b$ is isolated, the replica vanishes for marked $b$.
Otherwise use $(I+K_b)F_L$. On any smaller graph and
any mask $J$ we have
$$
                        \tau_J F\le_P r_J^2 F .              \tag{6}
$$
Indeed $\tau_J F=(H_m((-1)^J z)/H_m)F((-1)^J z)$.
The ratio has nonnegative logarithm supported on sets
meeting the marks evenly and $J$ oddly. Dropping the
mark condition gives the logarithm of $r_J^2$. Removing
variable signs from the last factor uses the smaller
preparations coefficientwise. This proves (6) and the
isolated case.

Finally let $b$ itself be a leaf at $j$. Put $B=L-j$,
$w=r_{N_L(j)}^B$, and let $w_e$ select mark parity $e$
on $B$. Write $\gamma,\beta$ for the bits at $j,b$.
If $b$ is unmarked take $[z_j]F_L$ and add
$(I+K_b)w_\gamma F_B$ as above. If $b$ is marked use
the preparation of $L$ with the mark at $j$ toggled and
copy its bit to $b$. In both cases the charged cost
is at most $w_{\gamma+\beta} F_B$ at full degree,
with identity at $j$. In the second case only columns
selecting $j$ can contribute. By invariance take
$j\notin T$. The two ratios on $L$ multiply to
$(r_T^B)^2(1+z_j w)$. The target thus contains
$(r_T^B)^2 w F_B$, which suffices by (6), and the
remaining term uses the original pattern on $L$.

With no left sites the graph is edgeless and the
claim follows by taking single-site factors. Otherwise,
if $b$ has degree at least two it has a neighbour of
degree at most two by hypothesis. Deletions and merging
preserve the degree hypothesis. This closes the induction.

The local steps impose no other degree bounds. On unrestricted
graphs a smallest failure of preparation for a replica,
assuming (1) at every smaller order, would have minimum
degree at least three. A smallest failure of (1) itself
must have a specified site of degree at least two whose
neighbours all have degree at least three. These are
conditions on this method. Failure of a single comparison
would leave open the separability of the sum.

## Choosing the marked middle site itself

There is one more way to use (4). Suppose the root of
the requested comparison is the marked site $i$ itself.
Exchange the colour names so that $a,b$ are now on the
right. Their degrees can be arbitrary. Assuming only
preparations of the smaller replicas, (4) gives a
preparation satisfying (1) at $i$. Thus a degree-two
root in a smallest failure of (1) must be unmarked.

Only the terms involving $P$ in (4) can be charged.
In the term with $PU$, the charge at $i$ is precisely
the cost of the columns selecting $a$ in the preparation
with its mark toggled, multiplied by $s$. That cost before
multiplication is bounded by the entire diagonal $r'F$.
The same argument with $PV$ gives $rs'F$. Neither cost
selects $a$ or $b$ after erasing $i$. For any shift
$T$ put $J=T\cap B$ and $x=r_J^B$. By (6) the shifted
charge is at most
$$
           x^2(sr'+rs')F\le_P x^2 r_R r_S F .
$$
It suffices to cover this from the term using both $a,b$
in the scalar part of the target on $H=G-i$. All other
terms are already available by induction.

Indeed put $d=r_R r_S$, $c=r_{R+S}$ on $B$ and let a
star reverse the variable signs on $J$. Deletion
of $a,b$ gives
$$
 [z_a z_b]r_T^H r_{T+\{a,b\}}^H-x^2 d
   =\frac{x^2}{2}\big((d-c)-\epsilon(d-c)^*\big),
 \qquad \epsilon=(-1)^{|T\cap\{a,b\}|}.                    \tag{7}
$$
The denominator relative to $Z_B(z/2)^2$ has inverse
coefficient $(3d-c)/2$. The two numerator factors together
have zero linear terms in $a,b$ and mixed coefficient
$\epsilon x^2(c-d)^*/2$ relative to the same
denominator. This proves (7). Its right side is nonnegative
since $d\ge c$ by the signed logarithm.

The [sharp sign comparison](marked-joint.md) treats the
case of an unmarked root with two marked twin neighbours.

The [neighbour split](neighbour-sectors.md) reduces
a root of arbitrary degree to smaller comparisons on
the zero pattern when toggling its neighbours leaves at
most one mark per component of the deletion.

## Formalization

Written proof without Lean formalization. Run
`python3 -B replica_merge_check.py` with assertions enabled.
The [construction](replica_merge.py) gives rational columns.
The [checker](replica_merge_check.py) tests their characters,
axes and coefficients by direct convolution for every even
mark pattern, left root and right mask on the qualifying
orientations of the two-connected bipartite representatives
through order seven. For the first root it also checks both
sums over all even patterns. A nine-site example uses the
pairs of a four-cycle and one site adjacent to all four
terminals, with four patterns. We also include all 143
qualifying labelled graphs with colour sizes $(2,2)$,
$(2,3)$ and $(3,2)$ to exercise the leaf and isolated-site
cases. Together these tests check
6,560 preparations and 47,808 comparisons.
The checker also verifies the scalar lower bound in (7)
in 9,224 cases, taking all degree-two roots on the same
block list through order eight and both split types with
every background mask.
