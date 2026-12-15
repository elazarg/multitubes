# One merge for a whole set of sites

In the [twin inequality](twin-filter.md) a spectral argument
chooses a part of a partition after seeing a graph label.
To prepare the operator from products, we need a choice that
works at every label. We will use a different partition
of the terms. Choose a site and ask whether its part meets
the other sites of interest oddly. Inclusion-exclusion then
has precisely the signs needed for merging.

**Theorem.** Let $L$ be bipartite with at most one right
site of degree above two. There is no bound on the left
degrees. For the zero replica, the following operators
have Pauli product preparations.

* For any nonempty left set $S$, take the contribution of
  partitions putting $S$ in one part, multiplied by
  $-(-1)^{|S|}$.
* For any nonempty even-sized left set $A$, take the
  difference in the sharp factor-two inequality
  $[L](\sinh(2l_A)-2)F_L$.

Consequently we can add two right sites with any common
neighbourhood and prepare the replica with exactly those
two sites marked.

The first conclusion only requires the degree condition
after merging $S$ to one vertex with neighbourhood the
symmetric difference of the old ones. The last conclusion
concerns a specific summand. The [three-site theorem](three-extra.md)
already handles the sum over all mark patterns here.

## From a parity test to joint parts

Use squarefree variables and the zero replica throughout.
Write $H=Z(z/2)^2$, $F=\sum_{T\ {\rm even}}K_T z_T/H$,
where even means that the induced degrees are even, and
$[L]$ extracts full degree. Put $g(C)=[z_C](-\log H)$ and
$l_A=\sum_{C:\,|C\cap A|\ {\rm odd}}g(C)z_C$.
Write $J_S$ for the first operator of the theorem.
We first give an identity valid without degree bounds.

Choose $i\in A$, put $B=L-i$, $M=A-i$ and use a star
for variable sign changes on $M$. On $B$ put
$$
 d=l_M,\qquad s=\sinh(2d),\quad c=\cosh(2d),\quad
 R=e^{2d}=H_B^*/H_B,\qquad r=[z_i](-\log H_L).
$$
Use ambient generators, writing $U=[z_i]F_L=rF_B+K_i G$.
Thus $G$ has denominator $H_B$. We claim
$$
 [L](\sinh(2l_A)-2)F_L
 =\sum_{\varnothing\ne D\subseteq M}2^{|D|}J_{D\cup\{i\}}
       +[B]\big((c-1)U+s(r-r^*)F_B\big).                    \tag{1}
$$
Both scalar multipliers on the right have nonnegative
coefficients and zero constant term. Thus the last two
products require only proper induced subgraphs. As usual,
conditioning on computational bits at omitted sites
dresses the smaller preparations with the ambient generators.

To prove (1), let $T$ be the contribution from partitions
in which the part containing $i$ meets $M$ oddly.
Expanding the odd indicator on $k$ sites as
$(1-(1-2)^k)/2$ shows that the sum in (1) is $-2T$.
Indeed requiring a given nonempty $D$ to be in that
part contributes the sign $(-1)^{|D|}$ after multiplication
by $-2$, exactly the sign of $J_{D\cup\{i\}}$.

Alternatively project the part containing $i$ onto odd
intersection with $M$ before division. In the denominator
this part comes from $-z_i r H_B$ and in the numerator
from $z_i K_i G H_B$. Hence
$$
                  -2T=[B]\big((Rr^*-r)F_B+K_i(RG^*-G)\big).
$$
Since $|M|$ is odd, $[B]RG^*=-[B]R^{-1}G$.
Also $l_A=d+z_i(r+r^*)/2$. The left side of (1) is
therefore $[B]((s-2)U+c(r+r^*)F_B)$. Subtract $-2T$
and use $c+s=R$, $c-s=R^{-1}$ to obtain (1).

## The cost of using a vertex

For a graph with a specified left vertex $f$ write $B$ for
its deletion and $N$ for its neighbourhood. On $B$ put
$r_T=Z_B((-1)^T z/2)/Z_B(z/2)$ and write $+$ for symmetric
difference. Use the columns of the [zero-replica merge](mixed-incidence.md)
in coordinates $W_X=(-1)^{|X|}K_X$. Each column is a product
of two character sums on compatible spaces of left and right
words. Allow either character to be trivial. Write $\le_P$
for comparison in this cone and $\tau_T$ for conjugation
by $Z_T$.

Charge only columns with a word selecting $f$. Their
computational diagonal at bit zero of $f$ is $C$. This
drops the words selecting $f$ and erases $f$ from the
generators of the others. We will use one preparation
at $f$ satisfying, for every right set $T$,
$$
             \tau_N C=C,\qquad
             \tau_T C\le_P [B]r_T r_{N+T}F_B .                \tag{2}
$$
The invariance follows from compatibility. The factor in
this comparison is one. We need every mask, even ones
meeting sites outside $N$.

Here is why (2) suffices for $J_S$. Merge $S$ to $f$
and put $B=L-S$. For $D\subseteq S$ let $P_D$ consist of
the sites of $B$ seeing $D$ oddly. Then $N=P_S$.
Take the charged columns on the merged graph. Average
over $\tau_{P_D}$ for uniform $D\subseteq S$. This
restricts each right space to words seeing every site
of $S$ evenly. Replace the $f$ bit in each left word
by equal bits on $S$, keeping its character in $W$
coordinates. This preserves compatibility and sends
$K_f$ to $-(-1)^{|S|}K_S$.

All words using $f$ were charged. The resulting transverse
terms therefore give exactly the part of $J_S$ selecting
$S$. Indeed the projection imposes the individual parity
conditions on $S$, and on $B$ the merged neighbourhood
already gives the right parities. The diagonal still
needed is the average of
$$
                 [B]r_{P_D} r_{N+P_D} F_B-\tau_{P_D}C .
$$
This follows from the joint formula in the [twin inequality](twin-filter.md)
and each difference is available by (2). Dress these
columns on $S$ by computational conditioning. In particular
the sign in the transverse term works for odd $|S|$ too.
For a singleton the construction returns the ordinary replica.

## Proving the simultaneous comparison

Induct on the number of sites, preparing the zero replica
and proving (2) at any specified left vertex. With no left
sites take the product of $I+K_j$. For isolated $f$ use
$(I+K_f)F_B$ and the comparison
$$
      r_T^2 F_B-\tau_T F_B=r_T^2(F_B-F_B((-1)^T z)).
$$
The right side retains twice the odd coefficients before
scalar multiplication.

If $f$ has just one neighbour $j$, put $D=B-j$ and
$w=r_{N_B(j)}^D$, with superscripts specifying the graph.
The full preparation is
$$
         [B]F_B+[D](I+K_f)w F_D .
$$
Indeed the denominator relative to $H_D$ is
$1-z_f-z_j w$ and the two sites cannot be selected together.
Only the second summand is charged. Take $j\notin T$ by
invariance and put $x=r_T^D$. Deletion gives
$r_T^B r_{T+\{j\}}^B=x^2(1+z_j w)$. Thus the slack in (2)
is the full coefficient on $D$ of
$$
              x^2[z_j]F_B+w x^2(F_D-F_D((-1)^T z)).
$$
Both terms use smaller preparations.

Otherwise some neighbour $i$ of $f$ has degree at most two.
For a right leaf $i$, take the preparation after deleting
$i$ and add $(I+K_i)r_{N-\{i\}} F_{B-i}$ at full degree,
using ratios on $B-i$. Only the old preparation contributes
to the charge. Since $i$ is isolated in $B$, the target in
(2) gains a factor $2+K_i$ upon extraction, which suffices.

For degree two we spell out the changes to the
[zero-replica merge](mixed-incidence.md). Use $a,b$ for the
neighbours of $i$, with $b=f$. In this calculation write
$H$ for the graph deleting $i$, $D=H-\{a,b\}$,
$R=N_H(a)$, $S=N_H(b)$ and
$r=r_R^D$, $s=r_S^D$, $P=K_i$. Merge $a,b$ in $H$ to
one site with neighbourhood $R+S$. Write $C_*$ for its
charged diagonal and $E$ for the uncharged columns.
All formulas below use full degree on $D$.

Take twice the preparation of $H$ at $b$. Lift the charged
columns of the merged site by copying its bit to both
$a,b$ and appending $|Y\cap R|\bmod 2$ at $i$ to each
right word $Y$, preserving characters. Add
$$
       (I-P)E/2+(I+P)(3rsF_D-\tau_R C_*)/2 .
$$
The second difference is available by (2) and the
nonnegative term $2rsF_D$. This is the same coefficient
identity as in the earlier merge. The required remaining
diagonals on $P=-1,+1$ are $r_{R+S}^D F_D,3rsF_D$,
and the lift contributes $C_*,\tau_R C_*$ respectively.
Only the lift contributes the remaining words selecting
$a,b$. Neither added term is charged at $b$. Allowing
trivial characters lets us include all columns omitting
the merged site in $E$.

For clarity, take $i\in T$ by invariance, put $J=T-\{i\}$,
$Q=J+S$ and on $D$ put
$$
    X=r_J r_Q,\qquad Y=r_{J+R}r_Q,\qquad Z'=r_J r_{Q+R}.
$$
Twice the old charge uses twice (2) on $H$ at $b$ with
mask $J$. The shifted lift costs at most
$((I-P)Y+(I+P)Z')F_D/2$ by (2) at the merged site
with masks $J+R,J$. Subtracting these bounds from the
target leaves
$$
                     (I+P)(2Xr-Z')F_D .
$$
This is the diagonal calculation of the earlier merge with
factor one throughout. It is available since $Z'\le Xr$
by the signed logarithm. Deletion and merging preserve
the degree hypothesis, closing the induction.

Finally add the two marked twins. Terms putting them
in separate parts vanish by the separate-part formula,
since each side then has an odd number of marks.
At odd common degree use the [twin inequality](twin-filter.md)
directly. At positive even degree its required payment
is the sharp difference plus the interior zero replica.
At degree zero the marked replica vanishes. This proves
the last assertion.

An [eight-cycle obstruction](grouped-neighbours.md)
rules out a general extension of the first conclusion to
independent sets meeting both colours. The joint operator
can then be entangled even though every partial transpose
fixes it.

## Formalization

Written proof without Lean formalization. Run
`python3 -B joint_merge_check.py` with assertions enabled.
The [construction](joint_merge.py) uses rational weights.
The [checker](joint_merge_check.py) verifies character signs,
local commutation and all coefficients independently by
division. It tests all qualifying orientations of the
two-connected bipartite representatives through nine
vertices, counting both colours, and a four-cycle of
pairs with one site touching all four terminals. It
checks 514 joint operators and 232 sharp differences,
with 34,721 and 16,334 weighted columns respectively.
