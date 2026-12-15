# Copying a terminal even when it meets a repeated site

Start with the incidence graph of a loopless multigraph. The old
vertices are terminals. On the other side call the sites representing
edges **ordinary**, allowing also leaves and isolates. Choose arbitrary
sets $A,D,H$ of terminals and add exceptional sites according to
either list, with omissions allowed.

1. One $A$, one $D$ and arbitrarily many $A\triangle D$.
2. One each of $A,D,A\triangle D,H$.

**Theorem.** Replace any one terminal $f$ by arbitrarily many
independent copies, each with all its old neighbours. Every induced
subgraph of the resulting graph has a [squarefree Pauli certificate](squarefree.md).
This covers the whole squarefree simplex of correlated phase errors,
including its vertices. In particular the colour partial transpose
decides full separability for independent dephasing, with the usual
[local conclusion](local-separability.md) at a positive singular
threshold on a connected graph with an edge.

For example, take all pairs on $n$ terminals, add a site joined to
every terminal, and duplicate both that site and a terminal as often
as desired. One may also add a partition of the original terminals
as two more neighbourhoods. The binary rank can grow with $n$ and
both copied classes can be arbitrarily large.

The [restricted masks](incidence-masks.md) certify the graph before
copying $f$. The [earlier copying theorem](copy-branches.md) gives
the independent-noise implication. Here the extra issue is the
coefficient selecting all copies when their number is even.
A degree-two neighbour permits us to pay for it despite having
only the factor-two estimate at the merged terminal.

## What the even case needs

Use squarefree formal variables, the [terminal notation](terminal-copies.md)
and the coefficientwise Pauli product order $\ge_P$. Write $L=G-f$,
$N=N_G(f)$, $T=Z_N$ for the Pauli string, $R=R_N^L$ for the sign
ratio, $F=F_L$ for the graph quotient and $F_0=F|_{z_N=0}$.
Write $F=E+D$ for the even and odd parts under conjugation by $T$,
using $D$ henceforth for the odd operator. In a preparation of
$$
       [z_f]F_G=(R+X_fT)(E+Z_fD)
$$
write $P_X,P_Y,P_Z$ for the identity coefficients of its axis
groups at $f$. Let $B_Z=P_Z+RD$ be the bit-zero diagonal of
just the computational group. We choose the preparation so that
$$
  RP_X\ge_P E,\qquad 2R(B_Z+F_0)\ge_P F .                     \tag{1}
$$
At every monomial involving at least one ordinary neighbour of
$f$ we will also have
$$
                       2R B_Z\ge_P F .                         \tag{2}
$$
The same requirements apply on bit one, conjugated by $T$.
All axes can be symmetrized by averaging with $K_f$.

The distinction matters. The first inequality suffices for
[odd counts](squarefree-twins.md#separating-the-copies). At an
even count pair the full selection of copies with one selection
omitting two. The two odd signals have magnitudes $D$ and
$(2R^2-1)D$, up to Pauli strings and signs. The identity
coefficients available to them sum to $2RP_Z$. At the **target
monomial** use $E$ for the first and $2RP_Z-E$ for the second.
They dominate both signs of the signals by positivity of $E\pm D$
and (2), since
$$
  2RP_Z-E\pm(2R^2-1)D=2R(P_Z\pm RD)-(E\pm D).
$$
This is the [paired construction](terminal-copies.md#even-numbers-of-copies).
Only this pair needs (2). Its multipliers have already been
extracted, so (2) is needed only at the target monomial. Every
other cost and the residual joint $X$ diagonal use just the
one-copy preparations and the first inequality of (1).

To check an induced subgraph, restrict it to one surviving copy
of $f$ and use full degree on $L$. If there is no ordinary
neighbour left at $f$, duplicating $f$ simply repeats a row on
the exceptional sites. All ordinary sites still have degree at
most two, and the exceptional rows still satisfy the original
relation. Thus the restricted-mask theorem itself applies to the
expanded graph. If no copy survives, use deletion. This is why
the weaker second inequality in (1) is enough for induction.

## The estimate without ordinary neighbours

We need the following bound in any certified graph when $f$ has
at most three neighbours or at most two neighbour types,
$$
                            F\le_P 2R F_0 .                    \tag{3}
$$
For three neighbours put $c=Z_{L-N}/Z_L$. The
[sign average](joint-substitution.md#two-bounds-from-one-calculation)
gives $F\le_P c^2 F_0$. Let $r_J$ be the sign ratio on $L-N$
for the symmetric difference of the contact sets of $J\subseteq N$.
By $c^{-1}=\sum_J(-1)^{|J|}r_J z_J$, the coefficients of
$2R-c^2$ on zero, one, two and three neighbours are respectively
$$
 1,\qquad 2r_1,\qquad 2(r_1r_2+r_{12}),\qquad
 2(r_1r_{23}+r_2r_{13}+r_3r_{12}+r_{123}).
$$

For two types use the [even group estimate](type-payments.md#a-sharper-cost-for-an-even-group).
Number the types by $I$, put $h_i$ equal to the sum of their site
variables and set $x_i=\tanh h_i$. Write $r_J$ now for the ratios
on representatives and
$$
 Q=\sum_J(-1)^{|J|}r_J x_J,\quad M=1/Q,\quad c_J=[x_J]M.
$$
We have $R=M Q(-x)$. In (2) of that proof take all selections
and immediately replace each correction $\delta_i$ by
$r_i\sinh(h_i)/4$ under the common factor $c$. This gives
$$
 F\le_P M\sum_{O\subseteq I} c_O x_O
                  \prod_{j\notin O}(1+r_j x_j/4)F_0 .
$$
Subtract the scalar from $2R$. The squarefree coefficients in
$x$ are $1$, $7r_i/4$ and $15r_1r_2/16+2r_{12}$. The numerator
over $Q$ is multiaffine, so the
[change of variables](type-payments.md#splitting-the-cost)
$u_i=e^{2h_i}-1$ gives nonnegative coefficients at all orders
in $h$. This proves (3).

If $f$ has no ordinary neighbours, the first list gives at most
two types. The two singleton bits and their sum cannot all be
one on a row. In the second list at most three bits are one.
Thus (3) gives the second inequality of (1) without using $B_Z$.
For the first inequality use the [three-type bound](type-payments.md).
There is no requirement (2) here.

## The step through an ordinary pair

Induct on the number of ordinary neighbours. For a leaf at $f$
use edge gluing. The computational term of the edge glued to
the whole old preparation supplies the entire old bit-zero
diagonal times $1+X_i$ at degree one in the leaf. This dominates
the corresponding coefficient of $F$. The first inequality of
(1) propagates by the [leaf argument](terminal-copies.md#how-the-inequalities-propagate).

Otherwise take an ordinary neighbour $i$ with other endpoint $w$.
Put $B=G-\{f,i,w\}$, $S=N-\{i\}$ and $W=N_G(w)-\{i\}$.
On $B$ write
$$
 r=R_W^B,\qquad s=R_S^B,\qquad c=R_{W\triangle S}^B,
 \qquad r_0=r|_{z_S=0}.
$$
Here $c$ denotes a sign ratio for the rest of the proof.
The key comparison is
$$
                       sr-c\ge r-r_0\ge0 .                    \tag{4}
$$
Indeed $c\le s r_0$ by the [independent-set comparison](odd-parity.md#a-comparison-with-an-independent-set)
on $S$, since the two masks agree outside $S$. Thus
$sr-c\ge s(r-r_0)$.

Use the generators of $L$ on $B$ and denote the resulting quotient
by $F_*$. Put $P=K_i^L$, $U=K_w^L$, $u=z_i$, $t=z_w$ and
$F_{00}=F_*|_{z_S=0}$. Deletion gives
$$
 R=s+t(sr-c)+2us+4ut sr,\qquad
 [ut]F=(2r+U+PU)F_*+r(1+P)F_* .                              \tag{5}
$$
In particular $(2r+U+PU)F_*$ is positive by the two rotations of
the [path proof](path-reduction.md#accounting-for-the-three-generators).

Use the inductive preparations on $G-i$ at degree zero in $u$,
retaining $i$ as a computational bit. At degree $u$ with $t$
absent glue the leaf, conditioning on the omitted bit of $w$.
At degree $ut$ use the three groups of the
[incidence step](incidence-split.md#the-step-at-a-degree-two-neighbour),
using twice the same preparation on $G-i$ in the first group.
The merged terminal has row $W\triangle S$. Its preparation
with transverse cost $C$ obeys $\tau_W C\le_P 2rsF_B$ by the
restricted-mask theorem with mask $W$. The old rows are allowed
even if the row space shrank after merging. These choices give
the first inequality of (1) by the [terminal calculation](terminal-copies.md#a-degree-two-neighbour),
which uses no smaller factor. At degree zero in $u$ we have
both inductive bounds. With $u$ present and $t$ absent the
leaf already gives (2).

Write $B_0,B_i,B_w,B_{iw}$ for the coefficients of $B_Z$ on
$1,u,t,ut$. In particular $2s(B_0+F_{00})\ge_P F_*$ by
induction, and $B_i\ge_P s(1+P)F_*$ by leaf gluing. We claim
$$
         B_{iw}\ge_P s(2r+U+PU)F_* + r_0(1+P)F_{00}.           \tag{6}
$$
The second path group gives the first summand at bit zero.
In the last group, on each word with $P=1$ the diagonal before
the lift is $4rs F_B$ relative to the indicated computational
word of $w$. The transverse terms use $2\tau_W C$, since the
shift on the other bit is equivalent by merged invariance.
The remainder is positive. Keep its restriction to $z_S=0$.
There $s=1$, $c=r_0$ and $\tau_W C=\tau_S C=C$ because no
string is transverse on $S$. The entire merged bit-zero diagonal
is now $r_0 F_B|_{z_S=0}$, so at least twice this much remains.
Place that part on computational words of $f,w$. The projector
$(1+P)/2$ on $L$ gives precisely the second summand of (6).
At bit one conjugate by $T$.

Finally set $Y=(2r+U+PU)F_*$. Using (5), (6) and $B_w\ge_P0$,
$$
 [ut]2R B_Z\ge_P
 2s^2Y+(1+P)\big(2sr_0 F_{00}+2s(sr-c)F_*+4sr B_0\big).
$$
Here the $8sr B_0$ term pays for $4sr(1+P)B_0$. The difference
uses $1-P$, allowed since $B_0$ is diagonal on $w$, identity
on $i$. Multiplication by $1+P$ below works in the same way.
The bracket minus $rF_*$ is
$$
 r_0\big(2s(B_0+F_{00})-F_*\big)
       +2s(2r-r_0)B_0+\big(2s(sr-c)-r+r_0\big)F_* .
$$
The first term is positive by induction and the others by (4).
Since $2s^2\ge1$, this proves (2) at $ut$. It also implies (1)
there and completes the induction.

The proof only uses the factor-two estimate on the merged
terminals. It does not supply that estimate for two independently
repeated exceptional neighbourhoods. The two large copied
classes in the example lie on **opposite** sides of the graph.

## Formalization

Written proof without Lean formalization. Run
`python3 -B terminal_reserve_check.py` with assertions enabled.
The [checker](terminal_reserve_check.py) tests 524,288 path
coefficients on all three-by-two backgrounds and both masks,
131,072 coefficients of the three-neighbour comparison and
21,952 two-type coefficients through six copies per type.
The [paired check](terminal_copies_check.py) verifies the
even-copy identity through forty copies.
