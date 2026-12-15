# Copying a vertex of unbounded degree

The size of a neighbourhood and the number of its sites a witness
can probe coherently are different constraints. A single preparation
of a certified graph defeats every midpoint witness whose Pauli
words use $X$ or $Y$ on at most five neighbours at a time. There
is no bound on how many words occur or on their support elsewhere.
For instance, this includes the [four-word witness](parity-remainder.md)
even when the copied site has many more neighbours.

There are two consequences for the states themselves. Call a
bipartite graph certified if the [squarefree operators](squarefree.md#a-change-of-basis)
of all its induced graphs have Pauli product preparations.

**Theorem.** In a certified core choose one vertex $v$ with
neighbourhood $N$. Suppose each other vertex sharing a neighbour
with $v$ misses at most four members of $N$. Replace $v$ by any
number of independent copies, or by any [marked expression](rank-one.md#expressions).
At arbitrary independent coherences the colour transpose decides full
separability. Pauli products suffice. At a connected positive singular
threshold with an edge the equivalence persists locally for arbitrary
density matrices.

For example take a [complete bipartite graph minus a matching](crowns.md)
of any size and substitute at one vertex. The earlier
[overlap theorem](double-contacts.md) handles simultaneous
substitutions but bounds the relevant degrees by ten. Here only
one vertex is expanded and its degree is unrestricted.

**Rate criterion without overlap.** Use positive rates with a strict
pass on $H=G-v$. For nonempty $N$ let $u$ be the largest coherence at $v$ passing
the colour test, all others fixed. The same global preparation works
with **no** overlap condition at effective coherence $0<t\le u$ if
$$
                 t\le \frac{16u^2}{(1+u)^4}.                 \tag{1}
$$
In particular it works all the way to the threshold if
$u\ge0.088$. A sharper test below uses two deletions and a derivative.
For doubling alone the sufficient threshold drops to $0.037$.
The numerical constants are rounded up and are not claimed optimal.

The proof uses an ordinary probability distribution on the integers
from zero to the degree. It comes from a signed partition function
whose derivatives alternate in sign at the physical rates.

## A preparation with many X poles

Write $B=H-N$. Use generators of $H$ even for smaller vertex sets,
so $V_D=\prod_{i\in D}(I+t_iK_i^H)$ retains the computational bits
at omitted sites. Put $T=Z_N$ for the Pauli word, $V=V_H$ and
$E=(V+TVT)/2$. For signed partition functions use $Z_D$ with graph
subscript and write $Z_D(S)$ to flip signs on $S$. For $i\in N$
let $C_i$ be its neighbours in $B$. Put
$$
 a=Z_H/Z_B,\qquad r=Z_H(N)/Z_B,\qquad u=a/r,\qquad
 w_i=t_i Z_B(C_i)/Z_B,\qquad l=\sum_{i\in N} w_i .
$$
Indeed the all-minus sum on $G$ is $Z_H-t Z_H(N)$, and the
[signed logarithm](signed-log.md) bounds every other sign ratio by
$1/u$. Assume $N$ nonempty and $H$ strictly passing. All comparisons
of operators use the cone of mixtures of Pauli products.

**Lemma.** The state times its dimension
$U=(I+tX_v T)(E+Z_v(V-E))$ has a Pauli preparation in which the
terms with axis $X$ at $v$ sum to $I_v P+X_v tTE$, with
$$
                     P\ge_P t a(1+l)V_B .                   \tag{2}
$$

To see this, the quotient $F_G=\prod(I+z_iK_i^G)/Z_G(z)$
has positive coefficients in the Pauli cone at **all** orders.
For a power $k\ge2$ at $i$ the coefficient is the linear coefficient
there times $(Z_{G-i}(N(i))/Z_{G-i})^{k-1}$. This follows by division
in $z_i$. The scalar ratio has nonnegative coefficients, so induction
on total degree reduces to the squarefree hypothesis. The series
on $H$ converge absolutely at a strict pass by the signed logarithm.

Use the constant and linear coefficients $F^{(0)},F^{(1)}$ in $z_v$.
After evaluation on $H$ one has
$$
 U=(1-t/u) Z_H F^{(0)}+t Z_H F^{(1)},\qquad
 F^{(1)}=(u^{-1}I+X_v T)(E+Z_v(V-E))/Z_H .
$$
The constant term can use axis $Z$ at $v$. For the linear term
keep the series in the variables of $N$ and evaluate the others.
In degrees zero and one on $N$ the $X_v$ coefficient, including
the rates, is respectively $T V_B/Z_B$ and $l T V_B/Z_B$.
Here the numerator of $E$ has no linear selection on $N$.

Choose Pauli preparations coefficient by coefficient, averaging
by the graph stabilizers. Their pole tables are diagonal at $N$
in these degrees. Indeed graph diagonality on $H$ and commutation
with $T$ require an even transverse selection on $N$. Omitted
neighbours can be dephased in the computational basis since their
variables do not occur. At most one neighbour remains. Thus the
unsigned pole table bounds the stated coefficient with either sign
in each computational sector, where $T$ acts by a sign. Adding
the two contributions and retaining all other pole terms gives (2).
There are only finitely many Pauli products, so convergent mixtures
remain in the cone.

## How much must be covered?

The [interpolation identity](parity-remainder.md#the-partial-transpose-bound)
shows that $P\ge_P t^2 E$ suffices for all split ratios. It also
suffices for the [physical substitution rule](physical-substitution.md#what-a-preparation-must-supply).
For the equal double it is enough that $P\ge_P(1-\sqrt{1-t^2})E$.

Scale the neighbour rates by $x$ and put
$$
 d(x)=Z_H(x)/Z_B=\sum_j(-1)^j r_j x^j,\qquad
 1/d(x)=\sum_j c_j x^j .
$$
Here $Z_H(x)$ denotes this scaling only. Thus $r_0=1$, $r_1=l$,
$d(1)=a$ and $d(-1)=r$. For $S\subseteq N$ put
$O(S)=\triangle_{i\in S} C_i$ and
$r_S=t_S Z_B(O(S))/Z_B$. The homogeneous sums of these numbers
are $r_j$, by expansion on the independent set $N$. In particular
$r_{S\cup\{i\}}\le w_i r_S$ for $i\notin S$ by the signed logarithm,
since an odd incidence in a symmetric difference is odd in at least
one mask. Thus $r_2\le l^2/2$.

In $E=\sum_{|S|\ {\rm even}}t_S K_S V_B$ the summand indexed by
$S$ has $X$ or $Y$ on precisely $S$ among the sites of $N$.
There exist costs $b_S$ satisfying
$$
 b_S V_B\ge_P\pm t_S K_S V_B,\qquad
 \sum_{|S|=j}b_S\le c_j.                                     \tag{3}
$$
Use the squarefree coefficient of the reciprocal $1/d$ in separate
neighbour scaling variables on $S$ as $b_S$. Indeed in the same
coefficient of $V_H/Z_H$ average conjugations by products of $Z$
on $S$ of prescribed parity. Only the empty and full numerator
selections survive, with either sign on the latter. For the empty
set take cost one. Positivity of the other coefficients gives (3).

It follows that $E\le_P (1/a+1/r)V_B/2$ by summing all even
coefficients. Hence (2) suffices whenever
$$
                    t\le 2a^2(1+l)/(1+u).                    \tag{4}
$$
For the double replace $t$ on the left by $t/(1+\sqrt{1-t^2})$.
Now $r+a\ge2$ and $(r-a)/(r+a)\le l$, by summing
$(j+1)r_{j+1}\le l r_j$ over even $j$. Thus $a\ge 2u/(1+u)$ and
$1+l\ge 2/(1+u)$, proving (1). The polynomial $(1+u)^4-16u$
is convex and nonpositive at $0.088$ and 1. For doubling use
$(1+u)^4\le16u(2-u)$ on $[0.037,1]$, again by convexity and
the endpoints, and $1-u\le\sqrt{1-u^2}$.

## The first four orders at arbitrary degree

The identity
$$
             d(x)=\mathbb E (1-x)^J
$$
defines a probability distribution. Indeed $(-1)^j d^{(j)}(1)$
is nonnegative. Differentiating on a subset deletes those
independent sites and flips the signs on their odd neighbours.
Every such signed sum is nonnegative at a pass. Taylor expansion
about one gives the assertion since $d(0)=1$. Consequently
$$
        r_j=\mathbb E\binom Jj,\qquad l=\mathbb E J,\qquad
        r=\mathbb E 2^J\ge 2^l .
$$

**Lemma.** Let
$$
 m(l)=1+\frac{l(l+1)}2+\frac{l(l+1)(l+2)(l+3)}{24}
                          +\frac{l^2(l-1)}4,\qquad
 h(l)=\sum_{j\ge6,\ j\ {\rm even}} l^j/j! .
$$
Then
$$
       (1+l)r-1-c_2-c_4 \ \ge\ (1+l)2^l-m(l).
                                                               \tag{5}
$$
The right side strictly exceeds $h(l)$ on $0<l\le8$.
For $l\ge8$ the left side strictly exceeds $4r$ and $32e^{l/2}$.

**Proof.** Reciprocal expansion gives
$c_2=l^2-r_2$ and
$c_4=l^4-3l^2r_2+r_2^2+2lr_3-r_4$.
Use $r_2^2\le l^2 r_2/2$. The left side is at least the expectation
at $J$ of
$$
 f(y)=(1+l)2^y-1-l^2-l^4+
          (1+5l^2/2)\binom y2-2l\binom y3+\binom y4 .
$$
The polynomial part has second derivative
$(y-2l-3/2)^2/2+(l-1)^2/2+7/24$.
Hence Jensen gives $f(l)$, the right side of (5).

On $[0,8]$ use the polynomial lower bound
$$
 p(l)=(1+l)\sum_{j=0}^{12}\frac{(2l/3)^j}{j!}-m(l)
       -\sum_{j=6,8,10}\frac{l^j}{j!}-2\frac{l^{12}}{12!}.
$$
Here $\log 2>2/3$ and the successive ratios in the even tail
from order twelve are less than $1/2$. For a short rational
check write $p(l)=\sum p_j l^j$. Its degree-thirteen Bernstein
coefficients on this interval are
$\sum_{j\le i}p_j8^j\binom ij/\binom{13}j$. The first is zero
and the remaining thirteen all exceed $1/6$. Thus $p(l)>0$
away from zero.

For $l\ge8$ the ratio $m(l)/2^l$ decreases termwise after
expanding $m$ in powers of $l$. Also $32e^{l/2}/2^l$ decreases.
At eight, $m(8)=479$ and $32e^4<1760<9\cdot256-479$.
Thus $1+l-m(l)/2^l$ exceeds both $4$ and $32e^{l/2}/2^l$.
For the first comparison with $4r$ use the slightly stronger
form of Jensen which leaves a multiple of $r$ untouched.
Replace $1+l$ by $1+l-4$ in $f$ and in (5). This is still a
convex function of $y$. This proves the lemma.

## Covering high orders only where needed

Say that a selection $S$ has double contacts if every site of
$C=\bigcup_{i\in S} C_i$ occurs in at least two of these sets.
Write $A_C=Z_{B-C}/Z_B\ge1$. We have a second cost, valid for
any $S$,
$$
                   A_C^2 V_B\ge_P\pm K_S V_B .                \tag{6}
$$
This is the ordinary-site part of the [double-contact proof](double-contacts.md#where-overlap-enters)
before using its overlap assumption. For clarity, put $W=B-C$.
Then $V_B/Z_B\ge_P V_W/Z_W$ by keeping the constant term on $C$.
In $V_B/Z_W$ separate the selections $J\subseteq C$. Each is
bounded with either sign by the corresponding squarefree term
of $Z_W/Z_B$ times $V_W/Z_W$ by the same sign average as (3).
Their scalar costs sum to at most $A_C$.

Multiplying each selection by $K_S$ preserves its bound. At
sites of $S$ the old diagonal letters are fixed by $J$, so first
condition there on positive computational bits. On $J$ the new
$Z$ factors exchange the transverse axes up to signs and phases.
On $C-J$ they act by signs in computational sectors, where we
can use either bound. The new transverse letters on $S$ are
fixed by $J$ and can be restored by correlating their signs.
The phases from the two sets combine to a real sign by counting
edges between $S$ and $J$ from each end. This proves (6).

Put $A=Z_{B-\cup_{i\in N} C_i}/Z_B$. One immediate test, with
no overlap assumption, is $A^2\le1+l$. Indeed $A_C\le A$ by
deletion, and (6) bounds the cost of the whole even sum by
$A^2\prod_i(1+t_i)\le A^2r$. This alone suffices by (2).

Under the missed-neighbour hypothesis, for $|S|=j\ge6$,
$$
          \prod_{i\in S}\frac{w_i}{t_i}\ge A^{j-4}.
$$
Indeed $Z_B(C_i)\ge Z_{B-C_i}$ by expansion on the independent
set $C_i$. In the logarithm of $Z_{B-C_i}/Z_B$ retain exactly
the terms meeting $C_i$. Each term meeting the full union
occurs for at least $j-4$ indices in $S$. Hence by (6) the
total cost for even $j\ge6$ is bounded by
$$
           \sum_{j\ge6,\ j\ {\rm even}} A^{6-j} l^j/j! .     \tag{7}
$$
For $l\le8$ this is at most $h(l)$. For $l\ge8$ and $A\ge2$
it is at most $64\cosh(l/2)$ with the first three even terms
removed, hence at most $32e^{l/2}$. For $l\ge8$ and $A\le2$
use (6) directly. The cost is at most $4\prod_{i\in N}(1+t_i)
\le4r$, since each sign quotient is at least one.

The lemma now bounds the entire cost by $(1+l)r$, strictly
when $l>0$. Since $tr\le a$, equation (2) proves
$P-t^2 E\ge_P0$, completing the preparation. For a marked
expression use the [parity rule](physical-substitution.md#what-a-preparation-must-supply)
at its effective coherence. The expanded pass gives the core
pass by summing over the two marked parities. Zero rates and
boundary cases follow by shrinking all rates, perturbing any
zeros and taking a limit in the closed Pauli cone.

At a connected positive singular pass with $N\ne\varnothing$,
$V_B$ is interior in the Pauli cone. Indeed its squarefree
expansion contains a positive multiple of identity by strict
deletion. Thus the strict margin above gives an interior
difference. The coefficient preparations in (2) can be chosen
once for all nearby singular passes. Use the same finite set
of Pauli products after collecting repeated terms. At a threshold
the constant weight vanishes and every term in the linear series
on $H$ has positive scalar weight wherever its coefficient is
nonzero. This gives the fixed support needed in the
[local argument](physical-substitution.md#what-a-preparation-must-supply).
An isolated expanded vertex is covered by the marked-expression
theorem alone.

## What this excludes in the dual

Even without any overlap hypothesis, (3) and (5) give a single
preparation with
$$
      P-t^2\sum_{|S|=0,2,4} t_S K_S V_B\ge_P0 .
$$
Consequently no [midpoint test](twirled-interpolation.md#choosing-the-preparation-after-the-witness)
can fail on this preparation if its witness is nonnegative on
products and has no Pauli word transverse on six or more sites
of $N$. Indeed it pairs identically with $E$ and the truncated
sum. This holds simultaneously for sums of such witnesses and
[partial-transpose tests](twirled-interpolation.md) after averaging.
There is no restriction on which sites the different words use.

In fact put $D=(1+l)r-1-c_2-c_4$. A witness that fails must
contain **more than $D$ distinct transverse supports of size
at least six**. In particular for $l\ge8$ this requires more
than $4\cdot 2^l$ such supports, regardless of overlap.

To see this, every individual cost $b_S$ in (3) is at most one.
Keep separate neighbour scaling variables $y_i$. Factor
$d=d_{-i}(1-y_i q_i)$ where $d_{-i}$ omits $i$ and
$q_i=t_i Z_{H-i}(C_i)/Z_{H-i}$. This ratio has nonnegative
coefficients with sum less than one by the strict pass.
In $1/d$ the linear coefficient in $y_i$ is $q_i/d_{-i}$.
By induction each squarefree coefficient of $1/d_{-i}$ is at
most one, so the convolution has the same bound. This proves
the claim. Keep just the higher supports occurring in the witness
and add their costs to $1+c_2+c_4$.

For $l\le8$ one can keep **all** higher even selections with
double contacts as well. In (6) it suffices that
$\prod_{i\in S} (w_i/t_i)\ge A_C^2$, true under this condition
by the same logarithm argument. Their total cost is at most
$h(l)$. Thus in this range a violating witness needs a word
using at least six transverse neighbours with some exterior site
touching exactly one of them. The four-word example shows why
choosing the preparation was essential.

## Formalization

Written proof without Lean formalization. The
[exact checks](contact_moments_check.py) verify the scalar
polynomial and the signed-sum and coefficient identities on
1,024 seven-site backgrounds and six larger examples. The graph statement uses the squarefree
hypothesis, which remains open for arbitrary bipartite graphs.
