# The exact price of closing a cycle

The [individual moves](tilted-columns.md#why-groups-matter)
exhaust the available weight on long rings. Yet by grouping
the coefficients first, the price of the same task can be
made exponentially small. We compute the minimum over all
Pauli product preparations, including ones using unrelated
groups. After grouping, the remaining transfers take at most four
moves per path.

## The price region

Label an even cycle in order $0,1,\ldots,m,m+1$. The edge
joins $f=0$ and $i=m+1$. Keep the endpoints separate. On the
path $B=[1,m]$ put
$$
 V_B=\prod_{j\in B}(I+t_j K_j),\qquad Z=Z_B,\qquad F=V_B/Z,
 \qquad (r,s,c)=\frac1Z\big(Z_B(1),Z_B(m),Z_B(\{1,m\})\big).
$$
Intervals include both ends. The generators are dressed on
the whole ring. An argument of $Z$ reverses the signs there.
Use either a positive strictly passing path at its actual
coherences or squarefree variables $t_j=z_j$. Consider
$$
 L=(c+K_f K_i)F+\lambda s(r+K_f)F+\mu r(s+K_i)F ,
                   \qquad \lambda,\mu\ge0.                    \tag{1}
$$
Take $ZL$ in the physical case and $[z_B]L$ in the
squarefree case. These are the [stationary edge](stationary-edges.md)
and [two-price](flip-components.md) problems, respectively.

Use a mass $p$ and a list $a_1,\ldots,a_{m+1}$ given by
$$
\begin{array}{c|c|c}
 &p&a_k\\ \hline
 \text{physical}&t_B&s\,t_{[1,k-1]} Z_{[k+1,m]}\\
 \text{squarefree}&1&(\ell+2)2^{\ell-1},\quad\ell=m+1-k .
\end{array}                                                   \tag{2}
$$
Empty products and empty path sums are one. Write $b_k$ for
the same calculation on the reversed path and put
$A=\sum_{k\ne m}a_k$, $D=\sum_{k\ne m}b_k$.

**Theorem.** For $m\ge4$ the exact region for Pauli product
preparation is
$$
                         \lambda A+\mu D\ge2p .                \tag{3}
$$
For $m=2$ the exact region is
$$
        \lambda a_1+\mu b_3\ge p,\qquad
        \lambda a_3+\mu b_1\ge p.                             \tag{4}
$$
In particular, on a ring of length $n$ the least squarefree
price with $\mu=0$ is
$$
              1\quad(n=4),\qquad
              \frac{2}{(n-1)2^{n-2}-3}\quad(n\ge6).           \tag{5}
$$
All tests take linear arithmetic time.

For example the first three prices after the square are
$2/77,2/445,2/2301$. At physical rates the least forward
price is at most the squarefree one. Indeed the proper
restrictions of the path have a break, and the paired
term there works alone by the component calculation below.
Thus one may use the same price throughout and apply
[averaging](physical-transfer.md) to each term of (1).
The average of $s(r+K_f)F$ costs at most $s(t)$ times the
average of $(r+K_f)F$, which in turn is bounded by
$(r(t)+K_f)V_B$ in the Pauli product order.

On the square the physical forward price is exactly $1/s$.
Indeed $a_3=sp$ and $a_1=s(1-t_2)>sp$ by strict passing.
If arbitrary axes are allowed the paired term there costs
zero by the [four-site product formula](paired-parity.md).
On every longer cycle it too costs zero with arbitrary axes.
Use the [repeated split](paired-parity.md#repeating-the-split)
on one end of the path. The two contacts are nonadjacent.
The term keeping just the controls has a single contact,
so an ordinary tree preparation suffices. The term keeping
just the path endpoint is a path threshold. The joint term
has a shorter path with its two endpoints as contacts.
Continue until the two contacts are adjacent, giving the
square formula. Unused controls can be inserted by averaging
opposite signs as in the split. Thus (3) measures the
extra cost of the Pauli restriction.

## What the two prices supply

For a proper selection $T$ of cycle sites define
$$
              P_T=\prod_{C\ {\rm component\ of}\ T}(I+K_C).
$$
Every component is a path and has $h_C=-1$, where
$h_S=(-1)^{|S|+e(S)}$ as usual. The factors commute locally
since the components have no edges between them. Put $W_S=h_SK_S$.
The all-minus evaluation after colour transpose sums the $W$
coefficients. Every $P_T$ except $P_\varnothing=I$ has zero
evaluation. Inverting the product on a proper selection $J$
gives coefficient $h_{J-T}$ on $P_T$ if $T$ is a union of
whole components of $J$, zero otherwise. Indeed $K_C=P_C-I$.

First consider the forward payment $s(r+K_f)F$. Its $P_T$
weights are nonnegative. In squarefree variables, before the
factor $s$, this is the coefficient of $z_f$ in the path
quotient on $B+f$. On any path the coefficient of $P_T$ in
the numerator is $z_T Z_{U}$ where $U$ deletes $T$ and all
its neighbours. Dividing by the path denominator leaves a
nonnegative series by the [logarithm](signed-log.md).
The same path expansion applies at physical rates, using the
threshold $1/r$ at $f$. In particular the constant column
has weight zero in either setting.

For the prefix $L_k=[0,k-1]$ the weight of $P_{L_k}$ is
exactly $a_k$. Indeed the selected run contributes $t_{[1,k-1]}$ in the
physical table and the free sites start at $k+1$.
For the squarefree weights the remaining interval has length
$\ell=m+1-k$. The weight is one if it is empty and otherwise
is the first of the two numbers
$$
 d^+_\ell=[z_H]\frac{Z_{H-u}}{Z_H}R_v^H,\qquad
 d^-_\ell=[z_H]\frac{Z_{H-u}(v)}{Z_H},                        \tag{6}
$$
where $H$ is that interval, $u$ its near end, $v$ its far
end, and $R_v^H=Z_H(v)/Z_H$. We include the second number
for later use. A reversal outside the remaining interval
does nothing.

On a path the single-end ratio starts at one on the empty
path and obeys $R_v^H=1+2z_v R_{v'}^{H-v}$, with $v'$ the
next site. Thus $R_v^H-R_v^{H-u}=2^\ell z_H$ and
$Z_{H-u}/Z_H=1+z_u R_{u'}^{H-u}$. Consequently
$d^+_\ell-d^-_\ell=2^\ell$ and $d^-_\ell=d^+_{\ell-1}$
with $d^+_0=1$. This proves (2). In particular
$\sum_k a_k=(m+1)2^m$ and $a_m=3$ in the squarefree case.

In both settings $a_1$ is at least half of $\sum_k a_k$.
For physical weights the sum is $s Z_B(1)$ by collecting the
first consecutive run starting at $f$. Equivalently, inverting
the path expansion retains just the prefix terms at the
all-minus evaluation of the background. Now
$2Z_{[2,m]}-Z_B(1)=Z_B>0$. For squarefree weights use (2).
All statements reverse for $b$.

## Why this much is necessary

Call a selection odd if it contains exactly one endpoint.
Write $w_S$ for the coefficient of $W_S$. Every Pauli column
in a preparation has zero all-minus evaluation, since (1)
does and each column has nonnegative evaluation. It is a
nontrivial character on a locally commuting subgroup, up to
scale. Its odd sum is nonpositive by summing the character
on a coset. A product $P_T$ contributes to this sum by $-1$
when $T$ is a single run containing just one endpoint, and
by zero otherwise. Indeed any additional component not
touching either endpoint cancels in the sum. The paired
term contains only even selections. Thus the negative odd
sum is $\lambda\sum_k a_k+\mu\sum_k b_k$ before exclusions.

Let $X,Y$ be the even and odd positions respectively, and
$V$ the full selection. The only labels compatible with $V$
are $\varnothing,X,Y,V$. Its local letters are all $X$
in Pauli notation, so the two neighbours of every position
must have the same selection bit. A character with positive
entry at $V$ must therefore have negative entries at both
$X,Y$. Thus its odd sum pays twice the entry at $V$.

We can exclude two more labels from the odd sum. The prefix
$L_m$ omits two adjacent sites. Their letters are both $Z$
so any compatible selection omits both. Along the remaining
path the selection bits of a compatible label are constant.
Indeed local commutation forces the first two bits equal
and then propagates equality. Hence $L_m$ is compatible
only with itself and identity, and the same holds for the
reversed prefix. Removing the two corresponding singleton
columns leaves the preceding argument valid. Since $w_V=p$,
this proves (3).

On a square the sharper inequality is
$$
          w_{\{i\}}+w_Y+w_{V-\{i\}}+w_V\le0 .
$$
In fact the only possible two-generator groups meeting
these labels have nonzero parts
$$
 \{\{i\},Y,Y-\{i\}\},\qquad
 \{V-\{i\},Y,V-\{f\}\},\qquad \{V,Y,X\}.
$$
This follows by the local commutation test. Each meets
the sum twice, and any two values of a nontrivial character
on such a triple have nonpositive sum. The one-generator
case is immediate. Substitution and reversal give (4).

## The paired term as a source of simultaneous payments

Write the paired term, obtained by setting both prices to zero,
in the form
$$
                   p(W_V-I)+\sum_{\varnothing\ne T\subsetneq V}
                                          g_T P_T .           \tag{7}
$$
There is no constant remainder by zero evaluation. We claim
the following lower bounds in units of $p$.
$$
\begin{array}{c|c}
 \text{selection }T & g_T/p\ \text{at least}\\ \hline
 \text{both endpoints}&1\\
 \text{exactly one endpoint}&0\\
 T\subseteq B,\ \text{both contacts }1,m\text{ in }T&0\\
 T\subseteq B,\ \text{one contact in }T&3\\
 T\subseteq B,\ \text{no contact in }T&8
\end{array}                                                    \tag{8}
$$

Prove this first for squarefree variables. Odd selections
have weight zero since the two endpoints, whenever selected,
are in the same component. For $T$ containing both endpoints
put $H=V-T$ and remove its sites adjacent to $T$ to get
$U$. Inversion gives $[z_H]Z_U/Z_H$. Every component of
$H$ touches $T$, so the logarithm gives a positive integer
after exponentiation.

For nonempty $T\subseteq B$ put $H=B-T$ and remove from $H$
the neighbours of $T$ to get $U$. Put $N=\{1,m\}$ and write
$R_N^H=Z_H(N)/Z_H$. Inversion gives
$$
 g_T=[z_H]\frac{Z_U}{Z_H}
       \left(R_N^H-\mathbf1_{T\cap N=\varnothing}R_N^U\right). \tag{9}
$$
Indeed the first term retains $T$ from $cF$. For the second
the two endpoints must be free of neighbours in $T$. Selecting
them together has sign minus and reverses the two contacts
on the remaining interval pieces. The full selection cannot
contribute to a proper nonempty column by this rule.

The components of $H$ between selected sites supply positive
integer factors from $Z_U/Z_H$. With just one contact selected
the other end supplies $d^+_\ell\ge3$. With neither selected
and exterior lengths $j,k\ge1$ the end factor is
$d^+_j d^+_k-d^-_j d^-_k\ge 3^2-1=8$ by (6).
This proves (8).

On any proper restriction of $B$ the same calculation gives
nonnegative weights throughout. There is no cycle, and the
difference of ratios in (9) has nonnegative coefficients by
deletion. Average these preparations and (7) with weights
$t_J Z_{B-J}$ over all $J\subseteq B$. The full weight is
$p$. The only deficit relative to the physical paired term
is
$$
 \sum_{J\subseteq B} t_J Z_{B-J}
       \big(c(t)-R_N^{B-J}(t)\big)\widehat Q_J .
$$
This is the [averaging identity](physical-transfer.md).
The factors are nonnegative and each path-forest operator
has nonnegative component weights. Thus (8) holds also at
physical rates.

## Four moves suffice

Take $m\ge4$ and first use only the forward price
$\lambda=2p/A$. The two-generator column
$(I-W_X)(I-W_Y)$ supplies the full string. Relative to
$W_V-I$ it also supplies $(I-W_X)+(I-W_Y)$. We must absorb
these two unwanted terms of size $p$ into the available
prefix terms. On compatible odd labels $S,T$ the
[Pauli move](flip-components.md) is
$$
               (I+W_S)(I-W_T)=W_S-W_T+(I-W_{S+T}),
$$
where addition denotes symmetric difference. Thus along a
path from $X$ or $Y$ to $L_k$ we consume the prefix
$I-W_{L_k}$ and one $I-W_{S+T}$ per step at the routed
amount. Contributions in the middle cancel.

Send all $p$ at $X$ directly to $L_1$. This is possible by
the bound on $a_1$. From $Y$ send
$\lambda a_k-p\mathbf1_{k=1}$ to each $L_k$ with $k\ne m$.
These amounts are nonnegative and sum to $p$. Define
$$
 T_k=\begin{cases}Y&k\ \text{odd},\\Y\cup\{k\}&k\ \text{even},
 \end{cases}\qquad
 S_k=V-\{i,k\}.
$$
Use the following routes, skipping a repeated final label.
$$
 \begin{array}{ll}
       Y,\ S_k,\ L_k & k\text{ odd},\\
       Y,\ \{i\},\ T_k,\ S_k,\ L_k & k\text{ even}.
 \end{array}                                                   \tag{10}
$$
For $k=i=m+1$ the set removed in $S_k$ is a singleton.
The initial reductions to $\{i\}$ are allowed since $i$ is
isolated in $Y,T_k$ for even $k\ne m$. The last step drops
a separate component or is empty. For the middle step,
the pairs of bits of $T_k,S_k$ around the cycle are nonzero
and consecutive pairs are distinct. Indeed at ordinary
positions the second bit is one and the first alternates.
At $i,k$ the pair is $(1,0)$, and these positions are never
distinct neighbours. Thus every consecutive determinant
is one modulo two. At each site its two incident determinants
cancel, which is exactly local commutation.

It remains to pay all differences at once. For any proper
nonempty difference $D'$ the coefficient of $P_T$ in
$I-W_{D'}$ is zero unless $T$ is a union of components of
$D'$, and then it is $(-1)^{\#\mathrm{components}(T)+1}$
for $T$ nonempty. This follows by expanding
$W_{D'}=\prod_C(I-P_C)$. There is no constant. It suffices
to count the charges that can meet each row of (8).

The only step changing the selected endpoint is $T_k,S_k$.
Its difference contains both endpoints and is proper since
the two labels intersect for $m\ge4$. This costs at most
$p$ on any column containing both endpoints. A retained
column contained in $B$ from this step must miss both contacts,
since a contact in the difference belongs to the endpoint
component. The other differences are
$$
 X-\{f\},\qquad Y-\{i\},\qquad T_k-\{i\},\qquad [k+1,m].
$$
Each family costs at most $p$ in total. Only the first and
last can meet $m$, and only the middle two can meet $1$.
No difference in this list meets both. Thus a column retaining
one contact costs at most $2p$, and one retaining neither at
most $5p$. All charges fit (8).

For the reverse orientation reflect the construction. Convex
combination and adding unused single-end terms now give (3).
On the square send $X$ to $\{f\}$ or $V-\{f\}$ and $Y$ to
$\{i\}$ or $V-\{i\}$. The capacities are exactly (4).
The differences are the two individual contacts and the two
distinct three-site paths containing both endpoints. Each
costs at most $p$, so (8) suffices here too.

This completes the proof. A forward and a backward scan with
the two-state path recurrence give all prefix products and
suffix sums, proving the running time. Listing a whole
preparation can still require exponential output.

## Formalization

Written proof without Lean verification. The [algorithm](cycle_price.py)
computes prices and generates rational columns. The
[checker](cycle_price_check.py) verifies 41,981 columns
and 45,632 coefficients in 230 boundary tables. It also tests
the lower bounds on 6,261 zero-evaluation Pauli columns.

Run `python3 -B cycle_price_check.py` in this directory.
