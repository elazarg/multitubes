# Arbitrary incidence graphs and one extra site

Take any loopless multigraph and insert one qubit in each edge.
Even the graph obtained from a large complete graph this way has
only degree-two sites opposite the original terminals. Deleting
some of the pairs or repeating others can change the graph
completely. The following result treats all choices at once.

**Theorem.** In a bipartite graph with any number of terminals on
the left, suppose at most one right site has degree greater than
two. Every induced subgraph has a squarefree Pauli certificate.
Consequently the colour partial transpose decides full separability
under independent phase flips. At a connected positive singular
threshold the same equivalence holds locally for arbitrary states.

In particular the edges of the multigraph can be replaced by
internally disjoint paths of arbitrary positive even length.
Apply the [path reduction](path-reduction.md) to the incidence
graph, whose entire subgraph family qualifies. Both the cycle
rank and the number of terminals can be unbounded. The
[six-terminal calculation](six-pairs.md) also permits arbitrary
multiplicity of the larger neighbourhood for independent noise.
Here the larger site occurs at most once in the squarefree
theorem. For independent noise [joint substitution](joint-substitution.md)
restores any number of copies of it if its degree is at most
seven or there are at most ten terminals.

The [restricted sign argument](incidence-masks.md) permits an
arbitrary multiplicity of the extra site and two further sites whose
neighbourhoods have that symmetric difference.

## One preparation for all splits

The problem in the [transverse test](hub-reduction.md#how-much-of-the-diagonal-must-be-copied)
is to choose a product preparation of the merged qubit that can
be separated again. We insist on a single preparation that works
for every split, even splits adding a common contact to both sides.

Use squarefree variables. For a graph $L$ put
$$
 F_L=\prod_{j\in L}(I+z_j K_j^L)/Z_L,\qquad
 R_T^L=Z_L(-_T z)/Z_L(z).
$$
Here $-_T$ reverses the variable signs on $T$,
$\tau_T$ denotes conjugation by $\prod_{j\in T}Z_j$, and
$+$ on sets means symmetric difference. All inequalities
are coefficientwise, with $\le_P$ denoting the Pauli product
cone. From the signed logarithm,
$$
 R_T^L\ge1,\qquad R_{T+W}^L\le R_T^L R_W^L .
$$
Indeed any term odd on $T+W$ is odd on exactly one of the
two sets. Also $\tau_T F_L\le_P R_T^L F_L$ whenever $F_L$
has certificates, since $\tau_T F_L=R_T^L F_L(-_T z)$.

Mark a terminal $f$, write $L=G-f$ and $N=N_G(f)$. In a
preparation of $[z_f]F_G$, take the $f=0$ diagonal entry
of just the terms using $X_f$ or $Y_f$. Denote the resulting
operator series on $L$ by $C$. The $f=1$ entry of those terms
is identical. We prove the following simultaneous bounds.
$$
 \tau_N C=C,\qquad
 \tau_T C\le_P R_T^L R_{N+T}^L F_L
 \quad\text{for every subset }T\text{ of the right sites}.       \tag{4}
$$
For each coefficient the preparation may depend on $f$, but
must work for all $T$ simultaneously. The two contact sets
after splitting are $T$ and $N+T$. A merged vertex loses
all record of their intersection, which is why masks outside
$N$ are essential.

Induct on the number of vertices, allowing any marked terminal.
If there are no terminals the graph consists of isolates.
It suffices to prove (4) at full squarefree degree in $L$.
Lower coefficients follow by deletion. Embed them by conditioning
on the omitted computational bits. Each such bit changes only
some generator signs, preserving which axes occur at $f$.
For (4) the same conjugations on $L$ apply to both sides,
and the scalar ratios simply restrict the masks.

## Two leaf cases

For an isolated $f$ take $C=F_L$, using the sign comparison
above. If a right leaf $i$ is joined to $f$, glue on the edge
at $f$. In the three edge terms $I+K_f,I+K_i,I+K_iK_f$,
two use transverse axes at $f$. The new cost at degree one
in $i$ is twice the old cost tensored with $I_i$. Indeed the
computational copy map multiplies matrix entries at $f$, so
both factors must be transverse to contribute. Their phases
multiply and each of the two edge terms contributes the old
diagonal. In $L$ the new site is isolated. Exactly one ratio
in (4) flips it. The right side gains the factor $3I_i+X_i$
at this degree, which dominates $2I_i$. Invariance persists.

If $f$ itself is a leaf with neighbour $i$, put $B=L-i$,
$R=N_L(i)$ and $r=R_R^B$. Dress $F_B$ by the ambient generators
on $B$, calling the result $F_0$. Write $U=K_i^G$, $V=K_f^G$.
The coefficient at $z_i z_f$ is
$$
         \big((r+U)+r(1+V)+(r+UV)\big)F_0.
$$
Here and below a scalar multiplies identity. The first term
uses $B+i$ with $f$ computational. The last rotates $X_i,Z_f$
to $Y_i,Y_f$ in that term. In the middle term condition on
the bit at $i$. This gives $C=2r F_0$ with $f$ erased, invariant
under $\tau_i$. Take $T$ omitting $i$ by invariance. With
$a=R_T^B$ the two ratios have product $a^2(1+2z_i r)$,
by deletion at $i$. The target at $z_i$ is $a^2(3r+K_i^L)F_0$,
which dominates $2raF_0$ by certification of $L$. This suffices
by sign comparison on $B$.

## The step at a degree-two neighbour

Otherwise $f$ has at least two neighbours, and at most one can
have degree above two. Choose a degree-two neighbour $i$ with
other end $w$. Relabel the path reduction as follows.
$$
 (v,a,b)=(i,w,f),\qquad B=G-\{i,w,f\},\quad
 R=N_G(w)-\{i\},\quad S=N_G(f)-\{i\}.
$$
On $B$ write $r=R_R^B,s=R_S^B,c=R_{R+S}^B$ and $q=2rs-c$.
Every graph required in the reduction is smaller. In particular
merging $w,f$ to a terminal with contacts $R+S$ cannot increase
any right degree. For that graph take (4) at the merged terminal
and denote its cost by $C_*$. Taking $T=R$ gives
$\tau_R C_*\le_P rsF_B$. This already pays the transverse test,
which allows $2rsF_B$.

For clarity we track the cost of this very construction at $f$.
Write $P=K_i^G,U=K_w^G,V=K_f^G$, and again use $F_0$ for
the dressed background. Recall the three groups in (2) and (3)
of the path proof.
$$
\begin{aligned}
 &2(q+sU+rV+UV)F_0,\\
 &\big(s(2r+U+PU)+r(2s+V+PV)\big)F_0,\\
 &(q+2c+qP+(P-1)UV)F_0 .
\end{aligned}
$$
Use (4) at $f$ in the first group on $G-i$ and in the two
terms with $V,PV$ on $B+f$. The $s$ terms use $f$ in the
computational basis. For the last group use the lift of just
the transverse terms of the merged preparation, placing the
other terms directly on their computational words.

On the $X_i$ eigenvalue $\xi$, write $\xi(-1)^e=-1$.
The last group contributes $2\tau_R^e C_*$ to the cost, with
identity on $w$. Indeed both transverse strings in the lift
are transverse at $f$, and the remaining entries use only
computational bits at $w,f$. The factor two restores the
normalization of (3). Reversing $i$ exchanges $e$ and $1-e$,
while $\tau_S C_*=\tau_R C_*$ by invariance on the merged
graph. The other contributing groups are diagonal at $i$
and invariant under $\tau_S$ by induction. This proves
$\tau_N C=C$.

## Paying all masks from the same preparation

By invariance assume $T=\{i\}+J$ with $J$ in $B$ and put
$D=S+J$. In this calculation $P,U,F_0$ mean their $f=0$
blocks, so $P=X_i Z_w$ and $U=K_w^L$. Write
$$
 a=R_J^B,\quad b=R_D^B,\quad p=R_{R+J}^B,\quad d=R_{R+D}^B,
 \qquad X=ab,\quad Y=bp,\quad Z=ad .
$$
The capital letters here are scalar series. Both $Y,Z\le Xr$.

For the first group, the shifted cost is at most
$$
                2(3Xr-Y-Z+XU)F_0 .
$$
Indeed on $B+w$ the two ratios are $a+z_w(ar-p)$ and
$b+z_w(br-d)$. Multiply by $(1+z_w(r+U))F_0$ and extract
$z_w$, conditioning on the computational bit of $i$.
The two terms with $V,PV$ together cost at most $2rX F_0$.
Here the rotation taking $V$ to $PV$ preserves the transverse
axes at $f$, and the erased cost is identity at $i$.

In the last group the shift on $i$ replaces $e$ by $1-e$.
At bit $l$ of $w$ the background is $\tau_R^l F_B$.
Relative to this background the shift of $C_*$ is by
$J+(1-e+l)R$, with the multiplier read modulo two.
On $P=-1$ we have $l=e$, so (4) bounds the cost by $2Y F_0$
using the split $J+R,D$. On $P=1$ the cost is bounded by
$2Z F_0$ using the split $J,D+R$. These are applications of
the same preparation that paid for the lift.

To compare with the target in (4), write $u=z_i,t=z_w$.
Deletion gives
$$
\begin{aligned}
 R_T^L &=a+t(ar-p)+2ua+4ut ar,\\
 R_D^L &=b+t(br-d)+2ut(br-d),\\
 F_L &=\big(1+t(r+U)+u(1+P)+ut(3r+U+rP+UP)\big)F_0 .
\end{aligned}
$$
The coefficient of $ut$ in their product is
$$
 \big(15Xr-Y-5Z+(3Xr-Y-Z)P+3XU+XPU\big)F_0 .
$$
Subtracting the three upper bounds leaves exactly
$$
 \Big(X(r+U)+X(r+PU)
       +(Xr-Z)(1-P)+(4Xr-3Z)(1+P)\Big)F_0.                   \tag{5}
$$
The first two terms have the preparations on $B+w$ and its
rotation as in the path proof. The last two have nonnegative
scalar weights and are prepared by conditioning on $Z_w$
and $X_i$. This proves (4) and closes the induction.

The [simplex expansion](squarefree.md) and the
[threshold span argument](local-separability.md) give both
physical conclusions. The only use of the bound on the number
of large sites was to find a degree-two neighbour at the marked
terminal after the leaf cases. The induction at that neighbour
is local and uses no degree bound elsewhere. In particular a
smallest failure of the simultaneous bounds on arbitrary bipartite
graphs must have a marked terminal with at least two neighbours,
all of degree at least three. A failure of this stronger statement
would leave the original separability question open.

[Allowing a factor of two](three-extra.md) handles three right
sites of arbitrary degree. It gives the same physical conclusions.

One original terminal may be [copied arbitrarily often](terminal-copies.md)
even at unbounded degree, keeping the squarefree certificates.

## Formalization

Written proof without Lean formalization. Run
`python3 -B incidence_split_check.py` with assertions enabled.
The [checker](incidence_split_check.py) reruns the three-site
decomposition and parity lift checks. It also enumerates all
backgrounds on three right sites and two terminals, and all
masks $R,J,D$. For these 32,768 choices it checks the
4,194,304 target coefficients, both mask shifts in the lift,
the leaf and deletion formulas and the nonnegative remainder
(5) by exact integer arithmetic.
