# How much of an isolated centre can a thermal state contain?

Imagine preparing a star exactly at its threshold. On some trials
we would like to turn off all the leaves and give the centre
perfect coherence. How often can we do this while preparing the
rest by individual qubits? The answer depends on the sum of
the leaf coherences. If we insist on Pauli eigenstates, a product
takes its place. If we allow a different preparation for each
bipartition, a third answer holds even on graphs with cycles.

Let $G$ be connected and bipartite with at least one edge.
Use positive coherences at a singular colour pass. Write
$V_L=\prod_{i\in L}(I+t_iK_i)$ for a vertex set or induced graph,
using the generators of the ambient graph unless specified.
Write $Z_L(x)$ for the signed sum
$$
 Z_L(x)=\sum_{S\subseteq L}(-1)^{|S|+e_L(S)+|S\cap x|}t_S,
 \qquad Z_L=Z_L(\varnothing).
$$
The graph basis label $x$ records plus signs. Fix a centre $j$,
put $N=N_G(j)$, $H=G-j$, $F=H-N$ and set
$$
 t=t_j=Z_H/Z_H(N),\qquad a=Z_H/Z_F,\qquad
 W_\lambda=V_G-\lambda a(I+K_j)V_F,\qquad \lambda\ge0 .
$$
The formula for $t$ follows by deletion since $Z_G=0$.
Every proper induced graph passes strictly. Both terms before
scaling have trace $2^{|G|}$, so the probability removed is
$a\lambda$. The second term freezes the neighbours in the
computational basis with uniform probabilities. Conditional on
these bits, it leaves a pure centre and a thermal state on $F$,
up to local signs. The remainder generally has correlated noise.

**Theorem.** On every such graph the largest $\lambda$ for
positivity under all partial transposes is $(1+t)/2$. The same
answer holds for separability across each bipartition, allowing
the preparation to depend on the cut.

Partition $H$ into nonempty parts $H_1,\ldots,H_n$ with no edges
between parts. Write $N_i=N\cap H_i$, $F_i=H_i-N_i$ and
$$
 r_i=Z_{H_i}/Z_{H_i}(N_i),\quad u_i=(1-r_i)/(1+r_i),\quad
 a_i=Z_{H_i}/Z_{F_i}.
$$
Thus $0<r_i<1$, $t=\prod_i r_i$ and $a=\prod_i a_i$.
Apply any partial transpose on individual qubits, then treat
$j,H_1,\ldots,H_n$ as the parties. The largest $\lambda$ that
works for every such transpose is
$$
\begin{array}{ll}
 \text{separability over the parties} & p(r)=1/(1+\sum_i u_i),\\
 \text{products of pure stabilizer states on the parties}
 & q(r)=\prod_i(1+u_i)^{-1}.
\end{array}
$$
The second line allows mixtures. Both numbers are upper bounds
for the corresponding preparations on individual qubits.

Suppose now that each $N_i$ consists of a single vertex $b_i$.
Raise its coherence in $H_i$ to its threshold $\gamma_i$ with
the other coherences fixed. If these threshold states admit
fully separable preparations, $p(r)$ is exact for full
separability of $W_\lambda$. If they admit Pauli product
preparations, $q(r)$ is exact for Pauli products as well.
Both conclusions hold on every tree.

For a star, $u_i$ is simply the coherence of leaf $i$ and
$a=\prod_i(1-u_i)$. With two leaves at $1/2$ the three limits
on $\lambda$ are $5/9,1/2,4/9$. With many leaves of fixed
coherence the first limit tends to a half, the second decays
inversely with the degree and the third exponentially. To compare
probabilities one must multiply all three by the same $a$.

## The spectral bound

We use two consequences of the [signed logarithm](signed-log.md).
For a spanning subgraph $D$ of a strictly passing $H$ and an
induced $F\subseteq H$, write $D_F=D[F]$. Restrict masks implicitly
to the graph in question. Then
$$
 \frac{Z_D(x)}{Z_{D_F}(x)}\ge\frac{Z_H}{Z_F},\qquad
 \frac{Z_D(x\triangle M)}{Z_D(x)}
 \le\frac{Z_H(M)}{Z_H}.
$$
Indeed the ordinary series $g=-\log Z$ has nonnegative
coefficients increasing under edge addition. To see the latter,
vary the pair interaction $w_{kl}$ from $1$ to $-1$. Then
$$
 -\partial_{w_{kl}}g
 = z_k z_l\, Z_{H-k-l}((w_{ki}w_{li}z_i)_i)/Z_H(z).
$$
The log of the quotient has nonnegative coefficients by restriction
to the smaller graph and $|w_{ki}w_{li}|\le1$. This proves
monotonicity, and convergence follows by comparison with $g_H$.
For the first inequality retain terms meeting $H-F$. For the
second retain terms with odd total multiplicity in $M$. In each
case setting $x=\varnothing$ maximizes the corresponding sum.
Also $Z_H(M)$ increases with the mask by single-site deletion,
since each new plus contributes twice its coherence times a
positive signed sum on the deletion.

Choose a transpose avoiding $j$, using reality to complement
the cut if necessary. Let $D$ consist of the crossing edges on
$H$ and let $T$ be the transposed neighbours of $j$. The eigenvalues
at label $x$ on $H$ and sign $\pm$ at $j$ are
$$
 Z_D(x)\pm t Z_D(x\triangle T)
       -\lambda a(1\pm1)Z_{D_F}(x).
$$
The minus row is unchanged and nonnegative by the second
inequality. In the plus row both signed sums on $H$ are at
least $a Z_{D_F}(x)$. Equality holds for both at $x=\varnothing$
when $D=H$ and $T=\varnothing$, obtained by transposing the
colour of $j$ except for $j$. This proves sharpness. Sufficiency
also works for any smaller centre coherence $t$ with the bound
$(1+t)/2$ evaluated at that coherence.

## Why every cut admits a preparation

First consider the colour cut, writing the colours as $A$ and
$B\cup\{j\}$. The controls in $B$ are still independent since
$B\subseteq F$. Remove their controlled-Z gates. The result is
a graph-diagonal operator $D_0$ on the star on $A,j$ tensored
with the factors $I+t_b X_b$ on $B$. Allow isolated vertices.

Apply the [control preparation](cut-preparation.md) with $A,j$
as target. For clarity, split $A$ into computational sectors
$P_c$ by the vector of neighbour parities of the controls. Form
$$
 D_* = \sum_{c,d} P_c D_0 P_d
             \prod_{b:c_b\ne d_b}\frac{1+t_b}{1-t_b}.
$$
Transposing the controls, undoing their gates and compressing
onto their minus $X$ outcomes gives $D_*\prod_b(1-t_b)$.
Transposing $j$ as well gives the same expression with
$D_*^{\Gamma_j}$. Both are positive by the spectral bound.

The multiplier preserves the star form. On a stabilizer word
it depends only on which sites in $A$ are flipped. In the
computational basis of $j$ and the $X$ basis of $A$, the only
coupled labels of $A$ are $x,x\triangle N$. Thus $D_*$ splits
locally on $A$ into two-qubit PPT blocks, separable by the
[two-qubit theorem](https://arxiv.org/abs/quant-ph/9605038).
For $N=\varnothing$ the labels are singletons. To restore
the controls, use a separable edge with coherences
$(1-t_b)/(1+t_b),t_b$ for each $b$. Contract the auxiliary
ends against $\sum_c P_c\otimes\langle c|$ on $A$ with the
normalizing power of two. The matrix elements cancel the
inverse multipliers and restore the controlled signs. This
leaves $j$ and each control separate.

For any other cut, undo the gates internal to its two sides.
Split the vertices into those agreeing with the colour cut
and those disagreeing, orienting agreement to include $j$.
The remaining graph is $G_+\sqcup H_-$ on these two sets,
each piece induced. Restrict $H,F$ by the same signs and put
$a_\pm=Z_{H_\pm}/Z_{F_\pm}$. The first spectral inequality
gives $a\le a_+a_-$. With generators now taken in the remaining
graph the operator is
$$
\begin{aligned}
 &V_{G_+}\otimes(V_{H_-}-a_- V_{F_-})\\
 &\quad+\big[V_{G_+}-\lambda(a/a_-)(I+K_j^+)V_{F_+}\big]
                                      \otimes a_- V_{F_-}.
\end{aligned}
$$
The bracket satisfies the colour argument above. Its centre
coherence is admissible by deletion and its subtraction
parameter is at most $\lambda$. The difference in the first
line lies in the [squarefree simplex](squarefree.md) cone.
Indeed at $S\subseteq F_-$ compare its two coefficients of
$\widehat Q_S$ using
$Z_{H_-\setminus S}/Z_{F_-\setminus S}\ge a_-$, obtained by dropping log terms
meeting $S$. Elsewhere only the positive first term contributes.
All simplex terms are [separable on each cut](mixed-cut.md),
as are the remaining thermal factors. Restoring the internal
gates preserves separability across the specified cut.

## The largest atom of a phase law

The following calculation extends the [roots of unity construction](singleton-budget.md).
For $0\le r_i<1$ let random phases $|\xi_i|=1$ satisfy
$$
                 {\mathbb E}\prod_{i\in S}\xi_i=r_S
                    =\prod_{i\in S}r_i
                 \qquad(S\subseteq\{1,\ldots,n\}).
$$
The largest possible mass at the all-ones vector is $p(r)$.
It determines a unique maximizing law. For signs the moments
already determine the independent law by Walsh inversion,
giving mass $q(r)$.

In any order put $P_0=1$, $P_i=\xi_1\cdots\xi_i$. The functions
$$
 v_0=1,\qquad v_i=(P_i-r_i P_{i-1})/\sqrt{1-r_i^2}
$$
are orthonormal since common factors cancel in nested products.
Their squared values at the all-ones vector sum to $1+\sum_i u_i$.
Bessel's inequality applied to the indicator of this atom gives
the upper bound.

For attainment use a finite Blaschke product and its
[Clark basis](https://facultystaff.richmond.edu/~wross/pdf/truncated-revised.pdf#page=3).
The calculation is short. Set
$$
 f_i(z)=\frac{r_i+z}{1+r_i z},\quad B(z)=z\prod_i f_i(z),
 \qquad \xi_i=f_i(z).
$$
Take the $n+1$ roots of $B(z)=1$ on the unit circle. The
argument increases strictly through $n+1$ turns, as each factor
makes one positive turn. For distinct points on the circle,
telescoping gives
$$
 \sum_{i=0}^n v_i(z)\overline{v_i(w)}
     =\frac{1-B(z)\overline{B(w)}}{1-z\bar w}.
$$
The rows at the roots are orthogonal. Their squared norms are
$1+\sum_i(1-r_i^2)/|1+r_i z|^2$. Give each root the reciprocal
of this norm squared as weight. The resulting square matrix
with rows scaled by square roots of the weights is unitary.
The first column gives total mass one and its orthogonality
to the others gives the moments on prefixes. The weights
are independent of order, proving all the required moments.
At $z=1$ the weight is $p(r)$.

At equality Bessel forces, off the all-ones atom, almost surely
in every order,
$$
            1+\sum_i P_{i-1}(\xi_i-r_i)/(1+r_i)=0.
$$
Swapping the first two positions shows that either all phases
are one or none are one and $(\xi_i-r_i)/(1-r_i\xi_i)$ is a
common $z$. Indeed the swap equates
$(\xi_i-r_i)(1-\xi_j)/(1+r_i)$ with its interchange.
Now the telescoping identity with $w=1$ forces $B(z)=1$,
and orthonormality forces the weights above.

## What grouping can see

Use the computational basis at $j$ and the real graph basis
on each $H_i$, obtained by controlled-Z gates from the $X$ basis.
Group labels locally in pairs $x_i,x_i\triangle N_i$.
The Pauli string $Z$ on $N_i$ interchanges these two vectors.
For a given partial transpose as above, restrict $D,T$ to
$D_i,T_i$ on each part and put
$$
 h_i(x)=\frac{Z_{D_i}(x)}{a_i Z_{D_i[F_i]}(x)} .
$$
Within each block divide by the product of the denominators,
unchanged by flipping any subset of $N_i$. For every word $x$
in the block write $\bar x$ for its partner obtained by flipping
all the pairs. The diagonal on both $|0,x\rangle,|1,\bar x\rangle$
and the entry joining them are respectively
$$
        d_x=\prod_i h_i(x_i)-\lambda,\qquad
        c_x=t\prod_i h_i(x_i\triangle T_i)-\lambda .
$$
These are the only entries. Indeed before transposition the
upper off-diagonal block of $V_G$ is $t V_H Z_N$ with $V_H$
now internal to $H$ and $Z_N$ here the Pauli string. The
transpose moves $Z_T$ to its left, giving the indicated shift.

Take the colour transpose with $D=H$, $T=N$ and the pairs
$\varnothing,N_i$. Index by the subset $S$ choosing the second
labels. Then $d_S=1/r_S-\lambda$, $c_S=r_S-\lambda$. At
$S=\varnothing$ the two amplitudes of each pure product in
a decomposition must agree since the difference vector has
zero expectation. Write $w$ for the weighted squared modulus
of that common amplitude. If it vanishes all complementary
entries vanish for that product. Otherwise switching both words
in a pair multiplies the entry by the squared phase $\xi_i$
of the local coordinate ratio. Thus
$$
                 \sum w\prod_{i\in S}\xi_i=r_S-\lambda .
$$
Restoring mass $\lambda$ at the all-ones vector gives exactly
the phase law above. This proves necessity. For stabilizer
products the phases are signs. Indeed each pair can be decoded
by undoing graph gates, changing basis and using binary linear
gates and bit flips to leave a single free bit. Projection on
the remaining bits preserves pure stabilizer states up to scale.

For sufficiency write $P=p$ or $q$. For each pair orient bit
zero toward the larger shifted value of $h_i$. Call the shifted
values $b_i,b_i s_i$ in that order and let $m_i$ be the minimum
of the two unshifted values. The spectral comparison gives
$$
 1\ge s_i\ge r_i,\quad m_i\ge1,\qquad
 M=\prod_i m_i,\quad C=t\prod_i b_i,\qquad
 t/\prod_i s_i\le C\le M .
$$
Indeed $b_i s_i\ge1$ and $b_i/m_i\le1/r_i$ since the two
arguments differ by a subset of $N_i$. The entries are now
$c_S=C s_S-\lambda$ with every diagonal at least $M-\lambda$.

Take the maximizing phase law for $s$ with total mass $C$,
omitting deterministic coordinates $s_i=1$. Subtract mass
$\lambda$ at the all-ones vector. Its signed weights have
total variation
$$
             C-\lambda+2\max(0,\lambda-C P(s)).
$$
This is at most $M-\lambda$ for $\lambda\le P(r)$. Indeed it
suffices to prove $M+C(2P(s)-1)\ge2P(r)$. If $2P(s)\le1$,
the left side is at least $2M P(s)$. Otherwise it is at least
$1+t(2P(s)-1)/\prod_i s_i$. The quotient
$(2P(s)-1)/\prod_i s_i$ decreases as any
$v_i=(1-s_i)/(1+s_i)$ increases. After removing a positive
factor the derivative is
$$
 (2P-1)+(1-v_i^2)\partial_{v_i}P
 =\begin{cases}
 (v_i^2-(\sum_k v_k)^2)/(1+\sum_k v_k)^2 & (P=p),\\
 P(1+v_i)-1 & (P=q).
 \end{cases}
$$
This proves the inequality by increasing $v_i$ to $u_i$.

For each signed weight take local unnormalized vectors
$(1,\sqrt{\xi_i})$ and a vector $(1,\eta)$ at $j$ with
$\eta$ the sign of the weight times $\prod_i\overline{\sqrt{\xi_i}}$.
Average over flipping the second coordinates at an even number
of parties. This keeps unit diagonals and just the complementary
entries, equal to the sign times $\prod_{i\in S}\xi_i$.
Use the absolute weights and fill the remaining diagonals with
basis projectors. In the sign case all local vectors are Pauli
eigenvectors and the inverse decoding uses Clifford gates. This
constructs the claimed products in every block.

## Returning to individual qubits

For a star each party already consists of a single qubit.
For one contact per part, deletion at $b_i$ gives
$$
 \gamma_i=Z_{F_i}/Z_{F_i}(N_{H_i}(b_i)),\qquad
 u_i=t_{b_i}/\gamma_i,\qquad a_i=1-u_i .
$$
The first formula gives the threshold by the spectral comparison.
In the star construction with leaf coherences $u_i$, apply at
each leaf the map
$$
 \rho\longmapsto U_i\big(\mathcal D_{\gamma_i}(\rho)
                         \otimes V_{F_i}\big)U_i^* ,
$$
where $V_{F_i}$ is internal, $\mathcal D$ scales off-diagonals
and $U_i$ applies the gates from $b_i$ to $F_i$. On a pure
input $(\alpha,\beta)$ this is the threshold operator on $H_i$
filtered at $b_i$ by $\operatorname{diag}(\alpha,\beta)$.
For a Pauli input this filter is proportional to a Clifford
gate or a computational projection. The maps commute with the
centre gates and send the two star terms exactly to the two
terms of $W_\lambda$. The hypotheses thus suffice. Trees follow
inductively by taking $\lambda=0$ on each smaller piece,
starting with the single-qubit threshold at coherence one.

## What the bound misses on a cycle

Add a second centre adjacent to every leaf of a star with
$n\ge2$ leaves. Give it coherence $\epsilon$ and adjust $t$
at the original centre by deletion, keeping the leaf coherences
fixed in $(0,1)$. For small positive $\epsilon$ the background
$H$ still passes strictly. At zero choose $\lambda$ strictly
between the star values $p(r)$ and $(1+t)/2$. Such a gap follows
from $\tanh(\sum_i\operatorname{arctanh}u_i)<\sum_i u_i$.
Conditioning on the new centre in the computational basis
recovers the star remainder up to local signs, so full
separability fails. By closedness it still fails for all
sufficiently small positive $\epsilon$, while each cut retains
a separable preparation. Now $H$ is connected, making the
only allowed grouping a single part with bound $(1+t)/2$.

Thus joining branches can erase the obstruction from the
grouped test even when the obstruction persists physically.
This example concerns $\lambda>0$. At $\lambda=0$ the graph
is complete bipartite and has a known product preparation.

The [Pauli decision problem](pauli-partition.md) for this
subtraction is coNP-complete on complete bipartite graphs,
even with a fully separable preparation using just three tilted
sites.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B thermal_reserve_check.py` with assertions enabled.
The [checker](thermal_reserve_check.py) visits all 218 connected
labelled bipartite graphs on two through five vertices with a
fixed centre, at one rational threshold per graph. It compares
51,188 pairs of eigenvalues by direct Pauli transposition and
checks the two total variation bounds for the component partition
in exact arithmetic. It tests every phase moment numerically
through ten branches at zero and at unequal parameters.
