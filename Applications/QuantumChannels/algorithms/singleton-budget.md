# Three exact thresholds on a tree

Consider a centre $j$ with a leaf $i$ and $k\ge1$ two-edge arms
$j,u_a,v_a$. Start with the unnormalized squarefree operator $Q_G$.
Keep the edge $ij$ and drop every arm. The smaller operator,
with its generators still dressed in $G$, is
$$
                    B=3I+K_i+K_j+K_iK_j .
$$
How much of it can we subtract? For $\lambda\ge0$ put
$$
                W_k(\lambda)=Q_G-\lambda\,4^k B .
$$

**Theorem.** The largest $\lambda$ for each of three requirements is
$$
\begin{array}{lc}
 \text{positive under every partial transpose} & 1/2\\
 \text{fully separable} & 1/(k+1)\\
 \text{a mixture of products of Pauli eigenstates} & 2^{-k}.
\end{array}
$$
Each bound is attained. Already on six qubits the three answers
are different.

The factor $4^k$ has a meaning beyond trees. It makes the subtracted
operator exactly the contribution from the first right set $\{j\}$.
We prove that half of that contribution can always be removed
while passing every partial transpose, on any bipartite graph.
The tree then rules out even a small constant fraction for full
separability. The example concerns a correlated remainder.
The original independent-noise conjecture holds on every tree.

The distinction between the last two thresholds comes from a
phase choice. A Gram matrix of $k+1$ successive products of phases
gives the obstruction for arbitrary axes. The nonidentity
$(k+1)$st roots of unity attain the bound and are forced at
equality. Restricting to
Pauli axes changes the underlying average to one over binary
signs on $k$ sites.

## A bound with one surviving right site

In the [first-layer expansion](first-layer.md) denote the singleton
part of $Q_G$ by $B_j$, including the factor $2^{|V|}$ in its
colour-transposed spectrum. This part has a Pauli product
preparation. The [projection bound](layer-projection.md) gives
a safe fraction $2^{1-|R|}$ for subtracting it. We improve
this to $1/2$ for $|R|\ge3$, independently of the number
of deleted sites.

Use squarefree variables and abbreviate $\ell_A=\sum_{i\in A}z_i$.
On a graph $H$ let $R_A=Z_H(-_A z)/Z_H$, with signs reversed on
$A$. We need a refinement of monotonicity in the mask.

**Lemma.** For disjoint sets $T,U$ with $U$ independent and no edges
between them,
$$
                       R_T\le e^{-\ell_U}R_{T\cup U}
$$
coefficientwise.

In fact for a mask $P$ containing $U$, $e^{-\ell_U}R_P$
has nonnegative coefficients. The logarithm of $R_P$ keeps
twice the terms of $-\log Z_H$ odd on $P$, including $2z_i$
for every $i\in U$.

Induct on $|U|$, starting with equality. Delete $i\in U$ and
take all ratios in the next display on $H-i$. Put
$M=N_H(i)$, $U'=U-\{i\}$, $N'=T\cup U'$, $s=R_M$,
$a=e^{-\ell_{U'}}R_{N'}$ and $c=R_T$. The constant of the
difference in $z_i$ is $a-c$. Its linear coefficient is
$$
         (a-c)(s-1)
         +e^{-\ell_{U'}} R_{N'\triangle M}
         +R_{T\cup M}-c .
$$
Indeed deletion contributes $s$ from the reciprocal and flips
$M$ in the numerator. The exponential subtracts $a$.
When $U$ is independent the middle term is nonnegative by the
logarithm observation. The last difference is nonnegative by
mask monotonicity. This proves the lemma for independent $U$.

**Theorem.** On every bipartite graph $Q_G-B_j/2$ is positive
under every partial transpose.

Put $H=G-j$, $N=N_G(j)$ and $r=R_N$. Fix a cut. Let $D$ be
its crossing graph on $H$, $T$ the crossing neighbours of $j$
and $U=N-T$. At a graph label write $\sigma_i=-1$ for a plus
site and $+1$ otherwise. Write $x$ for the set of left plus
sites, $Y=x\cap T$ and
$$
 q=Z_D(\sigma z)/Z_H,\quad q'=Z_D((-_T\sigma)z)/Z_H,
 \qquad a=e^{2\ell_x},\qquad b=e^{-\ell_U-2\ell_Y}.
$$
The two eigenvalues, before extracting $[z_H]$, are
$$
 \begin{array}{ll}
 Q_G & r q-\sigma_j q',\\
 B_j & r a(1-\sigma_j b^2).
 \end{array}
$$
The first row follows by deletion. The signs in both rows are
taken before the changes from the crossing edges at $j$.
For the second, after the
colour transpose the singleton formula gives
$r(e^{2\ell_x}-\sigma_j e^{2\ell_{x-N}-2\ell_{x\cap N}})$.
Changing the cut affects only the second term, which selects
$j$ and no other right site. It toggles the left labels on $U$
because each lost edge reverses the sign of words selecting
both ends. Substituting $x\triangle U$ in that term gives the
row displayed above.

The logarithm of $q$ has nonnegative coefficients and contains
the singletons $2z_i$ on $x$. Hence $q\ge a$. Also $rab^2$
has nonnegative coefficients, since its logarithm removes
only available singletons from $\log(ra)$. Thus $ra\ge rab^2$,
which proves the comparison for $\sigma_j=-1$ using $q'\ge0$.

For $\sigma_j=1$ put $q_0=q|_{z_T=0}$, setting every variable
on $T$ to zero. The [independent-set comparison](odd-parity.md)
and the lemma give
$$
 q'\le R_T q_0\le r e^{-\ell_U} q_0.
$$
We have $q_0\ge a e^{-2\ell_Y}$ and
$q-q_0\ge a(1-e^{-2\ell_Y})$ by retaining the terms that meet
$T$. As $r(1-e^{-\ell_U})\ge0$, this yields
$$
\begin{aligned}
 rq-q' &\ge r(q-q_0)+r(1-e^{-\ell_U})q_0\\
       &\ge ra(1-b)\ge \tfrac12 ra(1-b^2).
\end{aligned}
$$
The last slack is $rab^2(b^{-1}-1)^2/2$. This proves the theorem.
The proof applies on each induced support, so it also applies
to the whole simplex cone, with singleton part zero on supports
missing $j$.

## Reducing the tree to complementary matrix entries

Return to the tree with $j,v_a$ on the right. In the singleton
formula, deleting $j$ leaves an isolate $i$ and $k$ edges.
On each edge $uv$ the factor of $r$ is $1+2z_u+4z_u z_v$.
Extracting $z_u z_v$ therefore gives four regardless of a
further factor $1+c z_u$. The isolate gives the two-site
singleton formula on $ij$. Thus $B_j=4^k B$.

We give the reduction explicitly, including the operations
that have to be undone to prepare individual qubits.
Transpose $j$ and every $v_a$, then undo the controlled-Z
gate on each $u_a v_a$. Use the computational basis at $j$
and the $X$ basis everywhere else, writing $0$ for minus and
$1$ for plus in this latter basis. Divide by $2\cdot4^k$.
These gates serve to analyze the operator. They are internal
to the arms and can entangle the two sites of an arm. The
result is block diagonal in the $v$ labels. Let $P$ be
the arms with $v_a$ plus and let $x$ be the word on $i$ and
the $u$ sites. Use $x_a$ for the bit on $u_a$.

In each block there are only diagonal entries and entries
joining a word to its bitwise complement. The diagonal at
$|0,x\rangle$ and $|1,\bar x\rangle$ and their mutual entry are
$$
\begin{aligned}
 d_P(x)&=2^{x_i}\left(3^{|P|}2^{\sum_{a\notin P}x_a}-\lambda\right),\\
 c_P(x)&={\bf1}_{x_i=0}
       \left({\bf1}_{x_a=0\ \forall a\notin P}-\lambda\right).
\end{aligned}
$$

To check this, at each leaf or arm take two factors, the
diagonal one and the one multiplied by $K_j$. Deleting $j$
gives the products of these factors since $H$ is disconnected.
For the leaf they are $3+K_i$ and $1+K_i$. On an arm they
are, in order $I,K_u,K_v,K_u K_v$,
$$
                    (9,1,3,1),\qquad(3,1,1,1).
$$
These follow by multiplying the edge quotient by its factor
of $r$ for the diagonal. Transposing $v$ negates the last entry
in each row. Undoing the gate changes $K_u,K_v$ to $X_u Z_j,X_v$.
For $j=0$ divide the diagonal by four. At $v$ minus it gives
$2^{x_a}$ and at $v$ plus it gives three. With $K_j$ the factor
before transposing $j$ is $x_a$ at minus and one at plus.
The $Z$ letters in $K_j$ complement the $X$ bits, so transposing
$j$ evaluates that factor on $\bar x$. The leaf works the same
way with divisor two. The subtracted term has identity on the
arm variables in both rows apart from the letters of $K_j$.
This gives the stated entries.

## A Gram matrix forced by the saturated entry

Take $P=\varnothing$. A fully separable input gives a fully
separable block on $j,i,u_1,\ldots,u_k$. Indeed after the
transposes the gate and projection consume each arm separately,
leaving only $u_a$. A Pauli preparation gives a Pauli preparation
of the block. The gate is Clifford and conditioning on one
Pauli outcome leaves a one-qubit stabilizer state or zero.

For the all-zero word, the diagonal and complementary entry
are both $1-\lambda$. In any pure product decomposition the
two amplitudes there must be equal term by term. The expectation
on the difference of the two basis vectors vanishes, and each
product contributes a nonnegative square.

For a product let $w$ be the squared modulus of this common
amplitude, including the weight of the product. If $w=0$
every complementary entry of that product vanishes, since
some local coordinate is zero. Otherwise changing both
complementary words at $u_a$ multiplies the entry by a phase
$\xi_a$ of modulus one. It is the squared phase of the ratio
of the two local coordinates. Thus for every subset $S$ of
the arms the products must satisfy
$$
        \sum w\prod_{a\in S}\xi_a={\bf1}_{S=\varnothing}-\lambda .
$$
Here we keep $x_i=0$ and take the plus sites on the arms to be $S$.

Take the weighted Gram matrix of
$1,\xi_1,\xi_1\xi_2,\ldots,\xi_1\cdots\xi_k$.
Each off-diagonal compares two nested sets, so their common
phases cancel and the entry is $-\lambda$. The matrix is
$I-\lambda{\bf1}{\bf1}^{*}$. Positivity gives
$\lambda\le1/(k+1)$. For Pauli products the $\xi_a$ are signs.
Now use all $2^k$ subsets since cancellation works by symmetric
difference. The same argument gives $\lambda\le2^{-k}$.

For the partial-transpose upper bound transpose one $u_a$
in the reduced block. The entry with a single plus there,
equal to $-\lambda$, moves to the all-zero pair with diagonal
$1-\lambda$. This test must pass if the input passes every
partial transpose. Indeed transposing $u_a$ after conditioning
is equivalent to transposing both sites of that arm before the
gate and projection, which are real. Hence $\lambda\le1/2$.
The singleton theorem supplies the converse.

## The phases at equality are forced

The reduced blocks are GHZ-diagonal in the indicated local
bases. A general separability criterion for these states is
given by [Ha, Han and Kye](https://arxiv.org/abs/1803.00175),
Corollary 4.6. Here the saturated entry lets us recover the
phase distribution itself.

**Corollary.** At $\lambda=1/(k+1)$ in every pure product
preparation of the all-minus $v$ block, every term with $w>0$
has all $\xi_a$ equal to the same nonidentity $(k+1)$st root
of unity. Each such root has total weight $1/(k+1)$ in the
complementary entry. At the Pauli endpoint, in any Pauli
preparation the sign patterns other than the all-positive
word have weight $2^{-k}$ each and the all-positive word
has weight zero.

Indeed at the first endpoint every ordering of the arms
gives a Gram matrix killing the all-ones vector. Hence every
positive-weight term satisfies
$$
      1+\xi_{\pi(1)}+\xi_{\pi(1)}\xi_{\pi(2)}
       +\cdots+\xi_{\pi(1)}\cdots\xi_{\pi(k)}=0
$$
for every permutation $\pi$. Exchanging the first two arms
shows that their phases coincide. All phases are therefore
equal, and the geometric sum gives the roots claimed.
The moments of orders zero through $k$ determine their
weights uniquely by Fourier inversion. Adding mass $1/(k+1)$
at the identity makes the distribution uniform. In the Pauli
case adding mass $2^{-k}$ at the all-positive word makes every
nonconstant binary moment vanish, proving that claim too.

In fact each required pattern needs at least two distinct
phases at the leaf $i$. Denote its squared phase by $\eta$,
defined just like $\xi_a$. All entries with $x_i=1$ vanish,
so the same inversions give $\sum w\eta=0$ within each
pattern. Thus the minimum numbers of distinct joint patterns
on the arms and leaf contributing to the saturated entry
are $2k$ and $2(2^k-1)$, respectively. The constructions
below realize these counts.

## Preparing the complementary entries

We construct the two endpoint preparations. Write $\lambda=1/n$
with $n=k+1$ for arbitrary axes and $n=2^k$ for Pauli axes.
We need phases with
$$
 (1-\lambda)\,{\mathbb E}\prod_{a\in S}\xi_a
           ={\bf1}_{S=\varnothing}-\lambda .
$$
In the first case use the same phase on every arm, uniformly
chosen from the nonidentity $n$th roots of unity. A nonempty
$S$ has size between one and $n-1$. In the second case take
a uniform sign word other than the all-positive word.
Both identities follow by adding back the missing choice.

Work in the reduced coordinates, keeping both $v$ blocks on
every arm. We will verify that each local factor can be
returned to a product mixture on the physical qubits.
Let $I$ denote identity on an arm and $J$ identity on just its
$v$-plus block, zero at minus. For any unit phase $t$, put
$$
             M(t)=t|1\rangle\langle0|+\bar t|0\rangle\langle1|
$$
in the local working basis. In particular on a $u$ site this is
a linear combination of physical $Z$ and $Y$.

For each set $A$ of arms use the following product with
weight $1-\lambda$, averaging over the phases above.

* On $a\in A$ use $I+M(1)$ on the plus block only, zero at minus.
* On $a\notin A$ choose $t_a$ with $t_a^2=\xi_a$. Use
  $I+M(t_a)$ on the minus block and identity at plus.
* On $i$ use $I+M(t_i)$ where $t_i$ is independently uniform
  on $\{1,\mathrm i\}$. On $j$ use $I+M(t_j)$ where
  $\bar t_j=t_i\prod_{a\notin A}t_a$.

Average also over independent changes of the signs of the
off-diagonal terms at $i$ and the $u$ sites, changing the
sign at $j$ by their product. This keeps only diagonal and
fully complementary entries. For a complementary entry to
survive in block $P$ we need $A=P$. At $x=0$ the phases cancel.
Each bit changed to one at $a\notin P$ multiplies the entry
by $\xi_a$, and changing $x_i$ multiplies it by $t_i^2$ of
mean zero. This gives precisely $c_P(x)$.

The diagonal used is $(1-\lambda)\prod_a(I+J)_a$, with identity
on the centre and leaf. Indeed each subset of $P$ contributes
once. We finish by preparing the unused diagonal.

## Returning to individual qubits

On each arm write $D$ for the diagonal factor in $d_P$, with
blocks $(1,2)$ at minus and $(3,3)$ at plus. Then
$$
             D=I+J+H,
$$
where $H$ has blocks $|1\rangle\langle1|$ and identity,
respectively. At $x_i=0$ the unused diagonal is
$$
 \left(\prod_a D_a-\prod_a(I+J)_a\right)
       +\lambda\left(\prod_a(I+J)_a-I\right).
$$
At $x_i=1$ add $\prod_a D_a-\lambda I$. These are nonnegative
sums of products of $I,J,H$ by expansion. For $j=1$ complement
the leaf and $u$ labels. This only exchanges the two basis
projectors in the first block of $H$.

It remains to undo the controlled-Z gates, then the transposes.
These transposes preserve product preparations. The factor
$J$ and the plus-only coherent factors are diagonal on $u$ in
the physical computational basis, so undoing the gate just
controls a sign on $v$. The factor $H$ is identity less the
projector onto a product of two $X$ eigenstates. After the gate
it is identity less a Bell projector up to local Clifford gates.
This has a Pauli preparation. For the three nontrivial signed
stabilizers $S$ of that projector, sum $(I-S)/4$.

For the remaining coherent factor the two blocks are
$I+M(t)$ and $I$. Write $M(t)=cZ+sY$ with $c^2+s^2=1$.
Use computational coordinates on $u$ and $X$ coordinates on
$v$. The gate swaps the $v$ labels when $u=1$. Partial
transposition on $v$ now exchanges the off-diagonal entries
of the two paired blocks. The pair with diagonals $1+c,1-c$
becomes diagonal and the pair with diagonals $1,1$ receives
an entry of modulus $|s|\le1$. This proves positivity under
partial transpose and hence separability by the
[two-qubit theorem](https://arxiv.org/abs/quant-ph/9605038).
In the Pauli case choose square roots in $\{1,\mathrm i\}$.
Here $M(t)$ is a signed Pauli matrix. Before undoing the gate
this factor is identity plus a signed Pauli times a one-qubit
projector. Conjugation therefore gives identity plus two
signed Pauli strings of weight $1/2$ each, a Pauli preparation.
The compensating phases at $j$ are fourth roots as well.

In the all-minus block only $A=\varnothing$ contributes
to the saturated entry, as the unused diagonal vanishes there.
Sign averaging leaves squared phases unchanged. Thus these
preparations use exactly the joint patterns in the corollary.
Both separability bounds are attained. The endpoint at
$\lambda=0$ follows by restoring the separable singleton part.
Convexity gives the intervening values.

For a [thermal state at threshold](thermal-reserve.md) the
corresponding phases come from a finite Blaschke product. The
three limits depend continuously on the branch coherences.

## Formalization

Written proofs without Lean formalization. Run
`python3 -B singleton_budget_check.py` with assertions enabled.
The [checker](singleton_budget_check.py) uses all 1,290 labelled
bipartite graphs through six vertices with both colours nonempty.
It compares 111,412 singleton spectra after direct transposition
and tests 2,986,392 scalar coefficients. It recovers both tree
tables directly from the reciprocal and the first-layer expansion
through four arms. At both separable endpoints it checks the
reconstruction there by enumerating the diagonal products
and cancelling the complementary phases in complete regular
polygons. The two moment identities are tested through nine arms.
