# Keeping both ends of every edge in a matching separate

Take a bipartite graph under independent phase noise. Transpose
one colour. Choose a set $H$ of sites to be treated as a single
party. Suppose the graph induced on the other sites $B$ is a
matching with possible isolates.

**Theorem.** If the colour transpose is positive, it is separable
over $H$ and every individual qubit of $B$. The edges from $B$
to $H$ are arbitrary. The same conclusion holds for the original
state when $H$ lies in one colour. In general the theorem concerns
the transposed state, since undoing a transpose on part of $H$
need not preserve positivity on that party.

Consequently a witness evaluated on the colour transpose,
nonnegative on products that allow any joint state on $H$, must
leave at least two incident edges outside $H$ to detect a failure.
This applies to every choice of $H$ separately. The preparations
can depend on $H$.

The proof gives a stronger extension property. It suffices to
know the sign distribution on the slice where all sites of $B$
have minus signs. Any nonnegative weights on that slice extend
by the same product construction. The [independent control
preparation](cut-preparation.md) covers the case without edges
inside $B$. A single edge needs only two choices of complex
product amplitudes before averaging over stabilizers.

## An extension for any induced graph

Write $F=G[B]$, $m=|B|$, $M$ for the binary adjacency from $B$
to $H$ and $\chi_u(y)=(-1)^{|u\cap y|}$. Add masks by XOR. Use
unnormalized colour-transpose eigenvalues, with plus signs on
the displayed mask and minus elsewhere,
$$
 Z_F(y)=\sum_{S\subseteq B}(-1)^{|S|+e_F(S)}t_S\chi_S(y).
$$
Work first at a strict pass. Induced sums are positive by averaging.
For $u,b\subseteq B$ put
$$
 w_F(u,b)=2^{-m}\sum_y\chi_u(y)\frac{Z_F(y+b)}{Z_F(y)}.        \tag{1}
$$
Then for $x\subseteq H$ and $q(x)=Z_G(x,0)$,
$$
 Z_G(x,b)=\sum_u w_F(u,b)q(x+Mu).                             \tag{2}
$$
Indeed, fixing a selection $S$ in $H$ gives the factor
$Z_F(M^T S+b)$ instead of $Z_F(M^T S)$. Fourier inversion
of (1) gives exactly the required multiplier. Formula (1)
factors over the components of $F$.

Give each vertex in $B$ a private auxiliary leaf. On this graph
let $W_F$ have eigenvalues (1) in the graph basis with **minus**
bits $u$ on the leaves and **plus** bits $b$ on $B$. Group all
the leaves. Suppose $W_F$ has a product preparation over that
group and the individual sites of $B$. Start on $H$ with the
graph projectors of $G[H]$ weighted by $q(x)$. On $H$ and the
leaves apply the one local linear map
$$
  2^{m/2}\sum_z |z\rangle\langle z|\otimes\langle M^Tz|.
$$
Indeed the leaf bits now give exactly the crossing graph phases
and the sign $\chi_{Mu}(z)$, with the normalization cancelling
the leaf amplitudes. Each pair of projectors goes to the graph
projector of label $(x+Mu,b)$. This proves the claim by (2).
In particular, proving this property of $W_F$ for all bipartite
$F$ would suffice for unrestricted full separability, by taking
$H$ to be one site.

## How to construct a column

Choose a complex number $a_i$ per control and put
$$
 f(z)=\sum_{S\subseteq B}(-1)^{e_F(S)}\chi_S(z)\prod_{i\in S}a_i.
$$
Suppose $f$ has no zero. On the leaves take the joint vector of
amplitudes $1/f(z)$, and on each control take $|0\rangle-a_i|1\rangle$.
Dephase in the graph basis by averaging the stabilizer group.
Every stabilizer is a product of local Paulis. The resulting
eigenvalues are
$$
 C(u,b)=\left|2^{-m}\sum_z\chi_u(z)\frac{f(z+b)}{f(z)}\right|^2. \tag{3}
$$
This follows by taking the graph basis inner product, summing
over control bits first. In particular the row $b=0$ is the unit
mass at $u=0$ as in (1).

For a single site of coherence $s$ take $p^2=\mathrm i A$,
$A=2s/(1-s^2)$, and $a=p/(1+\sqrt{1+p^2})$ with principal
square root. Thus $2a/(1-a^2)=p$. The row $b=1$ has entries
$|1+p^2|,|p|^2$, which are $(1+s^2)/(1-s^2),A$ as required.

## One edge

Let the coherences be $s,t$. Write
$$
 A=\frac{2s}{1-s^2},\quad B'=\frac{2t}{1-t^2},\quad
 U=\frac{1+s^2}{1-s^2},\quad V=\frac{1+t^2}{1-t^2},\quad r=AB'.
$$
Strict passage gives $1-s-t-st>0$, so $r<1$ by multiplying
the four signed values. Here are all the nontrivial entries of
$(1-r^2)w_F$ with columns in order $0,1,2,12$ (site sets).
In the table write $D=B'$.
$$
 \begin{array}{c|rrrr}
 b&0&1&2&12\\\hline
 1&U&AV&A^2DV&rU\\
 2&V&AD^2U&DU&rV\\
 12&UV&AV^2&DU^2&rUV
 \end{array}                                                  \tag{4}
$$
To check it, multiply the Walsh polynomial of each row by
$1-sx-ty-stxy$ modulo $x^2=y^2=1$. This gives $1-r^2$
times the same polynomial $1-sx-ty-stxy$ with signs flipped
on the row set.

Take $p^2=\mathrm i A$, $q^2=\mathrm i\epsilon D$ for
$\epsilon=\pm1$. Use the single-site rule above to obtain $a,c$
from $p,q$. Put $P=(1+a^2)/(1-a^2)$ and $Q=(1+c^2)/(1-c^2)$.
Thus $|P|^2=U$, $|Q|^2=V$. The polynomial is
$f=1+ax+cy-acxy$ with $x,y$ the two signs. The product of its
four evaluations is $(1-a^2)^2(1-c^2)^2(1-p^2q^2)$, nonzero.
The Fourier amplitudes in (3), multiplied by $1-p^2q^2$, are
$$
 \begin{array}{c|rrrr}
 1&P&-pQ&-p^2qQ&pqP\\
 2&Q&-pq^2P&-qP&pqQ\\
 12&PQ&-pQ^2&-qP^2&pqPQ
 \end{array} .                                                \tag{5}
$$
Again multiply by $f$ and use $x^2=y^2=1$ to verify each row.
Taking absolute squares gives exactly (4). The only discrepancy
is the common denominator $(1+\epsilon r)^2$. Choose the sign
with probability $(1+\epsilon r)/2$. The mean reciprocal
denominator is $1/(1-r^2)$, and the unchanged row $b=0$ still
has mass one. This proves (1) for an edge. Tensoring over
components proves the theorem at a strict pass. Shrink all
coherences by the same factor below one and pass to the limit
for a singular pass. Independent dephasing mixes every sign
label with positive weight, and the separable cone is closed.

## Why the complex amplitudes matter

Even allowing an arbitrary joint state on the two leaves, one
cannot restrict both controls to Pauli eigenstates for an edge
with $s,t>0$. Consider the functional
$$
 -\sum_u w(u,0)+\sum_{b=1,2,12}\eta_b\sum_u\chi_b(u)w(u,b),
 \qquad (\eta_1,\eta_2,\eta_{12})=(1,1,-1).
$$
On (1) it is $-1+Z_0/Z_1+Z_0/Z_2-Z_0/Z_{12}$, with $Z_b=Z_F(b)$.
Multiplying by $Z_1 Z_2 Z_{12}$ gives
$-4st(3+s^2+t^2-s^2t^2)<0$.

For any product with the stated restriction the graph probabilities
are invariant under applying the two chosen control Paulis.
On control $i$ with partner $j$ the label shifts $(u,b)$ for
$Z,X,Y$ are $(0,i),(i,j),(i,12)$ respectively. Hence probabilities
are constant on cosets of the two shifts. Discard every coset
meeting $b=0,u\ne0$, where the target vanishes. For completeness
the surviving coset counts, ordered $Z,X,Y$ on each site, are
$$
 \begin{pmatrix}1&2&1\\2&1&1\\1&1&2\end{pmatrix}.
$$
Summing the four functional signs on each gives zero. This
finite test concerns the extension operator. Its contraction
may still admit Pauli products.

## Where the same amplitudes stop working

On the three-site path with all coherences $1/5$, no probability
law on the three signs in $p_i^2=\pm\mathrm i A_i$ works in (3).
Even the linear span misses (1). This rules out a direct iteration
of the sign rule. The [path witness](path-transfer.md) rules out every product
preparation for this extension operator. The [compression
theorem](three-controls.md) recovers the desired conclusion
for all physical inputs on the path.

Here is a small exact certificate. With $\sigma=\pm1$ the proposed
amplitudes are
$$
 a_\sigma=\frac{(1+\sigma\mathrm i)\sqrt5}
                     {\sqrt{24}+5+\sigma\mathrm i}.
$$
Changing the sign of a square root of $p_i^2$ just translates
$z$ in (3), and reversing all three signs conjugates the vector.
Fix the first sign positive and take the last two in order
$++,+-,-+,--$. Use the five entries at $b=\{1\}$ (first endpoint)
with $u=0,1,2,3,4$ in binary order, first site least significant.
Append the same entries of (1) as a fifth column. Reducing the
result modulo 241 by sending $\mathrm i,\sqrt{24},\sqrt5$ to
$64,54,103$ gives
$$
 \begin{pmatrix}
 155&208&148&164&128\\
 49&60&14&60&93\\
 94&224&15&173&74\\
 83&38&94&38&5\\
 112&118&23&118&121
 \end{pmatrix}.
$$
The three square classes are independent. All denominators are
units under this reduction, with conjugation performed before
reduction. The determinant is 78 modulo 241, proving the claim.

## Formalization

Written proof without Lean formalization. The [checker](matching_controls_check.py)
tests both row identities in the four-element sign algebra and
compares the extension with direct signed sums. It also verifies the path minor. The extension
criterion uses no assertion that every separable output of (2)
requires a separable $W_F$.
