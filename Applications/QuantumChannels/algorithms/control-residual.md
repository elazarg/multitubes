# Removing one control in the squarefree preparation

The [mixed difference preparation](mixed-cut.md) keeps an auxiliary
edge at a new control in some terms and dephases that control in
the rest. Can we handle the two parts separately when seeking a
mixture over individual qubits? Even the dephased part can be
entangled. On a four-cycle we can quantify the loss from insisting
on Pauli axes, both before and after conditioning on the new bit.

## A subtraction at every cut

Let $H$ be bipartite, $N$ a nonempty subset of one colour,
and $G$ the graph obtained by adding a control $v$ with neighbours
$N$. Use the [squarefree notation](squarefree.md). Put
$$
 F=\prod_{i\in H}(I+z_i K_i)/Z_H,\quad
 R=Z_H(-_N z)/Z_H,\quad
 \tau_N=\operatorname{Ad}\Big(\prod_{i\in N}Z_i\Big).
$$
Write a hat for replacing generators of $H$ by those of $G$.
Put $P=K_v^G$ and
$$
 A=2\widehat Q_H+\widehat{\tau_N Q_H}+P\widehat Q_H,
 \qquad Y_\lambda=[z_{V(H)}]R F-\lambda(2Q_H+\tau_N Q_H).
$$
By deletion at $v$,
$$
 Q_G-\lambda A=\widehat Y_\lambda+(1-\lambda)P\widehat Q_H. \tag{1}
$$
Here $A$ is exactly the part using the first kind of auxiliary
edge at $v$ in the mixed difference proof. Indeed after colour
transpose its eigenvalue divided by $2^{|V(G)|}$ is
$f_H(t)+b f_H(t\triangle N)$ at old plus set $t$ and new plus
bit $b$, as in the attachment calculation. Conditioning (1) on
the computational zero at $v$ gives $Y_\lambda$.

**Theorem.** For $0\le\lambda\le1$, $Y_\lambda$ and
$Q_G-\lambda A$ are separable across every bipartition.
For odd $|N|$, $Y_1$ is even in the cone of the induced
squarefree vertices of $H$.

It suffices to treat $Y_1$. Its dressing is separable at every
cut by conditioning on the outside bit. At $\lambda=0$ use the
[cut theorem](mixed-cut.md) for $Q_G$ and condition for $Y_0$.
Interpolate between the endpoints.

Write $B=H-N$, $F_0=F|_{z_N=0}$, and let $L_i$ be the neighbours
of $i\in N$ in $B$. For $S\subseteq N$ write
$$
 r_S=R^B_{\triangle_{i\in S} L_i},\qquad R_S=[z_S]R,
 \qquad F_S=[z_S]F .
$$
Here $R^B_D=Z_B(-_D z)/Z_B$ and extraction in $N$ sets all
remaining variables of $N$ to zero. All inequalities of scalar
series are coefficientwise. Write $F_o$ for the terms of odd
degree in the variables of $N$. Since $\tau_N F=R F(-_N z)$,
$$
 Y_1/2=[z_{V(H)}](R F_o-F).
$$
When $|N|$ is odd this leaves $[z_{V(B)}]\sum_S R_S F_{N-S}$
over nonempty even $S$. The weights are nonnegative by the
signed logarithm.

For even $|N|$ use
$$
 \Big(\sum_{S\subseteq N}(-1)^{|S|}r_S z_S\Big)F
   =F_0\prod_{i\in N}(I+z_i K_i).
$$
Extracting $z_N$ eliminates $-F_N$ and gives
$$
 Y_1/2=[z_{V(B)}]\left(
 \sum_{|S|\ \mathrm{odd}}(R_S-r_S) F_{N-S}
 +\sum_{\substack{\varnothing\ne S\subsetneq N\\ |S|\ \mathrm{even}}}r_S F_{N-S}
 +(r_N-K_N)F_0\right).                                        \tag{2}
$$
In the last term $K_N$ uses the generators of $H$.
For odd $S$, $R_S-r_S\ge\prod_{i\in S}r_i$. Indeed
$\log R$ retains twice every odd term of $-\log Z_H$ in
the neighbour variables. The singleton coefficients are $2r_i$.
Hence $R_S\ge 2^{|S|}\prod_{i\in S}r_i$ and
$r_S\le\prod_{i\in S}r_i$ by parity in $-\log Z_B$.

## Separating the last term

Fix a cut and undo all internal gates in $H$, leaving the crossing
graph $D$. Put primes on the corresponding ratios computed in
$D$, so $r'_S$ uses only surviving contacts and the background
$D[B]$. We claim
$$
 r'_N\le r_N+\sum_{i\in N}(r_i-r'_i)\prod_{j\in N-i}r_j,
 \qquad r_i\ge r'_i.                                        \tag{3}
$$

Split the vertices according to whether their side in the cut
agrees with their original colour. The graph $D$ keeps all edges
inside the two classes and none between them. Expand the ratios
as exponentials using the coefficients of $-2\log Z_B$.
For each partition of a background monomial use the product
of these nonnegative coefficients as common weight. A block
records the set $U$ of terminals with an odd number of contacts
in it. Its new record $U'$ is empty if it straddles the two
classes, since the logarithm on that support vanishes in $D[B]$.
Otherwise keep only terminals of its own class. In particular
$U'\subseteq U$ and singleton ratios decrease.

The partition contributes to $r'_N$ exactly when every new record
is odd in size. If it fails to contribute to $r_N$, one block has
even old size. Assign that block to a terminal $i\in U-U'$ and
every other block to any member of its old record. This assignment
occurs in the $i$ term of (3), since the designated block prevents
its subtraction. Every other assignment has nonnegative net
weight. This proves (3).

For each $i$ reserve $\prod_{j\ne i}r_j$ copies of
$F_{\{i\}}=(r_i+K_i)F_0$ from the first sum of (2).
The unreserved terms are separable at the chosen cut by the
simplex theorem. After undoing the internal gates, $F_0$ becomes
the corresponding dressed series for $D[B]$ multiplied by
$Z_{D[B]}/Z_B$, which has nonnegative coefficients by
[edge deletion](odd-parity.md). Split $r_i$ into $r'_i$ and
$r_i-r'_i$. The $r'_i+K_i^D$ parts are induced vertices, and
(3) leaves enough to replace $r_N$ in the last term by $r'_N$.

It remains to prepare $(r'_N-K_N^D)F'_0$. Work separately on the
two agreement classes above. Within one class all surviving
terminals $T$ are in the same party. For $T\ne\varnothing$,
divide their computational words into complementary pairs
$x,\bar x$. On each pair the simultaneous flip is a logical
$X$. The old generators at background sites carry a sign from
$x$ and a logical $Z$ precisely at the odd contacts of $T$.
Remove the signs by local $Z$ conjugations. The resulting
operator with either sign of the flip is the coefficient at
one new logical vertex with these odd contacts, with a possible
sign reversal by logical $Z$. It has a cut preparation by the
simplex theorem. The pair is encoded within one party.
With no terminals use the background alone and the zero
negative combination. Across two classes the ratios and flips
multiply. Average the two products with opposite sign choices,
using $(a+b)(c-d)/2+(a-b)(c+d)/2=ac-bd$.
Restore the internal gates to finish the proof.

## The exact three-qubit boundary

Let $H$ be the path $1,3,2$ and $N=\{1,2\}$, so $G$ is a
four-cycle. The greatest $\lambda$ giving a fully separable
$Y_\lambda$ is between $0.942415226$ and $0.942415227$.
The greatest giving a Pauli product preparation is $9/11$.

Apply Hadamards on sites 1 and 2. The generators become
$Z_1Z_3,Z_2Z_3,X_1X_2X_3$. Ordering complementary pairs by the
two $Z$ signs $++,-+,+-,--$, the equal diagonal entries within
each pair and the four complementary entries are respectively
$$
 (68-36\lambda,48-24\lambda,48-24\lambda,32-24\lambda),
 \qquad (16-8\lambda,8,8,4-4\lambda).
$$
This follows by expanding (1), using the reciprocal coefficients
$9,3,3$ on the path and its two edges and one elsewhere.

We give the short phase argument for this slice of the
[GHZ-diagonal criterion of Han and Kye](https://arxiv.org/abs/1608.01908).
Divide the complementary entries by the smallest diagonal.
Writing $u=1-\lambda$ gives $(x,y,y,z)=(1+u,1,1,u/2)/(1+3u)$.
Full separability means that this vector is an average of
$(\cos a,\cos b,\cos c,\cos d)$ with $a+d=b+c$.
Indeed for a pure product all four complementary entries have
the same modulus and the stated phase relation. The modulus is
bounded by the mean of either pair of opposite diagonal entries,
so the mixture has enough weight, filling any shortfall with a
zero vector. Conversely any such phases come from equatorial
products by solving for the three local phases. Average with
the complex conjugate and twirl by even products of $Z$ to keep
only diagonal and complementary entries. Fill the remaining
diagonal in the computational basis.

Consequently
$$
 2y^2-1\le \mathbb E\cos(b+c)=\mathbb E\cos(a+d)
       \le xz+\sqrt{(1-x^2)(1-z^2)}.                          \tag{4}
$$
For the first inequality square $(\cos b+\cos c)/2$ and use
Jensen. For the last, use Cauchy--Schwarz on the centred unit
vectors at angles $a,-d$. Conversely take
$a=\arccos x,d=-\arccos z$. By (4) we have
$y\le\cos((a+d)/2)$. Choose $b,c$ symmetrically about their
mean $(a+d)/2$ to attain this average cosine and randomly
exchange them. This proves sufficiency.

At the displayed endpoints $2y^2-1-xz>0$, and squaring reduces
(4) to $81u^4+162u^3-35u^2-68u+4\le0$, true at the lower
endpoint and false at the upper. Convexity along the line and
the pass at zero give the threshold. For Pauli products the
nonzero real patterns are the sign vectors of product one.
They are the four Walsh rows and their negatives. The sum of
absolute Walsh coefficients of $(x,y,y,z)$ after division by
four is $\max(x,(x+2y-z)/2)$, giving the claimed $9/11$.

## A product direction beyond the Pauli axes

The gap persists before conditioning. In (1) on the four-cycle
the Pauli threshold is $1/2$, but $\lambda=5/7$ admits a full
product preparation. Here we give a lower bound on the
unrestricted threshold.

There is a useful column on any induced star. Use Bloch vectors
$(0,\sin\theta_i,\cos\theta_i)$ on its leaves,
$(\cos\Theta,\sin\Theta,0)$ at its centre $j$, with
$\Theta=\sum_i\theta_i$, and computational zeros elsewhere.
Twirling by the graph stabilizers gives, up to normalization,
$$
 I+\sum_{S\subseteq N_*}
  \cos(\Theta-|S|\pi/2)
  \prod_{i\in S}\sin\theta_i\prod_{i\in N_*-S}\cos\theta_i
     K_{S\cup\{j\}},                                        \tag{5}
$$
where $N_*$ is the chosen leaf set. The leaves have zero $X$
expectation, so every nonconstant term must select the centre.
Each selected leaf supplies $XZ=-iY$ and the centre carries
$Z^{|S|}X$, giving the displayed cosine. The coefficients sum
to one by complex multiplication, so the column lies on the
singular face.

Write $K_{13}$ for $K_{\{1,3\}}$ and similarly, with $v=4$.
On this graph define a functional on stabilizers by $h_S$ except
for reversing the sign at $123$ and $124$, and zero on the other
Pauli directions. On locally commuting subgroups these signs
are a character. Indeed the correction exponent is
$s_1s_2(s_3+s_4)$ on binary membership bits. If a subgroup
element has odd second-colour parity, local commutation at
sites 1 and 2 forces every element with even second parity
to have both first bits zero. All elements with odd second
parity then have the same first bits. This proves linearity.
The original signs $h_S$ are characters there by colour transpose.
Thus the functional is nonnegative on Pauli products, by summing
the character against the signs of the product eigenstate.
It takes value $4-8\lambda$ on (1).

For both $\lambda=1/2$ and $5/7$ put $p=1-\lambda$ and $q=9-3\lambda$.
Use the following common sum, with $[a,b]=(I+a)(I+b)$,
$$
 \begin{aligned}
 &p([-K_{12},-K_{34}]+[K_{12},K_{134}]+[-K_{123},K_{124}])\\
 &+q[K_1,K_2]+4[-K_1,K_2]+4[K_1,-K_2]+3p[K_3,K_4]\\
 &+6p(I+K_4)+3p(2I+K_{14}+K_{24}).
 \end{aligned}
$$
At $1/2$ add $6(I+K_3)+5(2I+K_{13}+K_{23})/2$.
At $5/7$ add $18(I+K_3)/7$ and $50/7$ times the column
$$
 I+(12K_3+8K_{13}+8K_{23}-3K_{123})/25.
$$
This is (5) with $\tan\theta_1=\tan\theta_2=1/2$.
All paired factors commute at each site. Expanding gives (1)
in both cases. At zero use the ordinary cycle certificate.
The strict gap concerns a correlated subtraction from the full
vertex. The original independent-noise conjecture remains open.

Arbitrary axes also resolve the [degree-four Pauli
obstruction](odd-parity.md#one-additional-product-restores-separability)
in the one-site induction.

## Formalization

Written proof without Lean formalization. Run
`python3 -B control_residual_check.py` in this directory with
assertions enabled. The [checker](control_residual_check.py)
compares 136,194 coefficients and checks 4,186,594 cut eigenvalues
on 2,330 cases through six old sites, including the comparison
(3) at all even degrees. It also checks the rational bracket,
the character and both four-site expansions.
