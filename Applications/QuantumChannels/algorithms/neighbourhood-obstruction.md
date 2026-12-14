# Why the neighbourhood inequality cannot be universal

The [failure at seven](six-terminal.md#a-limit-at-seven) concerns one estimate used in a proof.
We now show that the inequality itself can fail. The obstruction
even survives allowing all single-qubit pure states in place
of Pauli eigenstates.

**Theorem.** Take $k$ four-cycles with just the vertex $v$ in
common. Use ordinary sites on $H=G-v$ and write
$$
                 \mathcal D=R F_0-E_N F
$$
as in the [proof of (4)](substitution.md#a-coefficient-proof). For $k=19$ the full squarefree coefficient of $\mathcal D$
is separable across each bipartition but not fully separable.
For $k=640$ the same holds for $\mathcal D$ evaluated at positive
coherences of a singular colour-PPT input on $G$.

The thermal state on $G$ itself is fully separable in the
second example by the [block theorem](squarefree.md#what-holds-at-every-size). The distinction matters.
Equation (4) grants us freedom in how to decompose its linear
coefficient. Insisting that the terms omitting the neighbourhood
alone cover the quadratic correction can produce an entangled
remainder.

## The three-site calculation

One component of $H$ is a path with ends $1,2$ in $N$ and middle
site $3$. Let $J,Q,Q'$ denote its contributions to $R F_0,F$
and $\tau_N F$, respectively. Use either full squarefree
extraction on each component or evaluation at identical levels
on the components. All factors before the parity average
multiply across components. The operator to test is therefore
$$
               J^{\otimes k}-\tfrac12
                 (Q^{\otimes k}+{Q'}^{\otimes k}).            \tag{11}
$$
After Hadamards at the ends the three generators become
$Z_1 Z_3,Z_2 Z_3,X_1 X_2 X_3$. List the diagonal entries $d$
and the entries $c$ between complementary strings in the order
$++,-+,+-,--$ of the first two generator signs. Both strings of
a complementary pair give the same entry in these real matrices.
Passing from $Q$ to $Q'$ reverses both signs.

For squarefree extraction the tables are
$$
 \begin{array}{c|rr}
  &d&c\\ \hline
 J&(20,20,20,20)&(4,4,4,4)\\
 Q&(16,8,8,4)&(4,0,0,0).
 \end{array}
$$
Indeed the path has reciprocal coefficients $9$ on all sites,
$3$ on either edge and $1$ elsewhere. With
$r=(1+z_3)/(1-z_3)$ the coefficient of $z_1z_2$ in $R$
is $4r^2$. Multiply by $(I+z_3 K_3)/(1-z_3)$ and extract
$z_3$ to obtain $J$.

For evaluation give the ends coherence $a=3/4$ and the middle
site $b=1/50$. The path denominator is
$(1-a)^2-b(1+a)^2=1/800$. Its value with both end signs
reversed is $2449/800$. The eight sign choices all give positive
values. The minimum ratio of a signed value to the value with
both its end signs reversed is $1/2449$. Indeed the equal end
signs give the two ratios
$$
 \frac{(1-a)^2\pm b(1+a)^2}{(1+a)^2\pm b(1-a)^2}
$$
and their reciprocals, while opposite end signs give one.
Thus $t_v=2449^{-k}$ gives a singular colour pass by expanding
the signed sum in $t_v$. Multiply all three operators on each
path by the same positive denominator $1/800$. We obtain
$$
 d(J)=\frac{2449}{784}(1,1,1,1),\quad
 d(Q)=\frac1{16}(49,7,7,1),\qquad c=b d
$$
for each table.

## Separate decompositions for every cut

In both calculations each of $J,Q,Q',J-Q,J-Q'$ satisfies
$\min d\ge\max |c|$. This proves separability across each
bipartition of a path. In fact pair the strings on each side
of the cut with their complements. On each resulting two-qubit
block subtract the smallest diagonal entry times identity from
the diagonal, leaving a nonnegative diagonal remainder. The
other part is $m I+u X X+w Y Y$, where $m$ is that minimum
and $|u|+|w|$ is the larger absolute antidiagonal entry.
This has a product decomposition in the two indicated bases.
If all three sites are on the same side only positivity is
required. Telescoping each difference of tensor powers in (11)
now proves separability across any specified cut.

## One witness for all single-qubit products

For an arbitrary three-qubit Hermitian matrix let $d_0$ be
the mean of the two diagonal entries at $000,111$. Take $c_0$
to be the real part of their mutual entry, and $c_1,c_2,c_3$
the real parts for the other three complementary pairs. Set
$$
        W=26d_0+5c_0-10(c_1+c_2+c_3).
$$
This linear functional is nonnegative on products. Indeed on
a pure product the four complementary entries have the same
modulus $r\le d_0$. When $r>0$ orient the last three from the
strings of weight one to their complements. Their phases
$\alpha,\beta,\gamma$ sum to the phase from $000$ to $111$.
Putting $x=|\cos((\alpha+\beta)/2)|$ gives
$$
 \cos\alpha+\cos\beta+\cos\gamma
          -\tfrac12\cos(\alpha+\beta+\gamma)
 \le 2x+\sqrt{9/4-2x^2}
 \le 3\sqrt3/2 < 13/5 .
$$
The first bound maximizes over $\gamma$ and the second is
Cauchy--Schwarz. The zero-modulus case is immediate.

In the first table $W(J),W(Q),W(Q')$ are $420,436,64$.
In the second $W(J),W(Q')>0$ and $W(Q)/W(J)=208397/208165$.
Since
$$
 (109/105)^{19}>2,\qquad (208397/208165)^{640}>2,
$$
the tensor functional $W^{\otimes k}$ is negative on (11)
in the respective examples. It is nonnegative on every product
over the $3k$ individual qubits, proving the claim.

For a shorter obstruction in the Pauli cone, let a linear
functional take value one on all path stabilizers $K_S$
except $K_3$, where it takes value minus one. Set it to zero
on every Pauli string outside this list up to sign.
Any subset
of stabilizers using common local axes is contained in
$\{I,K_1,K_2,K_1 K_2\}$ or in a pair $\{I,K_S\}$, as is seen
from the three generators. On each such group the assigned signs
form a character. The functional is therefore nonnegative on
Pauli products. Its values on the first table are $16,18,2$,
and its sixth tensor power gives $-228928$ on (11).

### Removing the articulation point

The failure at positive rates also occurs on a single
two-connected graph. In the second construction put
$t=2449^{-640}$. Add a false twin $w$ of $v$, give it coherence
$u=t/2$, and change the coherence at $v$ to $(t-u)/(1-tu)$.
The effective coherence of the pair is exactly $t$. The
rank-width-one scalar test still passes at equality. Indeed
the two ends of each path are false twins. Join each such pair
to its middle site, retaining the ends, take the union over
paths and join to the marked pair $v,w$. Each path passes
strictly and the final all-minus sum vanishes. Removing any
single vertex leaves this graph connected.

Test the same inequality at $v$, so $w$ is present on the
deleted graph. Compress its operator at $w$ against the
computational vector $|0\rangle$. The old denominator on $H$
is now multiplied by $1-u/t$, and its neighbour reversal by
$1-ut$. In the restriction setting all neighbour variables to
zero the new factor is $1-u$. The compressed numerators are
unchanged because all new gates act trivially at bit zero.
Thus, up to a positive common factor, the compressed remainder
is (11) with the first term multiplied by
$(1-ut)/(1-u)<1+1/2449$. The same witness is still negative
since $(208397/208165)^{640}>2(1+1/2449)$. Compression on one
qubit preserves full separability, so this disproves the
inequality even on two-connected graphs of rank-width one.

[Joint substitution](joint-substitution.md) resolves this obstruction
on the original family by using additional terms of the linear
coefficient in many branches at once. Any such allocation needs
terms spanning a linear number of branches.

## Formalization

Written proof without Lean formalization. Run
`python3 -B neighbourhood_check.py`. The [check](neighbourhood_check.py)
computes the two tables by extraction and evaluation, checks the
signed corners, the five cut bounds and the separating inequalities
with rational arithmetic, and enumerates all 216 Pauli products
on a path. The tensor identities avoid building large matrices.
