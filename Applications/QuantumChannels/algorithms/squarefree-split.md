# One representative for the last repeated neighbourhood

**Theorem.** Suppose every induced subgraph has a
[Pauli product certificate](squarefree.md). Pick one vertex whose
degree is at most three or whose neighbours lie in a colour of
size at most five. Replace it by an arbitrary positive number of
vertices with the same neighbourhood. For independent dephasing,
PPT on one colour implies full separability of the enlarged state.

This saves one site in the [finite problem](squarefree-twins.md).
For the independent-noise implication on all subgraphs of $K_{5,n}$
it suffices to certify a **56-site graph**. Use five terminals, two
copies of every pair, triple and four-set, and one universal site.
Delete unused sites and restore all other multiplicities by the
two-representative theorem. Split the universal site last.

The order matters. The earlier theorem supplies certificates for
all induced squarefree operators. Here the conclusion concerns the
actual state at each noise input. We have no justification for
iterating this last step.

## Why division becomes possible

Use the notation and estimates of the
[two-representative proof](squarefree-twins.md#what-has-to-be-paid-for).
Delete the chosen vertex, leaving $H$. Let $N$ be its neighbours
and $B=H-N$. We need the one-site decomposition
$$
 M=(R I+X T)(A+Z_{\rm site}D),\qquad
 P+P_Y+P_Z=RA,\quad P\pm TA\succeq_P0,\quad RP-A\succeq_P0 .
$$
The difference here is that we evaluate the series in the variables
of $H$ before splitting the site. Then $R$ is a number and division
by it is harmless even for an even number of copies.

For this evaluation first work with positive definite colour
transpose. Uniformly shrinking the coherences averages all signed
corners with strictly positive weights. The general case follows
by taking a limit in the closed, finitely generated product cone.
Every induced signed polynomial is positive. By deletion each
reciprocal is an absolutely convergent series at the input. Indeed
if $Z=Z_{H-i}(1-z_i D_i)$, the smaller reciprocal gives absolute
convergence for the sign ratio $D_i$ and $0\le z_iD_i<1$.

Write the new coherences as $\tanh x_j$ and $h=\sum_j x_j$.
Grouping even and odd selections in the all-minus test gives
$\cosh h-R\sinh h\ge0$. If $R=1$ the neighbours all have zero
coherence by the singleton terms in $\log R$, so condition on their
computational bits and use the induced certificates. Otherwise
increase $h$ to $\tanh h=1/R$. Independent local dephasing can
restore every original coherence afterwards.

At equality the target, up to positive scale, is
$$
 \frac1{\sinh h}\prod_j(\cosh x_j I+\sinh x_j X_j T)
                \left(A+\Big(\prod_j Z_j\Big)D\right).
$$
Put $a_S=\prod_{j\in S}\sinh x_j\prod_{j\notin S}\cosh x_j$.
Use the [same Pauli substitutions](squarefree-twins.md#separating-the-copies)
as for odd counts. For even $S$ use the Z group with weight
$a_S/\cosh h$ and for odd $S$ the Y group with weight $a_S/\sinh h$.
The Z coefficient is $RD$ and the Y coefficient is $-iTD$.
Thus all transverse terms are correct and each group consumes
total weight one.

In a joint X word put $x=\sum_j\pm x_j$,
$E=(\cosh h-\cosh x)/\sinh h$ and $J=\sinh x/\sinh h$.
The residual is
$$
 P-EA+JTA=E(RP-A)+\tfrac12\sum_{s=\pm1}(1-RE+sJ)(P+sTA).
$$
Here $E\ge0$ and $1-RE\pm J=(\cosh(h\pm x)-1)/\sinh^2 h\ge0$.
Every diagonal block has a product preparation.

## Justifying evaluation

It remains to prove the needed estimates for ordinary power series.
By the [simplex identity](squarefree.md#a-change-of-basis) divided
by the signed polynomial, every coefficient of $F$ is certified.
Indeed the scalar ratios $Z_{H-S}/Z_H$ have nonnegative coefficients
by the logarithm argument. Apply the same identity on the original
graph and extract the first power at the chosen site for $M$.
All coefficients omitting $N$ may still be assigned to the X group,
so $P\succeq_P F_0$. At evaluation the groups converge separately,
since their traces are nonnegative and sum to the convergent trace
of $M$.

The remaining inequality is $RF_0\succeq_P A$. Over denominator
$Z_H$ the numerator is multiaffine in $N$. In any variable $z_i$
there, from degree two on the coefficient is the previous one
times $D_i$ from deletion. Since $D_i$ is coefficientwise nonnegative,
induction on total degree reduces the problem to squarefree powers
on $N$ and arbitrary powers on $B$. The sign average and partition
estimates apply as written. Only the
[star estimate](squarefree-twins.md#the-operator-estimate) and
its extra charge need extending.

Use $(1+z_j)/(1-z_j)$ for each factor of $a_D$ and
$P'=\prod_j (I+z_jK_j)/(1-z_j)$. With the extra terminal $w$,
$$
 F_0=\frac{I+z_w K_w}{1-z_w a_w} P',\qquad
 r_i=a_i+\frac{z_w(a_i a_w-a_{\{i,w\}})}{1-z_w a_w}.
$$
In $p_U=\prod_{i\in U}r_i$ increase by one quarter only the terms
in which exactly one factor supplies a positive power of $z_w$,
giving $c_U$. For $l\ge1$ the coefficient of $z_w^l$ in $F_0$ is
$a_w^{l-1}$ times its linear term. The same holds for the part
of $c_U$ using just one such factor. Thus in $(c_U I-K_U)F_0$
the bound at degree one implies every higher degree. Retain the
constant part of $c_U$ times the degree-$l$ part of $F_0$ and
the single-factor part of $c_U$ of degree $l$ times $P'$. All
unused terms of $c_U F_0$ have certificates.

Take right exponents $l_j\ge1$ on support $V$, initially with
every site meeting $U$. The degree-zero argument is unchanged,
since a positive exponent in a factor of $P'$ gives $I+K_j$.
For the linear term at $w$ set $m=2^{|V|}$ and $W=V\cap N(w)$.
If $W$ is empty use the old argument. Otherwise put
$b=\prod_{j\in W}2l_j$. The linear coefficient of $p_U$ supplies
at least $mb$ identities at the chosen monomial. Assign each
site to a chosen neighbour in $U$ and distribute its exponent
between that neighbour and, when possible, $w$. Take the linear
term at the chosen neighbour $i$ of a fixed site of $W$. The
subtraction of $a_{\{i,w\}}$ removes none of these terms since
that site meets both. The squared ratio contributes $4l_j$ on
each site of $W$.

The cost of all strings is $m(b+1)$ since the corresponding
factor in $a_w P'$ is $(2l_j+1)I+(2l_j-1)K_j$ on $W$. For
$b\ge4$ the quarter covers it. Otherwise $W$ is a singleton of
exponent one and the original joint payment with $I+K_w$ applies.
Restore a site missing $U$ as before, gluing at $w$ with the old
edge operator plus $(2l_j-2)(I+K_j)$.

In the four-neighbour estimate, if $r$ factors in a term of $p_S$
supply positive powers of $z_w$, only $r(4-r)\le4$ pairs incur
the extra quarter. The total surcharge is bounded by
$(1+2\cdot4)p_S/4$, within the original margin of $3p_S$.
This completes the proof.

## Formalization

Written proof without Lean formalization. Run
`python3 -B squarefree_split_check.py` with assertions enabled.
The [check](squarefree_split_check.py) uses direct division for
31,744 scalar estimates with powers through three on the fifth
terminal and two right sites. It also checks 18,808 diagonal words
at rational coherences for two through six copies.
