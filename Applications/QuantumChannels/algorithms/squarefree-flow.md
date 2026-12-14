# The colour test on every subgraph of $K_{5,n}$

**Theorem.** Let one colour of a bipartite graph have at most five
vertices. Dephase the graph state independently at its sites, at
arbitrary rates. The state is fully separable exactly when its partial
transpose on one colour is positive semidefinite.

There is no restriction on the other colour. In particular for an
arbitrary graph and any cut with at most five qubits on one side,
PPT decides **separability across that cut**. Remove gates within
the parties, apply the theorem and put the gates back. This last
operation may create entanglement within a party.

The proof has two parts.

1. Keep one right site per distinct neighbourhood of size at least two.
   All 26 types together give one graph on 31 sites. We certify the
   [squarefree operator](squarefree.md) $Q$ for **every induced subgraph**
   of this graph, by the integer calculation below.
2. Delete unused types, attach any leaves and isolates by joining,
   then [split each representative](squarefree-split.md) into as many
   copies as desired. This uses the independent coherences and preserves
   preparations over individual qubits. It also preserves the
   [local result](local-separability.md) at positive singular inputs.

The whole simplex on a graph with repetitions is a stronger question.
Combining the [two-copy reduction](squarefree-twins.md) with
[one representative per pair](pair-doubling.md) gives a 47-site
target. The independent-noise theorem does not require that step.

For arbitrarily many terminals the [pair construction](pair-cover.md)
handles every family retaining all neighbourhoods of size two,
with any other sites present. The calculation here includes the
deletions of those pairs too.

## A basis adapted to the terminals

Write $L$ for the five terminals and $R$ for the opposite sites with
neighbourhoods $D_j$. Use the signed stabilizers $\widetilde K_S=h_S K_S$ where
$h_S=(-1)^{|S|+e(S)}$. For each selection $A$ of terminals, partition
$R$ into $I_A,O_A,E_A$ by whether $|A\cap D_j|$ is zero, odd or
positive even. At fixed $A$ use the basis
$$
   P_m \widetilde K_{A\cup o\cup w},\qquad P_m=\prod_{j\in m}(I+K_j),\qquad
   m\subseteq I_A,\quad o\subseteq O_A,\quad w\subseteq E_A .
$$
Indeed this just changes signs and replaces $K_j$ by $I+K_j$
on the sites missing $A$. The latter commute locally with the string.

For $J=m\cup o\cup w$ the initial coefficient in $Q$ is
$(-1)^{|A|+|w|} f_A(J)$ where
$$
 f_A(J)=\sum_{\pi\vdash L\setminus A}(-1)^{|L\setminus A|+|\pi|}|\pi|!
   \prod_{j\in R\setminus J}
      \left(\mathbf1_{j\notin I_A}+2d_j(\pi)\right).
$$
Here $d_j$ counts blocks meeting $D_j$ oddly. In the
[partition expansion](squarefree-layers.md#reusing-certificates-across-the-layer)
the substitution $K_j=P_{\{j\}}-I$ removes the one in each factor
on $I_A$. Equivalently, with $B=(L\setminus A)\cup(R\setminus J)$,
$f_A(J)=[z_B]Z_{I_A\setminus m}/Z_B$. This is nonnegative because
the logarithm retains exactly the terms of $-\log Z_B$ involving
a site outside $I_A\setminus m$.

## The calculation

Process nonempty terminal masks in decreasing binary order, so a
proper subset always comes later. At fixed $A,m,o$ group the subsets
$w$ by the XOR of the masks $D_j\cap A$ over $j\in w$. The first
member in binary order is the representative of the group.

* To transfer a signed coefficient $v$ from $w$ to another member
  $t$, put $S=A\cup o\cup w$ and $C=w\triangle t$. Subtract the column
  $|v|P_m(I+\operatorname{sgn}(v)\widetilde K_S)(I-\widetilde K_C)$. Every site of $C$
  sees an even number of selected terminals, and every selected
  terminal sees an even number of sites in $C$. Hence the factors
  commute locally and $\widetilde K_S \widetilde K_C=\widetilde K_{A\cup o\cup t}$. The extra cost
  is $|v|P_m(I-\widetilde K_C)$ on right sites alone.
* Transfer all entries to the representative and let $q$ be the
  signed sum. If $q\le0$, subtract $|q|P_m(I-\widetilde K_S)$ there.
  This costs $|q|P_m$ on the right.
* If $q>0$, transfer it to a member whose selection $S$ splits as
  $X\sqcup Y$ with terminals on both sides and all crossing degrees
  even. Subtract $qP_m(I-\widetilde K_X)(I-\widetilde K_Y)$. Local commutation and
  $\widetilde K_X \widetilde K_Y=\widetilde K_S$ follow from the degree condition. This costs
  $qP_m$ on the right and adds $qP_m \widetilde K_X$ and $qP_m \widetilde K_Y$ on
  smaller terminal masks. At a newly isolated selected site use
  $-K_j=I-P_{\{j\}}$.

For a split try each nonempty part of the terminals excluding the low
bit. Every site of $t$ must meet it evenly. Sites of $o$ belong to
that side precisely when they meet it oddly. Try subsets of $t$ on
that side and check both terminal parities. Prefer $h_X=-1$.
Every positive sum must admit a split. In particular a singleton
terminal must have only nonpositive sums.

On the right alone start with $f_\varnothing(m)$ at $P_m$. Subtract
the accumulated costs using
$I-\widetilde K_C=\sum_{\varnothing\ne U\subseteq C}(-1)^{|U|+1}P_U$.
If any residual coefficient $a_m$ is negative, require
$$
          \sum_{m\subseteq W}2^{|m|}a_m\ge0\qquad(W\subseteq R).
$$
These are the eigenvalues with positive generator signs exactly
on $W$. The right generators commute locally. Either final test
therefore gives a product preparation.

## What the verifier stores

The largest input has $2^{31}$ stabilizer coefficients. In
[squarefree_flow.cpp](squarefree_flow.cpp) the array `val` stores only
the signed sums. For each partition, sum the signed factors on $E_A$
within each group first, then multiply by the factors on $I_A,O_A$.
For the cost of the initial transfers the unsigned weight is $f_A(J)$.
Sum over $o$ by adding one to each omitted-site factor on $O_A$.
Store these costs in `cycle` indexed by $m,C$. Charge each incoming
update separately in absolute value. This can overpay for transfers
when signs cancel, which is valid since each excess payment is itself
a product column.

For a singleton terminal the initial entries are nonpositive.
Only positive net updates can violate this, so compute individual
entries only there. The resulting right cost is the total initial
unsigned weight less the signed updates. On the right alone only
entries charged a net positive cost need checking unless the eigenvalue
test is used. That test uses the subset zeta transform.

## Coverage

Deleting a terminal gives the [four-terminal theorem](squarefree-four.md).
A terminal of degree below two can be deleted and its possible
bridge glued back. Up to ten distinct right sites use the
[earlier layers](squarefree-layers.md). For the rest, number the
26 types by increasing binary mask. Visit family masks in increasing
order, marking all 120 images of each new mask and checking minimality.
The sieve covers all $2^{26}$ masks before filtering terminal degrees.
The [independent Burnside count](squarefree_layer_counts.py) must
agree for every size after filtering. These are the actual counts.

| Right sites | Representatives | Eigenvalue tests |
|---:|---:|---:|
| 11 | 69,736 | 2,795 |
| 12 | 86,624 | 1,532 |
| 13 | 93,096 | 775 |
| 14 | 86,628 | 339 |
| 15 | 69,756 | 83 |
| 16 | 48,533 | 6 |
| 17 | 29,125 | 0 |
| 18 | 15,044 | 0 |
| 19 | 6,672 | 0 |
| 20 | 2,544 | 0 |
| 21 | 841 | 0 |
| 22 | 243 | 0 |
| 23 | 62 | 0 |
| 24 | 15 | 0 |
| 25 | 4 | 0 |
| 26 | 1 | 0 |
| Total | 508,924 | 5,530 |

Every representative passed in the initial ordering. The last column
counts successful checks by eigenvalues where individual $P_m$
coefficients did not suffice.

## Formalization

Written proof with exhaustive integer verification, without Lean
formalization. Run in this directory with Python 3 and GCC on x86-64
with BMI2. Keep assertions and signed overflow checks enabled. The
verifier uses signed 64-bit and 128-bit arithmetic. Bit masks use
at most 26 right bits and five terminal bits separately.

```bash
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror
       -fsanitize=signed-integer-overflow -fno-sanitize-recover=all)
g++ "${flags[@]}" squarefree_flow.cpp -o /tmp/flow
g++ "${flags[@]}" squarefree_flow_audit.cpp -o /tmp/flow-audit
python3 -B squarefree_flow_check.py /tmp/flow {11..26}
python3 -B squarefree_flow_check.py /tmp/flow --audit /tmp/flow-audit
```

The [driver](squarefree_flow_check.py) checks the orbit counts, passes
batches of family masks to the verifier and requires every graph to
pass. Sizes can be run separately. To replay the largest graph alone,
pipe `67108863` to `/tmp/flow`. For the smaller base cases see the
[earlier verification instructions](squarefree-layers.md#formalization)
and [two-copy calculation](squarefree-twins.md#formalization).

The [audit](squarefree_flow_audit.cpp) uses the same choices of
splits but computes $Q$ independently by direct reciprocal convolution.
It reconstructs the individual columns, checks their local commutators
and subtracts them in the original stabilizer basis. It checks the
excess payments and remaining coefficients or eigenvalues against the
grouped calculation. At sizes 11 through 15 take respectively 64, 16,
4, 2 and 1 equally spaced indices starting at zero in sorted mask order,
rounding down. This replay covers 87 graphs, 9,035,089 columns and
9,437,184 coefficients, including two eigenvalue tests.
