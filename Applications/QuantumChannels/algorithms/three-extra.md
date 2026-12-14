# Three sites of arbitrary degree

**Theorem.** In a bipartite graph suppose that on one side at
most three vertices have degree above two. There is no condition
on the other side. Then every induced subgraph has a squarefree
Pauli certificate. This also holds with the condition imposed
separately in each block, choosing either side in each one.

Thus the colour partial transpose decides full separability under
independent phase flips, including the local equivalence at a
connected positive singular threshold. For example, insert a
qubit in each edge of any loopless multigraph. Add three new
qubits, each joined to any subset of the original vertices.
Their neighbourhoods can overlap arbitrarily. Another consequence
covers every bipartite block with at most **seven** vertices of
degree greater than two, by taking the smaller count over the
two colours.

For independent noise the [joint substitution theorem](joint-substitution.md)
allows copies of each additional site when its degree is at most
seven or there are at most ten terminals. In particular the result
covers six terminals with arbitrary pairs and three distinct larger
neighbourhoods, all with arbitrary multiplicities.

The [incidence proof](incidence-split.md) gives a stronger bound
than its own induction needs. We use the spare factor of two to
handle terminals attached only to the exceptional sites.

## A comparison for two masks

Use the notation of (4) in the incidence proof. In this calculation
all ratios are on a graph $L$ unless indicated otherwise. First,
$R_J$ is increasing in the mask $J$ for ordinary inclusion.
Adding $i$ outside $J$ increases the numerator by
$2z_i Z_{L-i}(-_{J+N_L(i)}z)$. Dividing by $Z_L$ gives a
nonnegative series, since $Z_{L-i}/Z_L$ and all sign ratios
have nonnegative logarithms. Here $+$ between masks is symmetric
difference.

**Lemma.** If $|A\setminus D|\le1$, then
$$
                 R_A R_{A+D}\le 2R_A R_D.                     \tag{6}
$$
If $A\subseteq D$ this follows from monotonicity with factor one.
Otherwise write $A=J\cup\{i\}$ and $D=J\sqcup Y$ with
$i\notin D$. On $B=L-i$ write $W=N_L(i)$ and set
$$
 a=R_J^B,\quad b=R_Y^B,\quad d=R_D^B,\quad r=R_W^B,\quad
 p=R_{J+W}^B,\quad q=R_{Y+W}^B,\quad t=R_{D+W}^B .
$$
By deletion,
$$
 R_A=a+z_i(ar+p),\qquad
 R_D=d+z_i(dr-t),\qquad
 R_{A+D}=b+z_i(br+q).
$$
In $R_A(2R_D-R_{A+D})$ the constant in $z_i$ is
$a(2d-b)\ge0$. The linear coefficient is
$$
              2(ar+p)(d-b)+2a(dr-t)+bp-aq .
$$
Let $O_M$ keep the terms odd on $M$. We have
$$
 aq-bp=2ab(O_J r-O_Y r)\le2ab O_D r
       \le 2ad O_D r=a(dr-t).
$$
Indeed $p=a r(-_J z)$, and similarly for $q,t$.
A term odd on $J$ and even on $Y$ is odd on $D$, and $b\le d$.
This proves (6).

## Keeping the same preparation

Mark any terminal $f$ on the left, with $N=N_G(f)$ on the right
and $L=G-f$. We claim the following version of (4) for a single
choice of the transverse cost $C$.
$$
            \tau_N C=C,\qquad
            \tau_T C\le_P 2 R_T^L R_{N+T}^L F_L
            \quad\text{for all right masks }T.                 \tag{7}
$$
First suppose we already have certificates on $G$ and all its
induced subgraphs. The entire $f=0$ diagonal of $[z_f]F_G$ is
$R_N^L F_L$. Hence $C\le_P R_N^L F_L$. Average the preparation
with its conjugate by $K_f$ to obtain $\tau_N C=C$. Now
$$
                 \tau_T C\le_P R_N^L R_T^L F_L
$$
by sign comparison. When $|N|\le3$, one of $T,N+T$ contains
at most one member of $N$. Use it as $A$ and the other mask
as $D$ in (6). Invariance gives (7) for both choices, with no
further change of preparation.

To use this observation without circularity, induct on the order
of $G$, proving certification and (7) together. As in the
incidence proof it suffices to treat full degree.

* For any marked terminal with a degree-two neighbour apply the
  step of that proof. Every smaller graph used there still has at
  most three right sites of degree above two. The merged cost
  bound is now $2rsF_B$, precisely the allowance in the transverse
  test. Every subsequent cost bound in the proof of (5) doubles,
  as does the target. The remainder is exactly twice (5).
  This proves certification and (7) for each such terminal using
  only smaller instances. A neighbouring right leaf also gives
  both conclusions by the edge step, with the same factor of two.
* Thus if any right vertex has degree one or two we have a
  certificate for $G$. Otherwise, after dropping isolates, at
  most three right vertices remain. Apply the
  [three-terminal theorem](squarefree-bundles.md) with colours
  exchanged. This supplies certification in every case.
* Every terminal still needing (7) now has at most three
  neighbours. Apply the preceding diagonal comparison.

This closes the induction. Gluing, the simplex expansion and the
threshold span argument yield the stated conclusions.

## What a failure would require

The same reasoning restricts a smallest failure of (7) on arbitrary
bipartite graphs. Marking a terminal on either side is allowed.
If the graph itself is certified, the marked vertex has at least
four neighbours, all of degree at least three. If the full graph
has no certificate, it has minimum degree at least three. Indeed
any degree-two vertex would allow the induction at one of its
neighbours, and a leaf or isolate is removable.

The comparison (6) cannot simply be extended to two private
contacts on each side. With four isolated vertices partitioned
into two pairs, the full coefficient of $R_A R_{A+D}$ is four
times that of $R_A R_D$. The transverse cost itself can still
satisfy (7), as the [star calculation](hub-reduction.md#how-much-of-the-diagonal-must-be-copied)
illustrates.

The [marked path reduction](outerplanar.md) preserves even (4)
when shortening certain paths away from the marked vertex. It
handles arbitrary masks when deleting the mark leaves an
outerplanar graph.

For independent noise, one original terminal can have
[arbitrary multiplicity](terminal-copies.md) without any restriction
on its degree.

The [weighted comparison](diagonal-weights.md) sharpens (6) by
bounding the two choices of presence or absence of the private
contact separately. Its general version also treats any number
of private contacts.

The [exact transverse price](transverse-price.md) shows that uniform
versions of (4) and (7) on all bipartite graphs are equivalent.

## Formalization

Written proof without Lean formalization. Run
`python3 -B three_extra_check.py` with assertions enabled.
The [checker](three_extra_check.py) tests the deletion and
odd-part calculation against direct division on all labelled
bipartite graphs with four or five contact sites and two
opposite sites. Fix the private site and assign all others
independently to $J,Y$ or neither. The checks compare 11,059,200
coefficients.
