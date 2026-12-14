# Three sign words can be indispensable at one temperature

Does the conflict between [one-colour costs](colour-reserve.md)
survive the product structure of independent noise? It survives
even at a common temperature, with every demand fixed by the same
fraction of the available increase above the all-minus word.

Write $A=\prod_{i\in V}(I+t_iK_i)$ at a positive singular pass
on a bipartite graph with sides $L,R$. At right generator signs
$x$ put
$$
 D(x)=\prod_{j\in R}(1+t_j x_j),\qquad
 \delta(x)=D(x)-D(-).
$$
For $0\le\gamma\le1$ ask whether we can withdraw $\gamma\delta$
while retaining a Pauli preparation. In the allocation inequality
this replaces the right hand side by $(1-\gamma)\delta(x)$.
At $\gamma=0$ this is exactly the Pauli version of the original
question. A larger $\gamma$ leaves less room for the variation in
cost across words.

## How many words can a failed test need?

Use the binary neighbourhood matrix $M$ with rows on the left.
Identify subsets with indicator vectors. Keep the following
nonempty right sets $T$ in a family $\mathcal D$.
$$
 \text{There is a nonempty }S\subseteq L\text{ with }
          S\cap MT=\varnothing,\qquad T\cap M^\top S=\varnothing .
                                                               \tag{1}
$$
Equivalently all degrees between the two sets are even.
For a word $x$ other than all minus set
$$
 v_x(T)=\frac{1-(-x)_T}{\delta(x)}\qquad(T\in\mathcal D).
                                                               \tag{2}
$$

**Theorem.** Require the all-minus condition throughout. To test
the allocation inequality with fraction $\gamma$ it suffices to
test collections of words whose vectors (2) are linearly independent
and lie together on a face of
$\operatorname{conv}(\{0\}\cup\{v_x\})$ excluding zero.
The splitting may depend on the collection. Thus at most
$|\mathcal D|$ additional words need be tested together.
If there are no such vectors, the all-minus condition alone suffices.

**Proof.** Fix a splitting satisfying the all-minus condition.
For each group $C$ write its exact cost as $m_C(-x)$ in the
[notation of the cost formula](colour-reserve.md). Its Fourier
support lies in the right-only subgroup spanned there by taking
products of group elements that cancel on the left. Every nonempty
$T$ in that subgroup is compatible with a string in the group
selecting some nonempty $S$ on the left. Local commutation at
the selected sites is exactly (1). Thus for some vector $b$
depending on the splitting, the total increase in cost from
all minus, divided by $\delta(x)$, is $b\cdot v_x$.

The set of simultaneous upper bounds on these normalized increases
is an upward closed convex polyhedron. Indeed the all-minus value
of each group is linear once its prescribed minimizer is imposed,
and the other costs are maxima of finitely many linear forms.
If there is no splitting at all at all minus we are done. Otherwise,
if the constant bound $1-\gamma$ fails, separation gives a
probability distribution on the words whose weighted average
increase exceeds $1-\gamma$ for every admissible splitting.
The weights can be taken nonnegative by upward closure.

Let $v$ be the corresponding average of (2). It is nonzero since
$1-\gamma\ge0$. Extend the ray through $v$ to its last point in
the convex hull. This only increases the violation. A supporting
face there excludes zero, since some defining inequality tight
there must stop further scaling. Represent the last point as a
convex combination of affinely independent vertices on this face.
They are linearly independent because the supporting hyperplane
misses zero. The resulting distribution still certifies failure,
which proves the claim. $\square$

For example, if a right set $P$ of plus signs splits into two
nonempty sets never both met by any $T\in\mathcal D$, its word
can be dropped. The numerator in (2) adds across the split while
$\delta$ is strictly superadditive, by expanding
$D(-)\prod_{j\in P}\frac{1+t_j}{1-t_j}$ and subtracting $D(-)$.

## A sharp thermal example

Take a six-cycle and add two left sites, each joined to all three
right sites. Label the left sites $0,\ldots,4$ and the right sites
$5,6,7$, with respective neighbourhoods $0134,0234,1234$.
Number a word by its set of minus signs on the right, using
bits $1,2,4$ in that order. Thus word $7$ is all minus.
Put the same coherence $t$ at all eight sites. Take the root in
$(0.128224256235,0.128224256236)$ of
$$
 Z(t)=1-8t+4t^2-20t^3+6t^4+16t^5+4t^6-4t^7+t^8 .
$$
All other colour-transpose eigenvalues are strictly positive there.

**Theorem.** The greatest simultaneous fraction is
$$
 \gamma_*=\frac{3-12t-12t^2-30t^3+4t^4-24t^5+24t^6+2t^7-3t^8}
                    {12t(1-t)}
 \in(0.89542,0.89543).                                        \tag{3}
$$
If any one of words $1,2,4$ is exempted from the withdrawal, the
greatest common fraction on all remaining words becomes
$$
 \gamma'=\frac{2-10t+2t^2-32t^3+40t^4+2t^5-6t^6+2t^8}
                   {6t+2t^3}
 \in(0.89719,0.89720).                                        \tag{4}
$$
In particular at $0.896$ all pairs of constraints pass, yet the
three words $1,2,4$ alone prevent a simultaneous allocation.

**Proof.** We give the certificate details so the small gap can
be checked without an optimizer. Write
$E_x=2^{-3}\sum_{T\subseteq R}x_T K_T$ for the right spectral
projectors. For a set $J$ of charged words the target is
$$
                  A-\gamma\sum_{x\in J}\delta(x) E_x .
$$
The [certificate file](thermal_budget.txt) treats all seven
nonconstant demands and then omits word $4$. The other omissions
follow by symmetry. Each section starts with eight rows describing
a functional on stabilizer coefficients. Subtract four from each
digit, using the left selection as column and the right selection
as row in binary order.

The [verifier](thermal_budget_check.py) tests both functionals
on all characters of all $573$ distinct subgroups surviving a
choice of axes. All values are nonnegative. On $A$ the values are
the respective numerators of (3) and (4). On the eight $E_x$
in order they are
$$
                (0,1,1,0,1,0,0,0),\qquad
                (1,0,0,0,0,0,0,1).
$$
This gives the denominators and proves the upper bounds. The
first functional ignores all words except $1,2,4$, so the
obstruction persists even if the splitting is unconstrained at
all other words except all minus.

For attainment the remaining lines give signed generators of
Pauli columns. Absolute values are selection masks and signs
specify the character. Sum each column over the permutations of
the right sites preserving the omission, permuting the three
degree-two left sites accordingly, and over both permutations
of the two universal sites. The two lists have $58$ and $117$
orbit sums. The verifier checks local commutation, then solves
for the weights by rational elimination after multiplying the
target by eight times its denominator. All polynomials are reduced
modulo $Z$. All $256$ coefficients agree in each case and every
weight is strictly positive throughout the isolating interval
in its reduced representation. Interval bounds on $Z'$, the
other $255$ signed sums and the two fractions verify the root,
the pass and the displayed gaps. $\square$

This is a conflict for withdrawing weight from a thermal state.
The state itself has a Pauli preparation. The result leaves open
whether a simultaneous allocation always exists at $\gamma=0$.

## Formalization

Written proof and exact integer and rational certificates without
Lean verification. Run `python3 -B thermal_budget_check.py` in this directory.
The verifier uses only Python and the local squarefree recurrence.
