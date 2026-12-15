# Exceptional sites in a random background

The uniform threshold on a fair bipartite graph with $n$ sites
per colour is asymptotic to $(\log 2)/n$. How far may individual
sites depart from the uniform coherence? A parity calculation
gives two answers, one allowing large changes at every site and
one allowing a much weaker background.

**Theorem.** Take independent fair edges between the two colours.
With probability tending to one the colour transpose decides
full separability simultaneously for all inputs in the following
two classes.

1. Every site has coherence at least $\log(7/4)/n$. There is no
   further restriction on the individual coherences in $[0,1]$.
2. All sites except at most two have coherence $c/n$, where
   $c>0$ is fixed. Choose the exceptional sites and their rates
   arbitrarily, even after seeing the graph.

In the second assertion one can take all $c$ in any fixed
compact subinterval of $(0,\infty)$ simultaneously. At every
connected positive singular pass covered here the same test
also works locally for arbitrary perturbations of the state.
In both cases the preparation uses local Pauli bases.

The [exceptional-site reduction](dense-parity.md#why-the-box-matters)
would settle the unrestricted conjecture if the second assertion
held with any fixed number of exceptions. The first assertion
allows any number but puts a floor on the coherences. In fact
even finitely many exceptional sites with arbitrarily small
backgrounds pose a different problem.

## Two facts about a typical graph

We work along any sequence with the following properties.
The maximum absolute signed sum of the edge sign matrix
($-1$ on edges, $+1$ elsewhere), with a sign per row and
column, is $o(n^2)$. Also for any fixed number of sites of
one colour every neighbourhood pattern on them occurs with
frequency $2^{-k}+o(1)$ on the opposite colour, uniformly in
the choice of the $k$ sites. The first property follows from
the [discrepancy estimate](dense-parity.md#random-graphs).
For the second, each count is a sum of independent indicators.
A union bound over the polynomially many choices suffices for
fixed $k$. One can impose both properties on events of probability
tending to one, by increasing the cutoff for $k$ sufficiently
slowly and decreasing the errors sufficiently slowly.

Write $t_i=c/n+p_i$, with the background $c/n$ omitted on
the two designated sites in case 2, so $p_i=t_i$ there and
$p_i=0$ elsewhere in that case. In case 1 take $c=\log(7/4)$.
Use limiting notation, passing to a subsequence with $c$
converging to a positive constant if necessary. Put
$$
 a=e^c,\quad d=a-1,\quad b=1/a,\quad \alpha=1-b,\quad r=\sqrt a.
$$
The all-minus sum on the background is $2b-1+o(1)$ by the
discrepancy estimate. A pass remains a pass under local
dephasing, so we need only treat $0<d\le1$ in the limit.
Errors below are additive $o(1)$ unless specified otherwise.

## The effect on an arbitrary set of sites

For a set $J$ write $h_J=(-1)^{|J|+e(J)}$ and $p_J=\prod_{i\in J}p_i$.
For any $U$ put
$$
 Z_U(p)=\sum_{J\subseteq U} h_Jp_J,\qquad
 P_L(U)=\prod_{i\in U\cap L}(1-p_i),\qquad
 M(U)=\prod_{i\in U}(1+p_i)
$$
and likewise for $P_R$. Suppose first that $\sum p_i$ is
bounded. Keep the whole background and retain the increments
$p_i$ only on $U$. The all-minus sum is
$$
 \Phi(U)+o(1),\qquad
 \Phi(U)=Z_U(p)-\alpha(P_L(U)+P_R(U)).                        \tag{1}
$$
Indeed expand in the increments. Given a selected set $J$
of increments, the background sites selected must avoid $J$.
Mixed background selections contribute $o(1)$ by fixing all
but one site per colour and applying discrepancy to the last
edge. With background only on the left, the nonempty selections
give $-\alpha$ if $J$ misses the right, and zero in the limit
otherwise by fair parity. Exchange the colours for the other
term. This proves (1). All estimates for bounded $|J|$ are
uniform. Larger sizes can be discarded with arbitrarily small
error by the exponential tail bound
$\sum_{|J|>k}p_J\le\sum_{j>k}(\sum p_i)^j/j!$ and the background
mass bound $e^{2c}$.

At a pass, $\Phi(U)\ge-o(1)$ for every $U$. Also
$Z_U(p)\le P_L(U)P_R(U)$, since adding a site of coherence
$p_i$ subtracts at least $p_i$ times the previous sum by
sign monotonicity on the passing restriction. To bound each
product below, take just the corresponding colour in (1).
Thus
$$
 P_L(U),P_R(U)\ge d-o(1),\qquad
 \frac{1}{P_L(U)}+\frac{1}{P_R(U)}\le\frac1\alpha+o(1).
$$
In particular
$$
 \exp\Big(\sum_{i\in U}p_i\Big)\le\frac1{P_L(U)P_R(U)}
       \le m+o(1),\qquad m=\frac{a^2}{4d^2}.                 \tag{2}
$$
This removes the boundedness assumption in case 1. If the sum
exceeded one, reduce the increments proportionally to sum to
one. This would still pass but $m=49/36<e$. Henceforth the
estimates are uniform even over increments chosen using the
graph.

We will also use the gain from deleting increments on $T$
disjoint from $U$,
$$
                   \Phi(U)\ge \alpha d\sum_{i\in T}p_i-o(1). \tag{3}
$$
Indeed when adding a left increment $p_i$ to a current set
$D$, the decrease of $\Phi$ is at least
$p_i(Z_D(p)-\alpha P_L(D))\ge p_i(\alpha d-o(1))$.
Use the reflected bound on the right and telescope. The error
remains small by (2).

## The cost of retaining a support

Use the [triangular expansion](dense-parity.md#retaining-a-support).
Recall that columns multiply on components, and inversion on
a positive connected support uses
$K_J=P_J-I+h_AK_A+h_BK_B$ for an even cut $J=A\sqcup B$.
Here $P_J$ denotes a column, distinct from the scalar products
$P_L(U),P_R(U)$. On a negative connected support $K_J=P_J-I$.
For nonempty $S$ the column weight is $t_S c_S$ with
$$
 c_S=\sum_{D\subseteq V-S}t_D F(S\cup D,S),\qquad
                 F(S\cup D,S)\in\{0,h_D\}.                  \tag{4}
$$
Indeed when a proper nonempty support survives a split it
lies on one side and the discarded side contributes its own
sign. Each site kept at this step sees the discarded side
evenly, so signs multiply on all discarded sets. Induct on
the split and multiply over components. In particular nonzero
terms require every site of $S$ to see $D$ evenly.

Fix any sequence of nonempty $S$. Put $x=2^{-|S\cap L|}$,
$y=2^{-|S\cap R|}$, taking limits on a subsequence. Either
coordinate is one or at most one half, and they are not both
one. Partition the sites outside $S$ into $U$ missing $S$
and $T$ touching it. The terms $D\subseteq U$ give $Z_U(t)$
exactly. We call this the baseline. For a lower bound we
may restore background coherence even on sites of $S$ that
miss $S$, by sign monotonicity at a pass. As always omit the
designated background sites in case 2. This gives the lower
bound
$$
 \Phi(U)+P_L(U) B(y)+P_R(U) B(x)-o(1),\qquad
                  B(z)=e^{-cz}-b .                         \tag{5}
$$
Indeed the available background fractions on the left and
right are $y,x$. The argument for (1) applies with the new
fractions. Conditional on missing $S$, the parity against a
fixed nonempty opposite increment selection outside $S$ is
still fair. When the opposite part of $S$ grows unboundedly,
the available fraction tends to zero by testing any fixed
number of its sites.

For the other terms in (4) charge only selections with negative
sign and the required parity. Expand $t_D$ into increments on
$J\subseteq V-S$ and background elsewhere. In upper bounds on
this negative mass allow background sites in $S$ as well.
Write $u,v$ for the indicators that the left and right parts
of $J$ respectively induce zero parity patterns on $S$.
For fixed $J$, omitting the multiplier $p_J$, the mass and
signed mass of parity-compatible selections are, up to $o(1)$,
$$
 \begin{aligned}
 M_J^*&=(u+dy)(v+dx),\\
 Z_J^*&=h_J\left(uv-\alpha y\,{\bf1}_{J\cap R=\varnothing}
                     -\alpha x\,{\bf1}_{J\cap L=\varnothing}\right).
 \end{aligned}                                               \tag{6}
$$
For a nonempty left background selection its parity pattern on
$S\cap R$ must equal that of $J\cap L$. For fixed size its
limiting fraction is $y$, by fixing all but one site. This
remains an upper bound tending to zero for unbounded $|S\cap R|$
by restricting the pattern. The same argument applies on the
right. In the signed sum with both colours of background,
pattern constraints still factor between the two free sites
in the discrepancy estimate. With only one colour, parity
against opposite increments is independent of the prescribed
pattern, giving the two indicator terms. These estimates are
uniform after the same tail truncation as in (1).

The charge is at most $(M_J^*-Z_J^*)/2$. For $J\subseteq U$
we must first subtract the negative mass of all selections
missing $S$, including the restored background sites. None
belongs to the required cost. For $J$ meeting $T$ use the
whole charge. This is the distinction between a zero parity
pattern and a missing neighbourhood.

### Increments missing the support

Sum (6) over $J\subseteq U$ with weights $p_J$. The unsigned
mass is $M(U)(1+dy)(1+dx)$, compared to $M(U)e^{c(x+y)}$
on selections missing $S$. The signed mass exceeds or equals
the signed mass on those selections in the limit. Indeed the
difference is
$$
 P_L(U)(1-\alpha y-e^{-cy})+P_R(U)(1-\alpha x-e^{-cx})\ge0
$$
by convexity. Thus the charge for this group is at most
$$
 D(M(U))(B(x)+B(y))+o(1),\qquad D(M)=\frac{Ma^2d}{4(1+r)}.   \tag{7}
$$
To see this put $G(z)=1+dz-e^{cz}$. For $z\le1/2$ the ratio
$G(z)/B(z)$ increases, since it equals
$a e^{cz}(1-d(1-z)/(a-e^{cz}))$ and the chord slope of the
exponential to its right endpoint increases. At $1/2$ it is
$a(r-1)/2$. At $z=1$ both functions vanish. Bound the
unsigned difference by $M(U)a(G(x)+G(y))$ and halve it.

### Increments touching the support

A single increment of size $p$ on a touching left site costs
$pdy(1+dx-b)/2$ by (6), at most $pd(a-b)/4$ since $y\le1/2$.
If the joint pattern is nonzero the charge per unit of $p_J$
is at most $d(a+b)/4$ by the same formula with either sign.
When two touching sites of the same colour are selected alone,
their joint pattern can vanish. Their sign is positive, so
even then the charge per unit is at most
$$
                 \frac{a(1+d/2)-1+\alpha/2}{2}
                 \le \frac d2(2+d/2).                       \tag{8}
$$
Two touching sites on opposite sides cost at most $d^2/8$
per unit since both patterns are nonzero.

## Any number of increments above the floor

In case 1, $d=3/4$. Put $l=\sum_{i\in T}p_i$. The contribution
of singletons is at most $ld(a-b)/4$. To bound the rest, mark
one touching site of $J$ in all possible ways. For $|J|=2$
the cost per marking is at most $5/8$. Indeed for a nonzero
pattern use $d(a+b)/4$, and for zero pattern use (8) divided
by two. For larger $J$ the cost per marking is at most one.
Only the zero pattern needs checking. Then at least two sites
are marked in turn, $M_J^*\le3$ because at least one of $x,y$
is at most half, and $Z_J^*\ge-1$ by (6).

The total marked mass for $|J|\ge2$ is at most $l(m-1)$
in the limit by (2). For $|J|\ge3$ it is at most
$l(m-1-\log m)$ by discarding the empty and singleton terms
in the exponential series on the unmarked sites. After (3)
the excess charge is therefore bounded by
$$
 (m-1)\left(\frac58(m-1)+\frac3{16}(m-1)^2-\frac1{10}\right)
 <0.055 .
$$
Here $l\le\log m\le m-1$, $m-1-\log m\le(m-1)^2/2$ and
$\alpha d-d(a-b)/4>1/10$. After (7) the remaining two terms
of (5) supply at least
$$
            (d-D(m))\frac{d}{a(1+r)}>0.061 ,
$$
since at least one of $B(x),B(y)$ is at least $B(1/2)$.
This proves strict positivity in case 1.

## Two arbitrary exceptions at any fixed positive scale

Now $0<d\le1$. Each exceptional coherence is at most $1-d$
in the limit. If neither touches $S$, (7) is sufficient since
$$
 D((2-d)^2)/d=\frac{((2-d)(1+d))^2}{4(1+r)}
                \le 81/128 <1.
$$
Use zero for an absent or retained exceptional site in the
remaining bounds.

Suppose a left exception of coherence $p$ touches $S$, so
$y\le1/2$. If the other exception $q$ also lies on the left
and misses $S$, the extra cost including their joint selection
is at most $pd((1+q)a-(1-q)b)/4$ by (6). The passing constraint
(1) gives $(1-p)(1-q)\ge d$ in the limit. Thus the cost is
at most $\Phi(U)= (1-d-q)/a$ times
$$
                       ((2-d)a^2-d)/4 < 1.                  \tag{9}
$$
If both touch on the left, $p+q\le2(1-\sqrt d)$ and
$pq\le(1-\sqrt d)^2$. Use the singleton bounds and (8).
The extra cost is at most $\Phi(U)=(1-d)/a$ times
$$
 \frac{ad}{2(1+\sqrt d)}
 \left(a-b+\frac{1-d}{1+\sqrt d}(2+d/2)\right)<1.             \tag{10}
$$
These bounds still apply when the multiplier is zero.

If $q$ is on the right and misses $S$, the extra cost is at
most $pd((1+q)a-b)/4$. The joint selection has a nonzero
left pattern and a zero right pattern, so its signed mass
vanishes irrespective of the edge between the exceptions.
Since $P_L(U)=1$, the cost fits into $B(y)$ after (7) by
$$
 D(2-d)+\frac{(1-d)a(1+r)}4((2-d)a-b)<1 .                    \tag{11}
$$
If both touch on opposite sides, divide the joint charge
$pq d^2/8$ equally. For the left site the total extra cost
is at most $pd(a-b+qd/4)/4$, also covered by (11).
The right site uses $B(x)$ instead.

For completeness, the strict bounds in (9)--(11) can be
checked using only rational arithmetic. On each interval
$[j/50,(j+1)/50]$, $0\le j<50$, use its upper endpoint
for increasing positive factors and its lower endpoint for
decreasing ones. In (10) bound $\sqrt d$ below by
$\lfloor\sqrt{200j}\rfloor/100$. In (11) use
$1+2d/5\le r\le1+d/2$ in the denominator and numerator
respectively. The resulting upper bounds are below $0.80$,
$0.78$ and $0.91$ respectively.

In every case the lower bound on $c_S$ is strictly positive
in the limit. This proves simultaneous positivity for all
large graphs in the sequence, since a violating sequence of
inputs and supports would admit the subsequences used above.
The empty coefficient is the all-minus sum and is nonnegative
by the colour test. Hence the expansion is a product preparation.
At a connected positive singular pass the strict nonempty
weights give the [local conclusion](local-separability.md#unbounded-blocks)
by triangularity.

## Why a different expansion will be needed

There is a limit to extending this proof by finer estimates.
Choose five left exceptions of coherence $p=19/20$. With high
probability we can find three ordinary right sites $S$ such
that the five neighbourhoods on $S$ are two copies of the
first pair, two of the second and one of the third. This
follows from the fixed-pattern counts. Use coherence $c/n$
everywhere else.

For every choice of even cuts in the triangular expansion,
the contribution to $c_S$ from discarding only exceptions is
$$
                         1+2p^2-4p^3<-0.6 .
$$
Indeed the retained sites must have even incidence into the
discarded set. Besides the empty selection, each doubled pair
and each of four triangles gives a single cycle, possibly with
an isolate. Its only nontrivial even cut alternates the colours.
The two doubled pairs together give a connected negative-sign
selection and hence no correction. This is the
[doubled triangle](squarefree.md#a-limitation-at-arbitrarily-large-girth)
in the physical expansion. All remaining terms together have
absolute value at most $(1+p)^5(e^{2c}-1)$.

At $c=10^{-10}$ this last bound is below $(1-p)^5$. Here
the state is fully separable. In the numerator the terms on
exceptions alone form $\prod_i(I+pK_i)$ in a common product
basis, with minimum eigenvalue $(1-p)^5$. For every other
term $t_J K_J$ use $t_J(I+K_J)$, taking the identity cost
from this minimum. Thus the failure occurs even in the
presence of an explicit alternative preparation.

It persists up to the first singular pass as $c$ increases.
Indeed (1) gives a negative all-minus sum at $c=10^{-6}$,
since $e^c-1>(1-p)^5$. Throughout this interval the bound
on the other terms is below $0.001$. The [marked construction](independent-columns.md)
gives a different product preparation at that singular pass.

## Formalization

Written proof without Lean formalization. The [checker](dense_exceptions_check.py)
verifies the rational bounds and tests the parity and sign
identities by 900 exact pattern sums and inversion on 682
labelled graphs. It also checks the doubled triangle bounds.
