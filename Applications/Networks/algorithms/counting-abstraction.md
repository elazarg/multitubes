# How much can a scalar equilibrium count observe?

Give two finite max-networks the same ports and disjoint private vertices. Glue
them by identifying their ports and taking maxima of their port floors. An
experiment reports the number of equilibria of the composite. The tester sees
no vertex values.

The [deficit histogram](boundary-multiplicity.md) counts extensions at each
display $z$ by the set $D$ of ports that need outside support. A context has
its own deficit histogram. At a fixed display private assignments are
independent. Each side must supply at most the display there. The joint supply
falls short at a port exactly when both sides fall short. Consequently

$$
 H_{M\parallel C}(z,D)=
 \sum_{I\cap J=D}H_M(z,I)H_C(z,J).
$$

Hiding a port requires it to have no deficit and sums over its displayed value.
In particular a closed experiment gives
$\sum_z\sum_{I\cap J=\varnothing}H_M(z,I)H_C(z,J)$.

## Full abstraction

Equal histograms suffice for equal counts in every context. To prove necessity,
fix a constant request $u$. First measure the baseline count. Then add one
private Boolean vertex with an identity loop and one incoming threshold wire
from each port, firing when $z_p>t_p$. This vertex has two choices exactly
when $z\le t$. Subtracting the baseline leaves
$\sum_{z\le t}N_M(u,z)$. Processing $t$ in a linear extension recovers the
whole response table. [Inversion at each display](boundary-multiplicity.md#recovering-the-histogram)
then recovers the histogram.

## A minimum linear representation

The connection matrix has one row and one column for each component, with
the closed count as entry. Its rank over every field is
$R=\prod_p(2|A_p|-1)$. In fact $R$ contexts with no private vertices recover
the whole histogram by integer linear combinations.

At a single port of levels $0,\ldots,n$ let $S_i$ be the coordinate vector
for a supplied display $i$ and $D_i$ that for a deficient one. There is no
$D_0$. A port with only a floor $i$ has histogram
$F_i=S_i+\sum_{j>i}D_j$. For $1\le i\le n$, use floor $i-1$ and a self-loop
returning $i$ at inputs at least $i$, zero below. Its row is $L_i=F_i+S_{i-1}$.
Take $S_n=F_n$, $S_{i-1}=L_i-F_i$ and $D_i=F_{i-1}-S_{i-1}-F_i+S_i$.
Thus the local test rows form an integer basis.

Order the coordinates as $S_0,(S_1,D_1),\ldots,(S_n,D_n)$. The local
pairing is the direct sum of $[1]$ and $n$ copies of
$\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$. For several
ports take the tensor product $J$ of these pairings and the tensor product
$U$ of the test matrices. Both have integer inverses. The connection matrix
factors as $\mathcal H J\mathcal H^\mathsf{T}$ through the matrix of all
histogram rows $\mathcal H$, with $R$ columns. Its submatrix on the tests is
$UJU^\mathsf{T}$ of determinant $\pm1$. This proves the rank claim. The
test outcomes $H_M J U^\mathsf{T}$ determine $H_M$ over the integers.

The dimension bound applies to representations with a linear readout per
context. It says nothing about arbitrary bit encodings or minimum hidden
vertices. The connection matrix method follows
[Freedman, Lovász and Schrijver](https://doi.org/10.1090/S0894-0347-06-00529-7).

## Formalization

The [companion](../../../Paper/Counting.lean) of *Counting equilibria under
feedback* restates the verified ingredients. `Maths.PortMultiplicity.histogram_product_sup`
proves the gluing identity for candidate products. `Maths.CountingContext.monitoredTotals_eq_iff`
proves scalar recovery for finite partially ordered display sets.
The companion theorem `full_abstraction` identifies equality of deficit histograms
with equality of weighted feedback tests. `Maths.PortMultiplicity.floor_loop_mem_iff`
checks the additive group argument for the local generators. The interpretation
by network contexts, hiding and the rank argument have written proofs. Codex
assisted with the mathematical development, proof checking and implementation.

## Checks

Run `python3 -B Applications/Networks/algorithms/counting_abstraction_check.py`.
The [checker](counting_abstraction_check.py) solves the original equations
for 120 pairs with private vertices and 15,244 request and threshold pairs.
It computes both determinants over the rationals for interfaces of sizes
$(2,2)$, $(2,3)$, $(2,2,2)$ and $(1,3)$, using 1,060 closed basis experiments.
