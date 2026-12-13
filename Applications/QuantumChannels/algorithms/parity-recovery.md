# Learning a hidden graph through small coherence tests

Suppose a hidden graph has $k$ terminals and $s$ nonzero
[parity factors](parity-profile.md). Neither the masks of the
factors nor their number is given. What can be learned by varying
the noise at a few terminals at once?

**Theorem.** Assume the terminal graph and coloring are known, that
the interior passes PPT and that each experiment gives the exact
maximum allowed coherence at one terminal while the others are fixed.
The entire PPT response can be recovered deterministically in at most
$$
       \min\{2^k-1,\ k(s+1)\}\quad\text{experiments},
$$
each using at most $1+\lfloor\log_2(s+1)\rfloor$ active terminals,
including the one being varied. Inactive terminals have zero
coherence. The method covers forced zeros. Rational inputs require
only rational thresholds.

These are mathematical queries about a positivity boundary. The
count assumes exact thresholds. [Finite-precision recovery](parity-precision.md)
gives the accuracy needed when the profile has bounded rational height.
Recovery identifies the profile seen at the boundary. Different
graphs can produce the same profile.

## Split one terminal at a time

Start with an empty terminal list and expose one new terminal $i$.
For every previously visible mask $S$ let $c_S$ be the old weight in
$\log R$. On extension it splits into weights $c_S-b_S$ on $S$
and $b_S$ on $S\cup\{i\}$. A new singleton of weight $b_\varnothing$
is possible. There are no other unknowns. Indeed, restriction to
the old terminals merges weights with the same projection and
nonnegativity prevents any missing mask from splitting into two
nonzero weights of opposite sign.

The candidate set $P$ consists of the old masks and the empty set.
It has size at most $s+1$. For any old subset $D$,
$$
  \log\frac{R(D\cup\{i\})}{R(D)}
       =\sum_{S\in P}(-1)^{|S\cap D|} b_S .                    \tag{1}
$$
A forced terminal will be detected separately by a zero limit in
the first experiment, $D=\varnothing$.

## Choosing the rows

For any finite set $P$ of binary points there is a downward closed
set of $|P|$ character rows giving an invertible square matrix on
$P$. Here is a constructive proof. For no points take no rows,
and for a singleton use the empty row. Otherwise split on the
highest occupied bit $j$. Let $P_0,P_1$ be the two slices with
$j$ deleted, $U=P_0\cup P_1$, $V=P_0\cap P_1$. Use
$$
     \mathcal D(P)=\mathcal D(U)\ \cup\
               \{D\cup\{j\}: D\in\mathcal D(V)\}.
$$
Unused high bits can be skipped. By induction this construction
respects inclusion of point sets, since union and intersection do.
Thus $\mathcal D(V)\subseteq\mathcal D(U)$ and the rows form a
downward closed family. Their number is $|U|+|V|=|P|$.
No row can have more than $\lfloor\log_2 |P|\rfloor$ bits because
all its subsets occur.

The rows without $j$ recover the sum of the two weights at each
projected point. This already identifies weights at points occurring
in only one slice. Subtracting each row with $j$ from its mate
without $j$ gives twice a character sum over the high slice.
Remove the known single-copy contributions and invert on $V$.
This recovers all high copies, and subtraction gives the low copies.
The only divisions are by two. More precisely the inverse entries
have denominators dividing $2^d$ where $d$ is the maximum row size.
For a high copy use the half-difference of the two rows first,
then subtract the known singles. The inverse on $V$ applies to
the half-differences with depth at most $d-1$. The subtracted
singles are projected-point weights from the inverse on $U$.
To see the dyadic bound without compounding these two inverse
costs, use the following equivalent basis.

Replace each character row by the monomial row
$\mathbf1_{D\subseteq S}$ using
$\prod_{j\in D}(1-\chi_{\{j\}})/2$.
All necessary subrows occur. The monomial matrix has determinant
$\pm1$ by induction. Subtract the low column from the high column
at every doubled point. The top block on the remaining representatives
is the monomial matrix on $U$, and the bottom block on the difference
columns is that on $V$, with zero above it. This proves the bound.
The [solver](parity_recovery.py) applies (1) multiplicatively,
storing exponentials at a common power of two and taking exact
square roots. No floating-point logarithms or rank decisions are needed.

## Obtaining a row from a single threshold

Process the chosen rows in increasing bit-mask order. Set $D$ to
the common coherence
$$
                 \epsilon=\frac{1}{2\sum_{A\subseteq D} R(A)}.
$$
All other old sites and all future sites are off. Before introducing
$i$, every normalized all-minus inequality is strictly positive
because the nonconstant terms have total absolute value at most
one half. At the allowed limit $z$ of $i$, the
[boundary polynomial](ppt-boundary.md#recovering-the-profile)
therefore vanishes,
$$
 \sum_{A\subseteq D}\epsilon^{|A|}
  \left(h_A R(A)+z h_{A\cup\{i\}}R(A\cup\{i\})\right)=0,
 \qquad h_A=(-1)^{|A|+e(A)} .
$$
This also holds at limit one by the singleton condition. Once
a forced zero has been ruled out by the first row, $z>0$.
All proper subsets of $D$ have already been processed. The equation
solves for the sole missing ratio $R(D\cup\{i\})$. The polynomial
is affine in $z$, so all limits are rational for rational profiles.

This gives $|P|$ measurements or fewer for this step. At the
$(j+1)$st terminal also $|P|\le2^j$. Summing proves the theorem.
The powers used for the inversion at each step need be no larger
than the largest $2^d$ so far, at most $s+1$.

The logarithmic width has a corresponding obstruction.
On $k$ same-color terminals build one hidden star per nonempty
even subset in the first graph, and one per odd subset in the
second. Give each star the same positive coherence below one.
Every proper restriction has identical parity coefficients after
projection, by toggling an omitted bit. The full profiles differ.
Thus at $s=2^{k-1}$ even knowing this sparsity bound cannot guarantee
recovery with fewer than $k$ simultaneously active sites.

## Formalization

This is a written proof by Codex, without Lean verification. The
interpolation step is related to Boolean standard monomials and
[learning Fourier-sparse set functions](https://proceedings.mlr.press/v22/stobbe12/stobbe12.pdf).
The special ingredients here are the nonnegative projected weights
and the implementation of a row using a physical parameter threshold.

## Checks

```sh
python3 -B Applications/QuantumChannels/algorithms/parity_recovery_check.py
```

The checker simulates a capacity oracle by intersecting all affine
constraints of a dense restricted profile. It compares the recovered
and original profiles, verifies the width and count bounds and
includes a 72-terminal instance with six unknown factors.
