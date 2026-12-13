# When ratios hide a divisibility condition

Three Boolean ports display a set $S$ of active bits. Request exactly
that display and count the extensions to a full equilibrium. Consider
the following counts per display, with $n,j$ positive integers.

| Number of active bits | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Extensions | $j$ | $j$ | $nj$ | $n^2j$ |

Every such table passes all the lattice inequalities. Its ratios are
always realizable. Yet the counts themselves are possible **exactly when
$n$ divides $j$**. For $j=1$ the least working multiplier is $n$.

The explanation is a missing entry. Away from the empty display, the
counts are a product of independent factors, one per port. Continue
that product to the empty display and it gives $j/n$. We will show that
this number counts a specific subset of the extensions in **every**
realization. The other extensions at the empty display can be added
freely.

This distinguishes two thresholds. With two Boolean ports the
[determinant test](two-port-multiplicity.md) already gives the exact
pinned counts. At three ports log-supermodularity still gives the ratios,
but exact realization admits variable divisibility. At four ports even
the ratio test needs more information. The same argument about pairs
of extensions explains both failures.

## Reading connectivity from counts

In a finite max-network on finite chains write $F(x)=N(x,x)$ for the
pinned count at a Boolean display $x$. As in the
[threshold construction](two-port-multiplicity.md#one-lattice-for-every-display),
adding loops at the ports identifies these extensions with upsets of
a finite order $P$. The optional ports mark points of the order.
A pinned-on mark forces its entire upper set in, and a pinned-off
mark forces its lower set out. Deleting the forced sets leaves the
order for that face. Summing out a port simply forgets its mark.

Suppose both constant displays have positive counts, so no port is
forced. Write $\bar x$ for the complementary display. For any subset
$S$ of the ports define the unnormalized Walsh coefficient

$$
 W(S)=\sum_x (-1)^{\sum_{i\in S}x_i}F(x)F(\bar x).
$$

**Exact support.** Every $W(S)$ is nonnegative. It is strictly positive
if and only if every connected component of the undirected comparability
graph of $P$ contains an even number of marks from $S$, counted with
multiplicity.

**Proof.** Count ordered pairs of upsets $(A,B)$ with complementary
displays. Group them by $I=A\cap B$ and $U=A\cup B$. All marks must
belong to $D=U\setminus I$. Inside $D$ a point belongs to exactly one
of the upsets, and comparable points must belong to the same one.
Conversely any choice of side for each connected component of $D$
works, since $I$ and $U$ are upsets. The signed sum over a group
cancels if one component contains an odd number of selected marks.
Otherwise every sign is positive.

Each component of $D$ lies in a component of $P$. An odd total in the
latter forces cancellation in every group. If all totals are even, the
group $I=\varnothing,\ U=P$ contributes positively. $\square$

For any two marks sum out all others. The coefficient selecting both
is twice the determinant of their marginal table. Thus two marks lie
in the same component exactly when this determinant is positive.
This recovers the partition needed in the theorem from the data alone.
It also gives a direct proof of the strict association criterion for
membership bits used below. More generally the grouping expresses
$F(x)F(\bar x)$ as a nonnegative integer combination of indicators
that $x$ is constant on each block of a partition. Unmarked components
give factors of two.

[The test](pinned_fourier.py) uses two fast Walsh transforms. If
$M$ is the transform of $F$, four times the marginal determinant for
$i,j$ is $M(\varnothing)M(\{i,j\})-M(\{i\})M(\{j\})$. Testing the
signs and support on a given $k$-bit table takes $O(k2^k)$ arithmetic
operations. It applies separately to every face. A face with a fixed
bit has identically zero complement product.

### Four ports where a zero rules out every scale

For a symmetric table, list its values by Hamming weight. Consider

$$
 (1,1,1,2,5).
$$

The successive ratios are nondecreasing, hence the table is
log-supermodular. Every pair has marginal matrix
$\left(\begin{smallmatrix}4&5\\5&10\end{smallmatrix}\right)$, with
positive determinant. All marks must therefore be in one component.
But the coefficient selecting all four marks is
$2\cdot5-8\cdot2+6=0$. Scaling multiplies it by a square and cannot
help. All Fourier signs pass, even on every face. Indeed odd coefficients
vanish by symmetry, pair coefficients are nonnegative by association
for the log-supermodular complement product, and the only remaining
nontrivial coefficient is the zero just computed.

[Bulatov, Dyer, Goldberg, Jerrum and McQuillan, §11](https://arxiv.org/pdf/1108.5288#page=32)
prove the Fourier sign test for the weighted implication setting. Their
example $(1,1,1,2,4)$ has a negative coefficient. The support argument
above exploits the existence of a finite order and also detects failure
at equality. It makes no assertion about limits of networks. For the
broader relation between conditional independence and total positivity,
see [Fallat et al.](https://doi.org/10.1214/16-AOS1478).

## The product forced by the interior counts

Partition the ports into nonempty blocks. Let $F$ be strictly positive
and suppose that, outside the exceptional displays $E$,

$$
 F(x)=c\prod_B f_B(x_B),
$$

where $c>0$ is rational and the $f_B$ are positive integer tables with
gcd one. Allow either of the following cases.

* One exceptional corner, all off or all on, with at least three blocks.
* Both corners exceptional, with at least four blocks.

A slice varying just block $B$, with one other block all on and a third
all off, determines $f_B$ by dividing out the gcd. This also determines
$c$. Write $R(x)=c\prod_B f_B(x_B)$ at **every** display.

**Factorization theorem.** In any realization of $tF$ there is a
restriction of the hidden order whose counts are $tR$. That restriction
splits into independent orders, each meeting at most one block.
In particular $F\ge R$ and $tc$ is an integer.

**Proof.** All marked points are incomparable by positivity. For an
exceptional all-off display let $U$ be the common upper bounds of all
marks and force them in. For an exceptional all-on display let $D$ be
the common lower bounds and force them out. Use the empty set for an
unneeded restriction. These sets are disjoint, and the residual order
is $P'=P\setminus(U\cup D)$. Outside $E$ those choices were already
forced, so the counts there are unchanged.

For each block $B$ let $L_B$ consist of its marks in $P'$ together
with their upper cones if all-off is exceptional and their lower cones
if all-on is exceptional. We claim these regions are pairwise disjoint.

Suppose a point is above marks in two different blocks. Pin a mark
in any third block on. In the two-corner case pin a mark in a fourth
block off as well. This face avoids $E$, so the two original marks are
independent by the product formula. By the determinant criterion they
must be disconnected in the remaining order. Their common upper bound
cannot have been deleted by the off pin, by incomparability. It must
therefore lie above the chosen on pin. Vary this choice to reach every
mark outside the original two blocks. Repeating with a new pair of
blocks reaches all marks, so the point lies in $U$. The lower-bound
argument is dual. An upper and a lower cone from different blocks
cannot meet by incomparability. This proves the claim.

If a component of $P'$ meets two regions, take a shortest path between
any two distinct regions. Its interior avoids all regions. Pin a mark
in a third block on for the all-off exception and a mark in a different
unused block off for the all-on exception, using just the pins needed.
None of the path or the links from its endpoints to their marks is
removed. The marks remain connected on a face where they are
independent, a contradiction.

Upsets of the residual components can now be chosen independently.
Group components by their block and collect unmarked components into
a constant factor. The resulting integral product agrees with $tF$
outside $E$. The slices above force each primitive factor to be $f_B$,
so this product is $tR$ everywhere. Its scalar $tc$ is the product of
integer gcds and the constant factor. Finally the restriction retains
a subset of the old extensions at each corner. $\square$

### An exact multiplier without searching through orders

If each block has size one or two, a positive integer $t$ works
**if and only if** all three conditions hold.

1. Every two-bit factor has nonnegative determinant.
2. $F(x)\ge R(x)$ at the exceptional corners.
3. The denominator of $c$ in lowest terms divides $t$.

Necessity follows from the theorem and the two-port determinant test.
For sufficiency, realize each primitive factor using the unary or
[two-port construction](two-port-multiplicity.md). Multiply by an
independent chain of $tc$ states. To add $d$ all-off extensions, use a
looped chain on $0,\ldots,d$ forced to the top by any positive old
vertex. Its $d$ extra levels occur only over the old all-zero state.
For the opposite corner use $d$ positive levels each forcing every
older vertex to the top. These constructions work together and change
only the prescribed entries. The minimum is the denominator of $c$.

[The algorithm](pinned_corners.py) finds the blocks as well. On every
two-bit square avoiding $E$, a nonzero determinant requires those two
bits to be in the same block. Conversely any genuine two-bit interaction
is visible on a safe slice. A rank-one pair can split into two singletons.
The algorithm tries the three choices of $E$, extracts primitive factors
and verifies the product on every required entry. The function
`minimum_corner_scale` takes $O(k^2 2^k)$ arithmetic operations without
building a network. `realize_corner_minimum` uses explicit chain tables,
whose lengths can grow with the values of the counts. Outside this class
the solver raises `ValueError`. Within it `None` means no scale works.

For larger blocks the same proof reduces the problem to distributing
the integer $tc$ among them. Each block needs a working multiplier for
its primitive factor, and the product of the chosen multipliers must
divide $tc$. The leftover quotient gives the independent chain.

### Consequences and sharpness

In the opening family every primitive unary factor is $(1,n)$ and
$c=j/n$. Hence the least scale is $n/\gcd(n,j)$. This works for every
number of ports at least three by taking $F(S)=j n^{\max(0,|S|-1)}$.
Consequently no fixed finite Boolean combination of polynomial signs
and fixed-modulus polynomial congruences decides exact pinned counts
at any such arity. Substitute the family and fix $n$ larger than a
common multiple $M$ of all the moduli and coprime to it. On $j=M,2M,\ldots$
all congruences are constant and each polynomial sign eventually
stabilizes. Yet divisibility by $n$ keeps alternating between success
and failure. Compare the [two-port obstruction](two-port-completion.md),
which uses counts with unequal requests and displays.

Three blocks really do fall short with **two** exceptional corners.
At three ports take a free hidden bit and a private bit per port that
implies both its port and the hidden bit. Loop every vertex. The counts
are $1+2^{|S|}$, or $(2,3,5,9)$. The two middle layers extrapolate to
$9/5$ and $25/3$ at the corners. The network realizes the table exactly.

## Which ratios are possible at three ports?

For nonnegative integers $F$ on three bits, some positive multiple is
realizable exactly when $F(111)>0$ and

$$
 F(x)F(y)\le F(x\wedge y)F(x\vee y)\qquad\text{for every }x,y.
$$

Necessity is the four-functions inequality on the upset lattice applied
to the two display fibers. The top upset supplies the all-on display.
Sufficiency is closely related to the weighted arity-three theorem of
[Bulatov et al., §11](https://arxiv.org/pdf/1108.5288#page=29).
Here is an exact rational construction, including zeros, with a linear
bound on the number of Boolean vertices and wires in the input bit length.

The support is closed under intersection and union. Force its least mask
by floors and wire each bit to all bits in the least supported mask
containing it. These implications realize the support because every
allowed mask is a union of those least masks and the forced bits.

Normalize by the value at the least mask. In increasing order choose
a positive rational $w_A$ at each other supported mask so the normalized
value at $X$ equals $\prod_{A\subseteq X}w_A$. With one lower cover,
the event $A\subseteq X$ is unary. Indeed any bit in $A$ missing from
the cover forces $A$ by intersection closure. With two lower covers
$B,C$, cancellation gives $w_A=F(A)F(B\cap C)/(F(B)F(C))\ge1$.
Three lower covers require the whole Boolean cube, since they omit
disjoint nonempty sets of bits and support is intersection-closed.

Only the full cube needs a further step. If the triple weight
$\beta<1$, reward the all-off display by $1/\beta$, multiply each
pair weight by $\beta$ and divide each unary weight by $\beta$.
Drop the triple weight. Checking the four Hamming layers shows the
same ratios, and the new pair weights are the upper-face minor ratios,
at least one. Any unary weight below one can be replaced by its
reciprocal rewarding the off bit.

**Compiling a rational reward.** Build a component with $d$ states by
reading the binary digits of $d$ after the leading one. Start empty,
double by an independent looped bit, and for a one digit add a bit
whose presence forces every older bit on. This adds exactly one state.
Wire only to the current minimal generators, replacing them by this new
bit after each increment. Each generator is consumed at most once.

To reward a conjunction by $a/b>1$, use a selector and two components
with $b$ and $a-b$ states. The selector forces the first component on
and is forced by every bit of the second. Make it imply all required
ports. There are $b$ choices when the selector is off and an additional
$a-b$ when it can be on. Reverse all local implications to reward an
all-off conjunction. Multiply independent rewards and clear any
denominator of the resulting common ratio by a disconnected component.
There are constantly many rational operations on the eight input
counts, so the bit lengths of all intermediate factors are linear in
the input length. The digit construction gives the same bound on
vertices and wires. The resulting scale need not be minimal.

## Formalization

The factorization theorem, strict Fourier support and constructions
above are written proofs by Codex with executable checks. They have
not been formalized in Lean. The two-bit building blocks use
[Result 27](../../../RESULTS.md#result-27). [The cycle bound](pinned-cycles.md) determines minimum
multipliers for a family with all square minors strictly positive.
Which scales work for an arbitrary three-bit table remains open.

## Checks

Run from the repository root.

```sh
python3 -B Applications/Networks/algorithms/pinned_corners_check.py
python3 -B Applications/Networks/algorithms/three_port_pinned_check.py
python3 -B Applications/Networks/algorithms/pinned_fourier_check.py
```

The corner check enumerates six-point orders with three or four
incomparable marks and replays all covered tables. The three-port
check sweeps all $3^8$ tables with entries from zero to two and tests
the size bound on large inputs. The Fourier check compares the fast
transform to the defining sum and tests restrictions of four-mark
tables on five-point orders.
