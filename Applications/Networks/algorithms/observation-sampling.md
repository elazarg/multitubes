# What is the total count worth to a sampling observer?

Add identity loops to the $k$ ports of a finite-chain max-network.
Write $M$ for the number of full equilibria of this augmented network,
and let $B\ge M$ be a known bound. One sample draws an equilibrium
uniformly and reveals just the display. Multiple extensions of the
same display count separately. The goal is to recover the
[finest independent partition](observation-partition.md).

For fixed $k\ge2$ and success probability $2/3$, the worst-case sample
complexities over $M\le B$ are

| Information provided | Samples |
| --- | ---: |
| The exact $M$ on each instance | $\Theta(B^2)$ |
| Only the bound $B$ | $\Theta(B^3)$ |

The upper bounds need only independent samples in the same experiment.
Both lower bounds hold even if the observer instead chooses any finite
feedback context per round, based on the preceding samples, and sees
all context variables as well as the ports. The hidden variables and
the number of equilibria of the composite are never revealed. Each
sample is drawn afresh. We count samples, without charging for context
size or computing a uniform draw.

## Decoding the partition

It suffices to test independence of every pair of top indicators.
Two distinct ports are in one block exactly when those indicators are
dependent. This is special to the [network model](observation-partition.md).
The next argument about a single pair works for any empirical law with
integer multiplicities.

**Known total.** If all four joint frequencies are within $1/(2M)$
of their probabilities, rounding after multiplication by $M$ recovers
the exact counts. Test the determinant.

**Unknown total.** Set $D=\lfloor\sqrt B\rfloor$. If a two-by-two
integer count table is independent, the reduced denominators of the
two marginal probabilities have product dividing $M$. Indeed write
each marginal as a primitive nonnegative integer vector divided by its
sum. Their outer product is primitive since the gcd of all pairwise
products is one. Multiplying this rational table by $M$ gives integers.
In particular **at least one marginal has denominator at most $D$**.

In both orientations of a pair $X,Y$, find the closest rational $p/q$
to the observed frequency of $X=1$ with $1\le q\le D$. Accept
independence if either orientation satisfies

$$
 \left|\widehat P(X=1,Y=b)-(p/q)\widehat P(Y=b)\right|
               \le\frac1{2BD}\qquad (b=0,1).
$$

Suppose every cell has error strictly below $\epsilon=1/(8BD)$.
A marginal has error below $2\epsilon$. Distinct rationals in this
denominator range differ by at least $1/D^2$, so the correct small
marginal of an independent pair is recovered. Each residual has error
below $3\epsilon$, which proves acceptance. For a dependent pair at
least one true residual is nonzero for **every** chosen rational,
even one selected from the data. Its absolute value is at least
$1/(Mq)\ge1/(BD)$ by integrality. This proves rejection.

For either radius $\epsilon$, the probability of any cell error at
least $\epsilon$ in $N$ samples is bounded by
$8\binom{k}{2}\exp(-2N\epsilon^2)$ by Hoeffding's inequality and a
union bound. Thus the upper bounds at failure probability $\delta$
gain only a factor $O(\log(k/\delta))$. The estimator uses integer
comparisons and continued fractions after tallying the samples.

## An adaptive experiment cannot magnify a small relative change

Use two Boolean ports. [Pinned synthesis](two-port-multiplicity.md)
realizes each positive integer table below with loops at the ports.
All original port supplies equal their displays at admissible states.
Consequently in any context each visible outcome, consisting of a
display $z$ and a particular compatible context assignment, has weight
exactly $F(z)$. The context determines which outcomes exist and cannot
change their relative weights between two tables except through $F$.

If for some $c>0$ the ratios $P(z)/(c Q(z))$ all lie in
$[1-\eta,1+\eta]$, $\eta\le1/2$, the normalized outcome likelihood
ratio differs from one by at most $4\eta$. Hence the relative entropy
per sample is at most $16\eta^2$, using $\log x\le x-1$. This holds
for every common history and the next chosen context. By the chain
rule the transcript divergence is at most $16N\eta^2$ even under
adaptive choices. Randomization can be included in the transcript
with the same seed law. Pinsker's inequality bounds the resulting
total variation by $\sqrt{8N}\eta$. Correct recovery on both members
of a pair with different partitions needs total variation at least
$1/3$. This gives $\Omega(\eta^{-2})$ samples. These are the usual
[information-theoretic tools for sequential experiments](https://perso.ens-lyon.fr/aurelien.garivier/teaching/lectureNotes.pdf).

**Known total.** Take $a=\lfloor B/4\rfloor\ge2$ and use

$$
 Q=\begin{pmatrix}a&a\\a&a\end{pmatrix},\qquad
 P=\begin{pmatrix}a+1&a-1\\a-1&a+1\end{pmatrix}.
$$

Both totals are $4a$. The determinants are zero and $4a$.
With $c=1$ we can take $\eta=1/a$, giving the quadratic lower bound.

**Unknown total.** Take the largest $a\ge2$ with $(2a+1)^2\le B$ and

$$
 Q=\begin{pmatrix}a^2&a(a+1)\\a(a+1)&(a+1)^2\end{pmatrix},\qquad
 P=\frac{a-1}{a}Q+\begin{pmatrix}0&0\\0&1/a\end{pmatrix}.
$$

Both tables have integer entries. Their determinants are zero and
$a-1$. Their totals differ, and both fit the same bound. Choosing
$c=(a-1)/a$ leaves a relative discrepancy only at the last entry,
of size $1/((a-1)(a+1)^2)=O(B^{-3/2})$. This proves the cubic lower
bound. Forced additional ports extend either example to any fixed
$k\ge2$.

## A different outcome at prime totals

The quadratic known-total theorem takes a worst case over totals.
Some individual totals are much easier. If the supplied $M$ is prime,
at most one block can contain nonconstant ports, since two independent
nonconstant top indicators would have marginal denominators greater
than one whose product divides $M$. Every remaining port is forced
to its top. The augmented least equilibrium simultaneously displays
all nonconstant ports below top.

One context can exploit this. At each port attach a private looped
chain with $L$ states, forced to its top by a top display. Thus each
below-top port multiplies the number of extensions by $L$. Relative
to the least equilibrium, any equilibrium missing even one possible
below-top reading has weight at most $1/L$. A single uniform sample
identifies the entire set of nonconstant ports with probability at
least $1-(M-1)/L$. Taking $L=3M$ suffices. Make that set one block
if nonempty and the other ports singletons. The conclusion uses a
large tailored context and the promise of a prime total.

## Formalization

The bounds and denominator arguments are written proofs by Codex.
They have not been formalized in Lean. The use of top indicators
follows [Result 32](../../../RESULTS.md#result-32). The estimates
depend on uniform sampling over full equilibria. Uniform sampling
over distinct displays would discard the multiplicities.

## Checks

[The IID estimator](observation_sampling.py) takes rows of Boolean
top indicators. `pair_counts` tallies their pair histograms,
`sample_budget` supplies the Hoeffding budget, and `recover_partition`
takes the histograms and the exact count or an upper bound. The
deterministic tests cover exact frequencies, perturbations close to
the prescribed radii, hard pairs with different totals and a
multiblock example. `prime_context` and `prime_partition` implement
the one-draw experiment under a supplied prime-total promise.

```sh
python3 -B Applications/Networks/algorithms/observation_sampling_check.py
```
