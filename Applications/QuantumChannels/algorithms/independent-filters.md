# How many filters have to be chosen together?

The one-qubit reduction need not iterate independently, even
on a complete bipartite graph with only two sites on one side.
Here is a quantitative obstruction that allows arbitrary axes
within each group.

A [sign coupling](axis-coupling.md) allows arbitrary correlations
while fixing the magnitudes on the right. It yields an exact
test for that restriction.

Take $K_{2,k}$ with two equally coherent sites on the left.
On the right use positive coherences $t_i<1$ and write
$$
 L=\sum_i\operatorname{arctanh}t_i,\qquad u=e^{-2L}.
$$
Choose the common left coherence $s$ by $2s/(1+s^2)=u$. This
is a singular colour pass. Indeed the two sides have effective
coherences $u,\tanh L$ and the join is at equality.

Partition the right sites into groups $J$. Set
$L_J=\sum_{i\in J}\operatorname{arctanh}t_i$, $v_J=\tanh L_J$
and $b_J=e^{-2L_J}$. Prepare independently for each group
the star on its sites and one auxiliary centre of coherence
$b_J$, using any mixture of pure products. Identify the centres
by the linear map that keeps only the two constant computational
words and sends them to the corresponding bits. Finally expand
the surviving qubit into the two left sites using (1).
The test requires a fully separable output for each nonzero
combination of terms, before averaging.

This procedure gives the correct operator upon summation.
The identification keeps matching centre flips, multiplying
their coherences to $u$ and combining the controls. The
expansion then inserts both left sites. A single group works
by the cap construction on the star, whose centre has coherence
$u$. The question is how small all groups can be.

**Theorem.** Any successful grouping satisfies
$$
           \sum_J\operatorname{arctanh}\sqrt{v_J}
                    \le\operatorname{arcosh}(e^{2L}).          \tag{F}
$$
In particular for $k$ equal right coherences $\tanh(L/k)$ the
largest group has size at least
$$
             k\,\frac{\tanh L}{\operatorname{arcosh}^2(e^{2L})}.
$$
At fixed total $L$ the necessary size is linear in $k$. The
fraction tends to $1/4$ as $L$ decreases to zero.

**Proof.** In each group compress the right register in the
Pauli $X$ basis, keeping just the two constant sign words and
sending them to the matching one-qubit $X$ states. Before the
gates their relative weights are $e^{2L_J}$ to one. The parity
operator on those sites exchanges the two words, so the
compressed star is proportional to the edge with coherences
$b_J,v_J$. The compression only reweights the auxiliary states,
dropping zero terms. Denote the resulting random unit Bloch
vectors on the centre and the compressed site by $a,d$.

The mean of $a_xd_z+a_yd_y+a_zd_x$ is
$b_J+b_J v_J+v_J=1$. Thus equality holds pointwise in
Cauchy--Schwarz and $d=(a_z,a_y,a_x)$. In particular
$l=a_z$ has mean zero and second moment $v_J$. If its support
ranges from $-n_J$ to $p_J$, then $p_J n_J\ge v_J$ by
averaging $(l+n_J)(p_J-l)\ge0$. Neither extreme can have
magnitude one on success. Combining such a pole with choices
of the same sign in the other groups would give a nonzero
pole, which fails the two-copy test.

For the surviving pure centre the log ratio of the moduli of
its computational amplitudes is $\sum_J\operatorname{arctanh}l_J$.
Thus the magnitude of its first Bloch coordinate is at most
the hyperbolic secant of this sum. The sharp two-copy test
requires magnitude at least $u$. Independence allows taking
all positive extremes or all negative extremes. Both sums of
absolute log ratios are therefore at most the right side of
(F). Their average bounds the left side from above by convexity
of $\operatorname{arctanh}$ on $[0,1)$ and the arithmetic and
geometric mean inequality.

For equal coherences put $f_J=|J|/k$. Concavity gives
$v_J\ge f_J\tanh L$, so the left side of (F) is at least
$\sqrt{\tanh L}\sum_J\sqrt{f_J}\ge\sqrt{\tanh L/\max_J f_J}$.
The limit follows from $\operatorname{arcosh}(e^{2L})\sim2\sqrt L$.
$\square$

**Three aligned filters.** Even three singletons can defeat
the particular eight-sign construction of (4). Give them
coherence $1/3$, so each auxiliary has positive-sign coordinates
$(1/\sqrt2,1/\sqrt6,1/\sqrt3)$. The relative phase of its two
amplitudes is $\pi/6$. The three positive choices together give
phase $\pi/2$, hence first Bloch coordinate zero, below $u=1/8$.
This only tests that choice of axes. Inequality (F) applies
regardless of the individual preparations.

When every group is a single edge, a
[rank condition](crowns.md#why-adaptive-auxiliary-edges-can-fail)
can rule out even adaptive choices on other graphs. It applies
to any joint decomposition of the tensor of those edges.

## Formalization

Written proof without Lean formalization. Equations (1) and (4)
refer to the [Bloch cap theorem](bloch-caps.md). The lower
bound concerns the independent grouping rule only. It gives no
lower bound on the size of groups needed by adaptive procedures.
