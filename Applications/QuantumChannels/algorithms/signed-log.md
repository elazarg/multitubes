# From a partial transpose to a zero-free polydisc

When two patterns of local dephasing pass the partial-transpose
test, so does every coordinatewise geometric interpolation between
them. On graph families where the test characterizes full
separability, this gives a convex region of noise exposures
$-\log t_i$ that destroy all entanglement. It allows different
patterns of exposure to be compared on the same graph.

The proof also identifies the exact interactions that appear in a
[terminal profile](parity-profile.md). The underlying polynomial
statement allows a larger class of real edge weights.

## Signed interactions

Let $w_{ij}\in[-1,1]$ on unordered pairs of distinct vertices.
Draw an edge precisely when $w_{ij}\ne1$. Define
$$
 Z(z)=\sum_{S\subseteq V}(-1)^{|S|}\prod_{i\in S}z_i
                             \prod_{\{i,j\}\subseteq S}w_{ij}.
$$
The graph-state case takes $w=-1$ on edges. On a bipartite graph
the eigenvalues of the partial transpose on one color, multiplied by
$2^{|V|}$, are $Z(\pm t)$ with independent sign choices, by the
[stabilizer calculation](ring-dephasing.md#the-signed-partition-sum).
For another cut retain only its crossing edges. We make no physical
claim for other values of $w$.

**Theorem.** In the formal series
$$
                 -\log Z(z)=\sum_{m\ne0} a_m z^m
$$
every coefficient is nonnegative. It is strictly positive exactly
when the support of $m$ induces a connected graph. For radii
$t_i\ge0$ the following are equivalent.

1. $Z(\pm t)>0$ at every signed corner.
2. $Z(z)\ne0$ for all complex $z$ with $|z_i|\le t_i$.
3. $\sum_m a_m t^m$ is finite.

Allowing zero at the corners gives the closure of this region,
equivalently absence of zeros on every closed polydisc of radii
$\lambda t$ for $0\le\lambda<1$.

## Proof

Delete a vertex $v$, write $H=V\setminus\{v\}$, and write $w_v z$
for coordinatewise multiplication by the interactions with $v$.
Separating sets according to whether they contain $v$ gives
$$
 Z(z)=Z_H(z)(1-z_v R(z)),\qquad
 R(z)=\frac{Z_H(w_vz)}{Z_H(z)}.
$$
Inductively, writing $a_m^H$ for the deleted coefficients,
$$
 \log R(z)=\sum_{m\ne0}a_m^H(1-w_v^m)z^m,\qquad
 -\log Z=-\log Z_H+\sum_{\ell\ge1}\frac{z_v^\ell}{\ell}
                                     \exp(\ell\log R).       \tag{1}
$$
All terms have nonnegative coefficients since $w_v^m\le1$.
This starts with the empty graph.

For strictness restrict to the support of $m$ by setting all other
variables to zero. Disconnected supports give zero by factorization.
For a connected support choose $v$ in it and put $\ell=m_v$.
Partition the remaining vertices into connected trees, each containing
exactly one neighbor of $v$. For example, root a forest at all those
neighbors and attach every other vertex toward a nearest root.
For each tree take the monomial with exponent one at the root
and the prescribed exponents at every other vertex. Its coefficient in $\log R$ is positive by induction and
$1-w_{v,\mathrm{root}}>0$. Use single-site monomials for all extra
root copies. Their product occurs with positive coefficient in
$\exp(\ell\log R)$. For a singleton support take the constant there.
This proves the strict assertion, including repeated powers.

For convergence assume condition 1. By averaging over the sign at
$v$, the smaller graph satisfies it too. By induction the series
for $-\log Z_H$ converges absolutely on the whole closed polydisc
and exponentiating its negative gives $Z_H$. Thus the series for
$\log R$ converges there and exponentiates to the displayed ratio.
At $t$ that ratio is positive, and $t_v R(t)<1$ since $Z(t)>0$.
The nonnegative sums in (1) converge, proving 3. Conversely, 3
gives absolute convergence throughout the closed polydisc.
The formal identity $Z=\exp(-\sum a_m z^m)$ holds there by absolute
convergence, proving 2. From 2 each real corner is positive by
continuity along the segment from the origin.

Finally $Z$ is multiaffine. Strictly shrinking all radii averages
the corner values with strictly positive weights, and their uniform
average is one. This proves the statement at the boundary. $\square$

The [local threshold test](local-threshold.md) certifies a zero-free
polydisc from finitely many log coefficients per vertex at bounded degree
and fixed slack.

## Consequences

* **Noise interpolation.** Hölder's inequality applied to the
  nonnegative series gives convergence at
  $t_i=s_i^{1-\theta}u_i^\theta$ for two strictly passing inputs
  $s,u$ and $0<\theta<1$. Shrink and take limits for a non-strict pass.
  In exposure coordinates $d_i=-\log t_i$, the strict region is the
  domain of the convex function $\sum_m a_m e^{-\langle m,d\rangle}$.
  For finite exposures its Hessian is positive definite in the
  interior, since the single-site first powers occur and the series
  converges on a slightly larger polydisc. Geometric interpolation
  also respects fully dephased sites by continuity.
* **Exactly which sign reversals interact.** For a strictly passing
  $t$ let $Z(D)$ denote the value with signs reversed at $D$.
  Taking the difference of the two series gives
  $$
      \log\frac{Z(D)}{Z(\varnothing)}
       = 2\sum_{m:\ \sum_{i\in D}m_i\ {\rm odd}} a_m t^m .   \tag{2}
  $$
  Thus every nonempty parity pattern within one connected component
  of positive sites has a strictly positive coefficient. Choose
  multiplicity one on the requested sites and two on all other
  sites of that component. No pattern spanning components can occur.
  This gives a [canonical star construction](parity-profile.md)
  when all terminals have the same color.
* **A multiplicative triangle inequality.** With $R_D=Z(D)/Z(\varnothing)$
  we have $R_{D\triangle E}\le R_D R_E$. In (2) every monomial on the
  left is counted once on the right, and every monomial odd on both
  sets contributes twice only on the right. Equality holds exactly
  when no positive component meets both sets. For the strict case
  choose one common site, or one site exclusive to each set in
  that component. This also explains why the two-end product
  bound on paths becomes an equality upon disconnecting the ends.

## Relation to earlier work

The connection between alternating coefficients in the logarithm
of a lattice-gas partition function, convergence, zero-free regions
and log-convexity is classical. See
[Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352) for the
repulsive lattice gas and its relation to the Lovász local lemma.
The proof above uses only deletion and the sign of $1-w_v^m$,
so it covers negative real pair weights including $-1$ directly.
The graph-state spectrum is due to
[Kay](https://arxiv.org/abs/1008.2316). We make no priority claim
for the general partition-function statements.

## Formalization

These are written proofs by Codex without Lean verification.
The equivalence concerns positivity under partial transpose.
Full separability additionally needs a sufficiency theorem for the
graph in question.

## Checks

[Exact coefficient and interpolation tests](signed_log_check.py)
use an independent recurrence from $Z\,\partial_i(-\log Z)=-\partial_i Z$.

```sh
python3 -B Applications/QuantumChannels/algorithms/signed_log_check.py
```
