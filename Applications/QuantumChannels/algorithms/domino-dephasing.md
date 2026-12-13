# Two squares sharing an edge

Start with the six-qubit graph state on the **domino**. Its three
paths from $u$ to $v$ are

$$
              u-v,\qquad u-a-b-v,\qquad u-c-d-v .
$$

Apply independent local Z dephasing, retaining any fraction
$t_i\in[0,1]$ of the coherence at each vertex.

**Theorem.** The resulting state is fully separable if and only if
its partial transpose on $\{u,b,d\}$ is positive semidefinite (PPT).
The same equivalence holds on the color cut of a forest of
controlled-Z edges, even rings and dominoes joined at single vertices.

The second assertion follows by [one-qubit gluing](ring-dephasing.md#gluing-at-one-qubit).
The first is the part that needs a new argument. Cutting at a
single vertex cannot pull the squares apart. Even their joint
stabilizer cannot be split by the two colors using the ring proof,
since $u$ and $v$ have odd degree. We will leave that term intact.
Only six of the 64 supports need to change.

For uniform coherence the threshold is the first positive root
of the all-minus polynomial

$$
  1-6t+t^2-4t^3-t^4+2t^5-t^6,
$$

between $0.168117$ and $0.168118$. Indeed at first loss of strict
positivity the all-minus eigenvalue vanishes. Every proper induced
subgraph is then strict, so increasing any one coherence makes that
eigenvalue negative. Further local dephasing preserves PPT, ruling
out reentry. See the [strictness argument](ring-dephasing.md#the-signed-partition-sum).

## A product basis for each support

Write $K_i=X_i\prod_{j\sim i} Z_j$ and use subscripts $S$ for
products over sites, so $64\rho=\sum_S t_S K_S$. Set
$h_S=(-1)^{|S|+e(S)}$ with $e(S)$ the number of internal edges.
For a set $D$ put $Z(D)=\sum_{S\subseteq D}h_S t_S$.
Transposing one color gives one sign per internal edge, and taking
the common $-1$ eigenvector of the generators gives the remaining
sign. Averaging over signs outside $D$ therefore gives $Z(D)\ge0$
under PPT. This also holds with arbitrary signs on the coherences.

Begin with the ordinary operators
$P_S=\prod_C(I+K_C)$ over the connected components of the induced
graph on $S$. Take $P_\varnothing=I$. Distinct components have no
edges between them. Where their Pauli operators overlap they use
only $Z$, so each product is positive and diagonal in a product basis.

There are six supports $W$ inducing exactly one cycle. Take either
square and optionally one of the two remaining vertices. Split the
square into its alternating colors $L,R$. If a pendant vertex is
present put it **with its neighbor**. Replace $P_W=I+K_W$ by

$$
             (I-h_L K_L)(I-h_R K_R).
$$

The only edges between the parts are the four square edges. Every
site has even crossing degree, so the opposite part contributes no
$Z$ there. Outside $W$ both factors use at most $Z$. This proves
local compatibility again. Each part induces two tree components,
hence $h_L=h_R=1$ and the coefficient of $K_W$ stays one.

## Accounting for the replacements

Let $R_S$ consist of the vertices outside $S$ with no neighbor in $S$.
In the ordinary basis, inclusion-exclusion gives the coefficient

$$
       t_S\sum_{T\subseteq R_S}(-1)^{\#\mathrm{components}(T)}t_T .
$$

Indeed, to contribute to $K_S$ one must add whole disconnected
components, and the alternating sum cancels every nonempty addition.
Each square touches or contains every vertex, so $R_S$ induces a forest
for $S\ne\varnothing$. The coefficient is then $t_S Z(R_S)$, and
in particular it is $t_W$ on the six exceptional supports. At the
empty set it is $Z(V)-2\sum_W t_W$. The full domino has two
independent cycles and its ordinary sign already agrees with $h_V$.

For each replacement add back $t_W(K_L+K_R)$. For either part
$D$ with components $C_1,C_2$, use

$$
 K_D=P_D-P_{C_1}-P_{C_2}+I .
$$

This restores the identity coefficient to $Z(V)$. The only negative
corrections are on singletons and pendant edges. We check them below.
The resulting nonnegative combination is fully separable because
each term is diagonal and positive in a product basis.

## Three inequalities

Use the vertex letters also for their coherences and write $w_S$
for the final coefficients. Interchanging the two squares and reversing
both paths give all cases from these three. The formulas are polynomial
identities, including at zero.

* **Shared vertex.** The four negative terms at $u$ give

  $$
    w_u=u[(1-b)(1-d)-vab(1+d)-vcd(1+b)] .
  $$

  On any edge $ij$, PPT implies $i(1+j)\le1-j$.
  Apply this on $vd$ and $ab$ to bound $vab(1+d)$ by
  $(1-b)(1-d)b/(1+b)$. The other term is bounded by the same
  product times $d/(1+d)$. Each fraction is at most one half.

* **Outer vertex.** Here

  $$
       w_a=a[Z(vdc)-ubv(1+c+d)] .
  $$

  Separating the terms containing $b$ on the path $b-v-d-c$ gives
  $Z(vdc)\ge b[Z(dc)+v(1-c+d+cd)]$.
  The edge $uc$ gives $1-c\ge u(1+c)$, while $d(1+c)\ge ud$.
  This proves the claimed sign.

* **Pendant edge.** Here $w_{uc}=uc(1-b-vab)$.
  Use $v(1+b)\le1-b$ and $ab\le1+b$.

This proves sufficiency. Necessity holds because transposition on
any subset preserves positivity of each product state. $\square$

## Relation to the open question

[Kay's graph-state questions](https://www.ma.rhul.ac.uk/akay/technicalities/multipartite.php)
link separability across the colors to full separability for thermal
states. The [even-ring argument](ring-dephasing.md) addresses the
finite checks in [Appendix C](https://arxiv.org/pdf/1008.2316#page=12).
The domino tests an overlap of cycles, including nonuniform noise.
Neither argument treats arbitrary bipartite graphs or arbitrary
correlated graph-basis probabilities. For [arbitrarily many even rings sharing
one edge](fused-rings.md), a cycle need no longer touch every vertex.
A different argument bounds the corrections simultaneously using
endpoint ratios on the intervening paths.

## Formalization

The decomposition and sign inequalities are written proofs by Codex,
without Lean verification. The exact checks below verify all symbolic
coefficient identities, not the implication from PPT over the continuum.

## Checks

[Expansion](domino_dephasing.py) · [Joined blocks](ring_dephasing.py)

```sh
python3 -B Applications/QuantumChannels/algorithms/domino_dephasing_check.py
python3 -B Applications/QuantumChannels/algorithms/ring_dephasing_check.py
```

The first check tests local Pauli compatibility at every support and
recovers the multiaffine weight polynomials from all Boolean corners.
It reconstructs the state at rational PPT points and on exact
heterogeneous boundaries. The second compares the block algorithm
with an independent partial-transpose solver. Supply dominoes in
the order `u,v,a,b,c,d` through the `dominoes` argument to
`separable_cactus`. The cost is linear in the total block sizes in
the rational arithmetic model.
