# Cellular sheaves and heterogeneous sensor fusion

This client treats a graph sheaf edge as a span of restriction maps between heterogeneous stalks:

```text
F(v) -> F(e) <- F(w),
```

Subdivision into a bipartite incidence graph turns the span into exact map transport. Taking the
pullback relation of the restrictions instead gives relation-labelled transport on the original
graph. Both descriptions recover the same compatible assignments; noninjective restrictions show
why compatibility need not determine a function or permit reconstruction.

The sensor-network development gives this compatibility condition a measured meaning. Each edge
compares two affine calibrations,

```text
sourceScale * sourceReading + offset = targetScale * targetReading.
```

Approximate consistency bounds the absolute discrepancy by an edge tolerance. Two signed linear
inequalities encode each bound. The rational assignment checker verifies proposed readings by
exact arithmetic, while the rational certificate checker verifies a Farkas obstruction that rules
out every real reading at the same tolerances.

The three-sensor example has unit scales and offsets `0`, `0`, and `1` around a directed triangle.
It has no exactly compatible reading. The checker accepts the reading
`(0, -1/3, -2/3)` at tolerance `1/3`, and a normalized obstruction proves that `1/3` is the least
nonnegative uniform tolerance.

For unit source and target scales, the absolute sensor residual is the absolute value of an
exact-mode additive defect. Doubling every edge into its two signed directions gives a cycle
characterization:
a uniform tolerance is feasible exactly when every closed walk has signed offset at most its
length times the tolerance. A positive-length cycle attaining the bound, together with a feasible
reading, certifies the minimum tolerance.

The general affine-consistency and duality results allow arbitrary scales, without positivity
or invertibility. The cycle characterization above assumes both scales are one. These results
establish consistency and optimal tolerance, not reconstruction of a hidden signal. For every
network with at least one comparison, every reading at the minimum tolerance has a normalized
optimal certificate whose positive rows are tight signed comparisons. The certificate can be
chosen with support at most the rank of the signed comparison normals plus one. This is an
existence theorem; it does not assert uniqueness, minimum support, or ordered alternation.

The Lean functions check supplied assignments and certificates. For unit scales, the Python
index computes the optimal tolerance as a function of each individual comparison's offset.
It also returns the entire interval of replacements that meet a requested tolerance. On the
six score margins from the 2022 World Cup Group E, changing the Spain–Costa Rica margin from
+7 to any value in $[-2,2]$ reduces the best uniform error in an additive rating model from
$3$ to $4/3$ goals. [Algorithm, data and exact certificates](algorithms/calibration-replacement.md)

For signed rows with fixed rational normals, several offsets may change affinely with a common
parameter. The general solver gives the full least-tolerance curve and the sparse comparisons
that determine each piece. [Parametric tolerance curves](algorithms/tolerance-curve.md)

Sheaf cohomology, topology, richer uncertainty models, and fusion algorithms remain outside the
current scope.
