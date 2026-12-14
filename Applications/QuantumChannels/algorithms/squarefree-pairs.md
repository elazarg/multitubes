# Five terminals and all ten pairs

Start with five vertices. Draw any loopless multigraph on them,
allowing arbitrary parallel edges. Insert a separate qubit in the
middle of every edge. There can be thousands of paths through the
same pair, all with different dephasing rates.

**Theorem.** For the resulting graph state with independent phase
flips, positivity under partial transpose on the terminals is
equivalent to full separability. This also holds with paths deleted,
pendant sites attached and blocks joined as in
[Result 49](../../../RESULTS.md#result-49). Every induced graph
admits a nonnegative integer expansion of its
[squarefree operator](squarefree.md) in locally commuting Pauli
columns. Testing and sampling a product preparation take linear
arithmetic time with exact biased coins.

Here the middle sites are called right sites. The ten possible
pairs are their classes. The result allows all subgraphs of the
incidence graph above. A [second reduction](squarefree-twins.md) allows any five
neighbourhood types simultaneously. For independent noise,
[all right neighbourhoods](squarefree-flow.md) are allowed.

## Which cycles to remove

Use the [four-terminal recurrence](squarefree-four.md#the-reduction-for-any-number-of-terminals)
with a different triangular basis. On a support $T$, strip isolates
and right leaves. Isolates use their own $I+K_i$. A leaf follows
its parent in each stabilizer index, including when stripping the
leaves makes the parent isolated. Multiply across components.

On a remaining connected component treat occupied classes as edges.
If some class has positive even size, let $C$ consist of all sites
of the first such class. Otherwise choose a simple cycle, preferring
length four, then five, then three. Let $C$ consist of all right
sites on that cycle. Order the terminal bits as $1,2,4,8,16$,
order edges by increasing sum of their two bits, and break ties by
the least binary edge mask with the first edge in the low bit.
These comparisons commute with increasing relabelling.

If neither choice exists the underlying simple graph is a tree
and every occupied class has odd multiplicity. Its sign $h_T$ is $-1$
since $h_T=(-1)^{a+o}$ for $a$ terminals and $o$ odd classes.
Use $I+K_T$. Otherwise put $R=T\setminus C$ and use

$$
 P_T=(I-h_C K_C)(I-h_C K_R).
$$

Each terminal has even degree into $C$ and each site of $C$ has
two neighbours in $R$. The two generators therefore commute locally.
The leading coefficient is one, and $h_T=h_C h_R$.
For the normalized inverse the multiplier on the side $R$ is
$-h_T h_R(-h_C)=1$ and on $C$ it is $h_T$. With a nonempty mark
at most one side survives. The inverse on the right sites of $C$
alone is one. This is the entire recursion in `inv` of the
[verifier](squarefree_pairs.cpp).

## Reducing the calculation

Fix the marked terminals $M$ and let $H$ be the simple graph of
classes with at least one marked right site. Use the presence and
parity of the marks and extra sites separately. In the numerator
of the recurrence the extra terminals $U$ meet each edge of $H$
evenly. No edge of $H$ can cross from $M$ to another terminal
without forcing that other terminal out of $U$. The forced deletion
argument therefore reduces this case to a proper projection.

There is a second deletion rule. A component of $H$ away from $M$
must be wholly inside $U$ or wholly outside. If inside, the inverse
must eventually remove its unmarked terminals while retaining the
marked right sites. As long as it follows a side $R$, the marked
component stays intact. It cannot disconnect across any marked
edge. Thus at some step the whole marked component must fit into
the chosen side $C$. Three distinct marked edges meeting one vertex
make this impossible. In that case a terminal is forced out and we
again use a proper projection.

Projections to at most four terminals use this same cycle rule.
They need no repairs. Projected leaves and merged classes preserve
positivity by the [leaf and substitution arguments](squarefree-four.md#carrying-repairs-to-more-terminals).
An isolated right site factors as $I+K_i$. For one terminal there
are only leaves and isolates.

For a marked class inside $M$, an extra twin cannot separate from
the marks while both terminals remain. The generating series has
a factor $1+y$ on that axis. We suppress the axis, restoring the
same factor for every repair that uses it. For a projected class
with no endpoints in $M\cup U$, sum the three possible extra counts
as for isolates. For a class with one endpoint, a leaf at a marked
terminal forbids any extra site. A leaf at an extra terminal can
be stripped before taking the inverse. These cases use only the
first column of the coefficient transform, with $d$ unchanged when
extras are forbidden and replaced by $d+w$ otherwise.

## Two sign reversals

In the basis $1,y,y^2/2$, only degrees zero, one and two per
class can need correction. Indeed every higher coefficient uses
only proper projections in the recurrence. The three functions on
a count are the indicator of zero, the indicator of a positive count
and the number of nonempty even subsets. All are nonnegative and
integer valued. The coefficients are integral by taking the values
at zero and one and the difference between those at two and one
on each axis.

Both corrections use an isolated marked site $i$ in the support $S$
and its parent $S'=S\setminus\{i\}$. A deficit $d_0$ can be removed
by spending $2d_0$ copies of the parent, since

$$
 2P_{S'}-P_S=(I-K_i)P_{S'}.
$$

**Terminal.** Group the rows with only odd marked counts on at most
three classes and at least one terminal outside their endpoints.
Fix the marked right sites. Vary $M$ over nonempty supersets of
the endpoints. Each suppressed axis is the same throughout this
group. At each low degree, visit terminal masks in descending
order and pay from the largest available parent retaining all
endpoints and at least one terminal. Only an isolated terminal
is removed. The verifier checks the parent has enough copies. It
checks all remaining rows with terminal marks without corrections.

**Right site.** Without terminal marks the only deficits have
odd marks on exactly the three edges of a triangle. In the first
of those classes the degree in the unmarked count is zero. Thus
every site of that class is marked. Remove the first site of that
class in a fixed order. A given parent can come from at most one
such child for this class, and only if it has exactly one unmarked
site there. Bound the cost by using the indicator of a positive
count, the degree-one basis function. Apply it to both possible
parents, those with no marks in the class and those with positive
even marks there. Sum all charges before checking each parent.
Neither kind can be a deficit row. This proves the claim for every
multiplicity, including the possibility of no sites in a class.

For example, take two triangles on the terminals meeting in just
one vertex, with one right site per edge. With the appropriate
ordering one triangle of three right marks needs two extra copies.
Its parent pays four. The [direct check](squarefree_pairs_check.py)
also tests a version with three copies of the first marked class.

## Sampling

Use the [prefix scan](squarefree-four.md#sampling) on the ten pair
classes. The extra multiplicities use the three low basis functions
and the same presence and parity data. Identifying the first site
of a class takes a single flag. For the exact residual subtract
the actual parent payments, retaining that flag and testing whether
there is just one unmarked site in the designated class. The
degree-one upper bound was only used to prove positivity.
The number of nontrivial components and constraints per component
is bounded, and isolates contribute independent one-site equations.
Thus the same linear arithmetic cost applies.

## Formalization

Written proof with an exhaustive integer calculation. No Lean
formalization. Run from this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra squarefree_pairs.cpp -o /tmp/squarefree_pairs
/tmp/squarefree_pairs
python3 -B squarefree_pairs_check.py
```

| Terminals | Scaled coefficients | Terminal reversals | Right reversals |
|---|---:|---:|---:|
| 2 | 17 | 0 | 0 |
| 3 | 1,205 | 0 | 0 |
| 4 | 310,519 | 0 | 0 |
| 5 | 286,413,511 | 98,752 | 120 |

The inverse has absolute value at most one. Absolute partition
weights sum to at most 1,082 and the absolute row sums are at most
12. Thus even doubling a coefficient costs at most
$2\cdot1082\cdot12^{10}<2^{63}$. At right reversals the scaled
deficit is at most 2,048 and there are only 120 payments per
parent type even before restricting to a particular coordinate.
The Python check reconstructs five examples by direct triangular
elimination and verifies local commutation, characters and reciprocal
convolution independently of the series calculation.
