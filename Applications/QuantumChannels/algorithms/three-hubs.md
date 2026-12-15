# A fourth index and three hubs

Each hub of arbitrary degree can see many paths. When
three hubs are present the paths between them can form
a triangle. We first extend the [link comparison](three-families.md)
to four indices, then give a product column that works on
this triangle.

**Theorem.** In a bipartite graph designate up to three
vertices as hubs. Suppose that outside the hubs all degrees
are at most three and all marks have degree at most two.
Then each such partition class, and hence its sum with the
other classes of the same pattern, has a Pauli preparation.

## The four-index comparison

Use four sets of ends under the same degree and deletion
rules as before. Introduce auxiliary vertices with variables
$y_1,\ldots,y_4$. Write $\Phi$ for their signed even
polynomial, including the exterior variables. Keep arbitrary
restrictions on pure paths. A link family between any pair
includes the fixed direct links. Its size is the number of
links, including those direct links.

Join a pair of selected indices when its family size is
odd. This simple graph has even degrees, so it has no
edges, a triangle, or a four-cycle. In addition to the pure
path and site restrictions, make the following choices.

* For the graph with no edges, impose an arbitrary list of
  allowed even families on each selected pair.
* For a triangle, impose those lists on the even pairs and
  an arbitrary joint test on the three odd families of the
  triangle. This test uses only the three families themselves.
* For a four-cycle, any choices of the six families may be
  retained or dropped.

With these restrictions the negative logarithm still has
nonnegative coefficients. Indeed with all families allowed
this is the auxiliary vertex argument. We verify the changes
to the logarithm directly.

First exclude an even family between 1 and 2 in the first
two cases, leaving the four-cycles untouched. Fix its exterior
paths, factor out their monomial, and remove their closed
neighbourhood. If an index among 3 and 4 would invalidate
these paths, its variable is set to zero in the removed terms.
Write $R$ for the removed polynomial after taking out the
monomial and $y_1y_2$. The increase in the negative logarithm,
apart from those factors, is
$$
                     R/(\Phi|_{y_1=y_2=0}).
$$
Indeed the removed term squares to zero. We may first restrict
the denominator to the same surviving sites and indices
as the numerator. The ratio of restricted to original
denominator has nonnegative logarithm by the two-index result.
It suffices to check the quotient after restriction.

Combine 1 and 2 into a single index $a$ with ends
$P_1\triangle P_2$. Delete unused common ends for this
index and forbid further paths between 1 and 2, exactly
as in the three-index proof. Only pure paths allowed on
their original side may be pure paths of $a$. Keep the
original identities of the ends, including those of direct
links, when testing a family. Between $a$ and $j$ require
both constituent families $1j,2j$ to be even and accepted.
Between 3 and 4 keep the original test.

With $H$ the even polynomial of the remaining exterior,
the numerator and denominator divided by $H$ are now
$$
 \begin{aligned}
  R/H &=p_a-y_3 D_{a3}-y_4 D_{a4}+y_3y_4 E,\\
  \Phi|_{y_1=y_2=0}/H &=1-y_3p_3-y_4p_4+y_3y_4D_{34}.
 \end{aligned}
$$
Here $E$ has all the admissible even terms of the
three-index comparison and a subset of its subtracted
odd terms. Indeed in the even case all the original
families must have been even, since no four-cycle was
removed. In the triangle case the original triangle
must use 3, 4 and exactly one of 1 and 2. Combining
the latter two gives three odd families. The original
end labels recover the choice uniquely. The mixed
coefficient in the quotient is therefore nonnegative
by the three-index comparison. The other coefficients
follow from its one- and two-index versions.

Next exclude a specified triple of odd families forming
a triangle. Again remove their sites and neighbours and
factor out their monomial and the three auxiliary variables.
The sign is positive since both the number of auxiliary
vertices and the number of links are odd. Combining all
three indices gives the same calculation with just one
free index. In detail, delete unused multiple contacts
for the combined index and allow only the original pure
paths. A multiple contact was either an already specified
link or unusable, since a triple contact has exterior
degree zero. The remaining numerator divided by the
restricted exterior polynomial is $p_a-y_4D_{a4}$, with
three even constituent families required in $D_{a4}$.
Dividing by $1-y_4p_4$ gives nonnegative coefficients.
Finally each removed four-cycle configuration has positive
sign after the four auxiliary vertices and all links are
counted. For fixed links its remaining pure and ordinary
components divided by the exterior polynomial have
nonnegative coefficients. This proves the comparison.

## The columns for three hubs

Consider first the zero pattern. Use all even selections.
Exterior components after removing selected hubs are
ordinary isolates, ordinary cycles, paths returning to
one hub, and links between two hubs. Use the previous
columns for the first two kinds of components, and join
the returning cycles at the end. For at most two selected
hubs use the one- and two-unit formulas.

Take all three hubs $1,2,3$ selected. Write $W_i$ for
the exterior vertices on links between the other two
hubs $j,k$. Set
$$
 x_i=K_i,\qquad t_i=K_{W_i},\qquad
 s_i=\sum_{v\in W_i}(I+K_v),\qquad L=x_1x_2x_3t_1t_2t_3 .
$$
Before joining the returning cycles, the two-hub column
on $j,k$ is $C_{jk}=I+x_j+x_k+x_jx_k t_i+s_i$ whenever
the family is even. Write $D_i=I+x_i$.

If the three families are odd use
$$
            C_{\rm odd}=\sum_i(D_i+s_i)-I+L .
$$
This is the usual telescoping difference since the entire
even selection has positive sign and splits by colour.
If all three families are even use
$$
 C_{\rm even}=I+L+\sum_i (x_i+x_jx_k t_i)
        +\sum_i (I+x_i)s_i+\sum_{i<j}s_i s_j .              \tag{1}
$$
In sums indexed by $i$ the other indices are $j,k$.
The absence of a term $s_1s_2s_3$ will matter in the
inverse.

## A finite certificate independent of the path lengths

For each $W_i$ let $U_i,V_i$ be its two colours. Put
$u_i=(-1)^{|U_i|}K_{U_i}$ and $v_i=(-1)^{|V_i|}K_{V_i}$.
The number of links is even and their lengths have the
same parity. Thus $|W_i|$ is even and $t_i=u_i v_i$.
It suffices to prove (1) with
$$
                   s_i^*=(I-u_i)+(I-v_i)
$$
in place of $s_i$. Indeed $s_i-s_i^*$ has a Pauli
preparation by the parity calculation on each colour.
It can be multiplied by $I+x_i$, or by $s_j$ or $s_j^*$
for another pair. These use nonadjacent selections.
Expanding each difference of products proves sufficiency.

This leaves just nine commuting involutions. Use the three
signs $-x_i$ followed by the six signs $u_i,v_i$ in that
order, indexed from zero in consecutive binary positions.
For clarity the hub indices in the formulas run from one
to three. A mask specifies a product $W_m$ of the indicated
signs. A certificate entry is a binary subspace $M$ and
a character mask $b$, giving the positive operator
$$
                 \sum_{m\in M}(-1)^{|m\cap b|} W_m .
$$
It is enough that the products have common local Pauli
axes. For each pair $j,k$ separately restrict the masks
to its two hubs and $u_i,v_i$. Check one of two conditions.
All restricted masks lie on one colour, or each restricted
mask selects a union of whole colours of this pair.
In the latter case the two colour products commute locally
since each vertex sees the other colour evenly within the
pair and its links. This remains valid for an empty colour
or a pair with no links. Checking separately suffices
because the three pair graphs partition the edges on the
selected vertices. At each site the local commutation
parity is additive in the incident edges. Outside sites
use only computational axes.

The [integer certificate](three_hubs_check.py) lists the
generators of each subspace, the character masks and
the multiplicities after multiplying by eight. There
are 76 terms for three hubs of one colour and 41 when
one hub has the other colour. In the latter case take
the first hub to be exceptional. The check compares all
512 formal coefficients of (1) with $s_i^*$ substituted.
It does not require independence of the physical signs,
so also covers empty sets. This is the finite part of
the proof.

## Inverting the columns

The two identities needed before joining returning cycles are
$$
 \begin{aligned}
 L&=C_{\rm odd}+I-\sum_i(D_i+s_i),\\
 L&=C_{\rm even}-\sum_i C_{jk}
       +\sum_i D_i(I-s_i)-I+\sum_i s_i-\sum_{i<j}s_i s_j .
 \end{aligned}                                               \tag{2}
$$
In each line use the column of the corresponding parity.
Both identities follow by expansion. To include returning
cycles take the alternating subset sums of the joined
columns at each retained hub, as in the two-unit inverse.
At an omitted hub multiply by the product of
$\sum_{v\in Q}(I+K_v)-I$ over its returning paths $Q$.
Indeed the constant part at the hub transforms to this
product and the part with a flip keeps exactly the full
string on its returning paths.

Fix an output. Its ordinary isolates and its retained hubs
supply one index $T$ with their individual tags. Retained
cycles and links stay intact. Delete sites with forbidden
contacts as before. A pure path of $T$ must join two equal
tags. Each omitted hub supplies a further index. A family
between it and $T$ passes the even test when the number
of connections to each individual tag is even. At an
ordinary isolate this allows zero or two connections and
at a retained hub it permits an arbitrary even number.
Connections to a retained cycle or link interior are
forbidden. In particular, if a direct edge forces such
a contact, reject every family containing it, including
in the triangle tests below. Include direct connections in all tests.
Families between omitted hubs have no additional pair
restriction.

For a triangle of odd families on $T$ and two omitted hubs
use the following test. Either precisely one retained hub
has odd connection count to both omitted hubs, or precisely
one ordinary isolate has one connection to each. All other
tags must have even counts to each. For a triangle on
omitted hubs alone impose no test. In the first alternative
a retained hub must actually occur in an input triangle.
There can be only one retained hub when two are omitted.

To see the coefficient being tested, let $\Phi$ be the
auxiliary polynomial for these indices on the remaining
exterior, and put $A=\Phi|_{y_T=0}$. The reciprocal on
the complement of the output is exactly $1/A$. All
remaining hubs there are ordinary graph vertices represented
by their auxiliary variables. We claim that the numerator
weight for the output is $-[y_T]\Phi$ with an appropriate
choice of four-cycles. The weight after division is then
$$
                 -\frac{[y_T]\Phi}{A}=[y_T](-\log\Phi),
$$
where the first extraction applies only to $\Phi$. Take
the full remaining coefficient. This is nonnegative by
the comparison.

Here is the detailed correspondence for the numerator.
Ignore the common signs for ordinary components and pure
paths. Each retained isolate from a returning cycle of an
omitted hub contributes positively and restores two links
to its tag. A retained isolate on a link between omitted
hubs cuts that link into two through $T$. This toggles
the parity of the three pairs in that triangle. The
original link is recovered uniquely by rejoining at the
isolate. Ordinary isolates have degree at most three, so
none can take part twice. As a result, the family data
determine which links have been cut and which returning
cycles left isolates.

* With zero or one omitted hub the single restricted ratio
  and the two-index test apply directly. In particular an
  input with three hubs retaining two can only use the
  term $-C_{jk}$ from the even line of (2). Its links to
  the omitted hub must be even at both retained hubs.
* With two omitted hubs the all-even term for both present
  has positive sign. A triangle has negative sign. With
  an additional retained hub these are respectively the
  $D_i$ term and the two possibilities $-D_i$ and $-D_i s_i$
  in (2). The first negative term comes from an input
  triangle, the second from cutting one link. With only
  two input hubs the same statements are the two-unit
  inverse, with just the cut available.
* With three omitted hubs all present, the constant $-I$
  in the even line gives all even families. The constant
  $I$ in the odd line gives a triangle on the three hubs
  with even connections to $T$. The positive $s_i$ terms
  in the even line give the remaining allowed triangles,
  those through $T$ formed by cutting one link. Conversely
  every configuration passing these triangle tests
  reconstructs the stated input. The negative terms
  $-s_i s_j$ in the even line and $-s_i$ in the odd line
  give four-cycles. Retain exactly the four-cycles obtained
  this way. There is no overlap since the tags determine
  whether one or two links were cut.

These signs are precisely minus the sign of the auxiliary
selection, including its selected auxiliary vertices.
This proves the claim and prepares the zero pattern.

## Two marked hubs

If only two hubs $a,b$ are marked, they lie in the same
connected component of one part. Write $c$ for the third.
After removing the hubs the usual chains between them
have parities determined by the degrees at their ends.
If $c$ is present there are just two possibilities.

If the number of $ab$ chains is odd and the numbers for
$ac,bc$ are even, take $a,b$ together with all $ab$ chains
as one negative unit and $c$ as a second unit. This also
covers partitions taking $c$ in a separate part. Allow
returning cycles at all three hubs. Each pair of hubs has
chains of one length parity. To split the links to $c$,
alternate first along the even-length chains, keeping the
units together. Remove their interior sites and alternate
along the odd-length chains with the two units on opposite
sides. Every crossing degree is even since each of $ac,bc$
has even multiplicity. Thus the two-unit proof applies.

Otherwise the $ab$ count is even and the $ac,bc$ counts
are odd. Take the three hubs and all chains between distinct
hubs as one unit. It is connected and has negative sign
since the total number of chains is even and there are
three hubs. Apply the single-unit proof with returning
cycles allowed at all hubs. In both cases the assignment
is unique and the even splits place each group in one
partition class.

In a smallest failure the missing-pair and cut-vertex
reductions again remove marks of degree below three.
The hypotheses pass to the smaller graphs since only a
cut vertex can change its bit at a split, and a cut
vertex outside the designated hubs drops to degree at
most two. All marks thus lie among the three hubs.
Their number is even, completing the proof.

## Formalization

Written proof with a finite integer certificate, without
Lean formalization. Run the [checker](three_hubs_check.py)
with assertions enabled.

    python3 -B three_hubs_check.py

In addition to verifying the two certificates, it inverts
the columns directly on all 246 two-connected bipartite
graphs through ten vertices with exactly three degrees
above three. It also tests 969 additional hub choices on
representatives of orders six through eight. These inversion
tests concern the zero pattern.
