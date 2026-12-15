# One neighbourhood forces the entire Bell table

Take a connected bipartite graph at a positive singular pass. Set
aside a single qubit whose deletion leaves the other sites connected.
Such a choice exists by taking a leaf of a spanning tree. Can we
prepare the [compressed table](bell-compression.md) by mixing easier
instances on these same controls?

**Rigidity theorem.** Every contributing table must be proportional
to the target. The mixture may change all noise levels, use arbitrary
environments from the signed model, translate the Bell labels and
take limits. Only the induced control graph and the choice of Bell
coordinates are fixed.

Thus the one-mask target is an extreme point even in this enlarged
convex hull after trace normalization. Any disproof or proof of
the unrestricted conjecture can still use arbitrary products.
The theorem concerns an intermediate strategy of decomposing the
input into other admissible Bell tests. It does not imply entanglement.

## Reading two deletions from four entries

Write $F$ for the connected control graph, $N$ for its adjacency
and $h(S)=(-1)^{|S|+e_F(S)}$. A mask $D\ne0$ in one colour is
the neighbourhood of the removed qubit. Write $t$ for the positive
control coherences. By strict deletion $F$ passes strictly and the
removed coherence is
$$
           r=Z_F(0;t)/Z_F(D;t)\in(0,1).
$$
The two eigenvalues over an old label $b$ are
$Z_F(b;t)\pm rZ_F(b+D;t)$. Conversely every positive strict
input on $F$ gives a threshold this way. The signed logarithm
bounds $Z_F(b+D;t)/Z_F(b;t)$ by its value at $b=0$ since only
terms odd on $D$ survive in the log ratio and all have positive
sign at zero.

A general compressed table has the form
$$
 d(u,v)=\sum_{S\subseteq V(F)} h(S)s_S
                \chi_{v+Nu}(S)L(u+S),\qquad s_S=\prod_{i\in S}s_i .
                                                               \tag{1}
$$
For a finite auxiliary representation take $L$ proportional to
$\prod_{a:a\cdot u=1}b_a$ with $b_a>0$, and use the pass condition
of Bell compression at $|s_i|$ and $\max(b_a,1/b_a)$.
Signs on $s$ implement translations of $v$. Translating $u$ by $w$
changes the signs on $s$ by $Nw$, reciprocates the $b_a$ with
$a\cdot w=1$ and changes the overall scale. This covers all
translations and, by compression, all nonzero orbit tables from
the signed model at a strict pass. Singular orbits follow by
limits, normalizing nonzero tables by their trace.

The target has $s=t$ and, up to scale,
$$
             L(u)=
     \begin{cases}1&D\cdot u=0,\\ (1+r)/(1-r)&D\cdot u=1.\end{cases}
$$
Its entry at $(0,0)$ vanishes. In any positive sum producing it,
every summand must vanish there too.

Fix a site $i$, also denoting its unit mask by $i$. For any
summand write $A_i,B_i$ for the half sums in the two rows below.
The half differences, taken right minus left, are indicated as well.
$$
\begin{array}{c|cc|cc}
 &\text{left}&\text{right}&\text{half sum}&\text{half difference}\\
 &d(0,0)&d(0,i)&A_i&s_i B_i\\
 &d(i,0)&d(i,i)&B_i&s_i A_i
\end{array}                                                     \tag{2}
$$
Indeed the sums restrict to $S$ missing $i$. Pair those terms
with $S+i$ in the differences, using
$h(S+i)=-h(S)\chi_{Ni}(S)$. In particular $B_i\ge0$ and
$A_i=s_i B_i$ at the common zero. As in the
[thermal exposure argument](merged-copies.md#why-mixtures-of-independent-inputs-fall-short),
the linear combination
$$
  \tfrac12(d(i,i)-d(i,0))-2t_i A_i+t_i^2 B_i
                       =(s_i-t_i)^2 B_i                         \tag{3}
$$
on this face is nonnegative. It vanishes on the target, hence
on every summand. This calculation uses just four Bell entries
and is independent of the auxiliary graph.

## Why degenerate terms cannot help

Normalize every summand by $\sum_u L(u)=1$. This just fixes the
trace by averaging (1) over $v$. For a limit take a subsequence
along which both $s$ and $L$ converge. If all $|s_i|$ have
positive limits then the auxiliary parameters remain bounded
away from zero and infinity by the edge tests
$|s_i|\max(b_a,1/b_a)\le1$ for $i\in a$. Thus (1) still comes
from a finite passing auxiliary graph. After removing inactive
auxiliaries it is connected because $F$ is connected. Its only
possible zero is the all-minus label, by the
[strict deletion argument](bell-extremes.md#the-feasible-set).
The zero at $(0,0)$ forces every $s_i>0$ and every $b_a\ge1$.
Moreover $B_i>0$ since $d(i,0)$ flips at least the auxiliary
signs incident to $i$ or the neighbouring control signs, unless
$i$ is isolated. In the isolated case $d(i,i)>0$ instead.
Equivalently $B_i$ is a positive multiple of a signed sum after
deleting $i$. Thus (3) forces $s=t$.

To discard the terms with zero coherences, use the full character
in each row of (1). After multiplying its Fourier coefficient by
$h(V)\chi_{Nu}(V)$ it equals $s_V L(u+V)$, where $V=V(F)$.
Sum over $u$. The result is $t_V>0$ on the target, $t_V$ on
each summand with all coherences nonzero and zero on every other
summand. Since the weights sum to one, the latter have no weight.
This argument includes limits with $L(0)=0$.

Finally, for every surviving summand $L(u)\ge L(0)$.
The target has equality throughout the kernel of $D$. Averaging
(1) over $v$ shows that each summand has equality there too.
Every active mask must therefore annihilate this kernel, leaving
only $D$. At $s=t$, the common zero fixes that last factor
uniquely, since the coefficient of $b_D$ in the all-minus sum
divided by $L(0)$ is $(Z_F(0;t)-Z_F(D;t))/2<0$.
This proves the theorem. The normalized closure is compact and
its convex hull in finite dimension requires only finite mixtures.

## Formalization

Written proof without Lean formalization. The [rational checks](bell_rigidity_check.py)
recover (2), the linear form in (3) including its correction away
from the zero face, and the full character using translated,
inhomogeneous and degenerate inputs.
