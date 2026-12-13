# Two-port counts with a missing mixed display

If either mixed pinned count vanishes, all nine counts have a direct arithmetic
test, and every feasible table is realized by one hidden chain. Use the
[notation and marked upsets](two-port-multiplicity.md#one-lattice-for-every-display)
for the signature $(a,x,b,y,c,z,u,v,d)$. Exchange the ports if necessary so that
$c=0$. For nonnegative integer counts the exact conditions are

$$
y=0,\qquad d>0,\qquad u=z,\qquad v=d,\qquad
0\le b-x\le a,\qquad 0\le d-z\le b.
$$

## Necessity

The full upset proves $d>0$. Since $10$ is absent, $y=0$. The port $q$ is
either forced or has a mark that is reached by the mark of $p$. Indeed, when
$q$ is optional, $p$ must also be optional. If its principal upset omitted
$q$, that upset would give display $10$. When the marks coincide, the two
ports lie on original cycles. In all cases $q$ is supplied at $11$.
Hence $u=z$ and $v=d$.

The count $b-x$ measures deficient $q$ at display $01$. Removing its mark
gives an upset at $00$. The removal is legal because a deficient mark is
minimal in its upset, and it is injective because reinserting that mark
recovers the original upset. Similarly $d-z$ counts deficient $p$ at $11$,
since $q$ is supplied there. Removing the mark of $p$ gives an upset at
$01$. These injections give the two upper bounds, including the cases in
which a port is always supplied and there is no mark to remove.

## One hidden chain

Let $h$ range from $0$ to $a+x+z-1$. Give it an identity loop, and use the
following wires with zero floors.

| Source and trigger | Target and imposed lower bound |
| --- | --- |
| $p=1$ | $q\ge 1$ |
| $q=1$ | $h\ge a+x-b$ |
| $p=1$ | $h\ge a+x-d+z$ |
| $h\ge a$ | $q\ge 1$ |
| $h\ge a+x$ | $p\ge 1$ |

For the two wires into $h$, each signal has value zero at source bit zero.
The bounds into $h$ are nonnegative because $d-z\le b\le a+x$, and the
bound from $p$ is at least the bound from $q$. The larger bound is
$a+x+z-d$, so $d>0$ puts both bounds in the chain and ensures the chain is
nonempty.

At each permitted display the pinned request supplies both displayed on
bits. The off bits must receive zero, and the two bounds into the hidden
chain must hold. The resulting half-open intervals are

| Display | Allowed $h$ | Supply within the interval |
| --- | --- | --- |
| $00$ | $[0,a)$ | Both ports off |
| $01$ | $[a+x-b,a+x)$ | $q$ supplied at $h\ge a$ |
| $11$ | $[a+x-d+z,a+x+z)$ | $q$ supplied throughout and $p$ supplied at $h\ge a+x$ |

The first wire excludes $10$. At $01$ there are $b-x$ deficient states and
$x$ supplied states. At $11$ there are $d-z$ states with $p$ deficient and
$z$ with both ports supplied. This accounts for every request below each
display. The same construction applies when $a=0$, in which case the
signal to $q$ is constant one, and when $b=0$, in which case the allowed
interval for $01$ is empty.

[The Python solver](two_port_comparable.py) implements the test and returns
the wire tables. The arithmetic test takes a fixed number of integer
operations. Materializing the tables takes time and space linear in the
hidden chain size.
