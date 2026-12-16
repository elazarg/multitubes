# A certified ball of correlations at zero fidelity

Given a forbidden pure vector $\psi$ on $n\ge3$ qubits, choose two
sites and fix all other bits. Suppose the resulting two-by-two
array of bra coefficients has nonzero determinant and at least
three nonzero entries. Then **$2^{n+1}$ explicit products**
orthogonal to $\psi$ suffice to reproduce every sufficiently small
full $X/Y$ tensor by mixing normalized projectors. One can certify
a positive radius over Gaussian rationals for rational complex
input. Global normalization of the forbidden vector is immaterial.

This applies to every nonproduct vector with full support.
Otherwise every elementary square would have determinant zero,
making each coefficient ratio independent of the other bits.
The [classification](equatorial-faces.md) also handles sparse
supports without such a square, including a single parity class.

## Four independent directions

Reverse bits and relabel so that the face is the first two sites
with all other bits zero, and the overlap there is
$a+bx+cy+dxy$ with $abc(ad-bc)\ne0$. For a ratio $x$ on the
first site use amplitudes $(c+dx,-a-bx)$ on the second. In
the plane of local $X,Y$ expectations the unnormalized pair
then gives
$$
     4\,(\Re x,\Im x)\otimes(\Re w,\Im w),\qquad
                         w=-(a+bx)\overline{(c+dx)}.
$$
Choose two rays $z$ from $1,i,1+i$ with
$\Im((bc-ad)z\overline{ac})\ne0$. At most one fails.
For each chosen ray take $x=rz,2rz$. A single positive integer
$r\le5$ works for both to give four independent rows.
Indeed $\Im(w(2rz)\overline{w(rz)})$ has zero constant term,
nonzero linear coefficient and zero quartic term. Thus each
ray excludes at most two positive values. The two first-site
directions are independent and each gives two independent
second-site directions.

## Filling the tensor block by block

For each outside word in $\{X,Y\}^{n-2}$ assign ratio $t$ at
its $X$ sites and $it$ at its $Y$ sites. Also make a copy
negating the first outside ratio. Here $t>0$ is small and
$n\ge3$ gives a site to negate. At each choice contract the
bra with these outside columns and use the same four $x$'s,
now setting the second column to the exact orthogonal solution
with the contracted coefficients. Every product is orthogonal
to $\psi$ and supported in just the four correlation coordinates
of its outside word. Divide its normalized signal by
$(2t/(1+t^2))^{n-2}$. As $t$ tends to zero the eight rows
converge to both signs of a basis (each basis row rescaled by
its local normalization). Their convex hull contains zero in
its interior for small $t$.

Here is an exact stopping rule for halving $t$ starting at one.
Use the actual normalized rows. Write $A$ for the first four
rows as a matrix, $s$ for the sum of the other four. Require
$A$ invertible and $b=-s A^{-1}$ strictly positive. This holds
eventually since $b$ tends to the all-ones row. Set
$$
 h=\min_{(A^{-1})_{ij}\ne0}\frac{b_j}{|(A^{-1})_{ij}|},
 \qquad
 L=4+\sum_j b_j+h\max_i\sum_j |(A^{-1})_{ij}|.
$$
Using weights $b\pm h e_i A^{-1}$ on the first four rows and
ones on the rest gives $\pm h e_i$ at total cost at most $L$.
Normalize and mix with the zero combination to obtain both signs
at radius $h/L$. Take the minimum over blocks. The convex hull
of the resulting points contains the full $\ell_1$ ball of
that radius. Matching a given tensor inside it only requires
the signed coordinate mixtures and leftover zero weight.

## Formalization

Written proof without Lean formalization. The function `block`
in [equatorial_faces.py](equatorial_faces.py) implements the
construction. Run `python3 -B equatorial_faces_check.py`.
It expands each product into amplitudes and evaluates every
Pauli word independently, verifies exact orthogonality, and
checks all signed radius points by solving for convex weights
on simplices of five columns over the rationals. The four
fixtures use 128 products altogether, covering path graph
states on three through five sites and a sparse complex example.
For the three-site path the certified radius is
$448160/2425099257$. These radii are lower bounds. The
[sharp graph theorem](equatorial-graph.md) gives $1/8$ on that
same example and uniformly on all connected graphs of order
at least three.
