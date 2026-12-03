# Crystallography

A space-group symmetry can force a diffraction peak to vanish for every arrangement of
symmetry-related scatterers. Phase transport gives a certificate for such a systematic absence.

## Phase transport on an orbit

Use fractional coordinates and the Fourier convention
$F(H)=\sum_j f_j\exp(2\pi i H\cdot x_j)$. For an operation $x\mapsto Rx+t$ preserving the
weighted sites up to lattice translations, a change of variables in the sum gives
$F(H)=\exp(2\pi i H\cdot t)F(R^T H)$. Take Miller indices in one symmetry orbit as vertices.
Each generator contributes an edge from $R^T H$ to $H$, labelled by the phase in turns
$H\cdot t$. A compatible amplitude family is an exact section of this transport.

If a closed walk at $H$ has multiplier $q$, the section obeys $q F(H)=F(H)$. A multiplier
different from one certifies $F(H)=0$. On a strongly connected orbit, if every return
multiplier equals one, any chosen complex value at $H$ extends uniquely to a section.
This characterizes what the symmetry equations permit. A particular crystal can have further
cancellations from its site positions and scattering weights.

## An odd axial reflection in P2₁

In the unique-axis-b setting the screw sends $(x,y,z)$ to $(-x,y+1/2,-z)$. Its reciprocal
rotation sends $(h,k,l)$ to $(-h,k,-l)$ and its half-translation contributes
$\exp(2\pi i k/2)=(-1)^k$. For $(0,k,0)$ the edge returns to its source. When $k$ is odd its
multiplier is $-1$, forcing zero amplitude. For even $k$ the same edge allows any amplitude.
For instance, with one unit-weight site at the origin and its mate at $(0,1/2,0)$ the axial
amplitude is $1+(-1)^k$, which is two for even $k$.
[IUCr derivation of phase shifts and systematic absences](https://www.iucr.org/what-we-do/education/pamphlets/rotation-matrices-and-translation-vectors-in-crystallography)

## Formalization

[Crystallography.lean](Crystallography.lean) proves the following statements.

- `Crystallography.zero_of_nontrivial_return` forces zero at a base with a nonidentity
  return multiplier, even when the graph is disconnected.
- `Crystallography.exists_nonzero_section_iff` characterizes nonzero symmetry-compatible
  amplitudes on a strongly connected orbit. Its converse uses the rooted-section theorem in
  [exact transport](../../Maths/Multitubes/Exact.lean).
- `Crystallography.fourierTerm_screwPosition` derives the rotation and phase factor directly
  from the action on a site. `Crystallography.phase_screwTurns` evaluates the exponential for
  every integer second index, including negative indices.
- `Crystallography.pairedFactor_isSection` proves exact compatibility for a finite structure
  factor built from arbitrary sites and their equally weighted screw mates.
  `Crystallography.pairedFactor_axial_zero` proves the odd-index extinction for that sum.
  `Crystallography.pairedFactor_origin_of_even` checks the even-index example above.

Run `lake build` in this directory. From the repository root,
`python3 scripts/audit-applications.py Crystallography` checks the compiled declarations.
