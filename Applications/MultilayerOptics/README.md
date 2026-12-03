# Multilayer optics

How bright can a stack of diffusely reflecting sheets become when a manufacturing rule restricts
the order of the sheets? At one wavelength, a passive symmetric sheet acts on the reflectance of
its backing by a scalar fractional-linear map. A finite directed graph specifies which sheet can
be added next. A path from the bare backing describes one permissible stack.

The [stack reflectance solver](algorithms/reflectance-bounds.md) gives the exact supremum at
each manufacturing state. Its certificate gives a finite sequence of sheets or a repeatable
block with an entry sequence and a finishing sequence. With two sheet types and consecutive
B sheets forbidden, an alternating stack on a black backing can approach about 64.143 percent
reflectance. The note derives the bound and gives commands for the example and checker.

The [Lean package](MultilayerOptics.lean) proves the sheet equation in reflectance odds and
its composition along permitted stacks. Run `lake build` in this directory.
