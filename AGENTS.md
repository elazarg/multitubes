# AGENTS.md

Project guidance for Multitubes (`multitubes`).

## What this is

A standalone, mathlib-idiomatic Lean library under a `Maths` umbrella. Its subject is
compositional data and constraints on quivers: operator- and relation-labelled transition
graphs, their walks, holonomy, sections and lax sections, with their exact, additive,
finite-inequality, join-semidirect and max-affine specializations, and the theory of networks
built on them. Six groups sit under the umbrella:

  ```
  Maths/Graph/             directed multigraphs, typed walks, walk labels, the path category,
                           condensation, circulations, Eulerian trails, infinite walks,
                           zero-charge lassos, positional strategies
  Maths/Recursion/         affine, max-affine and clamped-affine summaries, fixed points,
                           reflections; scalar concave, Möbius, subhomogeneous and
                           piecewise-linear maps, one-sided germs, strategy iteration
  Maths/LinearProgramming/ Fourier-Motzkin elimination, alternatives, standard-form LP,
                           sparsity, duality, scale covers, finite-inequality certificates
  Maths/Algebra/           the join-semidirect label algebra
  Maths/Multitubes/        the transport theory the other four serve (exact, lax, mixed,
                           relational, additive, gain-graph, max-affine), with the Bellman
                           operator of an arbitrary monotone transport
  Maths/Networks/          networks built on it: one and two players, concave, Möbius
                           and subhomogeneous maps, germs, dynamics, mean-payoff games;
                           StrategyIteration/ holds strategy iteration and Howard's algorithm
  ```

The first four depend on mathlib alone and not on each other, and `Maths/Multitubes/` does not
depend on `Maths/Networks/`. Keep it that way: an import from a higher group into a lower one
inverts the layering. A file belongs in `Multitubes` when it is about transports and their
sections for arbitrary edge maps of a stated kind (monotone, join-preserving, with adjoints),
which includes the Bellman operator of such a transport: its least fixed point, the generation
of its fixed points by holonomy, and backward relaxation. It belongs in `Networks` when its
subject is the Bellman operator of a particular class of edge maps (concave, Möbius,
subhomogeneous), a second player, dynamics, or strategies.

## Conventions

- Toolchain: `leanprover/lean4:v4.36.0`, mathlib pinned to `v4.36.0`.
- Root namespace is `Maths`, and namespaces stay shallow: the directory path carries the
  taxonomy, so `Maths/Graph/EdgeGraph.lean` declares `Maths.EdgeGraph`, not
  `Maths.Graph.EdgeGraph`. Only `Maths.LinearProgramming` and `Maths.FiniteInequality` repeat a
  directory name.
- License is Apache 2.0. Every file starts with the mathlib copyright header, verbatim:

  ```
  /-
  Copyright (c) 2026 Elazar Gershuni. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Elazar Gershuni
  -/
  ```

- Every file uses the module system: `module`, then `public import` for imports needed in a
  *public declaration's signature* and plain `import` otherwise, then either
  `@[expose] public section` (mostly-public files) or per-declaration `public def`/
  `public theorem`.
- Every file has a `/-! ... -/` module docstring with `# Title`, prose, and `## Main
  definitions` / `## Main results` sections naming fully-qualified declarations.
- Structure fields and all public declarations need doc comments.
- Section headings come from mathlib's own vocabulary and nothing else: `Main definitions`,
  `Main results`, `Implementation notes`, `TODO`, `References`, `Tags`. A census of the pinned
  snapshot found the alternatives this library once used (`Scope`, `Vocabulary`, and the rest)
  occur zero times in mathlib.
- Docstrings state mathematics, not history. No mention of porting, extraction, provenance, this
  repository's own development, or other project documents; and "this file", never "this
  library".
- Vocabulary follows `TERMINOLOGY.md`: use its canonical terms in docstrings, comments, and the
  README, and update it in the same commit when a term is introduced or changed.

## Style is enforced by mathlib's own linters

`lakefile.toml` turns on the real linters from `Mathlib.Tactic.Linter.*` (`linter.style.*`)
project-wide, so there is no bespoke lint script. They cover the copyright header, 100-char
lines, 1500-line files, `fun` over `λ`, `<|` over `$`, `open Classical` scoping, `·` usage,
`cases`/`induction`/`refine`/`show` forms, whitespace, doc strings, and name checks.

**The tree must build with zero warnings.** `lake build` output containing `warning:` is a
failure, not a pass. Do not silence a linter with `set_option ... false` to get a file
through; fix the code instead.

## Invariants

`scripts/check.sh` runs all of the following. They are what the project's claims rest on, so
treat a regression in any of them as a build failure.

CI (`.github/workflows/check.yml`) runs `scripts/check.sh` on GitHub: on every push to `main` and
on pull requests incrementally, from the previous run's cached build (`CHECK_CLEAN=0`; Lake
rebuilds every module whose sources or dependencies changed), and from clean weekly and on manual
dispatch. Locally there is no need to run all of it after every change: build the modules you
touched and what imports them, run the quick checks that apply (`scripts/check-docstrings.py`
after the audit, `scripts/check-layering.py`), and leave the rest to CI, or run `check.sh`
deliberately before pushing a large batch.

1. **The build** ends at zero errors and zero warnings, from clean in the weekly run. A build
   that does not reach the file you changed is no evidence: a new file absent from `Maths.lean`
   is not compiled at all.
2. **Zero docstring drift**: every name a `## Main ...` section promises resolves against the
   compiled environment, and every other backticked `Maths.…` in a docstring resolves as a
   declaration, a namespace, or a module. Nothing in the build reads docstrings, so this is
   the only thing that catches a reference to something that has moved or been renamed.
3. **Zero declarations depend on `sorryAx`**, checked at the kernel by `Lean.collectAxioms`. The
   only axioms used anywhere are `propext`, `Classical.choice` and `Quot.sound`.
4. **No line exceeds 100 characters**, and no `set_option` survives in a committed file.
5. **The layering holds**: each of `Graph`, `Recursion`, `LinearProgramming` and `Algebra`
   imports only mathlib and itself, `Multitubes` imports nothing from `Networks`, and
   `FixedPointTheorems` is imported by `MaxAffine/Eigenproblem` alone.

## Working rules

- Commit and push completed changes after verification.
- `Paper.lean` restates the statements of the paper in `overleaf/`, each under its number and
  label, and proves each by citing the library; every definition the paper makes is checked
  against the library's by `rfl`, and `#audit_namespace` (`Paper/Audit.lean`) checks its axioms
  at the end. It is a default build target, so renaming or weakening a declaration it cites
  breaks the build. When the paper adds, renumbers or changes a statement, update `Paper.lean` to
  match.
- Never introduce `sorry`. Work that needs one is unfinished - say so rather than committing it.
- Never weaken a theorem to make it provable, and never present a weaker result under a stronger
  name. If a statement will not go through, report where it fails; a quietly weakened theorem is
  worse than an absent one, because the library's value is that its claims are checkable.
- State the hypotheses a proof actually uses, not the ones the textbook assumes. Several results
  here hold under strictly weaker assumptions than their classical statements, and each says so.
- Prefer fixing a proof idiomatically over patching around it. When one breaks on a transparency
  or dependent-argument issue, restating the lemma to avoid the dependency (`List.head?` rather
  than `List.head` with a nonemptiness proof) usually beats forcing the original.
- Put a declaration where a reader would look for it, not where it was first needed. A statement
  mentioning only walks belongs in the walk calculus even if only one specialization uses it.
- Python in an application dossier imports only from its own `algorithms` folder and from
  `Applications/Networks/algorithms`, the shared network solvers. An algorithm built on another
  dossier's engine lives next to that engine, and the dossier it serves links to its note.
- `RESULTS.md` is for readers in or near each field: a short statement per result and a
  one-line status, with no Lean names. The detailed status and the Lean declarations live in the
  Formalization section of the result's note. The README, `Applications/RESULTS_MAP.md` and the
  ledger in `PRIOR_ART.md` link to the result's anchor (`RESULTS.md#result-N`) rather than
  restate its status. When a status changes, update the note and `RESULTS.md` in the same
  commit.
