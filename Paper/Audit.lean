/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# An axiom check for a namespace

`#audit_namespace N` fails unless every declaration below the namespace `N` depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`, the three that mathlib uses throughout.
The dependencies are collected by `Lean.collectAxioms`, through proofs, down to the kernel. A
`sorry` is the axiom `sorryAx`, so it fails the check too. On success the command reports that
every declaration passed; it fails when the namespace has no declarations.
-/

open Lean Elab Command

/-- Check that every declaration below a namespace depends only on `propext`,
`Classical.choice` and `Quot.sound`. -/
syntax (name := auditNamespace) "#audit_namespace " ident : command

elab_rules : command
  | `(#audit_namespace $namespaceName:ident) => do
    let target := namespaceName.getId
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let mut checked := false
    for (name, _) in (← getEnv).constants.toList do
      if target.isPrefixOf name then
        checked := true
        for axiomName in (← collectAxioms name) do
          unless allowed.contains axiomName do
            throwError "{name} depends on the axiom {axiomName}"
    unless checked do
      throwError "no declarations below {target}"
    logInfo m!"every declaration below {target} depends only on propext, Classical.choice and \
      Quot.sound"
