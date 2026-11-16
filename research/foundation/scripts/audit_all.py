#!/usr/bin/env python3
"""Audit every research module, including modules absent from the umbrella import."""

from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
MODULES = sorted(
    ".".join(path.relative_to(ROOT).with_suffix("").parts)
    for path in (ROOT / "Research").rglob("*.lean")
)

LAYERS = """
open Lean
run_elab do
  let modules := (← getEnv).header.moduleNames
  let forbidden := #[`Research.ExtensionBridge, `Research.ExtensionArithmetic,
    `Research.HistoryAmalgamation, `Research.ClassicalBaseExtensions]
  for name in forbidden do
    if modules.contains name then
      throwError "Fixed core imports extension-history machinery: {name}"
  let localModules := modules.filter fun name => (`Research).isPrefixOf name
  logInfo m!"Fixed-core layer check passed: {localModules.size} local modules."
"""

AUDIT = """
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
run_elab do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (fun ns n _ => ns.push n) (#[] : Array Name)
  let mut count : Nat := 0
  for name in names do
    if let some idx := env.getModuleIdxFor? name then
      if (`Research).isPrefixOf env.header.moduleNames[idx]! then
        count := count + 1
        for ax in (← Lean.collectAxioms name) do
          unless allowed.contains ax do
            throwError "{name} uses an unapproved axiom: {ax}"
  logInfo m!"All-module axiom audit passed for {count} declarations. Explicit hypotheses remain."
"""


def main() -> None:
    # Build discovered modules too: a new file need not already occur in Research.lean.
    subprocess.run(["lake", "build", "--wfail", *MODULES], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="vibemath-audit-") as directory:
        # Read Lean's actual import metadata rather than parsing source imports.
        layers = Path(directory) / "Layers.lean"
        layers.write_text("import Research.ArithmeticAxiomCore\n" + LAYERS)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(layers)], cwd=ROOT, check=True)
        entry = Path(directory) / "AuditAll.lean"
        entry.write_text("".join(f"import {module}\n" for module in MODULES) + AUDIT)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(entry)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
