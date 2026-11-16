#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

lake env lean --version
lake build --wfail
# Run the dependency audit explicitly, even when the build is cached.
lake env lean Research/Audit.lean
# Discover every source module, including ones not yet imported by Research.lean.
python3 scripts/audit_all.py
# All source modules are covered by the checked aggregate import.
python3 ../../scripts/check_imports.py
lake lint
