#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

# Each package selects its own pinned toolchain.
python3 scripts/check_imports.py
lake build --wfail
bash research/foundation/scripts/check.sh
