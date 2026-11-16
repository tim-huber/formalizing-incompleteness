#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

# Each package selects its own pinned toolchain.
lake build --wfail
bash research/foundation/scripts/check.sh
