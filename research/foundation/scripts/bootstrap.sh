#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

# Exact direct revisions are in lakefile.toml; retain lake-manifest.json.
# Mathlib's update hook downloads its matching compiled cache.
lake update
LAKE_CONFIG=lake-cache.toml lake cache get \
  --service ffl --max-revs=100 \
  --repo FormalizedFormalLogic/Foundation --package Foundation
lake build --wfail
