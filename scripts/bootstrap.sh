#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

# Lake materializes the revisions in lake-manifest.json on first use.
lake exe cache get
LAKE_CONFIG=lake-cache.toml lake cache get \
  --service ffl --max-revs=100 \
  --repo FormalizedFormalLogic/Foundation --package Foundation
