#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

# A custom executable path is useful without a global installation.
scanner="${GITLEAKS_BIN:-gitleaks}"
if ! command -v "$scanner" >/dev/null 2>&1; then
  echo "Install Gitleaks (8.25 or newer), or set GITLEAKS_BIN to its executable path." >&2
  exit 2
fi

"$scanner" dir . --config .gitleaks.toml --redact=100 --no-banner
if [[ -e .git ]]; then
  "$scanner" git . --config .gitleaks.toml --redact=100 --no-banner --log-opts="--all"
else
  echo "No project Git metadata: working-tree scan only; no project history to scan."
fi
