#!/usr/bin/env bash
# Everything CI runs: proofs, axioms, web tests and web build.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

(cd lean && lake build && lake env lean AxiomCheck.lean)
(cd web && npm test && npm run build)
echo "All checks passed."
