#!/usr/bin/env bash
# Installs what the project needs and builds both halves. Safe to run again.
set -euo pipefail
cd "$(dirname "$0")/.."

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lake >/dev/null; then
  echo "==> Installing elan, the Lean version manager"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --default-toolchain none
fi

echo "==> Lean: Mathlib cache and proofs"
(
  cd lean
  # Without the cache, lake compiles the parts of Mathlib we import (slow, but it works).
  lake exe cache get || echo "Mathlib cache unavailable, compiling from source instead."
  lake build
)

if command -v npm >/dev/null; then
  echo "==> Web: dependencies"
  (cd web && npm ci)
else
  echo "npm not found. Install Node 22 to use the web page."
fi

echo "Done. Run scripts/check.sh to check everything."
