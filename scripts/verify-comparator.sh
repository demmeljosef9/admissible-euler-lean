#!/usr/bin/env bash
set -euo pipefail

# Project CI using pinned Palomar components. This is not the full registry
# preflight: that also reconstructs trusted Challenge dependencies and checks
# source provenance independently of the submitted Lake configuration.
# Run this through GitHub Actions, as required by AGENTS.md.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

: "${PALOMAR_PIPELINE_DIR:?set PALOMAR_PIPELINE_DIR to the pinned PalomarSubmission checkout}"
: "${PALOMAR_BWRAP:?set PALOMAR_BWRAP to the pinned install_bwrap.sh output}"
: "${PALOMAR_OUTPUT:?set PALOMAR_OUTPUT to the verification artifact directory}"

exec python3 scripts/palomar-private-checks.py comparator \
  --pipeline "$PALOMAR_PIPELINE_DIR" \
  --output "$PALOMAR_OUTPUT" \
  --bwrap "$PALOMAR_BWRAP"
