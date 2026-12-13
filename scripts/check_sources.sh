#!/usr/bin/env bash
# Run from the repository root. Check the entry point as well as all submodules.
set -euo pipefail

# Match the axiom keyword anywhere, including after indentation or modifiers.
pattern='sorry|admit|native_decide|(^|[^[:alnum:]_])axiom([^[:alnum:]_]|$)'
status=0
grep -rnE --include='*.lean' "$pattern" AssetPricing.lean AssetPricing || status=$?
case "$status" in
  0) echo "Forbidden proof placeholder, tactic, or axiom in library sources." >&2; exit 1 ;;
  1) exit 0 ;; # No matches.
  *) exit "$status" ;; # Preserve file and search errors.
esac
