#!/usr/bin/env bash
# One project build, one bounded parallel pass, ordered byte comparisons.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/verify.sh' >&2; exit 2; }
source scripts/env.sh
export JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-4]$ ]] || { echo 'VERIFY_JOBS must be in 1..4' >&2; exit 2; }
exec python3 -B scripts/check.py
