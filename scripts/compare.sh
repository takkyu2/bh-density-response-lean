#!/usr/bin/env bash
# Linux reproduction of the two required kernel checks.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
source scripts/env.sh
mkdir -p .lake/audit
config=$(mktemp "$PWD/.lake/audit/comparator.XXXXXXXX")
trap 'rm -f -- "$config"' EXIT

python3 -B - "$config" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text())
targets = json.loads(Path("formalization.yaml").read_text())["alignment"]["targets"]
if cfg != {"challenge_module": "Challenge", "solution_module": "Solution",
           "theorem_names": targets, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}:
    raise ValueError("Unexpected submitted configuration")
checker = Path("/opt/palomar/bin/con-ron")
digest = sha256(checker.read_bytes()).hexdigest()
if digest != "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de":
    raise ValueError("Expected the registry's Linux con-ron for Lean 4.36.0")
cfg["external_kernels"] = {"con-ron": [str(checker), "--jobs=2", "--verified"]}
Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2) + "\n")
print("Submission config SHA-256", sha256(Path("comparator.json").read_bytes()).hexdigest())
print("Theorem count", len(targets))
print("con-ron SHA-256", digest)
print("Temporary addition", json.dumps(cfg["external_kernels"]))
PY
lake comparator --config "$config"
