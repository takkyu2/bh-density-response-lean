"""Static preflight with the installed PalomarSubmission code, no submission."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = Path(os.environ.get("PALOMAR_SUBMISSION", "/opt/palomar/PalomarSubmission")).resolve()
sys.path.insert(0, str(PAL))
from scripts import source_requirements as sr, submission_contract as sc, verify_submission as vs


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    os.chdir(ROOT)
    require(vs.ROOT == PAL, "wrong PalomarSubmission library")
    print("Local PalomarSubmission source preflight")
    print("Python", sys.version.split()[0], "PyYAML", yaml.__version__)
    for file in ("scripts/verify_submission.py", "scripts/submission_contract.py",
                 "scripts/source_requirements.py", "checker-revisions.json",
                 "execution-profiles.json", "verification-profile.json"):
        print(digest(PAL / file), file)
    meta = sc.load_formalization_metadata(ROOT / "formalization.yaml")
    prov = sc.normalized_provenance(meta)
    print(meta["version"], prov["result_origin"], prov["repository_role"])
    require(sc.declared_orcids(meta, prov) == ["0009-0002-7439-7066"], "ORCID metadata")
    cfg = vs.load_comparator_config(ROOT / "comparator.json")
    require(cfg["theorem_names"] == meta["alignment"]["targets"], "different targets")
    require("external_kernels" not in cfg and set(cfg["permitted_axioms"]) == vs.STANDARD_AXIOMS,
            "submitted comparator config")
    print(len(cfg["theorem_names"]), "targets", len(cfg["permitted_axioms"]), "standard axioms")
    lic = vs.repository_license_file(ROOT)
    cff = yaml.safe_load((ROOT / "CITATION.cff").read_text())
    require(lic.name == "LICENSE" and cff["license"] == meta["project"]["license"] == "Apache-2.0",
            "license identifier")
    require(digest(lic) == "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "license contents")
    print(lic.name, digest(lic))
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    rc = json.loads((PAL / "checker-revisions.json").read_text())["checkers"][toolchain]
    binary = Path("/opt/palomar/bin/con-ron")
    require(rc["binary_sha256"]["con-ron"] == digest(binary), "con-ron binary")
    print("Lean", vs.supported_toolchain(toolchain), "con-ron", rc["release_tag"], digest(binary))
    print("bwrap", digest(Path("/opt/palomar/bin/bwrap")))
    deps = vs.manifest_packages(ROOT)
    mathlib, = [d for d in deps if d["name"] == "mathlib"]
    require(vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"],
            "Mathlib release tags")
    print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
    lib = ROOT / ".lake/packages/mathlib"
    require((lib / "lean-toolchain").read_text().strip() == toolchain, "toolchain mismatch")
    package = {p["name"]: (p["url"], p["rev"]) for p in
               json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    required = {p["name"]: (p["url"], p["rev"]) for p in
                json.loads((lib / "lake-manifest.json").read_text())["packages"]}
    del package["mathlib"]
    require(package == required, "extra or unpinned dependencies")
    status, issues = sr.inspect_lean_sources(ROOT)
    require(not issues, issues)
    files = sr.lean_source_files(ROOT)
    data = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
    headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
               for f, row in zip(files, data, strict=True)}
    q = ROOT / "Challenge.lean"
    require(all(h.is_module and "Challenge" not in h.imports for h in headers.values()), "imports")
    require(headers[q].imports == ("Mathlib",), "challenge allowlist")
    require(q.stat().st_size <= vs.MAX_CHALLENGE_BYTES and
            sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES, "challenge size")
    print(status["files_checked"], "Lean modules, largest",
          max(sr.physical_lines(f.read_text()) for f in files), "physical lines")
    print("Challenge imports", *headers[q].imports, sr.physical_lines(q.read_text()), "lines",
          q.stat().st_size, "bytes")
    print("Checkout limit", vs.MAX_SOURCE_BYTES, "bytes, first con-ron limit",
          vs.CON_RON_REPLAY_SECONDS, "seconds")
    print("Static checks passed. No hosted job, license classifier or online identity check.")


if __name__ == "__main__":
    main()
