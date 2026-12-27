# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Upstream reuse](Reuse.md) ·
[Verify log](verification/verify.log) · [Compare log](verification/compare.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
2026-12-26 UTC together with the post-packaging integrity checks on this
standalone repository.

## Observed timings and resource usage

A single clean build and bounded parallel audit
([`scripts/verify.sh`](../scripts/verify.sh), `VERIFY_JOBS=4`, single-threaded
Lean workers via [`scripts/env.sh`](../scripts/env.sh), building `Challenge`
and `Solution` with all 36 imported `BH/` modules into a fresh output
directory) was followed immediately by dual-kernel Lake Comparator verification
([`scripts/compare.sh`](../scripts/compare.sh)) wrapped by
[`scripts/measure.py`](../scripts/measure.py).

| Run | Exit code | Wall time | GNU time max RSS (KiB) | Peak sampled process-tree RSS (KiB) |
| --- | ---: | ---: | ---: | ---: |
| [`verify.sh`](verification/verify.log) | 0 | 5 min 34.01 s (`334.03 s`) | `8,140,608` (`7.76 GiB`) | `13,324,008` (`12.71 GiB`) |
| [`compare.sh`](verification/compare.log) | 0 | 2 min 26.22 s (`146.25 s`) | `1,086,280` (`1.04 GiB`) | `7,860,156` (`7.50 GiB`) |

The combined wall time is **8 min 0.23 s**, excluding initial dependency
materialization ([`cache.log`](verification/cache.log)) and static registry
preflight ([`registry.log`](verification/registry.log)). In the `compare.sh`
run, `con-ron --jobs=2 --verified` accepted all **62,312** exported
declarations (including reachable Mathlib and Lean core declarations), followed
by Lean's default kernel accepting the solution, ending with
`Your solution is okay!`. The lines noting `Nat.mul._f` and `Nat.mul` reflect
`con-ron` hoisting the built-in natural-number reduction axioms ahead of the
pinned operations they ground.

[`scripts/measure.py`](../scripts/measure.py) sampled the launched job and its
visible descendants at approximately `0.5 s` intervals, recording both GNU
`time -v` statistics and aggregate descendant RSS in
[`verify.time`](verification/verify.time) and
[`compare.time`](verification/compare.time). Aggregate RSS counts shared pages
once per process and short peaks can fall between samples, so `12.71 GiB` and
`7.50 GiB` are observed measurements rather than strict memory bounds. Both
runs stayed comfortably within Palomar's standard `16x32` runner limits
(`31.4 GiB` RAM, `350 min` total budget, `60 min` initial `con-ron` limit).

## Standalone packaging updates after the timed run

The timed logs in [`docs/verification/`](verification/) were recorded on the
pre-packaging source snapshot (`lean-sha256`:
`243dcc376703d2429feadc084b3b3ecc5d1d06aa69e20e1cecefa09250605fe4`,
`inputs-sha256`:
`d23bb7423717482aaef1ac920e4a0e9d3376a40d2342bcc2bee2e836db3a9610`, `61`
verification inputs). Standalone packaging for public release and Palomar
submission made only strictly non-mathematical updates:

1. **Five single-line Lean comments only:** removed an internal milestone tag
   from a docstring in `BH/KineticControl.lean` (bringing all 17 reused `BH/`
   modules into byte-for-byte agreement with published
   `cubic-bose-hubbard-bec-lean`) and updated four single-line provenance
   comments (`BH/Contact.lean`, `BH/Infrared.lean`, `BH/Physical.lean`, and
   `scripts/Interface.lean`) to reference `cubic-bose-hubbard-bec-lean`. Comment-stripped comparison
   confirmed that 100% of executable Lean code, definitions, theorem
   statements, and proof terms across all 40 `.lean` files remain
   byte-for-byte identical to the VM-verified build, with
   [`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean)
   completely unchanged.
2. **Release metadata and English documentation:** updated
   [`formalization.yaml`](../formalization.yaml) to v0.4 person-object
   provenance citing `cubic-bose-hubbard-bec-lean` (`relationship: "adapts"`)
   and peer-reviewed background literature, updated
   [`CITATION.cff`](../CITATION.cff), added
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   replaced the Japanese documentation with the English release suite
   (`README.md`, `docs/Proof.md`, `docs/Modules.md`, `docs/Reuse.md`,
   `docs/Verification.md`), and refreshed
   [`docs/verification/sources.sha256`](verification/sources.sha256) to cover
   all 62 verification inputs.
3. **Post-packaging offline verification:** on the final standalone tree,
   `python3 -B scripts/check.py --static`, `sha256sum -c` on
   [`docs/verification/sources.sha256`](verification/sources.sha256), and the
   exact two-body integer check `python3 -B scripts/two_body.py` against
   [`checks/two_body.txt`](../checks/two_body.txt) all passed with zero diff.

## Scope of verification checks

1. **Static source and metadata audit.**
   All 40 `.lean` files (`50,847` physical lines) start with `module`, contain
   zero `native_decide` or unpermitted tokens, and stay below Palomar's
   `10,000`-line per-file cap (longest file:
   [`BH/PairedPaths.lean`](../BH/PairedPaths.lean) at `4,143` lines).
   [`Challenge.lean`](../Challenge.lean) has **275 physical lines** and
   **13,605 bytes** (within Palomar's preferred `300`-line / `32` KiB review
   surface) and imports only `Mathlib`.
2. **Distinction between independent problem slots and proofs.**
   [`Solution.lean`](../Solution.lean) and its 36 imported `BH/` modules
   contain zero `sorry` placeholders and never import `Challenge.lean`.
   [`Challenge.lean`](../Challenge.lean) places one intentional `:= by sorry`
   slot at each of the seventeen public theorem statements; the build check in
   [`scripts/check.py`](../scripts/check.py) verifies that warnings occur at
   those exact 17 line numbers and nowhere else. In addition,
   [`scripts/restate.py`](../scripts/restate.py) copies `Challenge.lean` into a
   fresh namespace `Independent`, fills every slot by applying the matching
   theorem from `Solution`, and verifies the resulting axioms against
   [`checks/restated.txt`](../checks/restated.txt).
3. **Full local declaration and axiom audit.**
   [`Axioms.lean`](../Axioms.lean) confirms against
   [`checks/axioms.txt`](../checks/axioms.txt) that all seventeen targets
   depend solely on `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input, audits all **37** solution modules and all **8,035** local kernel
   declarations in `Solution` (including **6,358** theorems and **1,504**
   definitions), audits all **49** non-slot declarations in `Challenge` (7
   theorems and 42 definitions), and checks exact type and body agreement for
   all **43** named model declarations and all **17** targets via
   `Lake.Check.compareAt` and `Lake.Check.checkAxioms`
   ([`checks/interface.txt`](../checks/interface.txt)).
4. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that
   [`comparator.json`](../comparator.json) contains only the four submitted
   keys (`challenge_module`, `solution_module`, `theorem_names`,
   `permitted_axioms`) with no `external_kernels`, verifies the Linux `con-ron`
   binary SHA-256 against Palomar's `checker-revisions.json` for Lean v4.36.0,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`,
   runs `lake comparator --config "$config"`, and removes the temporary
   configuration on exit.

## Independent exact two-body integer check

[`scripts/two_body.py`](../scripts/two_body.py) independently checks all core
operator identities in the two-particle symmetric coordinate representation on
$\ell = 3$ (26 nonzero momenta, 0 self-inverse) and $\ell = 4$ (63 nonzero
momenta, 7 self-inverse), using the deterministic unnormalized symmetric state
$\psi_{ij} = 1 + [((i + j + 1)(i j + 2) + (i - j)^2) \bmod 19]$ and exact
integer arithmetic ($2 \mathrm{e}^{\mathrm{i}\theta} = C + \mathrm{i}\sqrt{q}\,S$
with $q = 3$ for $\ell = 3$ and $q = 1$ for $\ell = 4$). Across all 89 nonzero
momenta it verifies exact equality between direct operator action and the
contracted formulas for the mixed commutator, density kinetic moment,
antisymmetric transfer kinetic moment, and six-term four-point contact
identity, recording the norm squared and ordered SHA-256 digest in
[`checks/two_body.txt`](../checks/two_body.txt). This vector is not a thermal
state and is never read by any Lean proof.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host | x86-64 Linux, Python `3.12.3`, PyYAML `6.0.1` |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean-sha256` (40 Lean files, final standalone tree) | `a53e655ebb61c3677c4ff036abca72c3db50dd55cc6f7280cb9e0d5afaef003b` |
| `inputs-sha256` (62 verification inputs, final tree) | `1c5b93eb7ffe47b347f67769a05d9e4fadf819bd75ca44029c66d8f65005a29c` |
| `lean-sha256` (pre-packaging Linux VM timed run) | `243dcc376703d2429feadc084b3b3ecc5d1d06aa69e20e1cecefa09250605fe4` |
| `inputs-sha256` (pre-packaging Linux VM timed run) | `d23bb7423717482aaef1ac920e4a0e9d3376a40d2342bcc2bee2e836db3a9610` |
| Lean source inventory | 40 files (`50,847` lines), all `module`, longest `BH/PairedPaths.lean` (`4,143` lines), `Challenge.lean` (`275` lines, `13,605` bytes) |

## Reproducing the verification

To verify all 62 recorded input digests, static contracts, and the exact
two-body integer check offline without invoking Lean:

```bash
python3 -B scripts/check.py --static
sha256sum -c --quiet docs/verification/sources.sha256
python3 -B scripts/two_body.py | diff -u checks/two_body.txt -
```

To reproduce the full clean verification and dual-kernel comparison on a Linux
x86-64 host with `elan`, `bubblewrap`, and Palomar's `con-ron` installed at
`/opt/palomar/bin/con-ron`:

```bash
source scripts/env.sh
lake exe cache get
sha256sum --check --quiet docs/verification/sources.sha256
VERIFY_JOBS=4 python3 -B scripts/measure.py verify
python3 -B scripts/measure.py compare
```

If timing logs are not needed, replace the last two lines with
`VERIFY_JOBS=4 ./scripts/verify.sh` and `./scripts/compare.sh` (do not run
both). Hosted Palomar runner execution, online ORCID queries, external license
classifiers, and registry acceptance decisions lie outside the scope of this
local self-assessment.
