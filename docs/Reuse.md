# Upstream Provenance and Adapted Infrastructure

[Overview](../README.md) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verification](Verification.md)

## Upstream repository and scope of adaptation

This standalone Apache-2.0 package builds on the canonical condensation
infrastructure from the author's published companion Lean 4.36.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
at commit `7a1e0cbc6633c42036516b65c4211b0ca1f0aad2`
([Zenodo Concept DOI 10.5281/zenodo.25576090](https://doi.org/10.5281/zenodo.25576090),
Apache License 2.0). Both repositories carry the verbatim official Apache-2.0
[LICENSE](../LICENSE) (SHA-256
`cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`).

The following 17 modules under `BH/` are byte-for-byte identical to the
published `cubic-bose-hubbard-bec-lean` repository:

* [`BH/ChoicesOfPaths.lean`](../BH/ChoicesOfPaths.lean)
* [`BH/TwoTime.lean`](../BH/TwoTime.lean)
* [`BH/KineticControl.lean`](../BH/KineticControl.lean)
* [`BH/Sectors.lean`](../BH/Sectors.lean)
* [`BH/LocalDensity.lean`](../BH/LocalDensity.lean)
* [`BH/Reserves.lean`](../BH/Reserves.lean)
* [`BH/PathTrace.lean`](../BH/PathTrace.lean)
* [`BH/Exposure.lean`](../BH/Exposure.lean)
* [`BH/Pins.lean`](../BH/Pins.lean)
* [`BH/TagTests.lean`](../BH/TagTests.lean)
* [`BH/ReplacementCosts.lean`](../BH/ReplacementCosts.lean)
* [`BH/TaggedGas.lean`](../BH/TaggedGas.lean)
* [`BH/PairedPaths.lean`](../BH/PairedPaths.lean)
* [`BH/Coupling.lean`](../BH/Coupling.lean)
* [`BH/Grid.lean`](../BH/Grid.lean)
* [`BH/Routes.lean`](../BH/Routes.lean)
* [`BH/Displacements.lean`](../BH/Displacements.lean)

Two upstream modules have minimal structural edits:

* [`BH/Model.lean`](../BH/Model.lean) preserves every definition from upstream
  `BH/Model.lean`, relocates `BH.rotate` immediately before `end BH`, and
  appends the `BH.Response` definitions for Fourier density modes and windowed
  observables. Keeping the spectral definitions alongside `BH.H` ensures that
  Lean's automatically generated auxiliary declarations match
  [`Challenge.lean`](../Challenge.lean) exactly.
* [`BH/Equilibrium.lean`](../BH/Equilibrium.lean) removes only the relocated
  `def rotate` line and its trailing blank line; every proof is unchanged.

Six self-contained helper lemmas originally located in upstream
`BH/Observables.lean` are re-proved in `BH.Response` without importing the
upstream optical or stiffness modules (`BH/Winding.lean`, `BH/Observables.lean`):

* `positive_entries` and `gamma_positive` in
  [`BH/Contact.lean`](../BH/Contact.lean#L26);
* `canonical_rounding` in [`BH/Infrared.lean`](../BH/Infrared.lean#L24);
* `symmetric_isometry`, `complex_orbit`, and `complex_symmetric` in
  [`BH/Physical.lean`](../BH/Physical.lean#L20).

On the verification side, [`scripts/Interface.lean`](../scripts/Interface.lean)
and the restatement pattern in [`scripts/restate.py`](../scripts/restate.py)
are adapted from `cubic-bose-hubbard-bec-lean` to cover all 43 named model
declarations, 37 solution modules, and 17 public targets of this repository.

## Results consumed from the adapted core and new contributions

From the adapted canonical core, the density-response proof consumes:

* [`Scale.condensation`](../BH/Displacements.lean#L2826) ($q \ge 83/100$ on the
  weak-coupling wedge), together with
  [`scale_exists`](../BH/KineticControl.lean#L1478) and
  [`Scale.inverse_temp`](../BH/KineticControl.lean#L1871);
* [`Scale.kinetic_thermal`](../BH/KineticControl.lean#L1623) and
  [`avg_le_sector`](../BH/TwoTime.lean#L1412) for the canonical energy cap
  used to prove the interacting pair-contact bound in
  [`BH/PairForms.lean`](../BH/PairForms.lean);
* [`gamma_lower`](../BH/Equilibrium.lean#L1168),
  [`gamma_le`](../BH/Equilibrium.lean#L1162),
  [`dia_le`](../BH/Equilibrium.lean#L1220), and
  [`unit_ground_state`](../BH/Equilibrium.lean#L925) from
  [`BH/Equilibrium.lean`](../BH/Equilibrium.lean);
* fixed-sector and single-particle-shift commutator identities (`ad_hop`,
  `bracket_ann`, `bracket_contact`, `ann_contact`, `pairs_cons`, `cre_ann`,
  `ladder_entry`) from [`BH/LocalDensity.lean`](../BH/LocalDensity.lean) and
  [`BH/Sectors.lean`](../BH/Sectors.lean).

All 17 density-response modules (`BH/ResponseModel.lean` through
`BH/Physical.lean`), [`Challenge.lean`](../Challenge.lean),
[`Solution.lean`](../Solution.lean), and the exact two-body integer check
[`scripts/two_body.py`](../scripts/two_body.py) are new to this repository.
No external paper or preprint is assumed as a logical input.
