# Module Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Upstream reuse](Reuse.md) · [Verification](Verification.md)

The repository contains 40 Lean 4.36.0 `module` files totaling 50,847 physical
lines (longest file [`BH/PairedPaths.lean`](../BH/PairedPaths.lean) at 4,143
lines; [`Challenge.lean`](../Challenge.lean) at 275 lines / 13,605 bytes). All
37 modules in [`checks/modules.txt`](../checks/modules.txt) belong to the
import closure of [`Solution.lean`](../Solution.lean); `Challenge.lean`,
`Axioms.lean`, and `scripts/Interface.lean` are standalone verification entry
points never imported by any proof module.

## Entry points and diagnostics

| File | Lines | Role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 275 | Independent specification importing only `Mathlib`: defines all 43 model declarations and states all 17 public targets in `BH.Response` with one `:= by sorry` slot each. |
| [`Solution.lean`](../Solution.lean) | 180 | Proof entry point assembling all 17 public theorems from `BH/` with zero `sorry` placeholders and zero imports of `Challenge.lean`. |
| [`Axioms.lean`](../Axioms.lean) | 21 | Prints `#print axioms` for all 17 public theorems in `Solution.lean`. |
| [`scripts/Interface.lean`](../scripts/Interface.lean) | 127 | Local Lake interface audit checking all 8,035 local kernel declarations in `Solution`, all 49 non-slot declarations in `Challenge`, and exact agreement of all 43 named model declarations and 17 targets. |

## New density-response modules (`BH/`, 17 files)

| Module | Lines | Role |
| --- | ---: | --- |
| [`BH/ResponseModel.lean`](../BH/ResponseModel.lean) | 38 | Connects the real cosine/sine rotated density matrices to the complex Fourier density matrix elements `amplitude_formula`. |
| [`BH/Fourier.lean`](../BH/Fourier.lean) | 126 | Additive characters on $(\mathbb{Z}/\ell\mathbb{Z})^3$, orthogonality for every $p \ne 0$, unit-circle kernel bounds, nearest-neighbor difference identity `edge_cost`, and positivity `epsilon_pos`. |
| [`BH/Spectral.lean`](../BH/Spectral.lean) | 222 | Double-commutator moments `moment_spectral`, hard-cutoff spectral splitting `cut_pair`, finite-window variational inequality `density_dual`, and positive-temperature fluctuation bound `fluctuation`. |
| [`BH/DensitySum.lean`](../BH/DensitySum.lean) | 139 | Commutators of real density observables with hopping and interactions, exact lattice $f$-sum rule `density_fsum`, upper bound `density_bound`, and occupation-contrast bounds `imbalance_bounds`. |
| [`BH/KineticSum.lean`](../BH/KineticSum.lean) | 126 | Exact eigenoperator relation `[H_0, gain f] = ε • gain f` (`kinetic_parts`), bracket identity `gain_bracket`, zero-momentum contact nonnegativity `constant_contact`, and moment split `sum_moment`. |
| [`BH/Contact.lean`](../BH/Contact.lean) | 228 | Entrywise state positivity and $\gamma_{xy} > 0$ (adapted from upstream `BH/Observables.lean`), four-point expectation `four`, exact six-term commutator expansion `entry_eq`, zero-transfer comparison `contact_compare`, and all-coupling transfer bound `transfer_bound`. |
| [`BH/PairForms.lean`](../BH/PairForms.lean) | 127 | Four-point reversal symmetry, Gram positivity `four_gram`, weighted two-particle Cauchy–Young inequality `four_young`, pair-contact identity `contact_identity`, and canonical weak-coupling contact cap `weak_contact`. |
| [`BH/PairControl.lean`](../BH/PairControl.lean) | 114 | Vertex Gram kernel `edgeGram`, orthogonality bound `edgeGram_mass`, Gram-completion bound `direct_bound` ($P \le 2 V M$), and Cauchy–Young contact bound `exchange_bound` ($R \le (2 + 8g) V M$). |
| [`BH/SkewContact.lean`](../BH/SkewContact.lean) | 132 | Antisymmetric transfer `anti`, four-index angle identity, six-term contraction `anti_identity` ($\sum_f Q_W(F_f) = 4P + 2R - 2J$), nonnegativity `loss_nn` ($J \ge 0$), and weak-coupling contact bound `anti_bound`. |
| [`BH/AntiTransfer.lean`](../BH/AntiTransfer.lean) | 77 | Normalized antisymmetric probe `probe`, preservation of mixed commutator `probe_comm`, halving of kinetic cost `anti_kinetic`, and combined double-commutator bound `probe_bound`. |
| [`BH/Window.lean`](../BH/Window.lean) | 253 | Monotone trial optimization `optimize`, all-coupling `variational_window`, weak-coupling `optimized` and `simple_bound`, sharpened and narrow-window bounds (`strong_window`, `narrow_window`, `strong_structure`), and zero-temperature active excitation `tight_ground`. |
| [`BH/Interpretation.lean`](../BH/Interpretation.lean) | 75 | Momentum reflection symmetry, self-inverse reality `self_inverse`, trigonometric dispersion identity `dispersion`, fundamental-mode upper bound `step_upper`, and cutoff envelope `cutoff_le`. |
| [`BH/Infrared.lean`](../BH/Infrared.lean) | 134 | Upward canonical rounding `canonical_rounding` (adapted from upstream `BH/Observables.lean`), fundamental dispersion limit `fundamental_limit`, continuous floor limit `floor_limit`, shrinking-window bounds `shrinking_window`, and vanishing-energy ground-state transitions `soft_ground_transition`. |
| [`BH/Consequences.lean`](../BH/Consequences.lean) | 78 | Ordered upward spectral summation `upward_sum`, spectral form of the lattice $f$-sum rule `density_first`, character form of the contrast `contrast_formula`, and full-sector pair-contact bound `full_contact`. |
| [`BH/Covariance.lean`](../BH/Covariance.lean) | 162 | Intertwining-unitary eigenspace support `overlap_support`, canonical weight invariance `overlap_prob` (including $T = 0$), matrix reweighting equivariance `reweight_conj`, and complex eigenbasis invariance `complex_weight`. |
| [`BH/Channels.lean`](../BH/Channels.lean) | 67 | Exact factor-of-two relation `channel_double` between single-orientation sums in any complex eigenbasis and the two-orientation observables, yielding `one_orientation`. |
| [`BH/Physical.lean`](../BH/Physical.lean) | 68 | Complex symmetric-tensor isometry and permutation characterization (adapted from upstream `BH/Observables.lean`) and explicit unit-filling thermal bound `unit_thermal`. |

*(Note: [`BH/Model.lean`](../BH/Model.lean) extends the upstream model file with the `BH.Response` definitions and is listed below with the adapted core.)*

## Adapted canonical-condensation modules (`BH/`, 19 files)

All 17 modules from `BH/TwoTime.lean` through `BH/Displacements.lean` match the
published upstream repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
(`7a1e0cbc6633c42036516b65c4211b0ca1f0aad2`) byte-for-byte; `BH/Model.lean` and
`BH/Equilibrium.lean` differ only in the placement of `BH.rotate` and the
appended `BH.Response` definitions (see [docs/Reuse.md](Reuse.md)).

| Module | Lines | Role |
| --- | ---: | --- |
| [`BH/Model.lean`](../BH/Model.lean) | 206 | Core canonical Bose–Hubbard definitions plus `BH.rotate` and all `BH.Response` density-response definitions. |
| [`BH/Equilibrium.lean`](../BH/Equilibrium.lean) | 2,293 | Occupation basis, canonical spectrum, Perron–Frobenius ground-state uniqueness, Gibbs representation, and one-body Gram bounds (`gamma_lower`, `gamma_le`, `dia_le`). |
| [`BH/TwoTime.lean`](../BH/TwoTime.lean) | 2,327 | Heat-kernel columns, sector energy trial `trial`, cooling, and variational action identities. |
| [`BH/KineticControl.lean`](../BH/KineticControl.lean) | 2,200 | Healing-scale structure `Scale`, Neumann-cube kinetic and canonical entropy bounds, thermal energy bound `Scale.kinetic_thermal`, and small-box condensation. |
| [`BH/Sectors.lean`](../BH/Sectors.lean) | 2,747 | Particle-insertion sector differences, `pairs_cons`, `cre_ann`, `ladder_entry`, and localized trials. |
| [`BH/LocalDensity.lean`](../BH/LocalDensity.lean) | 3,043 | Canonical commutator identities (`ad_hop`, `bracket_ann`, `bracket_contact`, `ann_contact`) and uniform local density caps. |
| [`BH/ChoicesOfPaths.lean`](../BH/ChoicesOfPaths.lean) | 3,347 | Finite path-sampling laws, crossing probabilities, and Lipschitz detours. |
| [`BH/Reserves.lean`](../BH/Reserves.lean) | 2,844 | Heat-kernel comparisons, box coverage, and simultaneous spatial reserve tails. |
| [`BH/PathTrace.lean`](../BH/PathTrace.lean) | 3,304 | Discrete-mesh repulsive path traces, Lie product limit, and marked observations. |
| [`BH/Exposure.lean`](../BH/Exposure.lean) | 2,304 | Confined bridge estimates and integrated contact bounds. |
| [`BH/Pins.lean`](../BH/Pins.lean) | 1,917 | Separated pinned bridges, conditional laws, and hereditary marked pools. |
| [`BH/TaggedGas.lean`](../BH/TaggedGas.lean) | 2,839 | Joint resampling of marked paths with pair repulsion. |
| [`BH/TagTests.lean`](../BH/TagTests.lean) | 2,024 | Two-time tests and conditioning on unmarked paths. |
| [`BH/ReplacementCosts.lean`](../BH/ReplacementCosts.lean) | 2,147 | Second-moment replacement estimates along open paths. |
| [`BH/PairedPaths.lean`](../BH/PairedPaths.lean) | 4,143 | Paired-path collision series, inverse counts, and marked-label distributions. |
| [`BH/Coupling.lean`](../BH/Coupling.lean) | 2,800 | Common assignments on connected sets and cost comparisons. |
| [`BH/Grid.lean`](../BH/Grid.lean) | 2,009 | Nonuniform mesoscopic cell partitions and periodic routes for all integer $\ell \ge 3$. |
| [`BH/Routes.lean`](../BH/Routes.lean) | 2,731 | Avoidance and weighted encounters of open and closed multiscale routes. |
| [`BH/Displacements.lean`](../BH/Displacements.lean) | 2,853 | Multiscale displacement identities and the uniform canonical condensation bound `Scale.condensation` ($q \ge 83/100$). |
