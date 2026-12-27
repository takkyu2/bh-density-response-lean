# Bogoliubov-Scale Density Response in the Three-Dimensional Bose–Hubbard Model

Consider the standard single-orbital soft-core Bose–Hubbard model on every
periodic simple cubic lattice $\Lambda_\ell = (\mathbb{Z} / \ell\mathbb{Z})^3$
of arbitrary integer side length $\ell = L + 3 \ge 3$ ($L \in \mathbb{N}$,
volume $V = \ell^3 \ge 27$) in the full canonical $N$-particle symmetric sector
($N \ge 1$), with nearest-neighbor hopping $t > 0$, on-site repulsion $U > 0$,
and no local occupation cutoff ($n_x \in \lbrace 0, 1, \dots, N \rbrace$).
Working in hopping units ($g = U / t$, $T = k_B T_{\mathrm{phys}} / t$,
$\rho = N / V$, $\rho' = (N - 1) / V$, and $\hbar = 1$), the microscopic
Hamiltonian is

$$
H
  = -\sum_{x \in \Lambda_\ell} \sum_{j = 1}^3
      \bigl(b_x^\dagger b_{x + e_j} + b_{x + e_j}^\dagger b_x\bigr)
    + \frac{g}{2} \sum_{x \in \Lambda_\ell} n_x(n_x - 1).
$$

For every nonzero reciprocal lattice index $p \in \Lambda_\ell \setminus \lbrace 0 \rbrace$
(physical wave vector $\theta = 2\pi p / \ell$), define the Fourier density
mode, the nearest-neighbor one-particle dispersion, the Bogoliubov-type energy
scale, and the low-frequency cutoff window:

$$
B_p = \sum_{x \in \Lambda_\ell} \mathrm{e}^{-\mathrm{i} \theta \cdot x} n_x,
\qquad
\varepsilon_p = \sum_{j = 1}^3 2(1 - \cos \theta_j) > 0,
\qquad
h = \varepsilon_p + 10 g \rho,
\qquad
\Omega = 4 \sqrt{\varepsilon_p h}.
$$

In a real orthonormal eigenbasis of $H$ with eigenvalues $E_i$, let $w_i$
denote the canonical weights (normalized Gibbs weights at $T > 0$ and the
unique ground-state projector at $T = 0$), set $d_{ik} = E_k - E_i$, and write
$I_{ik} = \lvert \langle i \vert B_p \vert k \rangle \rvert^2 + \lvert \langle k \vert B_p \vert i \rangle \rvert^2$
(counting both matrix-element orientations even when $-p = p$). For any cutoff
$\omega > 0$, define the windowed static density susceptibility and
positive-frequency structure factor (strictly excluding equal-energy pairs
$E_k = E_i$ and including the upper endpoint $d_{ik} \le \omega$):

$$
\chi_{\le \omega}(p)
  = \frac{1}{N} \sum_{0 < d_{ik} \le \omega} \frac{w_i - w_k}{d_{ik}} I_{ik},
\qquad
S^+_{\le \omega}(p)
  = \frac{1}{N} \sum_{0 < d_{ik} \le \omega} w_i I_{ik}.
$$

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization adapts the
canonical Bose–Einstein condensation infrastructure of
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25576090)) and proves from first
principles, throughout the uniform weak-coupling parameter wedge

$$
\ell \ge 3,
\qquad
0 < \rho = \frac{N}{\ell^3} \le 2,
\qquad
0 < g = \frac{U}{t} \le 2^{-26},
\qquad
0 \le T = \frac{k_B T_{\mathrm{phys}}}{t} \le 2^{-18} g \rho
$$

(covering both the ground state $T = 0$ and strictly positive temperatures,
including exact commensurate unit filling $\rho = 1$, with no parity
restriction on $\ell$), the following results simultaneously for **every
nonzero allowed momentum $p \ne 0$**:

**1. Uniform Bogoliubov-window susceptibility and structure-factor bounds.**
At the cutoff $\Omega = 4\sqrt{\varepsilon_p h}$,

$$
\chi_{\le \Omega}(p) \ge \frac{239}{200 h} \ge \frac{3}{10 h}
\qquad (T \ge 0),
\qquad\qquad
S^+_{\le \Omega}(p) \ge \frac{239 T}{200 h} \ge \frac{3 T}{10 h}
\qquad (T > 0).
$$

Both bounds follow from an arbitrary-window variational inequality proved
directly in the interacting canonical sector using an antisymmetric
one-particle transfer operator and a direct four-point contact bound
$2 V \langle W \rangle \le (1 + 8g)(N - 1)N$ (where $`W = \frac{1}{2}\sum_x n_x(n_x - 1)`$)
together with the condensate fraction $q \ge 83/100$: for every $\omega > 0$,

$$
\chi_{\le \omega}(p)
  \ge \frac{(33 / 50)^2}{(33 / 100)\varepsilon_p + (3 + 4g) g \rho'}
      - \frac{2 \varepsilon_p}{\omega^2}
  \gt \frac{33}{25 h} - \frac{2 \varepsilon_p}{\omega^2}.
$$

In particular, already at the narrower cutoff $\omega \ge \sqrt{2 \varepsilon_p h}$
one has $\chi_{\le \omega}(p) > 8 / (25 h)$ (and $S^+_{\le \omega}(p) > 8 T / (25 h)$
for $T > 0$), while for arbitrary $g > 0$, $T \ge 0$, and $\omega > 0$ outside
the weak-coupling wedge a one-body variational window lower bound holds in terms
of the momentum-mode occupation contrast $a = (n_0 - n_p) / N > 0$.

**2. Complex eigenbasis invariance and single-orientation bounds.**
For any complex unitary matrix $U$ diagonalizing $H$ with eigenvalues $E$ in
arbitrary order and any real-valued spectral weight $f(E_i, E_k, w_i, w_k)$
(including discontinuous window indicators), the weighted single-orientation
sum $\sum_{i,k} f(E_i, E_k, w_i, w_k) \lvert (U^\dagger B_p U)_{ik} \rvert^2$
is completely independent of the choice of eigenbasis. Consequently, in every
complex orthonormal eigenbasis, the single-orientation susceptibility and
positive-frequency structure factor satisfy the exact half-factor bounds
$\ge 239 / (400 h)$ and (for $T > 0$) $\ge 239 T / (400 h)$ within
$0 < E_k - E_i \le \Omega$.

**3. Zero-temperature density-active excitations.**
At $T = 0$, for every finite box $\ell \ge 3$ and every nonzero momentum
$p \ne 0$ in the wedge, there exist a unique ground-state eigenvector $i$ and
an excited eigenstate $k$ such that

$$
0 < E_k - E_i \le \sqrt{\frac{50}{33} \varepsilon_p h}
\qquad \text{and} \qquad
\lvert \langle i \vert B_p \vert k \rangle \rvert^2 > 0.
$$

**4. Fixed-temperature infrared sequences and unit-filling thermal response.**
Fixing $0 < g \le 2^{-26}$, target density $0 < r \le 2$, and
$0 \le T \le g r / 2^{18}$, along all integer side lengths $\ell = L + 3 \to \infty$
with upward-rounded particle number $N_L = \lceil r V \rceil$ and any sequence
of nonzero momenta $p_L \ne 0$ with $\varepsilon(p_L) \to 0$, we have
$\rho_L \to r$, $\Omega_L \to 0$, and for every

$$
c < \frac{(33 / 50)^2}{(3 + 4g) g r} - \frac{1}{80 g r},
$$

eventually $\chi_{\le \Omega_L}(p_L) > c$ and (when $T > 0$)
$`S^+_{\le \Omega_L}(p_L) > T c`$, without assuming convergence of either
observable to a thermodynamic limit. At $T = 0$, fundamental wave vectors
$`p_L = e_{j(L)}`$ produce density-active excitations of arbitrarily small
positive excitation energy $0 < E_k - E_i < \delta$. Finally, at exact
commensurate unit filling $N = \ell^3$ and positive temperature
$T = g / 2^{18} > 0$, every box $\ell \ge 3$ and axis $j \in \lbrace 0, 1, 2 \rbrace$
satisfy $0 < \Omega \le 4 \lvert s \rvert \sqrt{s^2 + 10 g}$ (with
$s = 2\pi / \ell$) and $S^+_{\le \Omega}(e_j) \ge 239 T / (200 h)$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Upstream reuse](docs/Reuse.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies seventeen comparison targets in
the `BH.Response` namespace checked by Lake Comparator.
[Challenge.lean](Challenge.lean) (275 physical lines, 13,605 bytes) imports
only `Mathlib` (within Palomar's preferred 300-line / 32 KiB review surface)
and states all seventeen targets with one intentional `:= by sorry` slot each.
[Solution.lean](Solution.lean) proves all seventeen targets from [`BH/`](BH/)
without importing `Challenge.lean`, contains zero `sorry` placeholders, and
depends solely on Lean's three standard axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`full_sector`](Challenge.lean#L143) | Proves $\lvert \Lambda_\ell \rvert = \ell^3$, $\lvert \mathrm{Fock}(\ell, N) \rvert = \binom{\ell^3 + N - 1}{N}$, fixed particle number $\sum_x n_x = N$, unrestricted single-site occupancy $n_x = N$, real symmetric-tensor isometry $B^{\mathsf{T}} B = I$, $b_x^\dagger b_x = n_x$, $a_x^\dagger a_y = b_x^\dagger b_y$, and bosonic ladder matrix elements $\sqrt{(n_x + 1)(n_y + 1)}$. | [Solution](Solution.lean#L20) |
| [`physical_model`](Challenge.lean#L153) | Proves complex symmetric-tensor isometry onto permutation-symmetric wavefunctions, absence of undirected bond double-counting for $\ell \ge 3$, and $t H(U / t) = -t \sum_{\langle x,y \rangle}(b_x^\dagger b_y + b_y^\dagger b_x) + \frac{U}{2} \sum_x n_x(n_x - 1)$ for all $t > 0$ and $U \in \mathbb{R}$. | [Solution](Solution.lean#L32) |
| [`canonical_state`](Challenge.lean#L162) | Proves orthonormality and diagonalization of `modes`, uniqueness of the ground state of $H$, probability normalization, positive semidefiniteness and unit trace of `state`, and exact agreement with $\exp(-H / T) / \mathrm{Tr}(\exp(-H / T))$ for all $T > 0$. | [Solution](Solution.lean#L42) |
| [`density_mode`](Challenge.lean#L171) | Proves the trigonometric formula for $\varepsilon_p$, strict positivity $\varepsilon_p > 0$ for $p \ne 0$, equality of `amplitude` with the matrix elements of $B_p = \sum_x \mathrm{e}^{-\mathrm{i}\theta\cdot x} n_x$, $I_{ik} = 2 \lvert B_{ik} \rvert^2$, and reality $\mathrm{Im}\, B_{ik} = 0$, $I_{ik} = 2 (\mathrm{Re}\, B_{ik})^2$ at self-inverse momenta $-p = p$. | [Solution](Solution.lean#L53) |
| [`sum_rule`](Challenge.lean#L179) | Proves the exact lattice density $f$-sum rule $\sum_{0 < d_{ik}} (w_i - w_k) d_{ik} I_{ik} = \sum_j 2(1 - \cos \theta_j) \langle D_j \rangle \le 2 N \varepsilon_p$ and the finite-window fluctuation–dissipation bound $T \chi_{\le \omega}(p) \le S^+_{\le \omega}(p)$ for all $T > 0$ and $\omega \in \mathbb{R}$. | [Solution](Solution.lean#L63) |
| [`basis_independence`](Challenge.lean#L187) | Proves that for every complex unitary diagonalization $U$ of $H$ with eigenvalues $E$ and every real weight function $f(E_i, E_k, w_i, w_k)$, the single-orientation weighted sum $\sum_{i,k} f \lvert (U^\dagger B_p U)_{ik} \rvert^2$ is independent of the eigenbasis. | [Solution](Solution.lean#L73) |
| [`general_response`](Challenge.lean#L196) | For all $N > 0$, $g > 0$, $T \ge 0$, $p \ne 0$, and $\omega > 0$, proves strict positivity of the momentum contrast $a = (n_0 - n_p)/N > 0$ and the all-coupling one-body variational bound $\chi_{\le \omega}(p) \ge a^2 / [a(\varepsilon_p + 2g\rho') + 4g\rho'] - 2\varepsilon_p / \omega^2$. | [Solution](Solution.lean#L83) |
| [`contact_and_order`](Challenge.lean#L202) | Throughout the weak-coupling wedge ($\ell \ge 3$, $0 < \rho \le 2$, $0 < g \le 2^{-26}$, $0 \le T \le 2^{-18} g\rho$), proves the interacting pair-contact cap $2 V \langle W \rangle \le (1 + 8g)(N - 1)N$ and condensate lower bound $q \ge 83/100$. | [Solution](Solution.lean#L91) |
| [`density_response`](Challenge.lean#L207) | Proves $\chi_{\le \Omega}(p) \ge 3 / (10 h)$ for every nonzero momentum $p \ne 0$ throughout the weak-coupling wedge ($T \ge 0$). | [Solution](Solution.lean#L98) |
| [`positive_frequency`](Challenge.lean#L211) | Proves $S^+_{\le \Omega}(p) \ge 3 T / (10 h)$ for every nonzero momentum $p \ne 0$ throughout the positive-temperature part of the wedge ($T > 0$). | [Solution](Solution.lean#L103) |
| [`sharpened`](Challenge.lean#L215) | Proves the strengthened constants $\chi_{\le \Omega}(p) \ge 239 / (200 h)$ ($T \ge 0$) and $S^+_{\le \Omega}(p) \ge 239 T / (200 h)$ ($T > 0$) throughout the wedge. | [Solution](Solution.lean#L108) |
| [`single_channel`](Challenge.lean#L220) | In any complex orthonormal eigenbasis $U$ with eigenvalues $E$, proves single-orientation lower bounds $239 / (400 h)$ for susceptibility and (when $T > 0$) $239 T / (400 h)$ for the positive-frequency structure factor within $0 < E_k - E_i \le \Omega$. | [Solution](Solution.lean#L114) |
| [`arbitrary_window`](Challenge.lean#L229) | Proves the general cutoff bound $\chi_{\le \omega}(p) \ge (33/50)^2 / [(33/100)\varepsilon_p + (3 + 4g)g\rho'] - 2\varepsilon_p / \omega^2$ for all $\omega > 0$, together with the narrow-window strict bounds $\chi_{\le \omega}(p) > 8 / (25 h)$ and (for $T > 0$) $S^+_{\le \omega}(p) > 8 T / (25 h)$ whenever $\omega \ge \sqrt{2 \varepsilon_p h}$. | [Solution](Solution.lean#L124) |
| [`ground_excitation`](Challenge.lean#L238) | At $T = 0$, proves for every $p \ne 0$ the existence of a ground-state index $i$ and excited index $k$ with $0 < E_k - E_i \le \sqrt{(50/33)\varepsilon_p h}$ and $\lvert B_{ik} \rvert^2 > 0$. | [Solution](Solution.lean#L138) |
| [`infrared_response`](Challenge.lean#L245) | For fixed $g$, $r \in (0, 2]$, $T \in [0, g r / 2^{18}]$, $N_L = \lceil r V \rceil$, and any $p_L \ne 0$ with $\varepsilon(p_L) \to 0$, proves $\rho_L \to r$, $\Omega_L \to 0$, and eventual strict lower bounds $\chi_{\le \Omega_L}(p_L) > c$ and (when $T > 0$) $S^+_{\le \Omega_L}(p_L) > T c$ for every $c < (33/50)^2 / [(3 + 4g)gr] - 1/(80gr)$. | [Solution](Solution.lean#L146) |
| [`fundamental`](Challenge.lean#L256) | At $T = 0$ with $N_L = \lceil r V \rceil$ and fundamental wave vectors $p_L = e_{j(L)}$, proves $p_L \ne 0$, $\varepsilon(p_L) \to 0$, and for every $\delta > 0$ eventual existence of a density-active ground-to-excited transition with $0 < E_k - E_i < \delta$. | [Solution](Solution.lean#L158) |
| [`unit_filling`](Challenge.lean#L266) | At exact unit filling $N = \ell^3$, fundamental wave vector $p = e_j$, and fixed positive temperature $T = g / 2^{18}$, proves $\rho = 1$, $0 < \Omega \le 4 \lvert s \rvert \sqrt{s^2 + 10 g}$ ($s = 2\pi / \ell$), and $S^+_{\le \Omega}(e_j) \ge 239 T / (200 h)$ for every $\ell \ge 3$. | [Solution](Solution.lean#L170) |

## Reading the specification

All seventeen targets are stated directly in terms of finite-dimensional real
and complex matrices on the canonical occupation basis `Fock L N = Sym (Site L) N`
with physical side length $\ell = L + 3 \ge 3$ and no external
statistical-mechanics axioms.

| Component | Meaning |
| --- | --- |
| [Lattice, Fock basis, and Hamiltonian](Challenge.lean#L19) | `Site L = Axis → ZMod (L + 3)`, `Fock L N`, `B L N`, `hop`, `dia`, `pairs`, `H`, `ann`, and `H_hermitian` define the untruncated canonical Bose–Hubbard model. |
| [Canonical state and condensate fraction](Challenge.lean#L62) | `modes`, `energies`, `factor`, `prob`, `state`, `avg`, `gamma`, `q`, and `rotate` define the real orthonormal eigenbasis, canonical Gibbs / ground state, one-body density matrix, and zero-momentum condensate fraction. |
| [Density modes and windowed observables](Challenge.lean#L94) | `phase`, `cosinePart`, `sinePart`, `epsilon`, `scale`, `cutoff`, `density`, `amplitude`, `intensity`, `susceptibility`, `structureFactor`, `partners`, `densityMatrix`, and `channel` encode the Fourier density operator, Bogoliubov cutoff, two-orientation and single-channel windowed sums. |

An independent exact integer check in [`scripts/two_body.py`](scripts/two_body.py)
verifies all operator identities (mixed commutator, density kinetic moment,
antisymmetric transfer kinetic moment, and exact six-term four-point contact
contraction) in the two-particle symmetric coordinate representation across all
89 nonzero momenta on $\ell = 3$ (26 momenta, 0 self-inverse) and $\ell = 4$
(63 momenta, 7 self-inverse), using purely integer arithmetic with no
floating-point error.

## How the proof works

The proof combines 19 adapted canonical-condensation modules from
`cubic-bose-hubbard-bec-lean` with 17 new density-response modules under
[`BH/`](BH/) in six self-contained steps:

1. **Finite-cutoff spectral duality and fluctuation bound ([`BH/Spectral.lean`](BH/Spectral.lean), [`BH/Consequences.lean`](BH/Consequences.lean)).**
   Writing $Q(C) = \langle [C^{\mathsf{T}}, [H, C]] \rangle = \sum_{i,k} (w_i - w_k) d_{ik} C_{ik}^2 \ge 0$
   and separating transitions inside $0 < d_{ik} \le \omega$ from the tail
   $\lvert d_{ik} \rvert > \omega$ bounded by $d_{ik}^2 / \omega^2$, a quadratic
   Cauchy–Schwarz completion yields for every real trial pair $A_f$ ($f \in \lbrace \cos, \sin \rbrace$)
   and every $r \in \mathbb{R}$:
   $2 r \sum_f \langle [D_f, A_f] \rangle \le N \chi_{\le \omega}(p) + \omega^{-2} \sum_f Q(D_f) + r^2 \sum_f Q(A_f)$,
   without ever dividing by $Q(A_f)$. At $T > 0$, the elementary inequality
   $T(1 - \mathrm{e}^{-d/T}) \le d$ for $d > 0$ gives $`S^+_{\le \omega}(p) \ge T \chi_{\le \omega}(p)`$.
2. **Exact lattice $f$-sum rule and occupation contrast ([`BH/Fourier.lean`](BH/Fourier.lean), [`BH/DensitySum.lean`](BH/DensitySum.lean)).**
   Since $[W, D_f] = 0$ and $\sum_f (f_x - f_{x+e_j})^2 = 2(1 - \cos \theta_j)$,
   the density first moment satisfies
   $\sum_{0 < d_{ik}} (w_i - w_k) d_{ik} I_{ik} = \sum_f Q(D_f) = \sum_j 2(1 - \cos \theta_j)\langle D_j \rangle \le 2 N \varepsilon_p$.
   With $G_f = \sum_{x,i} f_x b_x^\dagger b_i$, the mixed commutator normalized
   by $V N$ equals $m = (V N)^{-1} \sum_{x,y} (1 - K_{xy})\gamma_{xy} = (n_0 - n_p)/N$,
   which obeys $2q - 1 \le m \le 1$ by the translation-invariant Gram bound
   $\gamma_{xy} \ge (2q - 1)\rho$ and is strictly positive for all $g > 0, T \ge 0, p \ne 0$.
3. **Antisymmetric transfer operator and halved kinetic cost ([`BH/KineticSum.lean`](BH/KineticSum.lean), [`BH/AntiTransfer.lean`](BH/AntiTransfer.lean)).**
   Because $[H_0, G_f] = \varepsilon_p G_f$, replacing $G_f / V$ by the
   antisymmetrized transfer $A_f = (G_f - G_f^{\mathsf{T}}) / (2V)$ preserves
   the mixed commutator $N^{-1} \sum_f \langle [D_f, A_f] \rangle = m$ while
   halving the kinetic double commutator to
   $N^{-1} \sum_f Q_0(A_f) = \varepsilon_p m / 2$.
4. **Direct interacting pair-contact bound and six-term four-point contraction ([`BH/Contact.lean`](BH/Contact.lean), [`BH/PairForms.lean`](BH/PairForms.lean), [`BH/PairControl.lean`](BH/PairControl.lean), [`BH/SkewContact.lean`](BH/SkewContact.lean)).**
   From the canonical energy upper bound $\langle H \rangle + 6N \le g N(N-1)/(2V) + 2 g^2 \rho N$
   and $\langle H_0 \rangle \ge -6N$, we obtain the interacting pair-contact
   bound $V \sum_x t_{xxxx} = 2 V \langle W \rangle \le (1 + 8g)N(N-1)$
   directly in the $N$-particle sector (with $t_{abcd} = \langle b_a^\dagger b_b^\dagger b_c b_d \rangle$).
   Expanding $Q_W(F_f)$ ($F_f = G_f - G_f^{\mathsf{T}}$) produces six
   four-point contractions that fold into $4 P + 2 R - 2 J$, where
   entrywise positivity of the canonical state gives $J \ge 0$, Gram completion
   gives $P \le 2 V N(N-1)$, and a two-particle Cauchy–Young inequality with
   the pair-contact cap gives $R \le (2 + 8g) V N(N-1)$. Returning to
   $A_f = F_f / (2V)$ yields
   $N^{-1} \sum_f Q(A_f) \le \varepsilon_p m / 2 + (3 + 4g) g \rho'$.
   At arbitrary $g > 0$ outside the weak-coupling wedge, adding the zero-momentum
   transfer $G_1$ (whose contact moment is nonnegative because $[H_0, G_1] = 0$)
   gives the all-coupling one-body bound in `general_response`.
5. **Variational optimization, narrow windows, and ground-state excitations ([`BH/Window.lean`](BH/Window.lean)).**
   Using $q \ge 83/100$ (so $m \ge 33/50$) from the canonical condensation
   theorem and choosing the fixed trial coefficient $r = a / (a \varepsilon_p / 2 + u)$
   with $a = 33/50$ and $u = (3 + 4g)g\rho'$, the coefficient of $m$ stays
   nonnegative, giving the arbitrary-window lower bound, the sharpened
   constants $239 / (200 h)$ and $8 / (25 h)$, and (at $T = 0$ and
   $\omega = \sqrt{(50/33)\varepsilon_p h}$) strict positivity $\chi_{\le \omega}(p) > 0$,
   which forces a density-active excitation from the unique ground state.
6. **Complex eigenbasis invariance and infrared / unit-filling consequences ([`BH/Covariance.lean`](BH/Covariance.lean), [`BH/Channels.lean`](BH/Channels.lean), [`BH/Interpretation.lean`](BH/Interpretation.lean), [`BH/Infrared.lean`](BH/Infrared.lean), [`BH/Physical.lean`](BH/Physical.lean)).**
   For any two unitary diagonalizations $U, V_1$ of $H$, the intertwining
   unitary $R = U^\dagger V_1$ is block-diagonal across eigenspaces, so
   reweighting by any function $f(E_i, E_k, w_i, w_k)$ commutes with conjugation
   by $R$, proving basis invariance of single-orientation weighted sums.
   Continuity of the variational floor along $N_L = \lceil r V \rceil$ and
   $\varepsilon(p_L) \to 0$ completes `infrared_response`, `fundamental`, and
   `unit_filling`.

See [docs/Proof.md](docs/Proof.md) for the complete mathematical derivation,
[docs/Modules.md](docs/Modules.md) for the 40-file module map, and
[docs/Reuse.md](docs/Reuse.md) for exact upstream provenance.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Quasiparticle poles and dispersion lower bounds:** we do not isolate a
  single sharp quasiparticle pole, prove a lower bound on excitation energies,
  determine or prove uniqueness of the sound velocity, or prove persistence of
  a nonzero-frequency peak.
* **Thermodynamic limit convergence and limit exchanges:** `infrared_response`
  proves eventual strict lower bounds without claiming that $\chi_{\le \Omega}$
  or $S^+_{\le \Omega}$ converges to a unique thermodynamic limit, and no
  exchange among the limits $\ell \to \infty$, $T \downarrow 0$,
  $g \downarrow 0$, and $\omega \downarrow 0$ is performed.

Background references consulted for context (no external result is assumed as a
logical axiom):

* **M. P. A. Fisher, P. B. Weichman, G. Grinstein, and D. S. Fisher (1989)**,
  *Boson localization and the superfluid-insulator transition*, Phys. Rev. B
  **40**, 546–570 ([DOI](https://doi.org/10.1103/PhysRevB.40.546)).
* **J. K. Freericks and H. Monien (1996)**, *Strong-coupling expansions for the
  pure and disordered Bose-Hubbard model*, Phys. Rev. B **53**, 2691–2700
  ([DOI](https://doi.org/10.1103/PhysRevB.53.2691)).
* **G. Placzek (1952)**, *The Scattering of Neutrons by Systems of Heavy
  Nuclei*, Phys. Rev. **86**, 377–388
  ([DOI](https://doi.org/10.1103/PhysRev.86.377)).
* **R. P. Feynman (1954)**, *Atomic Theory of the Two-Fluid Model of Liquid
  Helium*, Phys. Rev. **94**, 262–277
  ([DOI](https://doi.org/10.1103/PhysRev.94.262)).
* **P. C. Hohenberg and P. C. Martin (1965)**, *Microscopic Theory of
  Superfluid Helium*, Ann. Phys. **34**, 291–359
  ([DOI](https://doi.org/10.1016/0003-4916(65)90280-0)).
* **H. Wagner (1966)**, *Long-Wavelength Excitations and the Goldstone Theorem
  in Many-Particle Systems with "Broken Symmetries"*, Z. Phys. **195**, 273–299
  ([DOI](https://doi.org/10.1007/BF01325630)).
* **S. Stringari (1992)**, *Sum rules for density and particle excitations in
  Bose superfluids*, Phys. Rev. B **46**, 2974–2984
  ([DOI](https://doi.org/10.1103/PhysRevB.46.2974)).
* **P. T. Ernst, S. Götze, J. S. Krauser, K. Pyka, D.-S. Lühmann,
  D. Pfannkuche, and K. Sengstock (2010)**, *Probing superfluids in optical
  lattices by momentum-resolved Bragg spectroscopy*, Nat. Phys. **6**, 56–61
  ([DOI](https://doi.org/10.1038/nphys1476)).
* **K. Misaki (2026)**, *Bose–Einstein Condensation, Superfluid Stiffness, and
  Optical Drude Weight in the Three-Dimensional Bose–Hubbard Model*, companion
  Lean 4 formalization
  [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
  ([Zenodo](https://doi.org/10.5281/zenodo.25576090)).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10+ (and `bubblewrap` plus
`con-ron` on Linux for [`scripts/compare.sh`](scripts/compare.sh)). Offline
static, manifest, and exact two-body integer checks require only Python 3:

```sh
python3 -B scripts/check.py --static
sha256sum -c --quiet docs/verification/sources.sha256
python3 -B scripts/two_body.py | diff -u checks/two_body.txt -
```

For full verification on a Linux x86-64 host, fetch the pinned Mathlib cache
once and run a single clean verification pass followed by dual-kernel
comparison:

```sh
source scripts/env.sh
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
./scripts/compare.sh
```

[`scripts/verify.sh`](scripts/verify.sh) audits package metadata, the canonical
Apache-2.0 license text, pinned dependencies, `module` headers, file-size and
line-count limits, prohibited tokens, and import-graph reachability; performs a
single clean build of `Challenge` and `Solution` (37 solution modules, zero
warnings) into a fresh output directory; and executes four checks in parallel
against the reference outputs in [`checks/`](checks/) (`axioms.txt`,
`restated.txt`, `interface.txt` auditing all 8,035 local kernel declarations in
`Solution` and all 43 named model declarations in `Challenge`, and
`two_body.txt`). [`scripts/compare.sh`](scripts/compare.sh) validates that
[comparator.json](comparator.json) omits `external_kernels`, writes a temporary
configuration enabling `con-ron --jobs=2 --verified`, and runs Lake Comparator
so that both `con-ron` (62,312 exported declarations) and Lean's default kernel
independently accept all seventeen targets. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
usage, input fingerprints, and `PalomarSubmission` static-check records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and exact two-body check.
The 17 identical canonical-condensation modules under `BH/` (along with
`BH/Equilibrium.lean`, the base definitions in `BH/Model.lean`, six helper
lemmas ported from upstream `BH/Observables.lean`, and `scripts/Interface.lean`)
are adapted from the author's companion Apache-2.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25576090)). All 17 density-response
modules under `BH/`, `Challenge.lean`, `Solution.lean`, and `scripts/two_body.py`
are new to this repository. The checks recorded here constitute a local
self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
