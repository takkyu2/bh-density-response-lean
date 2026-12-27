# Proof Guide: Bogoliubov-Scale Density Response in the 3D Canonical Bose–Hubbard Model

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Upstream reuse](Reuse.md) · [Verification](Verification.md)

Every identity and inequality in Sections 1–8 below is finite-dimensional and
evaluated at a fixed cubic torus, particle number, coupling, and temperature.
No limit is taken until the explicit sequences in Section 9. Declaration names
refer to the `BH.Response` namespace unless prefixed otherwise.

## 1. Canonical sector, Hamiltonian, and spectral conventions

Fix an integer side length $\ell = L + 3 \ge 3$ ($L \in \mathbb{N}$), cubic
torus $\Lambda_\ell = (\mathbb{Z} / \ell\mathbb{Z})^3$ of volume $V = \ell^3$,
and particle number $N \ge 1$. Write $\rho = N / V$, $\rho' = (N - 1) / V$,
$g = U / t$, and $T = k_B T_{\mathrm{phys}} / t$ in hopping units ($\hbar = 1$).
The microscopic Hamiltonian is

$$
H = H_0 + g W,
\qquad
H_0 = -\sum_{j = 1}^3 D_j,
\qquad
D_j = \sum_{x \in \Lambda_\ell}
  \bigl(b_x^\dagger b_{x + e_j} + b_{x + e_j}^\dagger b_x\bigr),
\qquad
W = \frac{1}{2} \sum_{x \in \Lambda_\ell} n_x(n_x - 1).
$$

In [`BH/Model.lean`](../BH/Model.lean#L25), `BH.Fock L N` is the type of
$N$-element multisets on $\Lambda_\ell$ (cardinality $\binom{V + N - 1}{N}$),
with no local occupation cutoff. The matrix `BH.B` whose columns are normalized
orbit sums over particle labelings defines an isometry onto permutation-symmetric
tensors (both over $\mathbb{R}$ and over $\mathbb{C}$), `BH.hop` agrees with
the product of rectangular ladder operators `ann`, and $\ell \ge 3$ ensures no
undirected nearest-neighbor bond is counted twice. These structural properties
are bundled in [`full_sector`](../Solution.lean#L20) and
[`physical_model`](../Solution.lean#L32) via
[`BH/Physical.lean`](../BH/Physical.lean),
[`BH/Equilibrium.lean`](../BH/Equilibrium.lean), and
[`BH/Sectors.lean`](../BH/Sectors.lean).

For a nonzero reciprocal lattice index $p \in \Lambda_\ell \setminus \lbrace 0 \rbrace$,
write $\theta_j = 2\pi p_j / \ell$, $z_x = \mathrm{e}^{\mathrm{i}\theta \cdot x}$,
$u_x = (\mathrm{Re}\, z_x, \mathrm{Im}\, z_x) \in \mathbb{R}^2$, and
$K_{xy} = u_x \cdot u_y = \cos(\theta \cdot (x - y))$. Set
$B_p = \sum_x \overline{z_x}\, n_x$ and
$\varepsilon_p = \sum_{j = 1}^3 2(1 - \cos \theta_j)$.
[`BH/Fourier.lean`](../BH/Fourier.lean) proves $\sum_x z_x = 0$
([`phase_sum`](../BH/Fourier.lean#L47)) and $\varepsilon_p > 0$
([`epsilon_pos`](../BH/Fourier.lean#L103)) for every $p \ne 0$ directly from
additive character orthogonality, without any primitivity or parity condition.

In the real orthonormal eigenbasis `BH.modes` of $H$ with eigenvalues $E_i$,
let $w_i$ be the canonical weights (normalized Gibbs weights at $T > 0$ and the
normalized lowest-eigenspace projector at $T = 0$).
[`canonical_state`](../Solution.lean#L42) verifies diagonalization, unit trace,
positive semidefiniteness, agreement with $\exp(-H / T) / \mathrm{Tr}(\exp(-H / T))$
for $T > 0$, and strict uniqueness of the ground state of $H$. Setting
$d_{ik} = E_k - E_i$, $B_{ik} = \langle i \vert B_p \vert k \rangle$, and
$I_{ik} = \lvert B_{ik} \rvert^2 + \lvert B_{ki} \rvert^2$, the windowed
observables are

$$
\chi_{\le \omega}(p)
  = \frac{1}{N} \sum_{0 < d_{ik} \le \omega} \frac{w_i - w_k}{d_{ik}} I_{ik},
\qquad
S^+_{\le \omega}(p)
  = \frac{1}{N} \sum_{0 < d_{ik} \le \omega} w_i I_{ik}.
$$

[`amplitude_formula`](../BH/ResponseModel.lean#L25) confirms that the real
cosine/sine implementation equals the complex matrix elements of $B_p$.
[`self_inverse`](../BH/Interpretation.lean#L33) verifies that at self-inverse
momenta $-p = p$, $B_{ik}$ is real and $I_{ik} = 2 (\mathrm{Re}\, B_{ik})^2$.
Equal-energy pairs ($E_k = E_i$) are excluded by definition regardless of
degeneracy, while the upper endpoint $d_{ik} \le \omega$ is included.

## 2. Finite-cutoff spectral variational inequality

[`BH/Spectral.lean`](../BH/Spectral.lean) derives the windowed duality directly
in the eigenbasis ([`scalar_dual`](../BH/Spectral.lean#L120),
[`moment_spectral`](../BH/Spectral.lean#L133),
[`density_dual`](../BH/Spectral.lean#L182)). For any real matrix $C$ on
`Fock L N`, define the double-commutator moment

$$
Q(C)
  = \langle [C^{\mathsf{T}}, [H, C]] \rangle
  = \sum_{i, k} (w_i - w_k) d_{ik} C_{ik}^2 \ge 0.
$$

Whenever $E_i = E_k$, one has $w_i = w_k$ (including at $T = 0$). Define the
inverse-energy weight $\lambda_{ik} = (w_i - w_k) / d_{ik}$ (with $\lambda_{ik} = 0$
when $E_i = E_k$) and its windowed restriction
$`\lambda_{ik}^\omega = \lambda_{ik} \mathbf{1}_{0 < d_{ik} \le \omega}`$.
For every $\omega > 0$ and every pair $(i, k)$
([`cut_pair`](../BH/Spectral.lean#L111)),

$$
0 \le \lambda_{ik}
  \le \lambda_{ik}^\omega + \lambda_{ki}^\omega + \frac{(w_i - w_k) d_{ik}}{\omega^2},
$$

because inside $0 < \lvert d_{ik} \rvert \le \omega$ exactly one orientation
contributes, whereas for $\lvert d_{ik} \rvert > \omega$ one has
$\lambda_{ik} \le (w_i - w_k) d_{ik} / \omega^2$. Expanding the nonnegative
square $\lambda_{ik} (D_{ik} - r d_{ik} A_{ki})^2 \ge 0$, applying the bound
above to $\lambda_{ik} D_{ik}^2$, and summing over the two real density
components $D_f = \sum_x f_x n_x$ for $f \in \lbrace \mathrm{Re}\, z, \mathrm{Im}\, z \rbrace$
yields, for every real trial pair $A_f$ and every $r \in \mathbb{R}$,

$$
2 r \sum_f \langle [D_f, A_f] \rangle
  \le N \chi_{\le \omega}(p)
      + \frac{1}{\omega^2} \sum_f Q(D_f)
      + r^2 \sum_f Q(A_f).
\tag{1}
$$

No division by $\sum_f Q(A_f)$ occurs at this stage. For $T > 0$ and $d > 0$,
the convexity bound $T(1 - \mathrm{e}^{-d / T}) \le d$ yields
[`detailed_balance`](../BH/Spectral.lean#L194) and
[`fluctuation`](../BH/Spectral.lean#L208):
$`S^+_{\le \omega}(p) \ge T \chi_{\le \omega}(p)`$ for every $\omega \in \mathbb{R}$.

## 3. Lattice density $f$-sum rule and occupation contrast

In [`BH/DensitySum.lean`](../BH/DensitySum.lean) and
[`BH/Consequences.lean`](../BH/Consequences.lean), the elementary commutators
$[D_f, b_x^\dagger b_y] = (f_x - f_y) b_x^\dagger b_y$ and $[W, D_f] = 0$,
together with $\sum_f (f_x - f_{x + e_j})^2 = 2(1 - \cos \theta_j)$, give the
exact lattice $f$-sum rule ([`density_fsum`](../BH/DensitySum.lean#L79),
[`density_first`](../BH/Consequences.lean#L36),
[`density_bound`](../BH/DensitySum.lean#L90)):

$$
\sum_{0 < d_{ik}} (w_i - w_k) d_{ik} I_{ik}
  = \sum_f Q(D_f)
  = \sum_{j = 1}^3 2(1 - \cos \theta_j) \langle D_j \rangle
  \le 2 N \varepsilon_p.
\tag{2}
$$

Writing $\gamma_{xy} = \langle b_x^\dagger b_y \rangle$,
$q = (V N)^{-1} \sum_{x,y} \gamma_{xy}$, and
$G_f = \sum_{x,i} f_x b_x^\dagger b_i$ (`gain`), define the normalized
momentum-mode occupation contrast $m$ (`contrast`) by

$$
V N m
  = \sum_f \langle [D_f, G_f] \rangle
  = \sum_{x, y} (1 - K_{xy}) \gamma_{xy}.
$$

Because $\gamma$ is real symmetric, $m = (n_0 - n_p) / N$. For $p \ne 0$,
$\sum_y K_{xy} = 0$ and $1 - K_{xy} \ge 0$, so inserting the translation-invariant
one-body bounds $(2q - 1)\rho \le \gamma_{xy} \le \rho$
([`BH.gamma_lower`](../BH/Equilibrium.lean#L1168),
[`BH.gamma_le`](../BH/Equilibrium.lean#L1162)) gives
$2q - 1 \le m \le 1$ ([`imbalance_bounds`](../BH/DensitySum.lean#L126)).
Throughout the weak-coupling wedge $0 < \rho \le 2$, $0 < g \le 2^{-26}$,
$0 \le T \le g \rho / 2^{18}$, the adapted canonical condensation theorem
[`Scale.condensation`](../BH/Displacements.lean#L2826) gives $q \ge 83 / 100$,
so [`weak_order`](../BH/Window.lean#L98) yields $m \ge 33 / 50$.

## 4. Antisymmetric transfer operator and halved kinetic cost

[`BH/KineticSum.lean`](../BH/KineticSum.lean) shows that for both real
components $f \in \lbrace \mathrm{Re}\, z, \mathrm{Im}\, z \rbrace$, the
nearest-neighbor hopping commutator satisfies $[H_0, G_f] = \varepsilon_p G_f$
([`kinetic_parts`](../BH/KineticSum.lean#L87)). Define the antisymmetric
transfer $F_f = G_f - G_f^{\mathsf{T}}$ (`anti`) and normalized trial
$A_f = F_f / (2 V)$ (`probe / V`).

Because the canonical state is real symmetric and $D_f^{\mathsf{T}} = D_f$,
one has $\langle [D_f, G_f^{\mathsf{T}}] \rangle = -\langle [D_f, G_f] \rangle$,
so antisymmetrization preserves the mixed commutator
([`probe_comm`](../BH/AntiTransfer.lean#L21)). On the other hand,
[`anti_kinetic`](../BH/AntiTransfer.lean#L30) proves the exact algebraic
identity $[F_f^{\mathsf{T}}, [H_0, F_f]] = 2 \varepsilon_p [G_f^{\mathsf{T}}, G_f]$,
and [`gain_bracket`](../BH/KineticSum.lean#L37) proves
$\langle [G_f^{\mathsf{T}}, G_f] \rangle = V \langle [D_f, G_f] \rangle$.
Denoting by $Q_0$ the kinetic part of $Q$, we obtain

$$
\frac{1}{N} \sum_f \langle [D_f, A_f] \rangle = m,
\qquad
\frac{1}{N} \sum_f Q_0(A_f) = \frac{\varepsilon_p m}{2}.
\tag{3}
$$

By contrast, using $G_f / V$ without antisymmetrization produces a kinetic term
$\varepsilon_p m$ twice as large.

## 5. Interacting pair-contact bound in the canonical sector

In [`BH/PairForms.lean`](../BH/PairForms.lean), write
$t_{abcd} = \langle b_a^\dagger b_b^\dagger b_c b_d \rangle$ (`four` in the
$(N - 1)$-particle intermediate sector, vanishing identically when $N = 1$) and
$M = N(N - 1)$. Throughout the weak-coupling wedge, the uniform trial energy at
$T = 0$ and the thermal energy bound
[`Scale.kinetic_thermal`](../BH/KineticControl.lean#L1623) at $T > 0$ (whose
inverse-temperature hypothesis is verified by
[`Scale.inverse_temp`](../BH/KineticControl.lean#L1871)) give
[`weak_energy`](../BH/PairForms.lean#L91):

$$
\langle H \rangle + 6 N \le \frac{g M}{2 V} + 2 g^2 \rho N.
$$

Using $\langle H_0 \rangle \ge -6 N$ ([`BH.dia_le`](../BH/Equilibrium.lean#L1220))
and $2 \langle W \rangle = \sum_x t_{xxxx}$
([`contact_identity`](../BH/PairForms.lean#L78)) gives
$V \sum_x t_{xxxx} \le M + 4 g N^2$. Since $N^2 \le 2 M$ for $N \ge 2$ and
both sides vanish at $N = 1$, [`weak_contact`](../BH/PairForms.lean#L104) and
[`full_contact`](../BH/Consequences.lean#L66) establish

$$
2 V \langle W \rangle = V \sum_{x \in \Lambda_\ell} t_{xxxx} \le (1 + 8 g) M.
\tag{4}
$$

This estimate works directly inside the interacting canonical $N$-particle
sector without comparing to a free Bose gas or commuting $\partial_g$ with the
thermodynamic limit.

## 6. Contact moment of the antisymmetric transfer

Set $Q_W(C) = \langle [C^{\mathsf{T}}, [W, C]] \rangle$ (`contact`, whose sign
is not assumed a priori). Writing $e_{xi} = b_x^\dagger b_i$,
[`entry_eq`](../BH/Contact.lean#L93) expands the elementary double commutator
into six four-point terms:

$$
\begin{aligned}
\langle [e_{jy}, [W, e_{xi}]] \rangle
  ={}& 2 \delta_{xy} t_{jxxi} + 2 \delta_{ij} t_{xiiy} \\
     & - \delta_{xj} t_{xxyi} - \delta_{iy} t_{xjii} \\
     & - \delta_{ij} t_{xxxy} - \delta_{xy} t_{jiii}.
\end{aligned}
$$

Since $F_f = \sum_{x,i} (f_x - f_i) e_{xi}$, multiplying by
$(u_x - u_i) \cdot (u_y - u_j)$, defining the vertex Gram kernel
$D_{xij} = (u_x - u_i) \cdot (u_x - u_j) = 1 - K_{xi} - K_{xj} + K_{ij}$
(`edgeGram`), and setting

$$
P = \sum_{x,i,j} D_{xij} t_{jxxi},
\qquad
R = \sum_{x,i,j} D_{xij} t_{xxji},
\qquad
J = \sum_{x,y,i} D_{ixy} t_{xxxy},
$$

real symmetry $t_{abcd} = t_{dcba}$ ([`four_reverse`](../BH/PairForms.lean#L19))
and index relabeling yield [`anti_identity`](../BH/SkewContact.lean#L113):

$$
\sum_f Q_W(F_f) = 4 P + 2 R - 2 J.
\tag{5}
$$

The three quantities are bounded in [`BH/PairControl.lean`](../BH/PairControl.lean)
and [`BH/SkewContact.lean`](../BH/SkewContact.lean):

1. **$J \ge 0$ ([`loss_nn`](../BH/SkewContact.lean#L65)):**
   Summing over $i$ first gives $\sum_i D_{ixy} = V(1 + K_{xy}) \ge 0$, while
   entrywise positivity of the canonical state
   ([`positive_entries`](../BH/Contact.lean#L26)) and nonnegativity of ladder
   entries give $t_{xxxy} \ge 0$ ([`four_nn`](../BH/Contact.lean#L54)).
2. **$P \le 2 V M$ ([`direct_bound`](../BH/PairControl.lean#L84)):**
   At each fixed site $x$, $`(t_{jxxi})_{i,j}`$ is positive semidefinite
   ([`four_gram`](../BH/PairForms.lean#L32)). Adding the nonnegative Gram form
   $(u_x + u_i) \cdot (u_x + u_j)$ replaces $D_{xij}$ by $2(1 + K_{ij})$,
   summing $x$ gives $\sum_x t_{jxxi} = (N - 1)\gamma_{ji}$
   ([`contract_four`](../BH/Contact.lean#L65)), and
   $\sum_{i,j} (1 + K_{ij})\gamma_{ji} = V N (2q - m) \le V N$
   ([`complement_mass`](../BH/PairControl.lean#L74)).
3. **$R \le (2 + 8g) V M$ ([`exchange_bound`](../BH/PairControl.lean#L95)):**
   For every $d \in \mathbb{R}$, nonnegativity of
   $\langle (d\, b_x b_x - 2 b_j b_i)^\dagger (d\, b_x b_x - 2 b_j b_i) \rangle$
   yields $4 d\, t_{xxji} \le d^2 t_{xxxx} + 4 t_{ijji}$
   ([`four_young`](../BH/PairForms.lean#L53)). Taking $d = D_{xij}$, applying
   Cauchy–Schwarz and character orthogonality to obtain
   $\sum_{i,j} D_{xij}^2 \le (\sum_i 2(1 - K_{xi}))^2 = 4 V^2$
   ([`edgeGram_mass`](../BH/PairControl.lean#L43)), using
   $\sum_{i,j} t_{ijji} = M$ ([`four_mass`](../BH/PairForms.lean#L74)), and
   substituting (4) yields the bound.

Hence (5) is at most $(12 + 16g) V M$ ([`anti_bound`](../BH/SkewContact.lean#L124)).
Rescaling back to $A_f = F_f / (2V)$ and combining with (3) produces
([`probe_bound`](../BH/AntiTransfer.lean#L58)):

$$
\frac{1}{N} \sum_f Q(A_f)
  \le \frac{\varepsilon_p m}{2} + (3 + 4g) g \rho'.
\tag{6}
$$

## 7. Variational optimization, cutoff choices, and all-coupling bound

In [`BH/Window.lean`](../BH/Window.lean), write $k = \varepsilon_p / 2$ and
$u = (3 + 4g) g \rho'$. Substituting (2), (3), and (6) into (1) gives

$$
\chi_{\le \omega}(p) \ge (2 r - k r^2) m - u r^2 - \frac{2 \varepsilon_p}{\omega^2}.
$$

Choosing $a = 33 / 50$ and $r = a / (a k + u)$ (whose denominator is strictly
positive even when $N = 1$ because $\varepsilon_p > 0$), the coefficient
$2 r - k r^2 = a(a k + 2 u) / (a k + u)^2 \ge 0$ preserves $m \ge a$
([`optimize`](../BH/Window.lean#L23)). With $h = \varepsilon_p + 10 g \rho$,
since $3 + 4g < 33 / 10$ and $\rho' \le \rho$,
[`optimized`](../BH/Window.lean#L104) and
[`simple_bound`](../BH/Window.lean#L124) prove

$$
\chi_{\le \omega}(p)
  \ge \frac{(33 / 50)^2}{(33 / 100)\varepsilon_p + (3 + 4g) g \rho'}
      - \frac{2 \varepsilon_p}{\omega^2}
  \gt \frac{33}{25 h} - \frac{2 \varepsilon_p}{\omega^2}.
\tag{7}
$$

Three immediate consequences follow:

* At $\omega = \Omega = 4 \sqrt{\varepsilon_p h}$, subtracting
  $2\varepsilon_p / \Omega^2 = 1 / (8 h)$ yields
  $\chi_{\le \Omega}(p) \ge 239 / (200 h) \ge 3 / (10 h)$
  ([`strong_window`](../BH/Window.lean#L144),
  [`prescribed`](../BH/Window.lean#L177)).
* Whenever $\omega \ge \sqrt{2 \varepsilon_p h}$, subtracting at most $1 / h$
  yields $\chi_{\le \omega}(p) > 8 / (25 h)$
  ([`narrow_window`](../BH/Window.lean#L154)).
* At $T = 0$ and $\omega = \sqrt{(50 / 33)\varepsilon_p h}$, the right-hand
  side of (7) vanishes, so the strict inequality gives $\chi_{\le \omega}(p) > 0$.
  Therefore at least one summand with $w_i > 0$ (the unique ground state),
  $0 < E_k - E_i \le \omega$, and $\lvert B_{ik} \rvert^2 > 0$ must occur
  ([`active_pair`](../BH/Window.lean#L205),
  [`tight_ground`](../BH/Window.lean#L237)).

For $T > 0$, multiplying each bound by $T$ via `fluctuation` yields the
corresponding $S^+_{\le \omega}(p)$ bound.

### All-coupling one-body estimate

Outside the weak-coupling wedge (for arbitrary $N > 0$, $g > 0$, $T \ge 0$,
$p \ne 0$, and $\omega > 0$), entrywise positivity of $\gamma_{xy} > 0$
([`gamma_positive`](../BH/Contact.lean#L36)) ensures $m > 0$
([`contrast_pos`](../BH/Window.lean#L49)). Adding the constant transfer $G_1$
(which commutes with $H_0$, so $Q_W(G_1) \ge 0$ by
[`constant_contact`](../BH/KineticSum.lean#L112)) turns the Fourier weight into
$1 + K_{xy} \ge 0$ ([`contact_compare`](../BH/Contact.lean#L160)), allowing
the four negative terms of `entry_eq` to be dropped. This gives
[`transfer_bound`](../BH/Contact.lean#L201) and
[`variational_window`](../BH/Window.lean#L64):

$$
\frac{1}{N} \sum_f Q(G_f / V) \le m(\varepsilon_p + 2 g \rho') + 4 g \rho',
\qquad
\chi_{\le \omega}(p)
  \ge \frac{m^2}{m(\varepsilon_p + 2 g \rho') + 4 g \rho'}
      - \frac{2 \varepsilon_p}{\omega^2}.
$$

## 8. Complex eigenbasis invariance and single-channel bounds

In [`BH/Covariance.lean`](../BH/Covariance.lean) and
[`BH/Channels.lean`](../BH/Channels.lean), let $U$ and $V_1$ be any two complex
unitary diagonalizations of $H$ with eigenvalue functions $E$ and $F$. Then
$R = U^\dagger V_1$ is unitary and satisfies $R_{ia} \ne 0 \implies E_i = F_a$
([`overlap_support`](../BH/Covariance.lean#L24)), which implies
$w_i(E) = w_a(F)$ for all $T \in \mathbb{R}$, including $T = 0$
([`overlap_prob`](../BH/Covariance.lean#L56)). Writing $`\mathcal{F}_E(C)`$ for
entrywise multiplication of $C_{ik}$ by any real function
$f(E_i, E_k, w_i, w_k)$, [`reweight_conj`](../BH/Covariance.lean#L80) shows
$`\mathcal{F}_F(R^\dagger C R) = R^\dagger \mathcal{F}_E(C) R`$. Taking
$`\mathrm{Re}\,\mathrm{Tr}(\mathcal{F}_E(C) C^\dagger)`$ proves
[`complex_weight`](../BH/Covariance.lean#L136): single-orientation weighted
sums $`\sum_{i,k} f(E_i, E_k, w_i, w_k) \lvert (U^\dagger B_p U)_{ik} \rvert^2`$
are strictly independent of the eigenbasis. Because $B_{ik} = B_{ki}$ in the
real eigenbasis (`amplitude_symmetric`), every complex eigenbasis gives a
single-orientation sum equal to exactly half the two-orientation sum
([`channel_double`](../BH/Channels.lean#L19)), proving
[`one_orientation`](../BH/Channels.lean#L42) with constants $239 / (400 h)$ and
$239 T / (400 h)$ without assuming entrywise symmetry $C_{ik} = C_{ki}$.

## 9. Infrared sequences and unit-filling thermal bounds

In [`BH/Infrared.lean`](../BH/Infrared.lean), fix $0 < g \le 2^{-26}$,
$0 < r \le 2$, and $0 \le T \le g r / 2^{18}$. Along all integer side lengths
$\ell = L + 3 \to \infty$ with upward-rounded particle number
$N_L = \lceil r V \rceil$, [`canonical_rounding`](../BH/Infrared.lean#L24)
keeps $r \le \rho_L \le 2$ for every $L$ (preserving $T \le g \rho_L / 2^{18}$
even at the upper temperature endpoint) and $\rho_L \to r$. For any sequence of
nonzero momenta $p_L \ne 0$ with $\varepsilon(p_L) \to 0$, one has
$\Omega_L \to 0$, and replacing $\rho'$ by $\rho$ in (7) gives the continuous
lower bound [`infraredFloor`](../BH/Infrared.lean#L60), whose limit as
$\rho_L \to r$ and $\varepsilon(p_L) \to 0$ is
$(33 / 50)^2 / [(3 + 4g) g r] - 1 / (80 g r)$
([`floor_limit`](../BH/Infrared.lean#L79)). This proves
[`shrinking_window`](../BH/Infrared.lean#L95) without assuming convergence of
$\chi_{\le \Omega_L}$ or $S^+_{\le \Omega_L}$.

For fundamental wave vectors $p_L = e_{j(L)}$,
[`step_upper`](../BH/Interpretation.lean#L63) gives
$\varepsilon(e_j) \le (2\pi / \ell)^2 \to 0$, so
[`soft_ground_transition`](../BH/Infrared.lean#L119) yields
[`fundamental`](../Solution.lean#L158) and
[`unit_thermal`](../BH/Physical.lean#L48) yields
[`unit_filling`](../Solution.lean#L170) at $N = \ell^3$ and $T = g / 2^{18}$.
