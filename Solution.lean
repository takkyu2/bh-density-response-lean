module

public import BH.Physical

/-!
# Canonical density response at every nonzero allowed momentum
The solution imports the proofs, never the independent question.
-/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem full_sector (L N : ℕ) :
    Fintype.card (Site L) = (L+3)^3 ∧ Fintype.card (Fock L N) = ((L+3)^3 + N - 1).choose N ∧
    (∀ m : Fock L N, (∑ x, occ m x) = N) ∧ (∀ x : Site L, ∃ m : Fock L N, occ m x = N) ∧
    (B L N)ᵀ * B L N = 1 ∧
    (∀ f : Labels L N → ℝ, (∃ v, B L N *ᵥ v = f) ↔ ∀ σ : Equiv.Perm (Fin N), ∀ X, f (X ∘ σ) = f X) ∧
    (∀ x : Site L, hop N x x = diagonal (fun m => (occ m x : ℝ))) ∧
    (∀ x y : Site L, (ann N x)ᵀ * ann N y = hop (N+1) x y) ∧
    ∀ (x y : Site L) (m : Fock L N), hop (N+1) x y (x ::ₛ m) (y ::ₛ m) =
      Real.sqrt ((occ m x + (1:ℝ)) * (occ m y + (1:ℝ))) :=
  ⟨card_site L, card_fock L N, occupation_sum, all_on_one_site N, B_isometry L N, B_image_iff,
    number N, cre_ann N, ladder_entry⟩

theorem physical_model (L N : ℕ) (t U : ℝ) (ht : 0 < t) :
    ((B L N).map Complex.ofReal)ᴴ * (B L N).map Complex.ofReal = 1 ∧
    (∀ f : Labels L N → ℂ, (∃ v, (B L N).map Complex.ofReal *ᵥ v = f) ↔
      ∀ (σ : Equiv.Perm (Fin N)) X, f (X ∘ σ) = f X) ∧
    (∀ (x y : Site L) (j k : Axis), (x = y ∧ x + step L j = y + step L k ∨
      x = y + step L k ∧ x + step L j = y) ↔ x = y ∧ j = k) ∧
    t • H L N (U/t) = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U/2 * ∑ x, (occ m x : ℝ) * (occ m x - 1)) :=
  ⟨symmetric_isometry L N, complex_symmetric, unique_bond, fock_H L N ht U⟩

theorem canonical_state (L N : ℕ) (g T : ℝ) :
    (modes L N g)ᵀ * modes L N g = 1 ∧
    (modes L N g)ᵀ * H L N g * modes L N g = diagonal (energies L N g) ∧
    (∃! i, ∀ k, energies L N g i ≤ energies L N g k) ∧
    (∑ i, prob (energies L N g) T i) = 1 ∧ (state L N g T).PosSemidef ∧ (state L N g T).trace = 1 ∧
    (0 < T → state L N g T =
      let R := NormedSpace.exp ((-T⁻¹) • H L N g)
      R.trace⁻¹ • R) :=
  ⟨modes_left L N g, diag_H L N g, unique_ground L N g, prob_sum _ _, state_pos L N g T,
    state_trace L N g T, fun ht => state_eq_gibbs L N g ht⟩

theorem density_mode (L N : ℕ) (g : ℝ) (p : Site L) (i k : Fock L N) :
    epsilon p = (∑ j, 2 * (1 - Real.cos (2 * Real.pi * ((p j).val / ((L+3:ℕ) : ℝ))))) ∧
    (p ≠ 0 → 0 < epsilon p) ∧
    amplitude g p i k = (∑ m, (modes L N g m i : ℂ) *
      ((∑ x, conj (phase p x) * (occ m x : ℂ)) * (modes L N g m k : ℂ))) ∧
    intensity g p i k = 2 * Complex.normSq (amplitude g p i k) ∧
    (-p = p → (amplitude g p i k).im = 0 ∧ intensity g p i k = 2 * (amplitude g p i k).re ^ 2) :=
  ⟨dispersion p, epsilon_pos, amplitude_formula g p i k, intensity_double g p i k,
    fun hp => self_inverse hp g i k⟩

theorem sum_rule (L N : ℕ) (g T : ℝ) (p : Site L) :
    let E := energies L N g
    let w := prob E T
    (∑ i, ∑ k, if 0 < E k - E i then (w i - w k) * (E k - E i) * intensity g p i k else 0) =
      (∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re) * avg g T (dia L N j)) ∧
    (∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re) * avg g T (dia L N j)) ≤ 2*N*epsilon p ∧
    (∀ ω : ℝ, 0 < T → T * susceptibility N g T p ω ≤ structureFactor N g T p ω) :=
  ⟨density_first N g T p, (density_fsum N g T p).symm.le.trans (density_bound N g T p),
    fun ω ht => fluctuation N g ht p ω⟩

theorem basis_independence (L N : ℕ) (g T : ℝ) (p : Site L) (E : Fock L N → ℝ) (U : COp L N)
    (hu : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ)))
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    let C := densityMatrix p U
    let F := energies L N g
    (∑ i, ∑ k, f (E i) (E k) (prob E T i) (prob E T k) * Complex.normSq (C i k)) =
    ∑ i, ∑ k, f (F i) (F k) (prob F T i) (prob F T k) * Complex.normSq (amplitude g p i k) :=
  complex_weight g T p E U hu hd f

theorem general_response (L N : ℕ) (g T ω : ℝ) (p : Site L) (hn : 0 < N) (hg : 0 < g)
    (hT : 0 ≤ T) (hp : p ≠ 0) (hω : 0 < ω) :
    let a := (∑ x, ∑ y, (1 - (phase p (x-y)).re) * gamma N g T x y) / (volume L * N)
    0 < a ∧ a^2 / (a * (epsilon p + 2 * (g * partners L N)) + 4 * (g * partners L N)) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω := by
  rw [← contrast_formula]
  exact ⟨contrast_pos hn hT hp, variational_window hn hg hT hp hω⟩

theorem contact_and_order (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    volume L * (2 * avg g T (diagonal (@pairs L N))) ≤ (1+8*g) * ((N:ℝ)-1) * N ∧
    83/100 ≤ q L N g T := by
  refine ⟨full_contact hn hr hg hs hT hu, ?_⟩
  linarith only [weak_order hn hr hg hs hT hu]

theorem density_response (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    3 / (10 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) :=
  prescribed hn hr hg hs hT hu hp

theorem positive_frequency (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 < T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    3 * T / (10 * scale N g p) ≤ structureFactor N g T p (cutoff N g p) :=
  prescribed_structure hn hr hg hs hT hu hp

theorem sharpened (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    239 / (200 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) ∧
    (0 < T → 239 * T / (200 * scale N g p) ≤ structureFactor N g T p (cutoff N g p)) :=
  ⟨strong_window hn hr hg hs hT hu hp, fun ht => strong_structure hn hr hg hs ht hu hp⟩

theorem single_channel (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    (p : Site L) (hp : p ≠ 0) (E : Fock L N → ℝ) (U : COp L N) (hv : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ))) :
    let C := densityMatrix p U
    let ω := cutoff N g p
    239 / (400 * scale N g p) ≤ channel T ω E C (fun a b d => (a-b)/d) ∧
    (0 < T → 239 * T / (400 * scale N g p) ≤ channel T ω E C (fun a _ _ => a)) :=
  one_orientation hn hr hg hs hT hu hp E U hv hd

theorem arbitrary_window (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0)
    (ω : ℝ) (hω : 0 < ω) :
    (33/50)^2 / (33/100 * epsilon p + (3+4*g) * g * partners L N) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω ∧
    (Real.sqrt (2 * epsilon p * scale N g p) ≤ ω →
      8 / (25 * scale N g p) < susceptibility N g T p ω ∧
      (0 < T → 8*T / (25 * scale N g p) < structureFactor N g T p ω)) := by
  refine ⟨optimized hn hr hg hs hT hu hp hω, fun hl => ?_⟩
  have hc := narrow_window hn hr hg hs hT hu hp hl
  refine ⟨hc, fun ht => ?_⟩
  rw [mul_comm (8:ℝ), mul_div_assoc]
  exact (mul_lt_mul_of_pos_left hc ht).trans_le (fluctuation N g ht p ω)

theorem ground_excitation (L N : ℕ) (g : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (p : Site L) (hp : p ≠ 0) :
    ∃ i k : Fock L N, (∀ j, energies L N g i ≤ energies L N g j) ∧
      0 < energies L N g k - energies L N g i ∧
      energies L N g k - energies L N g i ≤ Real.sqrt (50/33 * epsilon p * scale N g p) ∧
      0 < Complex.normSq (amplitude g p i k) :=
  tight_ground hn hr hg hs hp

theorem infrared_response (g T r : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (hT : 0 ≤ T) (hw : T ≤ g*r/2^18)
    (p : (L : ℕ) → Site L) (hp : ∀ L, p L ≠ 0)
    (he : Tendsto (fun L => epsilon (p L)) atTop (𝓝 0)) :
    let n := fun L => ⌈r * volume L⌉₊
    let ω := fun L => cutoff (n L) g (p L)
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) ∧ Tendsto ω atTop (𝓝 0) ∧
      ∀ c : ℝ, c < (33/50)^2 / ((3+4*g)*g*r) - 1 / (80*g*r) → ∀ᶠ L in atTop,
        c < susceptibility (n L) g T (p L) (ω L) ∧
        (0 < T → T*c < structureFactor (n L) g T (p L) (ω L)) :=
  shrinking_window hg hs hr hu hT hw p hp he

theorem fundamental (g r : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (j : ℕ → Axis) (δ : ℝ) (hδ : 0 < δ) :
    let n := fun L => ⌈r * volume L⌉₊
    let p := fun L => step L (j L)
    (∀ L, p L ≠ 0) ∧ Tendsto (fun L => epsilon (p L)) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, ∃ i k : Fock L (n L), (∀ a, energies L (n L) g i ≤ energies L (n L) g a) ∧
      0 < energies L (n L) g k - energies L (n L) g i ∧
      energies L (n L) g k - energies L (n L) g i < δ ∧
      0 < Complex.normSq (amplitude g (p L) i k) :=
  ⟨fun L => step_ne_zero L (j L), fundamental_limit j, soft_ground_transition hg hs hr hu
    (fun L => step L (j L)) (fun L => step_ne_zero L (j L)) (fundamental_limit j) hδ⟩

theorem unit_filling (L : ℕ) (j : Axis) (g : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26) :
    let n := (L+3)^3
    let p := step L j
    let T := g/2^18
    let s := 2 * Real.pi / ((L:ℝ)+3)
    rho L n = 1 ∧ p ≠ 0 ∧ 0 < T ∧ 0 < cutoff n g p ∧
    cutoff n g p ≤ 4 * |s| * Real.sqrt (s^2 + 10*g) ∧
    239 * T / (200 * scale n g p) ≤ structureFactor n g T p (cutoff n g p) :=
  unit_thermal L j hg hs

end BH.Response
