module

public import BH.AntiTransfer
public import BH.Displacements

/-!
# The optimized response and the weak-coupling window
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

/-- Optimize the spectral trial with only a lower bound on the commutator.
The coefficient left in front of m is nonnegative, so the same trial works
for every m ≥ v n a. No division by the transfer moment is needed. -/
theorem optimize {v n a e k u ω m b d χ : ℝ} (hv : 0 < v) (hn : 0 < n) (ha : 0 < a)
    (hk : 0 < k) (hu : 0 ≤ u) (hm : v*n*a ≤ m) (hb : b ≤ 2*n*e)
    (hd : d ≤ v * k * m + v^2 * n * u)
    (h : ∀ r : ℝ, 2*r*m ≤ n*χ + b/ω^2 + r^2*d) :
    a^2 / (a * k + u) - 2*e/ω^2 ≤ χ := by
  let D := a * k + u
  have hD : 0 < D := by unfold D; positivity
  have hb' : b/ω^2 ≤ n*(2*e/ω^2) := by
    rw [← mul_div_assoc, mul_left_comm]
    exact div_le_div_of_nonneg_right (by linarith only [hb]) (sq_nonneg _)
  have hc : 2*(a/(v*D))*m ≤ n*(χ+2*e/ω^2) +
      (a/(v*D))^2*(v*k*m + v^2*n*u) := by
    rw [mul_add n χ]
    exact (h _).trans (add_le_add (add_le_add le_rfl hb')
      (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))
  rw [sub_le_iff_le_add, div_le_iff₀ hD]
  apply le_of_mul_le_mul_left _ (show 0 < v*n*D by positivity)
  generalize χ + 2*e/ω^2 = z at hc ⊢
  field_simp at hc
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ a*(a*k + 2*u) by positivity)
  unfold D at *
  linarith only [hc,hm']

/-- The real occupation difference (n₀−nₚ)/N. -/
def contrast (N : ℕ) (g T : ℝ) (p : Site L) := imbalance N g T p / (volume L * N)

theorem contrast_pos {g T : ℝ} (hn : 0 < N) (hT : 0 ≤ T) {p : Site L} (hp : p ≠ 0) :
    0 < contrast N g T p := by
  have hv := volume_pos L
  have hx : 0 < ∑ y, (1 - kernel p 0 y) := by
    rw [sum_sub_distrib, kernel_row hp, sub_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact hv
  obtain ⟨y,_,hy⟩ := exists_pos_of_sum_pos hx
  have h (i j : Site L) : 0 ≤ (1 - kernel p i j) * gamma N g T i j :=
    mul_nonneg (sub_nonneg.mpr (kernel_bounds p i j).2) (gamma_positive hn _ hT i j).le
  apply div_pos _ (show 0 < volume L * (N:ℝ) by positivity)
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => h i j) ⟨0,mem_univ _,?_⟩
  exact sum_pos' (fun j _ => h 0 j) ⟨y, mem_univ _, mul_pos hy (gamma_positive hn _ hT 0 y)⟩

/-- Any positive coupling, particle number, canonical temperature and cutoff.
The bound uses only a one-body observable and can be negative for small ω. -/
theorem variational_window {g T ω : ℝ} (hn : 0 < N) (hg : 0 < g) (hT : 0 ≤ T)
    {p : Site L} (hp : p ≠ 0) (hω : 0 < ω) :
    let a := contrast N g T p
    a^2 / (a * (epsilon p + 2 * (g * partners L N)) + 4 * (g * partners L N)) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω := by
  have hv := volume_pos L
  have ha : 0 < contrast N g T p := contrast_pos hn hT hp
  have hm : volume L * N * contrast N g T p ≤ imbalance N g T p :=
    le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hd := transfer_bound hn hg hT hp
  rw [mul_assoc 2 g, mul_assoc 4 g] at hd
  have hc := mul_nonneg hg.le (partners_bounds L hn).1
  refine optimize hv (Nat.cast_pos.mpr hn) ha
    (add_pos_of_pos_of_nonneg (epsilon_pos hp) (mul_nonneg (by norm_num) hc))
    (mul_nonneg (by norm_num) hc) hm (density_bound N g T p) hd ?_
  intro r
  have h := density_dual p g hn hT hω (gain N (cosinePart p)) (gain N (sinePart p)) r
  dsimp only at h
  rw [mixed_sum] at h
  exact h

theorem scale_pos (p : Site L) (hn : 0 < N) {g : ℝ} (hg : 0 < g) : 0 < scale N g p := by
  have he : 0 ≤ epsilon p := sum_nonneg fun j _ => cost_nonneg p j
  exact add_pos_of_nonneg_of_pos he (mul_pos (by positivity) (rho_pos L hn))

theorem cutoff_pos {g : ℝ} (hn : 0 < N) (hg : 0 < g) {p : Site L} (hp : p ≠ 0) :
    0 < cutoff N g p :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (epsilon_pos hp) (scale_pos p hn hg)))

theorem cutoff_sq {g : ℝ} (hn : 0 < N) (hg : 0 < g) {p : Site L} (hp : p ≠ 0) :
    (cutoff N g p)^2 = 16 * (epsilon p * scale N g p) := by
  rw [cutoff, mul_pow, Real.sq_sqrt (mul_pos (epsilon_pos hp) (scale_pos p hn hg)).le]
  norm_num

theorem weak_order {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    33/50 ≤ 2*q L N g T-1 := by
  obtain ⟨h,s⟩ := scale_exists hn hg hs hr
  linarith only [s.condensation hT hu]

theorem optimized {g T ω : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) (hω : 0 < ω) :
    (33/50)^2 / (33/100 * epsilon p + (3+4*g) * g * partners L N) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω := by
  have hv := volume_pos L
  have he := epsilon_pos hp
  have hc := (partners_bounds L hn).1
  have hq := weak_order hn hr hg hs hT hu
  have hm := (mul_le_mul_of_nonneg_left hq (show 0 ≤ volume L * N by positivity)).trans
    (imbalance_bounds N g T hp).1
  rw [show 33/100 * epsilon p = 33/50 * (epsilon p / 2) by ring]
  refine optimize hv (Nat.cast_pos.mpr hn) (by norm_num) (by positivity) (by positivity)
    hm (density_bound N g T p) (probe_bound hn hr hg hs hT hu hp) ?_
  intro r
  have h := density_dual p g hn hT hω (probe N (cosinePart p)) (probe N (sinePart p)) r
  dsimp only at h
  rw [probe_comm, probe_comm, mixed_sum] at h
  exact h

theorem simple_bound {g T ω : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) (hω : 0 < ω) :
    33 / (25 * scale N g p) - 2 * epsilon p / ω^2 < susceptibility N g T p ω := by
  have he := epsilon_pos hp
  have hh := scale_pos p hn hg
  have hc := (partners_bounds L hn).1
  refine lt_of_lt_of_le ?_ (optimized hn hr hg hs hT hu hp hω)
  rw [sub_lt_sub_iff_right]
  calc
    _ = (33/50)^2 / (33/100 * scale N g p) := by field_simp; ring
    _ < _ := by
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
      have hx := mul_le_mul_of_nonneg_left (partners_bounds L hn).2
        (show 0 ≤ (3+4*g)*g by positivity)
      have hy := mul_lt_mul_of_pos_right (show 3+4*g < 33/10 by linarith only [hs])
        (mul_pos hg (rho_pos L hn))
      unfold scale
      linarith only [hx, hy]

theorem strong_window {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) :
    239 / (200 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) := by
  have he := epsilon_pos hp
  have hh := scale_pos p hn hg
  apply le_trans _ (simple_bound hn hr hg hs hT hu hp (cutoff_pos hn hg hp)).le
  rw [cutoff_sq hn hg hp]
  exact le_of_eq (by field_simp; ring)

theorem narrow_window {g T ω : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) (hω : Real.sqrt (2 * epsilon p * scale N g p) ≤ ω) :
    8 / (25 * scale N g p) < susceptibility N g T p ω := by
  have he := epsilon_pos hp
  have hh := scale_pos p hn hg
  have ho : 0 < ω := lt_of_lt_of_le (by positivity) hω
  have hx := pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
  rw [Real.sq_sqrt (by positivity)] at hx
  refine lt_of_le_of_lt ?_ (simple_bound hn hr hg hs hT hu hp ho)
  refine le_trans (le_of_eq ?_) (sub_le_sub le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hx))
  field_simp
  ring

theorem strong_structure {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 < T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) :
    239 * T / (200 * scale N g p) ≤ structureFactor N g T p (cutoff N g p) := by
  rw [mul_comm (239:ℝ), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (strong_window hn hr hg hs hT.le hu hp) hT.le).trans
    (fluctuation N g hT p _)

theorem prescribed {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) :
    3 / (10 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) := by
  have hh := scale_pos p hn hg
  apply le_trans _ (strong_window hn hr hg hs hT hu hp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem prescribed_structure {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 < T) (hu : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) :
    3 * T / (10 * scale N g p) ≤ structureFactor N g T p (cutoff N g p) := by
  rw [mul_comm (3:ℝ), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (prescribed hn hr hg hs hT.le hu hp) hT.le).trans
    (fluctuation N g hT p _)

theorem amplitude_symmetric (g : ℝ) (p : Site L) (i k : Fock L N) :
    amplitude g p k i = amplitude g p i k := by
  have ht (f : Site L → ℝ) : rotate g (density N f) k i = rotate g (density N f) i k := by
    change (rotate g (density N f))ᵀ i k = _
    rw [← rotate_T, density, diagonal_transpose]
  unfold amplitude
  rw [ht,ht]

/-- A strictly positive response has a contributing transition from the
support of the state. In particular, diagonal or degenerate terms cannot
provide the lower bound. -/
theorem active_pair {g T ω : ℝ} (p : Site L) (hs : 0 < susceptibility N g T p ω) :
    ∃ i k : Fock L N, 0 < prob (energies L N g) T i ∧
      0 < energies L N g k - energies L N g i ∧ energies L N g k - energies L N g i ≤ ω ∧
      0 < Complex.normSq (amplitude g p i k) := by
  by_contra! h
  apply hs.not_ge
  unfold susceptibility
  dsimp only
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonpos fun i _ => sum_nonpos fun k _ => ?_
  split
  · rename_i hd
    by_cases hw : 0 < prob (energies L N g) T i
    · have hz := le_antisymm (h i k hw hd.1 hd.2) (Complex.normSq_nonneg _)
      rw [intensity, amplitude_symmetric g p i k, hz, add_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((le_of_not_gt hw).trans (prob_nonneg _ _ _))) hd.1.le) (intensity_nn _ _ _ _)
  exact le_rfl

theorem ground_pair {g : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) {p : Site L} (hp : p ≠ 0) :
    ∃ i k : Fock L N, (∀ j, energies L N g i ≤ energies L N g j) ∧
      0 < energies L N g k - energies L N g i ∧
      energies L N g k - energies L N g i ≤ cutoff N g p ∧
      0 < Complex.normSq (amplitude g p i k) := by
  have hh := scale_pos p hn hg
  have ht := rho_pos L hn
  have hw := prescribed hn hr hg hs le_rfl (by positivity : 0 ≤ g*rho L N/2^18) hp
  obtain ⟨i,k,hi,hk⟩ := active_pair p (lt_of_lt_of_le (by positivity) hw)
  exact ⟨i,k,(prob_zero_iff _ _).mp hi,hk⟩

theorem tight_ground {g : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) {p : Site L} (hp : p ≠ 0) :
    ∃ i k : Fock L N, (∀ j, energies L N g i ≤ energies L N g j) ∧
      0 < energies L N g k - energies L N g i ∧
      energies L N g k - energies L N g i ≤ Real.sqrt (50/33 * epsilon p * scale N g p) ∧
      0 < Complex.normSq (amplitude g p i k) := by
  have he := epsilon_pos hp
  have hh := scale_pos p hn hg
  have ht := rho_pos L hn
  have hw := simple_bound hn hr hg hs le_rfl (by positivity : 0 ≤ g*rho L N/2^18) hp
    (by positivity : 0 < Real.sqrt (50/33 * epsilon p * scale N g p))
  rw [Real.sq_sqrt (by positivity), show 33 / (25 * scale N g p) -
      2 * epsilon p / (50/33 * epsilon p * scale N g p) = 0 by field_simp; ring] at hw
  obtain ⟨i,k,hi,hk⟩ := active_pair p hw
  exact ⟨i,k,(prob_zero_iff _ _).mp hi,hk⟩

end BH.Response
