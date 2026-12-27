module

public import BH.Covariance

/-!
# The bound for a single orientation in any orthonormal energy basis
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem channel_double (g T ω : ℝ) (p : Site L) (E : Fock L N → ℝ) (U : COp L N)
    (hu : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ)))
    (b : ℝ → ℝ → ℝ → ℝ) :
    let F := energies L N g
    let w := prob F T
    2 * channel T ω E (densityMatrix p U) b =
    (∑ i, ∑ k, if 0 < F k - F i ∧ F k - F i ≤ ω then
      b (w i) (w k) (F k - F i) * intensity g p i k else 0) / N := by
  intro F w
  have hw := complex_weight g T p E U hu hd
    (fun e e' a a' => if 0 < e' - e ∧ e' - e ≤ ω then b a a' (e'-e) else 0)
  simp only [ite_mul, zero_mul] at hw
  rw [channel, densityMatrix]
  rw [hw, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [intensity_double]
  unfold w F
  split <;> ring

theorem one_orientation {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (ht : T ≤ g*rho L N/2^18)
    {p : Site L} (hp : p ≠ 0) (E : Fock L N → ℝ) (U : COp L N)
    (hu : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ))) :
    let C := densityMatrix p U
    let ω := cutoff N g p
    239 / (400 * scale N g p) ≤ channel T ω E C (fun a b d => (a-b)/d) ∧
    (0 < T → 239 * T / (400 * scale N g p) ≤ channel T ω E C (fun a _ _ => a)) := by
  intro C ω
  have hw : 2 * channel T ω E C (fun a b d => (a-b)/d) = susceptibility N g T p ω :=
    channel_double g T ω p E U hu hd _
  have hv : 2 * channel T ω E C (fun a _ _ => a) = structureFactor N g T p ω :=
    channel_double g T ω p E U hu hd _
  constructor
  · rw [show 239 / (400 * scale N g p) = 239 / (200 * scale N g p) / 2 by
      rw [← div_mul_eq_div_div]; ring]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by rw [mul_comm _ (2:ℝ), hw]; exact strong_window hn hr hg hs hT ht hp)
  intro h
  rw [show 239 * T / (400 * scale N g p) = 239 * T / (200 * scale N g p) / 2 by
    rw [← div_mul_eq_div_div]; ring]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [mul_comm _ (2:ℝ), hv]; exact strong_structure hn hr hg hs h ht hp)

end BH.Response
