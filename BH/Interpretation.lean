module

public import BH.Window

/-!
# Connection to complex density matrix elements and physical momenta
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem phase_neg (p x : Site L) : phase (-p) x = conj (phase p x) := by
  have he : phase (-p) x = phase p (0 - x) := by
    rw [phase, phase, zero_sub, neg_dotProduct, dotProduct_neg]
  rw [he, phase_sub, phase_one, one_mul]

theorem amplitude_neg (g : ℝ) (p : Site L) (i k : Fock L N) :
    amplitude g (-p) i k = conj (amplitude g p i k) := by
  rw [amplitude_formula, amplitude_formula]
  simp only [phase_neg, map_sum, map_mul, Complex.conj_ofReal, map_natCast]

theorem intensity_double (g : ℝ) (p : Site L) (i k : Fock L N) :
    intensity g p i k = 2 * Complex.normSq (amplitude g p i k) := by
  rw [intensity, amplitude_symmetric g p i k, two_mul]

theorem self_inverse {p : Site L} (hp : -p = p) (g : ℝ) (i k : Fock L N) :
    (amplitude g p i k).im = 0 ∧ intensity g p i k = 2 * (amplitude g p i k).re ^ 2 := by
  have h := congrArg Complex.im (amplitude_neg g p i k)
  rw [hp, Complex.conj_im] at h
  have hz : (amplitude g p i k).im = 0 := by linarith only [h]
  rw [intensity_double, Complex.normSq_apply, hz]
  simp [sq]

theorem dispersion (p : Site L) :
    epsilon p = ∑ j, 2 * (1 - Real.cos (2 * Real.pi * ((p j).val / ((L+3:ℕ) : ℝ)))) :=
  sum_congr rfl fun j _ => cost_trig p j

/-- A real representative can have any choice of reciprocal period on
each axis. In particular one may put all components in [-π,π]. -/
theorem dispersion_le {p : Site L} (k : Axis → ℝ)
    (hk : ∀ j, (ZMod.stdAddChar (p j)).re = Real.cos (k j)) :
    epsilon p ≤ ∑ j, (k j)^2 := by
  refine sum_le_sum fun j _ => ?_
  rw [hk]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := k j)]

theorem step_dispersion (L : ℕ) (j : Axis) :
    epsilon (step L j) = 2 * (1 - Real.cos (2 * Real.pi / ((L:ℝ)+3))) := by
  rw [dispersion, Fintype.sum_eq_single j]
  · simp only [step, Pi.single_eq_same, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < L+3), Nat.cast_one, Nat.cast_add,
      Nat.cast_ofNat, ← mul_div_assoc, mul_one]
  intro i hi
  simp [step, hi]

theorem step_upper (L : ℕ) (j : Axis) :
    epsilon (step L j) ≤ (2 * Real.pi / ((L:ℝ)+3))^2 := by
  rw [step_dispersion]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / ((L:ℝ)+3))]

theorem cutoff_le {g : ℝ} (hn : 0 < N) (hg : 0 < g) {p : Site L}
    {s : ℝ} (he : epsilon p ≤ s^2) :
    cutoff N g p ≤ 4 * |s| * Real.sqrt (s^2 + 10*g*rho L N) := by
  rw [cutoff, mul_assoc, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul he
    (add_le_add he le_rfl) (scale_pos p hn hg).le (sq_nonneg _))) (by norm_num)

end BH.Response
