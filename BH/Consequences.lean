module

public import BH.Infrared

/-!
# Ordered spectral sums and matrix forms of the observable bounds
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

/-- Group the terms from both orientations without choosing an order inside
any degenerate eigenspace. -/
theorem upward_sum {ι : Type} [Fintype ι] (E : ι → ℝ) (f : ι → ι → ℝ)
    (hz : ∀ i k, E i = E k → f i k = 0) :
    (∑ i, ∑ k, if 0 < E k - E i then f i k + f k i else 0) = ∑ i, ∑ k, f i k := by
  have hsplit (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a+b else 0) = (if P then a else 0) + (if P then b else 0) := by
    split <;> simp
  simp only [hsplit, sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (E i) (E k) with h|h|h
  · rw [ite_eq_left (sub_pos.mpr h), ite_eq_right (not_lt.mpr (sub_nonpos.mpr h.le)), add_zero]
  · simp [h, hz i k h]
  rw [ite_eq_left (sub_pos.mpr h), ite_eq_right (not_lt.mpr (sub_nonpos.mpr h.le)), zero_add]

theorem density_first (N : ℕ) (g T : ℝ) (p : Site L) :
    let E := energies L N g
    let w := prob E T
    (∑ i, ∑ k, if 0 < E k - E i then (w i - w k) * (E k - E i) * intensity g p i k else 0) =
      ∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re) * avg g T (dia L N j) := by
  intro E w
  let f := fun i k => first E T i k * Complex.normSq (amplitude g p i k)
  have hz (i k) (he : E i = E k) : f i k = 0 := by simp [f, first, he]
  calc
    _ = ∑ i, ∑ k, if 0 < E k - E i then f i k + f k i else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      unfold f
      rw [first_symm E T i k, intensity, mul_add]
      rfl
    _ = _ := by
      rw [upward_sum E f hz]
      have h := density_fsum N g T p
      rw [moment_spectral, moment_spectral] at h
      simp only [f, normSq_amplitude, mul_add, sum_add_distrib]
      exact h

theorem contrast_formula (N : ℕ) (g T : ℝ) (p : Site L) :
    contrast N g T p =
      (∑ x, ∑ y, (1 - (phase p (x-y)).re) * gamma N g T x y) / (volume L * N) := by
  have he (x y : Site L) : (phase p (x-y)).re = kernel p x y := by
    rw [phase_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    unfold kernel cosinePart sinePart
    ring
  simp only [he, contrast, imbalance]

theorem full_contact {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    volume L * (2 * avg g T (diagonal (@pairs L N))) ≤ (1+8*g) * ((N:ℝ)-1) * N := by
  cases N with
  | zero => omega
  | succ n =>
    have he := contact_identity L n g T
    rw [show (diagonal fun m : Fock L (n+1) => g * pairs m) = g • diagonal pairs by
      rw [← diagonal_smul]; rfl, avg_smul, mul_left_comm (2:ℝ)] at he
    rw [← mul_left_cancel₀ hg.ne' he]
    simpa only [Nat.cast_succ, add_sub_cancel_right] using weak_contact hr hg hs hT hu

end BH.Response
