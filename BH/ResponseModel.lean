module

public import BH.Equilibrium

/-!
# The complex Fourier density in the energy basis
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem rotated_density (g : ℝ) (f : Site L → ℝ) (i k : Fock L N) :
    rotate g (density N f) i k =
      ∑ m, modes L N g m i * ((∑ x, f x * occ m x) * modes L N g m k) := by
  rw [rotate, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [density, diagonal_mul, transpose_apply]

theorem amplitude_formula (g : ℝ) (p : Site L) (i k : Fock L N) :
    amplitude g p i k =
      ∑ m, (modes L N g m i : ℂ) * ((∑ x, conj (phase p x) * (occ m x : ℂ)) *
        (modes L N g m k : ℂ)) := by
  rw [amplitude, rotated_density, rotated_density]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sum_mul,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun x _ => ?_
  rw [show conj (phase p x) = (cosinePart p x : ℂ) - (sinePart p x : ℂ) * Complex.I by
    apply Complex.ext <;> simp [cosinePart, sinePart]]
  ring


end BH.Response
