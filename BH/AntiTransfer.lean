module

public import BH.SkewContact

/-!
# Antisymmetrization halves the kinetic part of the transfer moment
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

def probe (N : ℕ) (f : Landscape L) := (1/2:ℝ) • anti N f

theorem probe_comm (N : ℕ) (g T : ℝ) (f : Landscape L) :
    avg g T (ad (density N f) (probe N f)) = avg g T (ad (density N f) (gain N f)) := by
  have ht : (density N f)ᵀ = density N f := diagonal_transpose _
  have he : avg g T (ad (density N f) (gain N f)ᵀ) = -avg g T (ad (density N f) (gain N f)) := by
    rw [← avg_transpose, ad_transpose _ ht, transpose_transpose]
    simp only [avg, Matrix.mul_neg, trace_neg]
  rw [probe, (ad_scale _ _ _).1, anti, ad_diff, avg_smul, avg_sub, he]
  ring

theorem anti_kinetic {A : Op L N} {e : ℝ} (he : ad (H L N 0) A = e • A) :
    ad (A - Aᵀ)ᵀ (ad (H L N 0) (A - Aᵀ)) = (2*e) • ad Aᵀ A := by
  have ht : ad (H L N 0) Aᵀ = -(e • A)ᵀ := by
    rw [← he, ad_transpose _ (H_symm L N 0), neg_neg]
  have ha : ad (Aᵀ - A) (A + Aᵀ) = ad Aᵀ A + ad Aᵀ A := by
    simp only [ad, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [transpose_sub, transpose_transpose, ad_diff (H L N 0), he, ht, transpose_smul,
    sub_neg_eq_add, ← smul_add, (ad_scale _ _ _).1, ha, smul_add, two_mul, add_smul]

theorem anti_moment (g T : ℝ) (N : ℕ) (f : Landscape L) {e : ℝ}
    (he : ad (H L N 0) (gain N f) = e • gain N f) :
    moment g T (anti N f) =
      2 * e * (volume L * avg g T (ad (density N f) (gain N f))) +
      g * contact g T (anti N f) := by
  have hh : H L N g = H L N 0 + g • diagonal (@pairs L N) := by
    rw [H, H, ← diagonal_smul]
    simp only [zero_mul, diagonal_zero, show g • (@pairs L N) = (fun m => g * pairs m) from rfl]
    abel
  rw [moment, hh, plus_ad, (ad_scale _ _ _).2, ad_plus, (ad_scale _ _ _).1, avg_add, avg_smul,
    contact, anti, anti_kinetic he, avg_smul, gain_bracket]

theorem probe_moment (g T : ℝ) (N : ℕ) (f : Landscape L) :
    moment g T (probe N f) = (1/4) * moment g T (anti N f) := by
  rw [moment, probe, transpose_smul, (ad_scale _ _ _).1, (ad_scale _ _ _).2,
    (ad_scale _ _ _).1, avg_smul, avg_smul, moment]
  ring

theorem probe_bound {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) {p : Site L} (hp : p ≠ 0) :
    moment g T (probe N (cosinePart p)) + moment g T (probe N (sinePart p)) ≤
      volume L * (epsilon p / 2) * imbalance N g T p +
        (volume L)^2 * N * ((3+4*g) * g * partners L N) := by
  cases N with
  | zero => omega
  | succ n =>
    have he : volume L * partners L (n+1) = n := by
      rw [partners, Nat.cast_succ, add_sub_cancel_right, mul_div_cancel₀ _ (volume_pos L).ne']
    have hc := mul_le_mul_of_nonneg_left (anti_bound hr hg hs hT hu hp) hg.le
    rw [probe_moment, probe_moment, anti_moment _ _ _ _ (kinetic_parts (n+1) p).1,
      anti_moment _ _ _ _ (kinetic_parts (n+1) p).2, ← mixed_sum]
    have he' : (volume L)^2 * (n+1:ℕ) * ((3+4*g) * g * partners L (n+1)) =
        ((3+4*g) * g * n) * (volume L * (n+1:ℕ)) := by
      linear_combination (volume L * (n+1:ℕ) * ((3+4*g)*g)) * he
    rw [he']
    linarith only [hc]

end BH.Response
