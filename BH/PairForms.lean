module

public import BH.Contact

/-!
# Positive forms and weak-coupling contact control in the full sector
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem four_reverse (N : ℕ) (g T : ℝ) (a b c d : Site L) :
    four N g T a b c d = four N g T d c b a := by
  unfold four
  rw [← avg_transpose, transpose_mul, transpose_mul, transpose_transpose,
    hop_transpose, Matrix.mul_assoc]

theorem gram_nonneg {ι : Type} [Fintype ι] (g T : ℝ)
    (C : Matrix ι (Fock L N) ℝ) : 0 ≤ avg g T (Cᵀ * C) := by
  rw [avg_eq]
  refine sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _) ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  exact norm_sq_nonneg _

theorem four_gram (N : ℕ) (g T : ℝ) (x : Site L) (f : Landscape L) :
    0 ≤ ∑ i, ∑ j, f i * f j * four N g T j x x i := by
  let C := ∑ i, f i • ann N i
  have h : 0 ≤ avg g T (Cᵀ * (hop N x x * C)) := by
    rw [avg_eq]
    refine sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _) ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, number, dotProduct]
    refine sum_nonneg fun m _ => ?_
    rw [mulVec_diagonal, mul_left_comm, ← sq]
    positivity
  unfold C at h
  simp only [transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, avg_sum, avg_smul, mul_sum] at h
  convert h using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold four
  ring

/-- A weighted two-particle Cauchy estimate, also when the intermediate
particle sector is the vacuum. -/
theorem four_young (N : ℕ) (g T : ℝ) (x i j : Site L) (r : ℝ) :
    4 * r * four N g T x x j i ≤
      r^2 * four N g T x x x x + 4 * four N g T i j j i := by
  cases N with
  | zero => simp [four, hop_zero, avg]
  | succ n =>
    let X := ann n x * ann (n+1) x
    let Y := ann n j * ann (n+1) i
    have h := gram_nonneg g T (r • X - (2:ℝ) • Y)
    have ht : avg g T (Yᵀ * X) = avg g T (Xᵀ * Y) := by
      rw [← avg_transpose, transpose_mul, transpose_transpose]
    simp only [transpose_sub, transpose_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, avg_sub, avg_smul, ht] at h
    have he (a b c d : Site L) :
        avg g T ((ann n b * ann (n+1) a)ᵀ * (ann n c * ann (n+1) d)) =
          four (n+1) g T a b c d := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ann n b)ᵀ,
        cre_ann, four]
    simp only [X, Y, he] at h
    linarith only [h]

theorem four_mass (L N : ℕ) (g T : ℝ) :
    (∑ i : Site L, ∑ j, four N g T i j j i) = N * ((N+1:ℕ):ℝ) := by
  simp only [contract_four, ← mul_sum, gamma_trace]

theorem contact_identity (L N : ℕ) (g T : ℝ) :
    g * (∑ x : Site L, four N g T x x x x) =
      2 * avg g T (diagonal fun m : Fock L (N+1) => g * pairs m) := by
  simp only [four, ann_contact, ← avg_sum, ← avg_smul]
  congr 1
  ext m n
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply]
  by_cases h : m = n
  · subst n
    simp only [diagonal_apply_eq, smul_eq_mul, pairs]
    ring
  simp [h]

theorem weak_energy {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    avg g T (H L N g) + 6*N ≤ trial L N g + 2 * errorScale L N g := by
  obtain ⟨h,s⟩ := scale_exists hn hg hs hr
  rcases hT.eq_or_lt with rfl|ht
  · have he := avg_le_sector L N g le_rfl
    linarith only [he, s.error_pos]
  have he : h^2 ≤ T⁻¹ := by linarith only [s.inverse_temp ht hu, sq_nonneg h]
  simpa only [inv_inv] using (s.kinetic_thermal he).2

/-- The ordered pair contact is within a factor 1+8g of the uniform
trial value throughout the stated temperature interval. No ideal-gas
decomposition and no contact estimate from another model are required. -/
theorem weak_contact {g T : ℝ} (hr : rho L (N+1) ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L (N+1)/2^18) :
    volume L * (∑ x : Site L, four N g T x x x x) ≤ (1+8*g) * N * ((N+1:ℕ):ℝ) := by
  by_cases hN : N = 0
  · subst N
    simp [four, hop_zero, avg]
  have he := weak_energy (by positivity) hr hg hs hT hu
  have hm := sum_le_sum (s := univ) fun j _ => dia_le L (N+1) g T j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hm
  rw [H, avg_sub, avg_sum] at he
  have hx : g * (∑ x : Site L, four N g T x x x x) ≤
      2 * trial L (N+1) g + 4 * errorScale L (N+1) g := by
    rw [contact_identity]
    linarith only [he, hm]
  have hv := volume_pos L
  apply le_of_mul_le_mul_left _ hg
  rw [mul_left_comm g]
  apply (mul_le_mul_of_nonneg_left hx hv.le).trans
  simp only [trial, errorScale, rho, Nat.cast_succ, add_sub_cancel_right]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hn hg.le]

end BH.Response
