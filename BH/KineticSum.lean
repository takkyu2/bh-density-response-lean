module

public import BH.DensitySum

/-!
# One-particle transfers and their exact kinetic commutator
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem hop_gain (N : ℕ) (f : Landscape L) (i y : Site L) :
    ad (hop N i y) (gain N f) =
      (∑ j, f y • hop N i j) - ∑ x, f x • hop N x y := by
  calc
    _ = (∑ x, if y = x then ∑ j, f x • hop N i j else 0) - ∑ x, f x • hop N x y := by
      rw [gain, ad_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [ad_sum]
      by_cases he : y = x <;>
        simp only [(ad_scale _ _ _).1, ad_hop, sameSite, he, smul_sub, sum_sub_distrib,
          ite_smul, one_smul, zero_smul, smul_ite, smul_zero, sum_ite_eq, mem_univ,
          ite_true, ite_false, sum_const_zero]
    _ = _ := by simp

theorem gain_T (N : ℕ) (f : Landscape L) :
    (gain N f)ᵀ = ∑ x, ∑ i, f x • hop N i x := by
  simp only [gain, transpose_sum, transpose_smul, hop_transpose]

theorem gain_bracket (N : ℕ) (g T : ℝ) (f : Landscape L) :
    avg g T (ad (gain N f)ᵀ (gain N f)) = volume L * avg g T (ad (density N f) (gain N f)) := by
  rw [gain_T, mixed, mul_sum]
  simp only [sum_ad, (ad_scale _ _ _).2, hop_gain, avg_sum, avg_smul, avg_sub]
  refine sum_congr rfl fun x _ => ?_
  have he (i : Site L) :
      f x * ((∑ j, f x * avg g T (hop N i j)) - ∑ y, f y * avg g T (hop N y x)) =
      ∑ y, f x * (f x - f y) * gamma N g T x y := by
    change f x * ((∑ j, f x * gamma N g T i j) - ∑ y, f y * gamma N g T y x) = _
    rw [← mul_sum, gamma_rowsum, ← gamma_rowsum N g T x, mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun y _ => by rw [gamma_symm N g T y x]; ring
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

def shiftHop (N : ℕ) (a : Site L) : Op L N := ∑ x, hop N x (x+a)

theorem shift_T (N : ℕ) (a : Site L) : (shiftHop N a)ᵀ = shiftHop N (-a) := by
  simp only [shiftHop, transpose_sum, hop_transpose]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  change hop N (x+a) x = hop N (x+a) (x+a+ -a)
  rw [add_neg_cancel_right]

theorem shift_gain (N : ℕ) (a : Site L) (f : Landscape L) :
    ad (shiftHop N a) (gain N f) = gain N (fun x => f (x+a)) - gain N f := by
  simp only [shiftHop, sum_ad, hop_gain, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun i => rfl

theorem dia_gain (N : ℕ) (f : Landscape L) (j : Axis) (e : ℝ)
    (hf : ∀ x, f (x+step L j) + f (x-step L j) = (2-e) * f x) :
    ad (dia L N j) (gain N f) = (-e) • gain N f := by
  change ad (shiftHop N (step L j) + (shiftHop N (step L j))ᵀ) _ = _
  rw [shift_T, plus_ad, shift_gain, shift_gain]
  simp only [gain, ← sum_sub_distrib, ← sum_add_distrib, Finset.smul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [← sub_smul, ← sub_smul, ← add_smul, smul_smul, ← sub_eq_add_neg]
  congr 1
  linarith only [hf x]

theorem kinetic_gain (N : ℕ) (f : Landscape L) (e : Axis → ℝ)
    (hf : ∀ j x, f (x+step L j) + f (x-step L j) = (2-e j) * f x) :
    ad (H L N 0) (gain N f) = (∑ j, e j) • gain N f := by
  have hz : (diagonal fun m : Fock L N => (0:ℝ) * pairs m) = 0 := by simp
  rw [H, hz, diff_ad, sum_ad]
  simp only [fun j => dia_gain N f j (e j) (hf j), ← sum_smul, sum_neg_distrib,
    neg_smul, show ad (0 : Op L N) (gain N f) = 0 by simp [ad], zero_sub, neg_neg]

theorem kinetic_parts (N : ℕ) (p : Site L) :
    ad (H L N 0) (gain N (cosinePart p)) = epsilon p • gain N (cosinePart p) ∧
    ad (H L N 0) (gain N (sinePart p)) = epsilon p • gain N (sinePart p) :=
  ⟨kinetic_gain N _ (cost p) (fun j x => (parts_shift p x j).1),
    kinetic_gain N _ (cost p) (fun j x => (parts_shift p x j).2)⟩

theorem kinetic_constant (L N : ℕ) :
    ad (H L N 0) (gain N (fun _ => (1:ℝ))) = 0 := by
  rw [kinetic_gain N _ (fun _ => 0) (by intros; norm_num), sum_const_zero, zero_smul]

/-- Contact part only. Its sign need not be determined at nonzero momentum. -/
def contact (g T : ℝ) (A : Op L N) :=
  avg g T (ad Aᵀ (ad (diagonal (@pairs L N)) A))

theorem split_moment (g T : ℝ) (A : Op L N) {e : ℝ}
    (he : ad (H L N 0) A = e • A) :
    moment g T A = e * avg g T (ad Aᵀ A) + g * contact g T A := by
  have hh : H L N g = H L N 0 + g • diagonal (@pairs L N) := by
    rw [H, H, ← diagonal_smul]
    simp only [zero_mul, diagonal_zero, show g • (@pairs L N) = (fun m => g * pairs m) from rfl]
    abel
  rw [moment, hh, plus_ad, he, (ad_scale _ _ _).2, ad_plus, (ad_scale _ _ _).1,
    (ad_scale _ _ g).1, avg_add, avg_smul, avg_smul]
  rfl

theorem constant_contact (L N : ℕ) {g T : ℝ} (hg : 0 < g) (hT : 0 ≤ T) :
    0 ≤ contact g T (gain N (fun _ : Site L => 1)) := by
  have hs := moment_nonneg g hT (gain N (fun _ : Site L => 1))
  rw [split_moment g T _ (e := 0) (by rw [kinetic_constant, zero_smul]), zero_mul, zero_add] at hs
  exact nonneg_of_mul_nonneg_right hs hg

theorem sum_moment (g T : ℝ) (N : ℕ) (p : Site L) :
    moment g T (gain N (cosinePart p)) + moment g T (gain N (sinePart p)) =
      epsilon p * (volume L * imbalance N g T p) +
        g * (contact g T (gain N (cosinePart p)) + contact g T (gain N (sinePart p))) := by
  rw [split_moment _ _ _ (kinetic_parts N p).1, split_moment _ _ _ (kinetic_parts N p).2,
    gain_bracket, gain_bracket, ← mixed_sum]
  ring

end BH.Response
