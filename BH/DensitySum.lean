module

public import BH.Fourier
public import BH.Spectral
public import BH.LocalDensity

/-!
# Density commutators and the lattice f-sum rule
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem ad_swap (A D : Op L N) : ad A D = -ad D A := by
  rw [ad, ad, neg_sub]

theorem ad_diff (A C D : Op L N) : ad A (C-D) = ad A C - ad A D := by
  simp only [ad, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem diff_ad (A C D : Op L N) : ad (A-C) D = ad A D - ad C D := by
  simp only [ad, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem ad_plus (A C D : Op L N) : ad A (C+D) = ad A C + ad A D := by
  simp only [ad, Matrix.mul_add, Matrix.add_mul]
  abel

theorem plus_ad (A C D : Op L N) : ad (A+C) D = ad A D + ad C D := by
  simp only [ad, Matrix.mul_add, Matrix.add_mul]
  abel

theorem ad_zero_right (A : Op L N) : ad A 0 = 0 := by simp [ad]

theorem ad_diagonals (v w : Fock L N → ℝ) : ad (diagonal v) (diagonal w) = 0 := by
  rw [ad, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm, sub_self]

theorem density_sum (N : ℕ) (f : Landscape L) :
    density N f = ∑ x, f x • hop N x x := by
  ext m n
  rw [Matrix.sum_apply]
  simp only [density, number, diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases he : m = n <;> simp [he]

theorem ad_density (N : ℕ) (f : Landscape L) (x y : Site L) :
    ad (density N f) (hop N x y) = (f x - f y) • hop N x y := by
  rw [density_sum, sum_ad]
  simp only [(ad_scale _ _ _).2, ad_hop, sameSite, smul_sub, sum_sub_distrib,
    ite_smul, one_smul, zero_smul, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true,
    sub_smul]

theorem density_bond (N : ℕ) (f : Landscape L) (x y : Site L) :
    ad (density N f) (ad (density N f) (hop N x y)) =
      ((f x - f y)^2) • hop N x y := by
  rw [ad_density, (ad_scale _ _ _).1, ad_density, smul_smul, sq]

theorem density_moment (g T : ℝ) (N : ℕ) (f : Landscape L) :
    moment g T (density N f) = ∑ j, ∑ x,
      (f x - f (x+step L j))^2 *
        (gamma N g T x (x+step L j) + gamma N g T (x+step L j) x) := by
  have ht : (density N f)ᵀ = density N f := diagonal_transpose _
  have hz : ad (density N f) (diagonal (fun m => g * pairs m)) = 0 := ad_diagonals _ _
  rw [moment, ht, ad_swap (H L N g), H, ad_diff, hz, zero_sub, neg_neg]
  simp only [dia, forward, transpose_sum, hop_transpose, ad_sum, ad_plus,
    density_bond, avg_sum, avg_add, avg_smul, gamma]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- Onsite interactions disappear exactly, for all couplings and temperatures. -/
theorem density_fsum (N : ℕ) (g T : ℝ) (p : Site L) :
    moment g T (density N (cosinePart p)) + moment g T (density N (sinePart p)) =
      ∑ j, cost p j * avg g T (dia L N j) := by
  rw [density_moment, density_moment, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dia, forward, transpose_sum, avg_add, avg_sum, avg_sum, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hop_transpose, ← add_mul, edge_cost]
  rfl

theorem density_bound (N : ℕ) (g T : ℝ) (p : Site L) :
    moment g T (density N (cosinePart p)) + moment g T (density N (sinePart p)) ≤
      2 * N * epsilon p := by
  rw [density_fsum, epsilon, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm (2 * (N:ℝ))]
  exact mul_le_mul_of_nonneg_left (dia_le L N g T j) (cost_nonneg p j)

/-- Unnormalized by V, so the commutators are free of denominators. -/
def gain (N : ℕ) (f : Landscape L) : Op L N := ∑ x, ∑ i, f x • hop N x i

theorem mixed (N : ℕ) (g T : ℝ) (f : Landscape L) :
    avg g T (ad (density N f) (gain N f)) =
      ∑ x, ∑ y, (f x * (f x - f y)) * gamma N g T x y := by
  simp only [gain, ad_sum, (ad_scale _ _ _).1, ad_density, smul_smul, avg_sum, avg_smul, gamma]

def imbalance (N : ℕ) (g T : ℝ) (p : Site L) : ℝ :=
  ∑ x, ∑ y, (1 - kernel p x y) * gamma N g T x y

theorem mixed_sum (N : ℕ) (g T : ℝ) (p : Site L) :
    avg g T (ad (density N (cosinePart p)) (gain N (cosinePart p))) +
    avg g T (ad (density N (sinePart p)) (gain N (sinePart p))) = imbalance N g T p := by
  rw [mixed, mixed, imbalance, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, kernel, ← parts_unit p x]
  ring

theorem kernel_mass (N : ℕ) {p : Site L} (hp : p ≠ 0) (a : ℝ) :
    (∑ x, ∑ y, (1 - kernel p x y) * (a * rho L N)) = volume L * N * a := by
  simp only [← sum_mul, sum_sub_distrib, kernel_row hp, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sub_zero]
  change volume L * volume L * (a * rho L N) = _
  linear_combination volume L * a * rho_volume L N

theorem imbalance_bounds (N : ℕ) (g T : ℝ) {p : Site L} (hp : p ≠ 0) :
    volume L * N * (2 * q L N g T - 1) ≤ imbalance N g T p ∧
    imbalance N g T p ≤ volume L * N := by
  constructor
  · rw [← kernel_mass N hp]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (gamma_lower N g T x y) (sub_nonneg.mpr (kernel_bounds p x y).2)
  have hm := kernel_mass N hp 1
  simp only [one_mul, mul_one] at hm
  rw [← hm]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (gamma_le N g T x y) (sub_nonneg.mpr (kernel_bounds p x y).2)

end BH.Response
