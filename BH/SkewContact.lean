module

public import BH.PairControl

/-!
# Exact contact cost of the antisymmetric test
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

def anti (N : ℕ) (f : Landscape L) := gain N f - (gain N f)ᵀ

theorem anti_sum (N : ℕ) (f : Landscape L) :
    anti N f = ∑ x, ∑ i, (f x - f i) • hop N x i := by
  rw [anti, gain_T]
  conv_lhs => rhs; rw [sum_comm]
  simp only [gain, sub_smul, sum_sub_distrib]

theorem anti_contact (N : ℕ) (g T : ℝ) (f : Landscape L) :
    contact g T (anti (N+1) f) = ∑ x, ∑ y, ∑ i, ∑ j,
      (f x - f i) * (f y - f j) * entry N g T x y i j := by
  simp only [contact, anti_sum, transpose_sum, transpose_smul, hop_transpose,
    ad_sum, (ad_scale _ _ _).1, sum_ad, (ad_scale _ _ _).2, avg_sum, avg_smul, entry, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def angle (p x y i j : Site L) := kernel p x y - kernel p x j - kernel p i y + kernel p i j

theorem anti_total (N : ℕ) (g T : ℝ) (p : Site L) :
    contact g T (anti (N+1) (cosinePart p)) + contact g T (anti (N+1) (sinePart p)) =
      ∑ x, ∑ y, ∑ i, ∑ j, angle p x y i j * entry N g T x y i j := by
  rw [anti_contact, anti_contact]
  simp only [← sum_add_distrib, angle, kernel]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem angle_xx (p x i j : Site L) : angle p x x i j = edgeGram p x i j := by
  rw [angle, kernel_diag, kernel_swap p i x, edgeGram]
  ring

theorem angle_ii (p x y i : Site L) : angle p x y i i = edgeGram p i x y := by
  rw [angle, kernel_diag, kernel_swap p x i, edgeGram]
  ring

theorem angle_xj (p x y i : Site L) : angle p x y i x = -edgeGram p x i y := by
  rw [angle, kernel_diag, kernel_swap p i x, edgeGram]
  ring

theorem angle_iy (p x y j : Site L) : angle p x y y j = -edgeGram p y x j := by
  rw [angle, kernel_diag, kernel_swap p x y, edgeGram]
  ring

def loss (N : ℕ) (g T : ℝ) (p : Site L) :=
  ∑ x, ∑ y, ∑ i, edgeGram p i x y * four N g T x x x y

theorem loss_nn (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) {p : Site L} (hp : p ≠ 0) :
    0 ≤ loss N g T p := by
  have hk (x : Site L) : ∑ i, kernel p i x = 0 := by
    simp_rw [fun i => kernel_swap p i x]
    exact kernel_row hp _
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  rw [← sum_mul]
  refine mul_nonneg ?_ (four_nn _ g hT _ _ _ _)
  simp only [edgeGram, sum_add_distrib, sum_sub_distrib, hk, sum_const, card_univ,
    nsmul_eq_mul, sub_zero, ← mul_add]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [(kernel_bounds p x y).1])

theorem second_direct (N : ℕ) (g T : ℝ) (p : Site L) :
    (∑ x, ∑ y, ∑ i, edgeGram p i x y * four N g T x i i y) = direct N g T p := by
  simp_rw [sum_comm (f := fun y i => edgeGram p i _ y * four N g T _ i i y)]
  rw [sum_comm, direct]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => by rw [four_reverse N g T x i i y]

theorem second_exchange (N : ℕ) (g T : ℝ) (p : Site L) :
    (∑ x, ∑ y, ∑ j, edgeGram p y x j * four N g T x j y y) = exchange N g T p := by
  rw [sum_comm, exchange]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun j _ => by rw [four_reverse N g T x j y y]

theorem second_loss (N : ℕ) (g T : ℝ) (p : Site L) :
    (∑ x, ∑ i, ∑ j, edgeGram p x i j * four N g T j i i i) = loss N g T p := by
  rw [sum_comm, loss]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [four_reverse N g T j i i i]

/-- Separate all six contractions before estimating any of them. -/
theorem contract_entry (N : ℕ) (g T : ℝ) (w : Site L → Site L → Site L → Site L → ℝ) :
    (∑ x, ∑ y, ∑ i, ∑ j, w x y i j * entry N g T x y i j) =
      ((∑ x, ∑ i, ∑ j, w x x i j * (2 * four N g T j x x i)) +
       (∑ x, ∑ y, ∑ i, w x y i i * (2 * four N g T x i i y))) -
      ((∑ x, ∑ y, ∑ i, w x y i x * four N g T x x y i) +
       (∑ x, ∑ y, ∑ j, w x y y j * four N g T x j y y)) -
      ((∑ x, ∑ y, ∑ i, w x y i i * four N g T x x x y) +
       (∑ x, ∑ i, ∑ j, w x x i j * four N g T j i i i)) := by
  have he (a b : Site L) (f : Site L → ℝ) :
      (∑ z, if a = b then f z else 0) = if a = b then ∑ z, f z else 0 := by
    by_cases h : a = b <;> simp [h]
  simp only [entry_eq, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, sameSite,
    mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one, he,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

theorem anti_identity (N : ℕ) (g T : ℝ) (p : Site L) :
    contact g T (anti (N+1) (cosinePart p)) + contact g T (anti (N+1) (sinePart p)) =
      4 * direct N g T p + 2 * exchange N g T p - 2 * loss N g T p := by
  have he : (∑ x, ∑ y, ∑ i, edgeGram p x i y * four N g T x x y i) =
      exchange N g T p := sum_congr rfl fun x _ => sum_comm
  rw [anti_total, contract_entry]
  simp only [angle_xx, angle_ii, angle_xj, angle_iy, neg_mul, sum_neg_distrib,
    mul_left_comm (edgeGram p _ _ _) 2, ← mul_sum, second_direct, second_exchange, he, second_loss]
  unfold direct loss
  ring

theorem anti_bound {g T : ℝ} (hr : rho L (N+1) ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L (N+1)/2^18)
    {p : Site L} (hp : p ≠ 0) :
    contact g T (anti (N+1) (cosinePart p)) + contact g T (anti (N+1) (sinePart p)) ≤
      (12 + 16*g) * N * (volume L * (N+1:ℕ)) := by
  rw [anti_identity]
  linarith only [loss_nn N g hT hp, direct_bound N g T hp, exchange_bound hr hg hs hT hu hp]

end BH.Response
