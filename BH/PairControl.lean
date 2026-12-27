module

public import BH.PairForms

/-!
# Four-point bounds for real antisymmetric transfers
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem kernel_swap (p x y : Site L) : kernel p x y = kernel p y x := by
  unfold kernel
  ring

/-- Inner product of the two unit-circle differences at a common vertex x. -/
def edgeGram (p x i j : Site L) := 1 - kernel p x i - kernel p x j + kernel p i j

theorem edgeGram_sq (p x i j : Site L) :
    (edgeGram p x i j)^2 ≤ (2 * (1-kernel p x i)) * (2 * (1-kernel p x j)) := by
  let a := cosinePart p x - cosinePart p i
  let b := sinePart p x - sinePart p i
  let c := cosinePart p x - cosinePart p j
  let d := sinePart p x - sinePart p j
  have he : edgeGram p x i j = a*c + b*d := by
    unfold edgeGram kernel a b c d
    linarith only [parts_unit p x]
  have hi (y : Site L) : 2 * (1-kernel p x y) =
      (cosinePart p x - cosinePart p y)^2 + (sinePart p x - sinePart p y)^2 := by
    unfold kernel
    linarith only [parts_unit p x, parts_unit p y]
  rw [he, hi, hi]
  change (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2)
  linarith only [sq_nonneg (a*d-b*c)]

theorem edgeGram_mass {p : Site L} (hp : p ≠ 0) (x : Site L) :
    (∑ i, ∑ j, (edgeGram p x i j)^2) ≤ 4 * (volume L)^2 := by
  have he : (∑ i, 2 * (1-kernel p x i)) = 2 * volume L := by
    rw [← mul_sum, sum_sub_distrib, kernel_row hp, sub_zero, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    rfl
  apply (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    edgeGram_sq p x i j).trans_eq
  rw [← sum_mul_sum, he]
  ring

def direct (N : ℕ) (g T : ℝ) (p : Site L) :=
  ∑ x, ∑ i, ∑ j, edgeGram p x i j * four N g T j x x i

def exchange (N : ℕ) (g T : ℝ) (p : Site L) :=
  ∑ x, ∑ i, ∑ j, edgeGram p x i j * four N g T x x j i

/-- Complete the difference of two packet tests to a sum of positive squares. -/
theorem direct_site (N : ℕ) (g T : ℝ) (p x : Site L) :
    (∑ i, ∑ j, edgeGram p x i j * four N g T j x x i) ≤
      ∑ i, ∑ j, 2 * (1 + kernel p i j) * four N g T j x x i := by
  let c := fun i => cosinePart p x + cosinePart p i
  let s := fun i => sinePart p x + sinePart p i
  have he (i j : Site L) : 2 * (1 + kernel p i j) =
      edgeGram p x i j + c i * c j + s i * s j := by
    unfold edgeGram kernel c s
    linarith only [parts_unit p x]
  simp only [he, add_mul, sum_add_distrib]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (four_gram N g T x c))
    (four_gram N g T x s)

theorem complement_mass (N : ℕ) (g T : ℝ) {p : Site L} (hp : p ≠ 0) :
    (∑ i, ∑ j, (1 + kernel p i j) * gamma N g T j i) ≤ volume L * N := by
  have he : (∑ i, ∑ j, (1 + kernel p i j) * gamma N g T j i) + imbalance N g T p =
      2 * (volume L * N * q L N g T) := by
    rw [← gamma_sum, imbalance, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by rw [gamma_symm N g T j i]; ring
  linarith only [he, (imbalance_bounds N g T hp).1]

theorem direct_bound (N : ℕ) (g T : ℝ) {p : Site L} (hp : p ≠ 0) :
    direct N g T p ≤ 2 * N * (volume L * (N+1:ℕ)) := by
  apply (sum_le_sum (s := univ) fun x _ => direct_site N g T p x).trans
  rw [sum_comm]
  simp_rw [sum_comm (f := fun x j => 2 * (1 + kernel p _ j) * four N g T j x x _)]
  simp only [← mul_sum, contract_four]
  apply le_trans _ (mul_le_mul_of_nonneg_left (complement_mass (N+1) g T hp)
    (show (0:ℝ) ≤ 2 * N by positivity))
  simp only [mul_sum]
  exact le_of_eq <| sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem exchange_bound {g T : ℝ} (hr : rho L (N+1) ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L (N+1)/2^18)
    {p : Site L} (hp : p ≠ 0) :
    exchange N g T p ≤ (2 + 8*g) * N * (volume L * (N+1:ℕ)) := by
  have he (x : Site L) :
      4 * (∑ i, ∑ j, edgeGram p x i j * four N g T x x j i) ≤
        4 * (volume L)^2 * four N g T x x x x + 4 * (N * ((N+1:ℕ):ℝ)) := by
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
      four_young N g T x i j (edgeGram p x i j)
    simp only [sum_add_distrib, mul_assoc 4 (edgeGram p x _ _), ← mul_sum, ← sum_mul,
      four_mass] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (edgeGram_mass hp x)
      (four_nn N g hT x x x x)) le_rfl)
  have h := sum_le_sum (s := univ) fun x _ => he x
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  have hc := mul_le_mul_of_nonneg_left (weak_contact hr hg hs hT hu) (volume_pos L).le
  unfold exchange volume at *
  linarith only [h,hc]

end BH.Response
