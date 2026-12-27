module

public import BH.ResponseModel
public import BH.TwoTime

/-!
# A finite spectral variational inequality with a hard frequency cutoff
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

def moment (g T : ℝ) (A : Op L N) := avg g T (ad Aᵀ (ad (H L N g) A))

theorem rotate_mul (g : ℝ) (A D : Op L N) :
    rotate g (A*D) = rotate g A * rotate g D := by
  simp only [rotate, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (modes L N g) (modes L N g)ᵀ, modes_right, one_mul]

theorem rotate_T (g : ℝ) (A : Op L N) : rotate g Aᵀ = (rotate g A)ᵀ := by
  simp only [rotate, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem comm_spectral (g T : ℝ) (D A : Op L N) :
    avg g T (ad D A) =
      ∑ i, ∑ k, (prob (energies L N g) T i - prob (energies L N g) T k) *
        rotate g D i k * rotate g A k i := by
  rw [ad, avg_sub, ← rotated_average, ← rotated_average, rotate_mul, rotate_mul]
  simp only [Matrix.mul_apply, mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem rotate_change (g : ℝ) (A : Op L N) (i k : Fock L N) :
    rotate g (ad (H L N g) A) i k =
      (energies L N g i - energies L N g k) * rotate g A i k :=
  energy_cross (modes_left L N g) (spectral L N g)
    (modes_left L N g) (spectral L N g) A i k

section Weights

variable {ι : Type} [Fintype ι] [Nonempty ι] (E : ι → ℝ) {T : ℝ}

/-- Equal energies have equal canonical weights even at zero temperature.
Real division by zero also gives zero, so their inverse moment vanishes. -/
def slope (E : ι → ℝ) (T : ℝ) (i k : ι) :=
  (prob E T i - prob E T k) / (E k - E i)

def first (E : ι → ℝ) (T : ℝ) (i k : ι) :=
  (prob E T i - prob E T k) * (E k - E i)

def inside (E : ι → ℝ) (T ω : ℝ) (i k : ι) :=
  if 0 < E k - E i ∧ E k - E i ≤ ω then slope E T i k else 0

omit [Nonempty ι] in
theorem slope_mul (T : ℝ) (i k : ι) :
    slope E T i k * (E k - E i) = prob E T i - prob E T k := by
  by_cases he : E k = E i
  · rw [he, prob_eq E T he, sub_self, sub_self, mul_zero]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr he)

omit [Nonempty ι] in
theorem first_eq (T : ℝ) (i k : ι) :
    first E T i k = slope E T i k * (E k - E i)^2 := by
  rw [sq, ← mul_assoc, slope_mul, first]

omit [Nonempty ι] in
theorem first_symm (T : ℝ) (i k : ι) : first E T k i = first E T i k := by
  unfold first
  ring

omit [Nonempty ι] in
theorem slope_symm (T : ℝ) (i k : ι) : slope E T k i = slope E T i k := by
  unfold slope
  rw [← neg_sub (prob E T i), ← neg_sub (E k), neg_div_neg_eq]

theorem slope_nn (hT : 0 ≤ T) (i k : ι) : 0 ≤ slope E T i k := by
  rcases le_total (E i) (E k) with h|h
  · exact div_nonneg (sub_nonneg.mpr (prob_antitone E hT h)) (sub_nonneg.mpr h)
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (prob_antitone E hT h)) (sub_nonpos.mpr h)

theorem first_nn (hT : 0 ≤ T) (i k : ι) : 0 ≤ first E T i k := by
  rw [first_eq]
  exact mul_nonneg (slope_nn E hT i k) (sq_nonneg _)

theorem inside_nn (hT : 0 ≤ T) (ω : ℝ) (i k : ι) : 0 ≤ inside E T ω i k := by
  unfold inside
  split
  · exact slope_nn E hT i k
  exact le_rfl

theorem cut_one (hT : 0 ≤ T) {ω : ℝ} (hω : 0 < ω) {i k : ι} (he : E i ≤ E k) :
    slope E T i k ≤ inside E T ω i k + first E T i k / ω^2 := by
  rcases he.eq_or_lt with he|he
  · have hz : slope E T i k = 0 := by simp [slope, he]
    rw [hz]
    exact add_nonneg (inside_nn E hT _ _ _) (div_nonneg (first_nn E hT i k) (sq_nonneg _))
  rcases le_or_gt (E k - E i) ω with hw|hw
  · rw [inside, ite_eq_left ⟨sub_pos.mpr he, hw⟩]
    exact le_add_of_nonneg_right (div_nonneg (first_nn E hT i k) (sq_nonneg _))
  apply le_add_of_nonneg_of_le (inside_nn E hT ω i k)
  rw [le_div_iff₀ (pow_pos hω 2), first_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω.le hw.le 2) (slope_nn E hT i k)

theorem cut_pair (hT : 0 ≤ T) {ω : ℝ} (hω : 0 < ω) (i k : ι) :
    slope E T i k ≤ inside E T ω i k + inside E T ω k i + first E T i k / ω^2 := by
  rcases le_total (E i) (E k) with he|he
  · exact (cut_one E hT hω he).trans
      (add_le_add (le_add_of_nonneg_right (inside_nn E hT ω k i)) le_rfl)
  rw [slope_symm E T k i, first_symm E T k i]
  exact (cut_one E hT hω he).trans
    (add_le_add (le_add_of_nonneg_left (inside_nn E hT ω i k)) le_rfl)

theorem scalar_dual (hT : 0 ≤ T) {ω : ℝ} (hω : 0 < ω) (i k : ι) (a b r : ℝ) :
    2*r * ((prob E T i - prob E T k) * b * a) ≤
      inside E T ω i k * b^2 + inside E T ω k i * b^2 +
      first E T i k * b^2 / ω^2 + r^2 * (first E T k i * a^2) := by
  have hc := mul_le_mul_of_nonneg_right (cut_pair E hT hω i k) (sq_nonneg b)
  have hs := mul_nonneg (slope_nn E hT i k) (sq_nonneg (b - r * (E k - E i) * a))
  rw [first_symm E T i k, ← slope_mul E T i k, first_eq]
  rw [first_eq] at hc
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc, hs]

end Weights

theorem moment_spectral (g T : ℝ) (A : Op L N) :
    moment g T A = ∑ i, ∑ k, first (energies L N g) T i k * (rotate g A i k)^2 := by
  rw [moment, comm_spectral, rotate_T, sum_comm]
  simp only [rotate_change, transpose_apply, first]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem moment_nonneg (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (A : Op L N) :
    0 ≤ moment g T A := by
  rw [moment_spectral]
  exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
    mul_nonneg (first_nn _ hT i k) (sq_nonneg _)

def response (g T ω : ℝ) (D : Op L N) :=
  ∑ i, ∑ k, inside (energies L N g) T ω i k * ((rotate g D i k)^2 + (rotate g D k i)^2)

theorem dual (g : ℝ) {T ω : ℝ} (hT : 0 ≤ T) (hω : 0 < ω) (D A : Op L N) (r : ℝ) :
    2*r * avg g T (ad D A) ≤ response g T ω D + moment g T D / ω^2 + r^2 * moment g T A := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ =>
    scalar_dual (energies L N g) hT hω i k (rotate g A k i) (rotate g D i k) r
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at h
  rw [comm_spectral, moment_spectral, moment_spectral, response]
  simp only [mul_add, sum_add_distrib]
  conv_rhs => lhs; lhs; rhs; rw [sum_comm]
  conv_rhs => rhs; rhs; rw [sum_comm]
  exact h

theorem normSq_amplitude (g : ℝ) (p : Site L) (i k : Fock L N) :
    Complex.normSq (amplitude g p i k) =
      (rotate g (density N (cosinePart p)) i k)^2 +
      (rotate g (density N (sinePart p)) i k)^2 := by
  simp [amplitude, Complex.normSq_apply, sq]

theorem intensity_nn (g : ℝ) (p : Site L) (i k : Fock L N) : 0 ≤ intensity g p i k :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem response_eq (g T ω : ℝ) (p : Site L) (hn : 0 < N) :
    response g T ω (density N (cosinePart p)) + response g T ω (density N (sinePart p)) =
      N * susceptibility N g T p ω := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  unfold susceptibility
  dsimp only
  rw [mul_div_cancel₀ _ hn', response, response, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [inside, intensity, normSq_amplitude, normSq_amplitude]
  unfold slope
  split <;> ring

theorem density_dual (p : Site L) (g : ℝ) {T ω : ℝ} (hn : 0 < N) (hT : 0 ≤ T)
    (hω : 0 < ω) (A C : Op L N) (r : ℝ) :
    let X := density N (cosinePart p)
    let Y := density N (sinePart p)
    2*r * (avg g T (ad X A) + avg g T (ad Y C)) ≤
      N * susceptibility N g T p ω +
      (moment g T X + moment g T Y) / ω^2 + r^2 * (moment g T A + moment g T C) := by
  dsimp only
  rw [← response_eq g T ω p hn, add_div]
  linarith only [dual g hT hω (density N (cosinePart p)) A r,
    dual g hT hω (density N (sinePart p)) C r]

theorem detailed_balance {ι : Type} [Fintype ι] [Nonempty ι] (E : ι → ℝ)
    {T : ℝ} (hT : 0 < T) {i k : ι} (hd : 0 < E k - E i) :
    T * ((prob E T i - prob E T k) / (E k - E i)) ≤ prob E T i := by
  have hw : prob E T k = prob E T i * Real.exp (-(E k - E i)/T) := by
    simp only [prob, factor, ite_eq_right hT.ne', div_mul_eq_mul_div, ← Real.exp_add]
    rw [show -E i / T + -(E k - E i) / T = -E k / T by ring]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(E k - E i)/T))
    (prob_nonneg E T i)
  rw [← hw] at he
  rw [← mul_div_assoc, div_le_iff₀ hd]
  have h := mul_le_mul_of_nonneg_left he hT.le
  field_simp at h
  linarith only [h]

theorem fluctuation (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) (p : Site L) (ω : ℝ) :
    T * susceptibility N g T p ω ≤ structureFactor N g T p ω := by
  unfold susceptibility structureFactor
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  split
  · rename_i h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (detailed_balance _ hT h.1) (intensity_nn _ _ _ _)
  simp

end BH.Response
