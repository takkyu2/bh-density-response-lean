module

public import BH.KineticSum

/-!
# A contact comparison with the transfer at zero momentum
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

/-!
Write N+1 for the particle number in this section. The intermediate sector
has N particles, including the vacuum when there is only one particle.
All statements are at the actual coupling and temperature.
-/

-- Adapted from cubic-bose-hubbard-bec-lean (BH/Observables.lean); see docs/Reuse.md.
theorem positive_entries (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (m n : Fock L N) :
    0 < state L N g T m n := by
  rcases hT.eq_or_lt with rfl|hp
  · obtain ⟨_,_,_,_,_,h,_,he⟩ := unit_ground_state L N g
    rw [he]
    exact mul_pos (h _) (h _)
  have h := heat_pos g (inv_pos.mpr hp) m n
  rw [heat_gibbs L N g (inv_pos.mpr hp),inv_inv,Matrix.smul_apply,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (Z_strict _ _ _ _).le

theorem gamma_positive (hN : 0 < N) (g : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x y : Site L) : 0 < gamma N g T x y := by
  cases N
  · omega
  next n =>
    let v : Fock L n := pack (fun _ => x)
    have hp (m k : Fock L (n+1)) :
        0 ≤ state L (n+1) g T m k * hop (n+1) x y k m :=
      mul_nonneg (positive_entries _ hT m k).le (hop_nonneg _ _ _ _)
    simp only [gamma,avg,Matrix.trace,diag_apply,Matrix.mul_apply]
    refine sum_pos' (fun m _ => sum_nonneg (fun k _ => hp m k)) ⟨y ::ₛ v,mem_univ _,?_⟩
    refine sum_pos' (fun k _ => hp _ k) ⟨x ::ₛ v,mem_univ _,?_⟩
    rw [ladder_entry]
    exact mul_pos (positive_entries _ hT _ _) (by positivity)

def four (N : ℕ) (g T : ℝ) (a b c d : Site L) :=
  avg g T ((ann N a)ᵀ * (hop N b c * ann N d))

theorem four_nn (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (a b c d : Site L) :
    0 ≤ four N g T a b c d := by
  rw [four, avg, Matrix.trace]
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_nonneg fun k _ => mul_nonneg (positive_entries _ hT _ _).le ?_
  rw [Matrix.mul_apply]
  refine sum_nonneg fun j _ => mul_nonneg (ann_nonneg _ _ _) ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun m _ => mul_nonneg (hop_nonneg _ _ _ _) (ann_nonneg _ _ _)

theorem contract_four (N : ℕ) (g T : ℝ) (a d : Site L) :
    ∑ x, four N g T a x x d = N * gamma (N+1) g T a d := by
  unfold four
  rw [← avg_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, number_total, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, cre_ann, avg_smul]
  rfl

theorem pair_lowering (N : ℕ) (x : Site L) :
    ann N x * (diagonal pairs : Op L (N+1)) - (diagonal pairs : Op L N) * ann N x = hop N x x * ann N x := by
  ext m n
  rw [number, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_mul]
  by_cases he : x ::ₛ m = n
  · subst n
    rw [pairs_cons]
    ring
  simp [ann, he]

theorem pair_hop (N : ℕ) (x i : Site L) :
    ad (diagonal pairs) (hop (N+1) x i) =
      (hop N x x * ann N x)ᵀ * ann N i - (ann N x)ᵀ * (hop N i i * ann N i) := by
  rw [← pair_lowering, ← pair_lowering, ad, ← cre_ann]
  simp only [transpose_sub, transpose_mul, diagonal_transpose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

def entry (N : ℕ) (g T : ℝ) (x y i j : Site L) :=
  avg g T (ad (hop (N+1) j y) (ad (diagonal pairs) (hop (N+1) x i)))

theorem entry_eq (N : ℕ) (g T : ℝ) (x y i j : Site L) :
    entry N g T x y i j =
      (2*sameSite x y) * four N g T j x x i + (2*sameSite i j) * four N g T x i i y -
      (sameSite x j * four N g T x x y i + sameSite i y * four N g T x j i i) -
      (sameSite i j * four N g T x x x y + sameSite x y * four N g T j i i i) := by
  rw [entry, pair_hop, ad_diff, ad_product, ad_product]
  simp only [bracket_ann, bracket_contact, transpose_smul, transpose_sub, transpose_mul,
    hop_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, avg_sub, avg_smul]
  unfold four
  ring

/-- Before putting in the character, four of the six terms have a minus
sign. Dropping them here gives an upper bound on the unweighted coefficient. -/
theorem entry_upper (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (x y i j : Site L) :
    entry N g T x y i j ≤
      (2*sameSite x y) * four N g T j x x i + (2*sameSite i j) * four N g T x i i y := by
  rw [entry_eq]
  have h₁ := mul_nonneg (same_nonneg x j) (four_nn N g hT x x y i)
  have h₂ := mul_nonneg (same_nonneg i j) (four_nn N g hT x x x y)
  have h₃ := mul_nonneg (same_nonneg x y) (four_nn N g hT j i i i)
  have h₄ := mul_nonneg (same_nonneg i y) (four_nn N g hT x j i i)
  linarith only [h₁, h₂, h₃, h₄]

def coeff (N : ℕ) (g T : ℝ) (x y : Site L) := ∑ i, ∑ j, entry N g T x y i j
def localTerm (N : ℕ) (g T : ℝ) (x : Site L) := ∑ i, ∑ j, four N g T j x x i

theorem coeff_upper (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (x y : Site L) :
    coeff N g T x y ≤ 2 * sameSite x y * localTerm N g T x + 2 * (N:ℝ) * gamma (N+1) g T x y := by
  unfold coeff
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => entry_upper N g hT x y i j) ?_
  have he (i : Site L) : (∑ j, 2 * sameSite i j * four N g T x i i y) =
      2 * four N g T x i i y := by simp [sameSite, mul_ite, ite_mul]
  simp only [sum_add_distrib, he]
  simp only [localTerm, ← mul_sum, contract_four, mul_assoc]
  exact le_rfl

theorem contact_coeff (N : ℕ) (g T : ℝ) (f : Landscape L) :
    contact g T (gain (N+1) f) = ∑ x, ∑ y, f x * f y * coeff N g T x y := by
  rw [contact, gain_T]
  simp only [gain, ad_sum, (ad_scale _ _ _).1, sum_ad, (ad_scale _ _ _).2,
    avg_sum, avg_smul, coeff, entry, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem local_sum (L N : ℕ) (g T : ℝ) :
    (∑ x : Site L, localTerm N g T x) =
      N * (volume L * (N+1:ℕ) * q L (N+1) g T) := by
  unfold localTerm
  rw [sum_comm]
  simp_rw [sum_comm (f := fun x j => four N g T j x x _)]
  simp only [contract_four, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [gamma_rowsum, sum_const, card_univ, nsmul_eq_mul, volume]
  ring

theorem gamma_sum (L N : ℕ) (g T : ℝ) :
    (∑ x : Site L, ∑ y, gamma N g T x y) = volume L * N * q L N g T := by
  simp only [gamma_rowsum, sum_const, card_univ, nsmul_eq_mul, volume]
  ring

/-- The coefficient has no fixed sign after the commutator is expanded.
Adding the zero transfer changes the Fourier weight to 1+cos, which is
nonnegative. The comparison remains valid for self-inverse momenta. -/
theorem contact_compare (N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (p : Site L) :
    contact g T (gain (N+1) (cosinePart p)) + contact g T (gain (N+1) (sinePart p)) +
      contact g T (gain (N+1) (fun _ : Site L => 1)) ≤
      4 * (∑ x : Site L, localTerm N g T x) +
        2 * N * (2 * (∑ x : Site L, ∑ y, gamma (N+1) g T x y) - imbalance (N+1) g T p) := by
  rw [contact_coeff, contact_coeff, contact_coeff, imbalance]
  have he (x : Site L) : 4 * localTerm N g T x =
      ∑ y, 4 * sameSite x y * localTerm N g T x := by simp [sameSite, mul_ite, ite_mul]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hw : 0 ≤ 1 + kernel p x y := by linarith only [(kernel_bounds p x y).1]
  have hk : (1 + kernel p x y) * (2 * sameSite x y * localTerm N g T x) =
      4 * sameSite x y * localTerm N g T x := by
    by_cases h : x = y
    · subst y
      rw [kernel_diag]
      ring
    simp [sameSite, h]
  have hh := mul_le_mul_of_nonneg_left (coeff_upper N g hT x y) hw
  rw [mul_add, hk] at hh
  unfold kernel at hh ⊢
  linarith only [hh]

theorem contact_bound (N : ℕ) {g T : ℝ} (hg : 0 < g) (hT : 0 ≤ T) {p : Site L} (hp : p ≠ 0) :
    contact g T (gain (N+1) (cosinePart p)) + contact g T (gain (N+1) (sinePart p)) ≤
      N * (4 * (volume L * (N+1:ℕ)) + 2 * imbalance (N+1) g T p) := by
  have h := contact_compare N g hT p
  rw [local_sum, gamma_sum] at h
  have hm := mul_le_mul_of_nonneg_left (imbalance_bounds (N+1) g T hp).1 (Nat.cast_nonneg N)
  linarith only [h, hm, constant_contact L (N+1) hg hT]

theorem partners_bounds (L : ℕ) {N : ℕ} (hn : 0 < N) :
    0 ≤ partners L N ∧ partners L N ≤ rho L N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact ⟨div_nonneg (sub_nonneg.mpr h) (volume_pos L).le,
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (volume_pos L).le⟩

/-- The affine dependence on the actual commutator is useful for a sharper
variational estimate. Division of both transfers by V gives the usual modes. -/
theorem transfer_bound {g T : ℝ} (hn : 0 < N) (hg : 0 < g) (hT : 0 ≤ T)
    {p : Site L} (hp : p ≠ 0) :
    moment g T (gain N (cosinePart p)) + moment g T (gain N (sinePart p)) ≤
      volume L * (epsilon p + 2 * g * partners L N) * imbalance N g T p +
      (volume L)^2 * N * (4 * g * partners L N) := by
  cases N with
  | zero => omega
  | succ n =>
    rw [sum_moment]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (contact_bound n hg hT hp) hg.le)).trans_eq ?_
    have hv := volume_pos L
    simp only [partners, Nat.cast_succ, add_sub_cancel_right]
    field_simp
    ring

theorem six_bound {g T : ℝ} (hn : 0 < N) (hg : 0 < g) (hT : 0 ≤ T)
    {p : Site L} (hp : p ≠ 0) :
    moment g T (gain N (cosinePart p)) + moment g T (gain N (sinePart p)) ≤
      (volume L)^2 * N * (epsilon p + 6 * g * partners L N) := by
  have hv := volume_pos L
  have hc := (partners_bounds L hn).1
  have he := epsilon_pos hp
  apply (transfer_bound hn hg hT hp).trans
  have hm := mul_le_mul_of_nonneg_left (imbalance_bounds N g T hp).2
    (show 0 ≤ volume L * (epsilon p + 2 * g * partners L N) by positivity)
  linarith only [hm]

end BH.Response
