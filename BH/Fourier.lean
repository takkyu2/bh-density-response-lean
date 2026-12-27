module

public import BH.ResponseModel

/-!
# Characters, orthogonality and exact nearest-neighbour differences
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

theorem phase_add (p x y : Site L) : phase p (x+y) = phase p x * phase p y := by
  rw [phase, dotProduct_add, AddChar.map_add_eq_mul]
  rfl

theorem phase_step (p : Site L) (j : Axis) : phase p (step L j) = ZMod.stdAddChar (p j) := by
  simp [phase, step, dotProduct_single]

theorem phase_one (p : Site L) : phase p 0 = 1 := by
  rw [phase, dotProduct_zero, AddChar.map_zero_eq_one]

theorem phase_unit (p x : Site L) : Complex.normSq (phase p x) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]

theorem phase_sub (p x y : Site L) : phase p (x-y) = phase p x * conj (phase p y) := by
  have he := phase_add p (x-y) y
  rw [sub_add_cancel] at he
  calc
    _ = phase p (x-y) * (phase p y * conj (phase p y)) := by
      rw [Complex.mul_conj, phase_unit, Complex.ofReal_one, mul_one]
    _ = _ := by rw [← mul_assoc, ← he]

theorem phase_distinct {p : Site L} (hp : p ≠ 0) : ∃ j, phase p (step L j) ≠ 1 := by
  by_contra! h
  apply hp
  ext j
  apply ZMod.injective_stdAddChar
  rw [Pi.zero_apply, AddChar.map_zero_eq_one, ← phase_step, h]

theorem phase_sum {p : Site L} (hp : p ≠ 0) : ∑ x, phase p x = 0 := by
  obtain ⟨j,hj⟩ := phase_distinct hp
  have h : ∑ x, phase p x * phase p (step L j) = ∑ x, phase p x := by
    simp_rw [← phase_add]
    exact Fintype.sum_equiv (Equiv.addRight (step L j)) _ _ fun _ => rfl
  rw [← sum_mul] at h
  exact (mul_eq_zero.mp (show (∑ x, phase p x) * (phase p (step L j) - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hj)

theorem parts_sum {p : Site L} (hp : p ≠ 0) :
    (∑ x, cosinePart p x) = 0 ∧ (∑ x, sinePart p x) = 0 := by
  simp only [cosinePart, sinePart, ← Complex.re_sum, ← Complex.im_sum, phase_sum hp,
    Complex.zero_re, Complex.zero_im, and_self]

theorem parts_unit (p x : Site L) :
    cosinePart p x * cosinePart p x + sinePart p x * sinePart p x = 1 := by
  simpa only [Complex.normSq_apply, cosinePart, sinePart] using phase_unit p x

def kernel (p x y : Site L) := cosinePart p x * cosinePart p y + sinePart p x * sinePart p y

theorem kernel_bounds (p x y : Site L) : -1 ≤ kernel p x y ∧ kernel p x y ≤ 1 := by
  unfold kernel
  constructor
  · linarith only [parts_unit p x, parts_unit p y, sq_nonneg (cosinePart p x + cosinePart p y),
      sq_nonneg (sinePart p x + sinePart p y)]
  · linarith only [parts_unit p x, parts_unit p y, sq_nonneg (cosinePart p x - cosinePart p y),
      sq_nonneg (sinePart p x - sinePart p y)]

theorem kernel_diag (p x : Site L) : kernel p x x = 1 := parts_unit p x

theorem kernel_row {p : Site L} (hp : p ≠ 0) (x : Site L) : ∑ y, kernel p x y = 0 := by
  simp only [kernel, sum_add_distrib, ← mul_sum, (parts_sum hp).1, (parts_sum hp).2,
    mul_zero, add_zero]

def cost (p : Site L) (j : Axis) := 2 * (1 - (ZMod.stdAddChar (p j)).re)

theorem cost_trig (p : Site L) (j : Axis) :
    cost p j = 2 * (1 - Real.cos (2 * Real.pi * ((p j).val / ((L+3:ℕ) : ℝ)))) := by
  rw [cost, ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]

theorem edge_cost (p x : Site L) (j : Axis) :
    (cosinePart p x - cosinePart p (x+step L j))^2 +
    (sinePart p x - sinePart p (x+step L j))^2 = cost p j := by
  have he := congrArg Complex.re (phase_sub p (x+step L j) x)
  rw [add_sub_cancel_left, phase_step, Complex.mul_re, Complex.conj_re, Complex.conj_im] at he
  have hx := parts_unit p x
  have hy := parts_unit p (x+step L j)
  unfold cosinePart sinePart at hx hy ⊢
  unfold cost
  linarith only [hx, hy, he]

theorem cost_nonneg (p : Site L) (j : Axis) : 0 ≤ cost p j := by
  rw [← edge_cost p 0 j]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem epsilon_pos {p : Site L} (hp : p ≠ 0) : 0 < epsilon p := by
  obtain ⟨j,hj⟩ := phase_distinct hp
  refine sum_pos' (fun j _ => cost_nonneg p j) ⟨j, mem_univ j, ?_⟩
  apply lt_of_le_of_ne (cost_nonneg p j)
  intro hz
  rw [← edge_cost p 0 j, zero_add] at hz
  apply hj
  rw [← phase_one p]
  exact Complex.ext (by
    change cosinePart _ _ = cosinePart _ _
    nlinarith only [hz, sq_nonneg (sinePart p 0 - sinePart p (step L j))]) (by
    change sinePart _ _ = sinePart _ _
    nlinarith only [hz, sq_nonneg (cosinePart p 0 - cosinePart p (step L j))])

theorem parts_shift (p x : Site L) (j : Axis) :
    cosinePart p (x+step L j) + cosinePart p (x-step L j) =
      (2 - cost p j) * cosinePart p x ∧
    sinePart p (x+step L j) + sinePart p (x-step L j) =
      (2 - cost p j) * sinePart p x := by
  simp only [cosinePart, sinePart, phase_add, phase_sub, phase_step, cost, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

end BH.Response
