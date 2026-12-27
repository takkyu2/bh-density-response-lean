module

public import BH.Consequences

/-!
# Independence of weighted transition sums from the complex eigenbasis
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

section SpectralBlocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U V R H₀ : Matrix ι ι ℂ} {E F : ι → ℝ}

theorem overlap_support (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : Uᴴ * H₀ * U = diagonal (fun i => (E i : ℂ)))
    (hf : Vᴴ * H₀ * V = diagonal (fun i => (F i : ℂ)))
    (i k : ι) (h : (Uᴴ * V) i k ≠ 0) : E i = F k := by
  have ha : diagonal (fun i => (E i : ℂ)) * (Uᴴ * V) =
      (Uᴴ * V) * diagonal (fun i => (F i : ℂ)) := by
    rw [← he, ← hf]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc V Vᴴ,
      mul_eq_one_comm.mp hu, mul_eq_one_comm.mp hv, one_mul]
  have hb := congrArg (fun A => A i k) ha
  simp only [diagonal_mul, mul_diagonal] at hb
  rw [mul_comm _ (F k : ℂ)] at hb
  exact Complex.ofReal_injective (mul_right_cancel₀ h hb)

theorem row_witness (hr : Rᴴ * R = 1) (i : ι) : ∃ k, R i k ≠ 0 := by
  by_contra! h
  have he := congrArg (fun A : Matrix ι ι ℂ => A i i) (mul_eq_one_comm.mp hr)
  simp [Matrix.mul_apply, h] at he

theorem spectral_sum_eq (hr : Rᴴ * R = 1) (a b : ι → ℝ)
    (hab : ∀ i k, R i k ≠ 0 → a i = b k) : ∑ i, a i = ∑ k, b k := by
  have he : diagonal (fun i => (a i : ℂ)) * R = R * diagonal (fun i => (b i : ℂ)) := by
    ext i k : 1
    rw [diagonal_mul, mul_diagonal]
    by_cases h : R i k = 0
    · rw [h, zero_mul, mul_zero]
    rw [hab i k h, mul_comm]
  have ht := congrArg (fun A : Matrix ι ι ℂ => (A * Rᴴ).trace) he
  rw [Matrix.mul_assoc, mul_eq_one_comm.mp hr, mul_one, trace_mul_cycle R, hr, one_mul,
    trace_diagonal, trace_diagonal] at ht
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum] using ht)

theorem overlap_prob (hr : Rᴴ * R = 1) (T : ℝ) (h : ∀ i k, R i k ≠ 0 → E i = F k)
    (i k : ι) (hne : R i k ≠ 0) : prob E T i = prob F T k := by
  have hf (a b : ι) (hab : R a b ≠ 0) : factor E T a = factor F T b := by
    have he : (∀ x, E a ≤ E x) ↔ ∀ y, F b ≤ F y := by
      constructor
      · intro hh y
        obtain ⟨x, hx⟩ := row_witness (R := Rᴴ)
          (by rw [conjTranspose_conjTranspose, mul_eq_one_comm.mp hr]) y
        have hx' : R x y ≠ 0 := by simpa using hx
        rw [← h a b hab, ← h x y hx']
        exact hh x
      intro hh x
      obtain ⟨y, hy⟩ := row_witness hr x
      rw [h a b hab, h x y hy]
      exact hh y
    simp only [factor, he]
    rw [h a b hab]
  rw [prob, prob, hf i k hne, spectral_sum_eq hr _ _ hf]

/-- The multiplier may be discontinuous, and is unrestricted on the diagonal. -/
def reweight (f : ι → ι → ℝ) (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i k => (f i k : ℂ) * C i k

omit [DecidableEq ι] in
theorem reweight_conj (A : Matrix ι ι ℂ) (f f' : ι → ι → ℝ)
    (hf : ∀ i k a b, R i a ≠ 0 → R k b ≠ 0 → f i k = f' a b) :
    reweight f' (Rᴴ * A * R) = Rᴴ * reweight f A * R := by
  ext a b : 1
  simp only [reweight, of_apply, Matrix.mul_apply, sum_mul, mul_sum, conjTranspose_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  by_cases ha : R i a = 0
  · simp [ha]
  by_cases hb : R k b = 0
  · simp [hb]
  rw [hf i k a b ha hb]
  ring

omit [DecidableEq ι] in
theorem trace_reweight (f : ι → ι → ℝ) (A : Matrix ι ι ℂ) :
    (reweight f A * Aᴴ).trace.re = ∑ i, ∑ k, f i k * Complex.normSq (A i k) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum, reweight, of_apply,
    conjTranspose_apply, Complex.star_def, mul_assoc, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem transition_sum_eq (hr : Rᴴ * R = 1) (A : Matrix ι ι ℂ) (f f' : ι → ι → ℝ)
    (hf : ∀ i k a b, R i a ≠ 0 → R k b ≠ 0 → f i k = f' a b) :
    (∑ i, ∑ k, f' i k * Complex.normSq ((Rᴴ * A * R) i k)) =
    ∑ i, ∑ k, f i k * Complex.normSq (A i k) := by
  rw [← trace_reweight, ← trace_reweight, reweight_conj A f f' hf,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R Rᴴ, mul_eq_one_comm.mp hr, one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc R Rᴴ,
    mul_eq_one_comm.mp hr, one_mul]

theorem spectral_weight (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : Uᴴ * H₀ * U = diagonal (fun i => (E i : ℂ)))
    (hf : Vᴴ * H₀ * V = diagonal (fun i => (F i : ℂ)))
    (D : Matrix ι ι ℂ) (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (∑ i, ∑ k, f (F i) (F k) (prob F T i) (prob F T k) * Complex.normSq ((Vᴴ * D * V) i k)) =
    ∑ i, ∑ k, f (E i) (E k) (prob E T i) (prob E T k) * Complex.normSq ((Uᴴ * D * U) i k) := by
  have hr : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ,
      mul_eq_one_comm.mp hu, one_mul, hv]
  have hd : Vᴴ * D * V = (Uᴴ * V)ᴴ * (Uᴴ * D * U) * (Uᴴ * V) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hu, one_mul]
  rw [hd]
  apply transition_sum_eq hr (Uᴴ * D * U)
    (fun i k => f (E i) (E k) (prob E T i) (prob E T k))
    (fun i k => f (F i) (F k) (prob F T i) (prob F T k))
  intro i k a b ha hb
  have hs := overlap_support hu hv he hf
  have hw := overlap_prob hr T hs
  rw [hs i a ha, hs k b hb, hw i a ha, hw k b hb]

end SpectralBlocks

/-- Any complex diagonalization, with arbitrary ordering of the eigenvalues.
The equality holds separately for a single matrix element orientation. -/
theorem complex_weight (g T : ℝ) (p : Site L) (E : Fock L N → ℝ) (U : COp L N)
    (hu : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ)))
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    let D := diagonal fun m : Fock L N => ∑ x, conj (phase p x) * (occ m x : ℂ)
    let C := Uᴴ * D * U
    let F := energies L N g
    (∑ i, ∑ k, f (E i) (E k) (prob E T i) (prob E T k) * Complex.normSq (C i k)) =
    ∑ i, ∑ k, f (F i) (F k) (prob F T i) (prob F T k) * Complex.normSq (amplitude g p i k) := by
  intro D C F
  let V := complexify (modes L N g)
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [complexify_star, ← complexify_mul, modes_left, complexify_one]
  have he : Vᴴ * complexify (H L N g) * V = diagonal (fun i => (F i : ℂ)) := by
    unfold V
    rw [complexify_star, ← complexify_mul, ← complexify_mul, diag_H]
    ext i k : 1
    by_cases h : i = k <;> simp [complexify, F, h]
  refine (spectral_weight hv hu he hd D T f).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [amplitude_formula, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [D, V, diagonal_mul, conjTranspose_apply, complexify, map_apply, Complex.star_def,
    Complex.conj_ofReal]


end BH.Response
