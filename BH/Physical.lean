module

public import BH.Channels

/-!
# Complex permutation symmetry and the first reciprocal lattice shell
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

-- Complex orbit lemmas adapted from cubic-bose-hubbard-bec-lean (BH/Observables.lean); see docs/Reuse.md.
theorem symmetric_isometry (L N : ℕ) :
    ((B L N).map Complex.ofReal)ᴴ * (B L N).map Complex.ofReal = 1 := by
  have he : ((B L N).map Complex.ofReal)ᴴ = (B L N)ᵀ.map Complex.ofReal := by
    ext
    simp
  rw [he]
  change ((B L N)ᵀ.map Complex.ofRealHom) * (B L N).map Complex.ofRealHom = _
  rw [← Matrix.map_mul,B_isometry,Matrix.map_one _ (map_zero _) (map_one _)]

theorem complex_orbit (v : Fock L N → ℂ) (X : Labels L N) :
    ((B L N).map Complex.ofReal *ᵥ v) X =
      v (pack X) / ↑(Real.sqrt (copies (pack X))) := by
  simp [Matrix.mulVec,dotProduct,B,apply_ite Complex.ofReal,div_eq_mul_inv,mul_comm]

theorem complex_symmetric (f : Labels L N → ℂ) :
    (∃ v, (B L N).map Complex.ofReal *ᵥ v = f) ↔
    ∀ (σ : Equiv.Perm (Fin N)) X, f (X ∘ σ) = f X := by
  constructor
  · rintro ⟨v,rfl⟩ σ X
    rw [complex_orbit,complex_orbit,pack_perm]
  intro hs
  choose r hr using pack_surjective L N
  refine ⟨fun m => f (r m) * ↑(Real.sqrt (copies m)),?_⟩
  funext X
  obtain ⟨σ,hσ⟩ := (pack_eq_iff X (r (pack X))).mp (hr _).symm
  rw [complex_orbit,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (copies_pos _)).ne'),hσ,hs]

theorem unit_thermal (L : ℕ) (j : Axis) {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26) :
    let n := (L+3)^3
    let p := step L j
    let T := g/2^18
    let s := 2 * Real.pi / ((L:ℝ)+3)
    rho L n = 1 ∧ p ≠ 0 ∧ 0 < T ∧ 0 < cutoff n g p ∧
    cutoff n g p ≤ 4 * |s| * Real.sqrt (s^2 + 10*g) ∧
    239 * T / (200 * scale n g p) ≤ structureFactor n g T p (cutoff n g p) := by
  intro n p T s
  have hn : 0 < n := by unfold n; positivity
  have hp := step_ne_zero L j
  have ht : 0 < T := by unfold T; positivity
  have hr : rho L n = 1 := by
    rw [rho, volume, card_site, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨hr, hp, ht, cutoff_pos hn hg hp, ?_, strong_structure hn (by rw [hr]; norm_num)
    hg hs ht (by rw [hr, mul_one]) hp⟩
  have hc := cutoff_le hn hg (step_upper L j)
  rwa [hr, mul_one] at hc


end BH.Response
