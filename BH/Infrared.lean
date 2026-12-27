module

public import BH.Interpretation

/-!
# Fixed density and temperature along nonzero momenta with vanishing dispersion
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset
open scoped ComplexConjugate

namespace BH.Response

variable {L N : ℕ}

open Filter Topology

-- Adapted from cubic-bose-hubbard-bec-lean (BH/Observables.lean); see docs/Reuse.md.
/-- The ceiling keeps the actual density above the target even at the upper
temperature endpoint, and never exceeds the maximum allowed density. -/
theorem canonical_rounding {r : ℝ} (hr : 0 < r) (hu : r ≤ 2) :
    let n := fun L => ⌈r * volume L⌉₊
    (∀ L, 0 < n L ∧ r ≤ rho L (n L) ∧ rho L (n L) ≤ 2) ∧
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) := by
  intro n
  have hl (L : ℕ) : r ≤ rho L (n L) :=
    (le_div_iff₀ (volume_pos L)).mpr (Nat.le_ceil _)
  constructor
  · intro L
    have hp := volume_pos L
    refine ⟨Nat.ceil_pos.mpr (mul_pos hr hp),hl L,(div_le_iff₀ hp).mpr ?_⟩
    have hc : n L ≤ 2 * Fintype.card (Site L) :=
      Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_right hu hp.le)
    unfold volume
    exact_mod_cast hc
  have hv : Tendsto volume atTop atTop := by
    rw [show volume = fun L : ℕ => ((L:ℝ)+3)^3 from funext volume_eq]
    exact (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have he := (tendsto_inv_atTop_zero.comp hv).const_add r
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hl fun L => ?_
  have hp := volume_pos L
  apply (div_le_iff₀ hp).mpr
  simp only [Function.comp_apply,add_mul,inv_mul_cancel₀ hp.ne']
  exact (Nat.ceil_lt_add_one (mul_pos hr hp).le).le


theorem fundamental_limit (j : ℕ → Axis) :
    Tendsto (fun L => epsilon (step L (j L))) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℕ => 2 * Real.pi / ((L:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simp_rw [step_dispersion]
  have he := ((tendsto_const_nhds (x := (1:ℝ))).sub ((Real.continuous_cos.tendsto 0).comp ht)).const_mul 2
  simpa [Function.comp_def] using he

def infraredFloor (g r e : ℝ) :=
  (33/50)^2 / (33/100*e + (3+4*g)*g*r) - 1 / (8*(e + 10*g*r))

theorem floor_bound {g T : ℝ} (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) {p : Site L} (hp : p ≠ 0) :
    infraredFloor g (rho L N) (epsilon p) ≤ susceptibility N g T p (cutoff N g p) := by
  apply le_trans _ (optimized hn hr hg hs hT hu hp (cutoff_pos hn hg hp))
  have he := epsilon_pos hp
  have hh := scale_pos p hn hg
  have hc := (partners_bounds L hn).1
  rw [cutoff_sq hn hg hp, infraredFloor]
  refine sub_le_sub ?_ (le_of_eq ?_)
  · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (partners_bounds L hn).2 (by positivity))
  change 2 * epsilon p / (16 * (epsilon p * scale N g p)) = 1 / (8 * scale N g p)
  field_simp
  norm_num

theorem floor_limit {g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    {a e : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun L => infraredFloor g (a L) (e L)) atTop (𝓝 ((33/50)^2 / ((3+4*g)*g*r) - 1 / (80*g*r))) := by
  have hf : Tendsto (fun L => infraredFloor g (a L) (e L)) atTop
      (𝓝 (infraredFloor g r 0)) :=
    (tendsto_const_nhds.div ((he.const_mul _).add (ha.const_mul _))
      (by positivity : 33/100*(0:ℝ) + (3+4*g)*g*r ≠ 0)).sub
      (tendsto_const_nhds.div ((he.add (ha.const_mul _)).const_mul _)
        (by positivity : 8*((0:ℝ) + 10*g*r) ≠ 0))
  rwa [show infraredFloor g r 0 = (33/50)^2 / ((3+4*g)*g*r) - 1 / (80*g*r) by
    unfold infraredFloor
    field_simp
    ring] at hf

/-- Eventual strict lower bounds avoid assuming that either spectral
observable has a finite limit. T is held fixed including at the upper endpoint. -/
theorem shrinking_window {g T r : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (hT : 0 ≤ T) (hw : T ≤ g*r/2^18)
    (p : (L : ℕ) → Site L) (hp : ∀ L, p L ≠ 0)
    (he : Tendsto (fun L => epsilon (p L)) atTop (𝓝 0)) :
    let n := fun L => ⌈r * volume L⌉₊
    let ω := fun L => cutoff (n L) g (p L)
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) ∧ Tendsto ω atTop (𝓝 0) ∧
      ∀ c : ℝ, c < (33/50)^2 / ((3+4*g)*g*r) - 1 / (80*g*r) → ∀ᶠ L in atTop,
        c < susceptibility (n L) g T (p L) (ω L) ∧
        (0 < T → T*c < structureFactor (n L) g T (p L) (ω L)) := by
  intro n ω
  obtain ⟨h, hv⟩ := canonical_rounding hr hu
  refine ⟨hv, ?_, ?_⟩
  · have ho := (he.mul (he.add (hv.const_mul (10*g)))).sqrt.const_mul 4
    simpa only [ω, n, cutoff, scale, zero_mul, Real.sqrt_zero, mul_zero] using ho
  intro c hc
  filter_upwards [(floor_limit hg hr hv he).eventually (lt_mem_nhds hc)] with L hL
  have ht : T ≤ g * rho L (n L) / 2^18 := hw.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h L).2.1 hg.le) (by positivity))
  have hχ : c < susceptibility (n L) g T (p L) (ω L) := lt_of_lt_of_le hL
    (floor_bound (h L).1 (h L).2.2 hg hs hT ht (hp L))
  exact ⟨hχ, fun ht' => (mul_lt_mul_of_pos_left hχ ht').trans_le
    (fluctuation _ g ht' _ _)⟩

theorem soft_ground_transition {g r : ℝ} (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (p : (L : ℕ) → Site L) (hp : ∀ L, p L ≠ 0)
    (he : Tendsto (fun L => epsilon (p L)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    let n := fun L => ⌈r * volume L⌉₊
    ∀ᶠ L in atTop, ∃ i k : Fock L (n L), (∀ j, energies L (n L) g i ≤ energies L (n L) g j) ∧
      0 < energies L (n L) g k - energies L (n L) g i ∧
      energies L (n L) g k - energies L (n L) g i < δ ∧
      0 < Complex.normSq (amplitude g (p L) i k) := by
  intro n
  have hw := (shrinking_window hg hs hr hu (le_refl 0) (by positivity) p hp he).2.1
  have h := (canonical_rounding hr hu).1
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with L hL
  obtain ⟨i,k,hi,hk,hw',ha⟩ := ground_pair (h L).1 (h L).2.2 hg hs (hp L)
  exact ⟨i,k,hi,hk,hw'.trans_lt hL,ha⟩

end BH.Response
