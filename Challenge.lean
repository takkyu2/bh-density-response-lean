module

public import Mathlib

/-!
# Low-frequency density response of the canonical three-dimensional Bose–Hubbard gas
The physical side is L+3. All energies and temperatures use hopping units.
The independent theorem slots below are filled in Solution.lean.
-/

@[expose] public section
noncomputable section

open Classical Matrix Filter Topology
open scoped ComplexConjugate

namespace BH

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → ZMod (L + 3)
abbrev Labels (L N : ℕ) := Fin N → Site L
abbrev Fock (L N : ℕ) := Sym (Site L) N
abbrev Op (L N : ℕ) := Matrix (Fock L N) (Fock L N) ℝ
abbrev COp (L N : ℕ) := Matrix (Fock L N) (Fock L N) ℂ

def volume (L : ℕ) : ℝ := Fintype.card (Site L)
def rho (L N : ℕ) : ℝ := N / volume L
def step (L : ℕ) (j : Axis) : Site L := Pi.single j 1

variable {L N : ℕ}

def pack (X : Labels L N) : Fock L N := Sym.ofVector (List.Vector.ofFn X)
def occ (m : Fock L N) (x : Site L) : ℕ := (m : Multiset (Site L)).count x
def copies (m : Fock L N) : ℝ :=
  Fintype.card {X : Labels L N // pack X = m}
def B (L N : ℕ) : Matrix (Labels L N) (Fock L N) ℝ :=
  Matrix.of fun X m => if pack X = m then (Real.sqrt (copies m))⁻¹ else 0

/-- Sum of the N one-particle matrix units |x⟩⟨y|, restricted to symmetric tensors. -/
def hop (N : ℕ) (x y : Site L) : Op L N :=
  (B L N)ᵀ * (∑ i : Fin N, Matrix.of fun X Y : Labels L N =>
    if X i = x ∧ Function.update X i y = Y then (1 : ℝ) else 0) * B L N

def forward (L N : ℕ) (j : Axis) : Op L N :=
  ∑ x : Site L, hop N x (x + step L j)
def dia (L N : ℕ) (j : Axis) : Op L N := forward L N j + (forward L N j)ᵀ

def pairs (m : Fock L N) : ℝ :=
  (∑ x, (occ m x : ℝ) * (occ m x - (1 : ℝ))) / 2

def H (L N : ℕ) (g : ℝ) : Op L N :=
  diagonal (fun m => g * pairs m) - ∑ j, dia L N j

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem H_hermitian (L N : ℕ) (g : ℝ) : (H L N g).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, H, transpose_sub,
    diagonal_transpose, transpose_sum]
  simp only [dia, transpose_add, transpose_transpose, add_comm]

/-- Real orthonormal eigenvectors as columns, suitable at zero twist. -/
def modes (L N : ℕ) (g : ℝ) : Op L N :=
  (H_hermitian L N g).eigenvectorUnitary
def energies (L N : ℕ) (g : ℝ) : Fock L N → ℝ := (H_hermitian L N g).eigenvalues

def factor (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ :=
  if T = 0 then (if ∀ k, E i ≤ E k then 1 else 0) else Real.exp (-E i / T)
def prob (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ := factor E T i / ∑ k, factor E T k

/-- Gibbs state, with the normalized lowest spectral projector at T=0. -/
def state (L N : ℕ) (g T : ℝ) : Op L N :=
  modes L N g * diagonal (prob (energies L N g) T) * (modes L N g)ᵀ

def avg (g T : ℝ) (A : Op L N) : ℝ := (state L N g T * A).trace
def gamma (N : ℕ) (g T : ℝ) (x y : Site L) : ℝ := avg g T (hop N x y)

/-- The constant mode has amplitude 1/√V at every site. -/
def q (L N : ℕ) (g T : ℝ) : ℝ :=
  (∑ x : Site L, ∑ y, gamma N g T x y) / (volume L * N)

/-- Rectangular annihilation matrix from N+1 to N particles. -/
def ann (N : ℕ) (x : Site L) : Matrix (Fock L N) (Fock L (N+1)) ℝ :=
  Matrix.of fun m n => if x ::ₛ m = n then Real.sqrt (occ m x + (1:ℝ)) else 0

def rotate (g : ℝ) (A : Op L N) : Op L N := (modes L N g)ᵀ * A * modes L N g

end BH

namespace BH.Response

variable {L N : ℕ}

/-- Momentum p labels the character exp(2π i p·x/(L+3)). -/
def phase (p x : Site L) : ℂ := ZMod.stdAddChar (p ⬝ᵥ x)

def cosinePart (p x : Site L) : ℝ := (phase p x).re
def sinePart (p x : Site L) : ℝ := (phase p x).im

/-- The nearest-neighbour one-particle dispersion above the minimum. -/
def epsilon (p : Site L) : ℝ := ∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re)

def scale (N : ℕ) (g : ℝ) (p : Site L) : ℝ := epsilon p + 10 * g * rho L N

def cutoff (N : ℕ) (g : ℝ) (p : Site L) : ℝ :=
  4 * Real.sqrt (epsilon p * scale N g p)

/-- The real density observable ∑ₓ f(x) nₓ in the occupation basis. -/
def density (N : ℕ) (f : Site L → ℝ) : Op L N :=
  diagonal fun m => ∑ x, f x * occ m x

/-- Matrix elements of ∑ₓ exp(-2π i p·x/(L+3)) nₓ in the real energy basis. -/
def amplitude (g : ℝ) (p : Site L) (i k : Fock L N) : ℂ :=
  (rotate g (density N (cosinePart p)) i k : ℂ) -
    (rotate g (density N (sinePart p)) i k : ℂ) * Complex.I

/-- Two orientations even at a self-inverse momentum. -/
def intensity (g : ℝ) (p : Site L) (i k : Fock L N) : ℝ :=
  Complex.normSq (amplitude g p i k) + Complex.normSq (amplitude g p k i)

def susceptibility (N : ℕ) (g T : ℝ) (p : Site L) (ω : ℝ) : ℝ :=
  let E := energies L N g
  let w := prob E T
  (∑ i, ∑ k, if 0 < E k - E i ∧ E k - E i ≤ ω then
    (w i - w k) / (E k - E i) * intensity g p i k else 0) / N

def structureFactor (N : ℕ) (g T : ℝ) (p : Site L) (ω : ℝ) : ℝ :=
  let E := energies L N g
  let w := prob E T
  (∑ i, ∑ k, if 0 < E k - E i ∧ E k - E i ≤ ω then
    w i * intensity g p i k else 0) / N

def partners (L N : ℕ) : ℝ := ((N:ℝ)-1) / volume L

def densityMatrix (p : Site L) (U : COp L N) : COp L N :=
  Uᴴ * diagonal (fun m => ∑ x, conj (phase p x) * (occ m x : ℂ)) * U

def channel (T ω : ℝ) (E : Fock L N → ℝ) (C : COp L N)
    (b : ℝ → ℝ → ℝ → ℝ) :=
  let w := prob E T
  (∑ i, ∑ k, if 0 < E k - E i ∧ E k - E i ≤ ω then
    b (w i) (w k) (E k - E i) * Complex.normSq (C i k) else 0) / N

theorem full_sector (L N : ℕ) :
    Fintype.card (Site L) = (L+3)^3 ∧ Fintype.card (Fock L N) = ((L+3)^3 + N - 1).choose N ∧
    (∀ m : Fock L N, (∑ x, occ m x) = N) ∧ (∀ x : Site L, ∃ m : Fock L N, occ m x = N) ∧
    (B L N)ᵀ * B L N = 1 ∧
    (∀ f : Labels L N → ℝ, (∃ v, B L N *ᵥ v = f) ↔ ∀ σ : Equiv.Perm (Fin N), ∀ X, f (X ∘ σ) = f X) ∧
    (∀ x : Site L, hop N x x = diagonal (fun m => (occ m x : ℝ))) ∧
    (∀ x y : Site L, (ann N x)ᵀ * ann N y = hop (N+1) x y) ∧
    ∀ (x y : Site L) (m : Fock L N), hop (N+1) x y (x ::ₛ m) (y ::ₛ m) =
      Real.sqrt ((occ m x + (1:ℝ)) * (occ m y + (1:ℝ))) := by sorry

theorem physical_model (L N : ℕ) (t U : ℝ) (ht : 0 < t) :
    ((B L N).map Complex.ofReal)ᴴ * (B L N).map Complex.ofReal = 1 ∧
    (∀ f : Labels L N → ℂ, (∃ v, (B L N).map Complex.ofReal *ᵥ v = f) ↔
      ∀ (σ : Equiv.Perm (Fin N)) X, f (X ∘ σ) = f X) ∧
    (∀ (x y : Site L) (j k : Axis), (x = y ∧ x + step L j = y + step L k ∨
      x = y + step L k ∧ x + step L j = y) ↔ x = y ∧ j = k) ∧
    t • H L N (U/t) = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U/2 * ∑ x, (occ m x : ℝ) * (occ m x - 1)) := by sorry

theorem canonical_state (L N : ℕ) (g T : ℝ) :
    (modes L N g)ᵀ * modes L N g = 1 ∧
    (modes L N g)ᵀ * H L N g * modes L N g = diagonal (energies L N g) ∧
    (∃! i, ∀ k, energies L N g i ≤ energies L N g k) ∧
    (∑ i, prob (energies L N g) T i) = 1 ∧ (state L N g T).PosSemidef ∧ (state L N g T).trace = 1 ∧
    (0 < T → state L N g T =
      let R := NormedSpace.exp ((-T⁻¹) • H L N g)
      R.trace⁻¹ • R) := by sorry

theorem density_mode (L N : ℕ) (g : ℝ) (p : Site L) (i k : Fock L N) :
    epsilon p = (∑ j, 2 * (1 - Real.cos (2 * Real.pi * ((p j).val / ((L+3:ℕ) : ℝ))))) ∧
    (p ≠ 0 → 0 < epsilon p) ∧
    amplitude g p i k = (∑ m, (modes L N g m i : ℂ) *
      ((∑ x, conj (phase p x) * (occ m x : ℂ)) * (modes L N g m k : ℂ))) ∧
    intensity g p i k = 2 * Complex.normSq (amplitude g p i k) ∧
    (-p = p → (amplitude g p i k).im = 0 ∧ intensity g p i k = 2 * (amplitude g p i k).re ^ 2) := by sorry

theorem sum_rule (L N : ℕ) (g T : ℝ) (p : Site L) :
    let E := energies L N g
    let w := prob E T
    (∑ i, ∑ k, if 0 < E k - E i then (w i - w k) * (E k - E i) * intensity g p i k else 0) =
      (∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re) * avg g T (dia L N j)) ∧
    (∑ j, 2 * (1 - (ZMod.stdAddChar (p j)).re) * avg g T (dia L N j)) ≤ 2*N*epsilon p ∧
    (∀ ω : ℝ, 0 < T → T * susceptibility N g T p ω ≤ structureFactor N g T p ω) := by sorry

theorem basis_independence (L N : ℕ) (g T : ℝ) (p : Site L) (E : Fock L N → ℝ) (U : COp L N)
    (hu : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ)))
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    let C := densityMatrix p U
    let F := energies L N g
    (∑ i, ∑ k, f (E i) (E k) (prob E T i) (prob E T k) * Complex.normSq (C i k)) =
    ∑ i, ∑ k, f (F i) (F k) (prob F T i) (prob F T k) * Complex.normSq (amplitude g p i k) := by sorry

theorem general_response (L N : ℕ) (g T ω : ℝ) (p : Site L) (hn : 0 < N) (hg : 0 < g)
    (hT : 0 ≤ T) (hp : p ≠ 0) (hω : 0 < ω) :
    let a := (∑ x, ∑ y, (1 - (phase p (x-y)).re) * gamma N g T x y) / (volume L * N)
    0 < a ∧ a^2 / (a * (epsilon p + 2 * (g * partners L N)) + 4 * (g * partners L N)) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω := by sorry

theorem contact_and_order (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) :
    volume L * (2 * avg g T (diagonal (@pairs L N))) ≤ (1+8*g) * ((N:ℝ)-1) * N ∧
    83/100 ≤ q L N g T := by sorry

theorem density_response (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    3 / (10 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) := by sorry

theorem positive_frequency (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 < T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    3 * T / (10 * scale N g p) ≤ structureFactor N g T p (cutoff N g p) := by sorry

theorem sharpened (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0) :
    239 / (200 * scale N g p) ≤ susceptibility N g T p (cutoff N g p) ∧
    (0 < T → 239 * T / (200 * scale N g p) ≤ structureFactor N g T p (cutoff N g p)) := by sorry

theorem single_channel (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18)
    (p : Site L) (hp : p ≠ 0) (E : Fock L N → ℝ) (U : COp L N) (hv : Uᴴ * U = 1)
    (hd : Uᴴ * (H L N g).map Complex.ofReal * U = diagonal (fun i => (E i : ℂ))) :
    let C := densityMatrix p U
    let ω := cutoff N g p
    239 / (400 * scale N g p) ≤ channel T ω E C (fun a b d => (a-b)/d) ∧
    (0 < T → 239 * T / (400 * scale N g p) ≤ channel T ω E C (fun a _ _ => a)) := by sorry

theorem arbitrary_window (L N : ℕ) (g T : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (hT : 0 ≤ T) (hu : T ≤ g*rho L N/2^18) (p : Site L) (hp : p ≠ 0)
    (ω : ℝ) (hω : 0 < ω) :
    (33/50)^2 / (33/100 * epsilon p + (3+4*g) * g * partners L N) -
      2*epsilon p / ω^2 ≤ susceptibility N g T p ω ∧
    (Real.sqrt (2 * epsilon p * scale N g p) ≤ ω →
      8 / (25 * scale N g p) < susceptibility N g T p ω ∧
      (0 < T → 8*T / (25 * scale N g p) < structureFactor N g T p ω)) := by sorry

theorem ground_excitation (L N : ℕ) (g : ℝ) (hn : 0 < N) (hr : rho L N ≤ 2) (hg : 0 < g)
    (hs : g ≤ 1/2^26) (p : Site L) (hp : p ≠ 0) :
    ∃ i k : Fock L N, (∀ j, energies L N g i ≤ energies L N g j) ∧
      0 < energies L N g k - energies L N g i ∧
      energies L N g k - energies L N g i ≤ Real.sqrt (50/33 * epsilon p * scale N g p) ∧
      0 < Complex.normSq (amplitude g p i k) := by sorry

theorem infrared_response (g T r : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (hT : 0 ≤ T) (hw : T ≤ g*r/2^18)
    (p : (L : ℕ) → Site L) (hp : ∀ L, p L ≠ 0)
    (he : Tendsto (fun L => epsilon (p L)) atTop (𝓝 0)) :
    let n := fun L => ⌈r * volume L⌉₊
    let ω := fun L => cutoff (n L) g (p L)
    Tendsto (fun L => rho L (n L)) atTop (𝓝 r) ∧ Tendsto ω atTop (𝓝 0) ∧
      ∀ c : ℝ, c < (33/50)^2 / ((3+4*g)*g*r) - 1 / (80*g*r) → ∀ᶠ L in atTop,
        c < susceptibility (n L) g T (p L) (ω L) ∧
        (0 < T → T*c < structureFactor (n L) g T (p L) (ω L)) := by sorry

theorem fundamental (g r : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26)
    (hr : 0 < r) (hu : r ≤ 2) (j : ℕ → Axis) (δ : ℝ) (hδ : 0 < δ) :
    let n := fun L => ⌈r * volume L⌉₊
    let p := fun L => step L (j L)
    (∀ L, p L ≠ 0) ∧ Tendsto (fun L => epsilon (p L)) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, ∃ i k : Fock L (n L), (∀ a, energies L (n L) g i ≤ energies L (n L) g a) ∧
      0 < energies L (n L) g k - energies L (n L) g i ∧
      energies L (n L) g k - energies L (n L) g i < δ ∧
      0 < Complex.normSq (amplitude g (p L) i k) := by sorry

theorem unit_filling (L : ℕ) (j : Axis) (g : ℝ) (hg : 0 < g) (hs : g ≤ 1/2^26) :
    let n := (L+3)^3
    let p := step L j
    let T := g/2^18
    let s := 2 * Real.pi / ((L:ℝ)+3)
    rho L n = 1 ∧ p ≠ 0 ∧ 0 < T ∧ 0 < cutoff n g p ∧
    cutoff n g p ≤ 4 * |s| * Real.sqrt (s^2 + 10*g) ∧
    239 * T / (200 * scale n g p) ≤ structureFactor n g T p (cutoff n g p) := by sorry

end BH.Response
