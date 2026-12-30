import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.Cosmo
open Real
open scoped InnerProductSpace

/-!
# Linear cosmological mode chronometry: reparameterized ODE and Heisenberg Gram floor

For a canonical mode `(q, p)` with positive geometric inertia `M(η)` and
frequency squared `Ω(η)` (e.g., `M(t) = t` in polarized vacuum `T³` Gowdy
gravity, or `M(η) = a(η)²` in 3+1D flat FLRW cosmology), evolving under an
arbitrary unknown nonlinear `C²` clock `u ↦ η(u)` with `v = η'(u) ≠ 0`, any
linear Hilbert-space trajectory `F(u) = g • q(η(u))` (covering pure states,
centered states, translation-invariant cosine/sine pairs, and mixed-state
purifications) satisfies

  `F''(u) = (n - μ) • F'(u) + (-(v² * Ω)) • F(u)`,

where `n = v'/v` and `μ = (M ∘ η)' / (M ∘ η)`. Its 2×2 real symmetric Gram
matrix is strictly positive-definite on every nonzero quantum state because
the Heisenberg/Robertson–Schrödinger commutator supplies an explicit positive
determinant floor `gramDet F F' ≥ (Im ⟪F, F'⟫)²`.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hamilton's canonical equations `q' = p / M` and `p' = -M Ω q` yield the
second-order damped wave equation `q'' = -(M'/M) q' - Ω q` in conformal or
areal time `η`. -/
theorem canonical_second_order
    {M : ℝ → ℝ} {q p : ℝ → E} {z dM Ω : ℝ}
    (hM0 : M z ≠ 0) (hM : HasDerivAt M dM z)
    (hp : HasDerivAt p ((-(M z * Ω) : ℝ) • q z) z) :
    HasDerivAt (fun w => (M w)⁻¹ • p w)
      ((-(dM / M z) : ℝ) • ((M z)⁻¹ • p z) + (-Ω : ℝ) • q z) z := by
  have hinv : HasDerivAt (fun w => (M w)⁻¹) (-dM / (M z)^2) z := hM.inv hM0
  convert hinv.smul hp using 1
  rw [add_comm]
  simp only [smul_smul]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

/-- Reparameterizing `q'' = -(M'/M) q' - Ω q` by an unknown nonlinear clock
`u ↦ η(u)` with `η'(u) = v ≠ 0`, `η''(u) = dv`, chart acceleration
`n = dv / v`, and signed inertia rate `μ = v * (dM / M)` gives the exact
second-order linear ODE in the observer's mark `u`. -/
theorem reparam_ode
    {η η' : ℝ → ℝ} {q q' : ℝ → E} {u v dv Mval dM Ω : ℝ}
    (hv : v ≠ 0) (hM0 : Mval ≠ 0)
    (hη : HasDerivAt η v u) (hηu : η' u = v) (hη' : HasDerivAt η' dv u)
    (hq' : HasDerivAt q' ((-(dM / Mval) : ℝ) • q' (η u) + (-Ω : ℝ) • q (η u)) (η u)) :
    HasDerivAt (fun x => η' x • q' (η x))
      (((dv / v - v * (dM / Mval)) : ℝ) • (η' u • q' (η u)) +
        (-(v^2 * Ω) : ℝ) • q (η u)) u := by
  have hcomp : HasDerivAt (fun x => q' (η x))
      (v • ((-(dM / Mval) : ℝ) • q' (η u) + (-Ω : ℝ) • q (η u))) u :=
    hq'.scomp u hη
  convert hη'.smul hcomp using 1
  simp only [hηu, smul_add, smul_smul]
  rw [add_right_comm, ← add_smul]
  congr 1
  · congr 1; field_simp; ring
  · congr 1; ring

/-- First derivative of the reparameterized trajectory `F(x) = q(η(x))`. -/
theorem reparam_first_deriv
    {η : ℝ → ℝ} {q q' : ℝ → E} {u v : ℝ}
    (hη : HasDerivAt η v u) (hq : HasDerivAt q (q' (η u)) (η u)) :
    HasDerivAt (fun x => q (η x)) (v • q' (η u)) u :=
  hq.scomp u hη

/-- Real 2×2 Gram determinant of two Hilbert-space vectors `x, y`. -/
def gramDet (x y : E) : ℝ := ‖x‖^2 * ‖y‖^2 - (⟪x, y⟫_ℂ).re^2

/-- Cauchy–Schwarz / Robertson–Schrödinger floor: the 2×2 real symmetric Gram
determinant always dominates the squared imaginary part of the inner product. -/
theorem det_ge_im_sq (x y : E) : ((⟪x, y⟫_ℂ).im)^2 ≤ gramDet x y := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow] at h
  unfold gramDet
  linarith

/-- Any nonzero commutator expectation (`Im ⟪x, y⟫ ≠ 0`) forces the 2×2 real
Gram matrix to be strictly positive-definite. -/
theorem det_pos_of_im_ne_zero {x y : E} (h : (⟪x, y⟫_ℂ).im ≠ 0) :
    0 < gramDet x y :=
  lt_of_lt_of_le (sq_pos_of_ne_zero h) (det_ge_im_sq x y)

/-- Explicit Heisenberg uncertainty floor for a canonical mode vector
`x = g • q`, `y = (g * v / M) • p` with canonical form commutator
`Im ⟪q, p⟫ = w / 2` (for a unit state `w = 1`; for a translation-invariant
cosine+sine pair `w = 2`; for any mixed state purification `w = Tr ρ = 1`). -/
theorem gram_heisenberg {q p : E} {g v M w : ℝ}
    (him : (⟪q, p⟫_ℂ).im = w / 2) :
    (g^2 * v * w / (2 * M))^2 ≤ gramDet (g • q) ((g * v / M) • p) := by
  have h1 : (⟪(g : ℝ) • q, ((g * v / M) : ℝ) • p⟫_ℂ).im = g^2 * v * w / (2 * M) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    simp only [Complex.im_ofReal_mul, him]
    ring
  rw [← h1]
  exact det_ge_im_sq _ _

/-- Closed-form Cramer recovery of `β` from the 2×2 real Gram data. -/
def cramerBeta (g00 g01 g11 g02 g12 : ℝ) : ℝ :=
  (g11 * g02 - g01 * g12) / (g00 * g11 - g01^2)

/-- Closed-form Cramer recovery of `α` from the 2×2 real Gram data. -/
def cramerAlpha (g00 g01 g11 g02 g12 : ℝ) : ℝ :=
  (g00 * g12 - g01 * g02) / (g00 * g11 - g01^2)

/-- Exact recovery of `(β, α)` from the real symmetric Gram entries whenever
`z = α • y + β • x` and `gramDet x y > 0`. Both the unknown detector gain and
the unknown quantum state cancel identically. -/
theorem gram_recover {x y z : E} {α β : ℝ}
    (hode : z = α • y + β • x) (hdet : 0 < gramDet x y) :
    cramerBeta (‖x‖^2) (⟪x, y⟫_ℂ).re (‖y‖^2) (⟪x, z⟫_ℂ).re (⟪y, z⟫_ℂ).re = β ∧
    cramerAlpha (‖x‖^2) (⟪x, y⟫_ℂ).re (‖y‖^2) (⟪x, z⟫_ℂ).re (⟪y, z⟫_ℂ).re = α := by
  have h02 : (⟪x, z⟫_ℂ).re = α * (⟪x, y⟫_ℂ).re + β * ‖x‖^2 := by
    rw [hode, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have h12 : (⟪y, z⟫_ℂ).re = α * ‖y‖^2 + β * (⟪x, y⟫_ℂ).re := by
    have hsym : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hode, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, hsym]
  have hd : ‖x‖^2 * ‖y‖^2 - (⟪x, y⟫_ℂ).re^2 ≠ 0 := ne_of_gt hdet
  constructor
  · simp only [cramerBeta, h02, h12]
    have hnum : ‖y‖^2 * (α * (⟪x, y⟫_ℂ).re + β * ‖x‖^2) -
        (⟪x, y⟫_ℂ).re * (α * ‖y‖^2 + β * (⟪x, y⟫_ℂ).re) =
        β * (‖x‖^2 * ‖y‖^2 - (⟪x, y⟫_ℂ).re^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]
  · simp only [cramerAlpha, h02, h12]
    have hnum : ‖x‖^2 * (α * ‖y‖^2 + β * (⟪x, y⟫_ℂ).re) -
        (⟪x, y⟫_ℂ).re * (α * (⟪x, y⟫_ℂ).re + β * ‖x‖^2) =
        α * (‖x‖^2 * ‖y‖^2 - (⟪x, y⟫_ℂ).re^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]

/-- Constant detector gain invariance: scaling all Gram entries by `g²` (`g ≠ 0`)
leaves both `cramerBeta` and `cramerAlpha` identically unchanged. -/
theorem gain_invariant {g g00 g01 g11 g02 g12 : ℝ} (hg : g ≠ 0) :
    cramerBeta (g^2 * g00) (g^2 * g01) (g^2 * g11) (g^2 * g02) (g^2 * g12) =
      cramerBeta g00 g01 g11 g02 g12 ∧
    cramerAlpha (g^2 * g00) (g^2 * g01) (g^2 * g11) (g^2 * g02) (g^2 * g12) =
      cramerAlpha g00 g01 g11 g02 g12 := by
  have hg4 : g^4 ≠ 0 := pow_ne_zero 4 hg
  constructor
  · simp only [cramerBeta]
    have hnum : (g^2 * g11) * (g^2 * g02) - (g^2 * g01) * (g^2 * g12) =
        g^4 * (g11 * g02 - g01 * g12) := by ring
    have hden : (g^2 * g00) * (g^2 * g11) - (g^2 * g01)^2 =
        g^4 * (g00 * g11 - g01^2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hg4]
  · simp only [cramerAlpha]
    have hnum : (g^2 * g00) * (g^2 * g12) - (g^2 * g01) * (g^2 * g02) =
        g^4 * (g00 * g12 - g01 * g02) := by ring
    have hden : (g^2 * g00) * (g^2 * g11) - (g^2 * g01)^2 =
        g^4 * (g00 * g11 - g01^2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hg4]

end ModularTime.Cosmo
