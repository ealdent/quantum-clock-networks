import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.Cosmo
open Real Filter
open scoped InnerProductSpace Topology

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

/-- **Centering invariance of the canonical commutator:** subtracting real
expectations `μq • ψ, μp • ψ` (where `⟪ψ, q⟫ = μq ‖ψ‖²` and `⟪ψ, p⟫ = μp ‖ψ‖²`,
as holds for symmetric operators `q, p` on `ψ`) leaves `Im ⟪q, p⟫` unchanged. -/
theorem centered_im_inner {q p ψ : E} {μq μp : ℝ}
    (hq : ⟪ψ, q⟫_ℂ = ((μq * ‖ψ‖^2 : ℝ) : ℂ))
    (hp : ⟪ψ, p⟫_ℂ = ((μp * ‖ψ‖^2 : ℝ) : ℂ)) :
    (⟪q - μq • ψ, p - μp • ψ⟫_ℂ).im = (⟪q, p⟫_ℂ).im := by
  have hq' : ⟪q, ψ⟫_ℂ = ((μq * ‖ψ‖^2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hq, Complex.conj_ofReal]
  have hψ : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    Complex.conj_ofReal, hq', hp, hψ]
  simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Mixed-state / direct-sum Heisenberg Gram floor:** for any finite ensemble
`w : ι → ℝ` (`0 ≤ w j`) of trajectories `(x j, y j)` (covering mixed states
`ρ = ∑ w_j |ψ_j⟩⟨ψ_j|` with `∑ w_j = 1`, as well as translation-invariant
cosine+sine pairs with `w = (1, 1)`), the ensemble-averaged real 2×2 Gram
determinant dominates `(∑ w_j Im ⟪x_j, y_j⟫)²`. -/
theorem ensemble_det_ge_im_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x y : ι → E)
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).im)^2 ≤
      (∑ j ∈ s, w j * ‖x j‖^2) * (∑ j ∈ s, w j * ‖y j‖^2) -
        (∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).re)^2 := by
  set z : ℂ := ∑ j ∈ s, ((w j : ℝ) : ℂ) * ⟪x j, y j⟫_ℂ
  have hz_re : z.re = ∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).re := by
    dsimp only [z]; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  have hz_im : z.im = ∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).im := by
    dsimp only [z]; rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _
  have hnorm_z : ‖z‖ ≤ ∑ j ∈ s, (√(w j) * ‖x j‖) * (√(w j) * ‖y j‖) := by
    calc ‖z‖ ≤ ∑ j ∈ s, ‖((w j : ℝ) : ℂ) * ⟪x j, y j⟫_ℂ‖ := norm_sum_le _ _
      _ = ∑ j ∈ s, w j * ‖⟪x j, y j⟫_ℂ‖ := by
          apply Finset.sum_congr rfl; intro j hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj)]
      _ ≤ ∑ j ∈ s, w j * (‖x j‖ * ‖y j‖) := by
          apply Finset.sum_le_sum; intro j hj
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) (x j) (y j)) (hw j hj)
      _ = ∑ j ∈ s, (√(w j) * ‖x j‖) * (√(w j) * ‖y j‖) := by
          apply Finset.sum_congr rfl; intro j hj
          have hsq : √(w j) * √(w j) = w j := Real.mul_self_sqrt (hw j hj)
          calc w j * (‖x j‖ * ‖y j‖) = (√(w j) * √(w j)) * (‖x j‖ * ‖y j‖) := by rw [hsq]
            _ = (√(w j) * ‖x j‖) * (√(w j) * ‖y j‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => √(w j) * ‖x j‖) (fun j => √(w j) * ‖y j‖)
  have hx_eq : (∑ j ∈ s, (√(w j) * ‖x j‖)^2) = ∑ j ∈ s, w j * ‖x j‖^2 := by
    apply Finset.sum_congr rfl; intro j hj
    rw [mul_pow, Real.sq_sqrt (hw j hj)]
  have hy_eq : (∑ j ∈ s, (√(w j) * ‖y j‖)^2) = ∑ j ∈ s, w j * ‖y j‖^2 := by
    apply Finset.sum_congr rfl; intro j hj
    rw [mul_pow, Real.sq_sqrt (hw j hj)]
  have hsq_z : ‖z‖^2 ≤ (∑ j ∈ s, w j * ‖x j‖^2) * (∑ j ∈ s, w j * ‖y j‖^2) := by
    calc ‖z‖^2 ≤ (∑ j ∈ s, (√(w j) * ‖x j‖) * (√(w j) * ‖y j‖))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_z 2
      _ ≤ (∑ j ∈ s, (√(w j) * ‖x j‖)^2) * (∑ j ∈ s, (√(w j) * ‖y j‖)^2) := hcs
      _ = (∑ j ∈ s, w j * ‖x j‖^2) * (∑ j ∈ s, w j * ‖y j‖^2) := by rw [hx_eq, hy_eq]
  have hnsq : z.re^2 + z.im^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← hz_re, ← hz_im]
  linarith

/-- **Mixed-state / direct-sum Cramer recovery:** if every branch `j ∈ s` obeys
the same linear ODE `z j = α • y j + β • x j` and the ensemble-averaged 2×2
Gram determinant is positive, Cramer's rule on the ensemble-averaged Gram
entries recovers `(β, α)` identically. -/
theorem ensemble_gram_recover {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x y z : ι → E)
    {α β : ℝ}
    (hode : ∀ j ∈ s, z j = α • y j + β • x j)
    (hdet : 0 < (∑ j ∈ s, w j * ‖x j‖^2) * (∑ j ∈ s, w j * ‖y j‖^2) -
      (∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).re)^2) :
    let g00 := ∑ j ∈ s, w j * ‖x j‖^2
    let g01 := ∑ j ∈ s, w j * (⟪x j, y j⟫_ℂ).re
    let g11 := ∑ j ∈ s, w j * ‖y j‖^2
    let g02 := ∑ j ∈ s, w j * (⟪x j, z j⟫_ℂ).re
    let g12 := ∑ j ∈ s, w j * (⟪y j, z j⟫_ℂ).re
    cramerBeta g00 g01 g11 g02 g12 = β ∧ cramerAlpha g00 g01 g11 g02 g12 = α := by
  intro g00 g01 g11 g02 g12
  have h02 : g02 = α * g01 + β * g00 := by
    dsimp only [g02, g01, g00]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hj02 : (⟪x j, z j⟫_ℂ).re = α * (⟪x j, y j⟫_ℂ).re + β * ‖x j‖^2 := by
      rw [hode j hj, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hj02]; ring
  have h12 : g12 = α * g11 + β * g01 := by
    dsimp only [g12, g11, g01]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hsym : (⟪y j, x j⟫_ℂ).re = (⟪x j, y j⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hj12 : (⟪y j, z j⟫_ℂ).re = α * ‖y j‖^2 + β * (⟪x j, y j⟫_ℂ).re := by
      rw [hode j hj, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, hsym]
    rw [hj12]; ring
  have hd : g00 * g11 - g01^2 ≠ 0 := ne_of_gt hdet
  constructor
  · simp only [cramerBeta, h02, h12]
    have hnum : g11 * (α * g01 + β * g00) - g01 * (α * g11 + β * g01) =
        β * (g00 * g11 - g01^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]
  · simp only [cramerAlpha, h02, h12]
    have hnum : g00 * (α * g11 + β * g01) - g01 * (α * g01 + β * g00) =
        α * (g00 * g11 - g01^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]

/-- **Countable / infinite mixed-state Heisenberg Gram floor:**
for any mixed state (density operator with countable spectral decomposition)
`ρ = ∑_{j=0}^∞ w_j |ψ_j⟩⟨ψ_j|` (`w j ≥ 0`, including infinite-level thermal
Gibbs states) with finite second moments
`∑' j, w j * ‖x j‖² < ∞` and `∑' j, w j * ‖y j‖² < ∞`, the real and imaginary
mixed-state correlations converge and satisfy the exact Heisenberg determinant
floor `(∑' j, w j * Im ⟪x j, y j⟫)² ≤ G00 * G11 - G01²`. -/
theorem tsum_det_ge_im_sq {w : ℕ → ℝ} {x y : ℕ → E}
    (hw : ∀ j, 0 ≤ w j)
    (hx : Summable (fun j => w j * ‖x j‖^2))
    (hy : Summable (fun j => w j * ‖y j‖^2)) :
    Summable (fun j => w j * (⟪x j, y j⟫_ℂ).re) ∧
    Summable (fun j => w j * (⟪x j, y j⟫_ℂ).im) ∧
    (∑' j, w j * (⟪x j, y j⟫_ℂ).im)^2 ≤
      (∑' j, w j * ‖x j‖^2) * (∑' j, w j * ‖y j‖^2) -
        (∑' j, w j * (⟪x j, y j⟫_ℂ).re)^2 := by
  have hdom : Summable (fun j => (1 / 2 : ℝ) * (w j * ‖x j‖^2 + w j * ‖y j‖^2)) :=
    (hx.add hy).mul_left (1 / 2)
  have hbound : ∀ j, w j * ‖⟪x j, y j⟫_ℂ‖ ≤ (1 / 2) * (w j * ‖x j‖^2 + w j * ‖y j‖^2) := fun j => by
    have hcs : ‖⟪x j, y j⟫_ℂ‖ ≤ ‖x j‖ * ‖y j‖ := norm_inner_le_norm (𝕜 := ℂ) (x j) (y j)
    have ham : ‖x j‖ * ‖y j‖ ≤ (1 / 2) * (‖x j‖^2 + ‖y j‖^2) := by
      nlinarith [sq_nonneg (‖x j‖ - ‖y j‖)]
    have h1 := mul_le_mul_of_nonneg_left (hcs.trans ham) (hw j)
    linarith
  have hre : Summable (fun j => w j * (⟪x j, y j⟫_ℂ).re) := by
    apply Summable.of_norm_bounded hdom; intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw j)).trans (hbound j)
  have him : Summable (fun j => w j * (⟪x j, y j⟫_ℂ).im) := by
    apply Summable.of_norm_bounded hdom; intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (hw j)).trans (hbound j)
  refine ⟨hre, him, ?_⟩
  have hlhs : Tendsto (fun N => (∑ j ∈ Finset.range N, w j * (⟪x j, y j⟫_ℂ).im)^2)
      atTop (𝓝 ((∑' j, w j * (⟪x j, y j⟫_ℂ).im)^2)) :=
    him.hasSum.tendsto_sum_nat.pow 2
  have hrhs : Tendsto (fun N =>
      (∑ j ∈ Finset.range N, w j * ‖x j‖^2) * (∑ j ∈ Finset.range N, w j * ‖y j‖^2) -
        (∑ j ∈ Finset.range N, w j * (⟪x j, y j⟫_ℂ).re)^2)
      atTop (𝓝 ((∑' j, w j * ‖x j‖^2) * (∑' j, w j * ‖y j‖^2) -
        (∑' j, w j * (⟪x j, y j⟫_ℂ).re)^2)) :=
    (hx.hasSum.tendsto_sum_nat.mul hy.hasSum.tendsto_sum_nat).sub
      (hre.hasSum.tendsto_sum_nat.pow 2)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun N =>
    ensemble_det_ge_im_sq (Finset.range N) w x y (fun j _ => hw j))

/-- **Countable / infinite mixed-state Cramer recovery:**
for any mixed state (density operator with countable spectral decomposition)
`ρ = ∑_{j=0}^∞ w_j |ψ_j⟩⟨ψ_j|` with finite
second moments whose branches all obey `z j = α • y j + β • x j` and whose
mixed-state 2×2 Gram determinant is positive, Cramer's rule on the infinite-sum
Gram entries recovers `(β, α)` identically. -/
theorem tsum_gram_recover {w : ℕ → ℝ} {x y z : ℕ → E} {α β : ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (hx : Summable (fun j => w j * ‖x j‖^2))
    (hy : Summable (fun j => w j * ‖y j‖^2))
    (hode : ∀ j, z j = α • y j + β • x j)
    (hdet : 0 < (∑' j, w j * ‖x j‖^2) * (∑' j, w j * ‖y j‖^2) -
      (∑' j, w j * (⟪x j, y j⟫_ℂ).re)^2) :
    let g00 := ∑' j, w j * ‖x j‖^2
    let g01 := ∑' j, w j * (⟪x j, y j⟫_ℂ).re
    let g11 := ∑' j, w j * ‖y j‖^2
    let g02 := ∑' j, w j * (⟪x j, z j⟫_ℂ).re
    let g12 := ∑' j, w j * (⟪y j, z j⟫_ℂ).re
    cramerBeta g00 g01 g11 g02 g12 = β ∧ cramerAlpha g00 g01 g11 g02 g12 = α := by
  intro g00 g01 g11 g02 g12
  have hre : Summable (fun j => w j * (⟪x j, y j⟫_ℂ).re) :=
    (tsum_det_ge_im_sq hw hx hy).1
  have h02 : g02 = α * g01 + β * g00 := by
    dsimp only [g02, g01, g00]
    have hpt : (fun j => w j * (⟪x j, z j⟫_ℂ).re) =
        fun j => α * (w j * (⟪x j, y j⟫_ℂ).re) + β * (w j * ‖x j‖^2) := by
      funext j
      have hj02 : (⟪x j, z j⟫_ℂ).re = α * (⟪x j, y j⟫_ℂ).re + β * ‖x j‖^2 := by
        rw [hode j, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
          inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hj02]; ring
    rw [hpt, (hre.mul_left α).tsum_add (hx.mul_left β), tsum_mul_left, tsum_mul_left]
  have h12 : g12 = α * g11 + β * g01 := by
    dsimp only [g12, g11, g01]
    have hpt : (fun j => w j * (⟪y j, z j⟫_ℂ).re) =
        fun j => α * (w j * ‖y j‖^2) + β * (w j * (⟪x j, y j⟫_ℂ).re) := by
      funext j
      have hsym : (⟪y j, x j⟫_ℂ).re = (⟪x j, y j⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hj12 : (⟪y j, z j⟫_ℂ).re = α * ‖y j‖^2 + β * (⟪x j, y j⟫_ℂ).re := by
        rw [hode j, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
          inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp only [Complex.add_re, Complex.re_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re, hsym]
      rw [hj12]; ring
    rw [hpt, (hy.mul_left α).tsum_add (hre.mul_left β), tsum_mul_left, tsum_mul_left]
  have hd : g00 * g11 - g01^2 ≠ 0 := ne_of_gt hdet
  constructor
  · simp only [cramerBeta, h02, h12]
    have hnum : g11 * (α * g01 + β * g00) - g01 * (α * g11 + β * g01) =
        β * (g00 * g11 - g01^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]
  · simp only [cramerAlpha, h02, h12]
    have hnum : g00 * (α * g11 + β * g01) - g01 * (α * g01 + β * g00) =
        α * (g00 * g11 - g01^2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]

/-- Real symmetric two-point correlation function `W(F, x, y) = Re ⟪F x, F y⟫`. -/
def correlator (F : ℝ → E) (x y : ℝ) : ℝ := (⟪F x, F y⟫_ℂ).re

/-- **Repeated correlator-to-Gram derivative link:** for any trajectory `F`
differentiable on a neighborhood of `u` (`∀ᶠ x in 𝓝 u, HasDerivAt F (F' x) x`)
with `HasDerivAt F' F2 u`, the actual repeated partial `deriv`s of
`W(x, y) = correlator F x y = Re ⟪F x, F y⟫` at `(u, u)` yield all five exact
Gram entries `(G00, G01, G11, G02, G12)`. -/
theorem correlator_gram_derivs {F F' : ℝ → E} {F2 : E} {u : ℝ}
    (hF : ∀ᶠ x in 𝓝 u, HasDerivAt F (F' x) x) (hF' : HasDerivAt F' F2 u) :
    correlator F u u = ‖F u‖^2 ∧
    deriv (fun y => correlator F u y) u = (⟪F u, F' u⟫_ℂ).re ∧
    deriv (fun x => deriv (fun y => correlator F x y) u) u = ‖F' u‖^2 ∧
    deriv (fun y => deriv (fun z => correlator F u z) y) u = (⟪F u, F2⟫_ℂ).re ∧
    deriv (fun y => deriv (fun x => deriv (fun z => correlator F x z) y) u) u = (⟪F' u, F2⟫_ℂ).re := by
  have hre : ∀ (a : E) {t : ℝ} {g : ℝ → E} {dg : E}, HasDerivAt g dg t →
      HasDerivAt (fun s => (⟪a, g s⟫_ℂ).re) (⟪a, dg⟫_ℂ).re t := by
    intro a t g dg hg
    let L : E →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun v => (⟪a, v⟫_ℂ).re
        map_add' := fun v w => by rw [inner_add_right, Complex.add_re]
        map_smul' := fun r v => by
          rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]; rfl }
      ‖a‖
      (fun v => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a v))
    exact L.hasFDerivAt.comp_hasDerivAt t hg
  have hFu : HasDerivAt F (F' u) u := hF.self_of_nhds
  have hdy : ∀ (x : ℝ), ∀ᶠ y in 𝓝 u,
      deriv (fun z => correlator F x z) y = (⟪F x, F' y⟫_ℂ).re := fun x =>
    hF.mono fun y hy => (hre (F x) hy).deriv
  have hdy_u : ∀ x : ℝ, deriv (fun z => correlator F x z) u = (⟪F x, F' u⟫_ℂ).re := fun x =>
    (hre (F x) hFu).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold correlator
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [← Complex.ofReal_pow]
  · exact hdy_u u
  · have hfn : (fun x => deriv (fun y => correlator F x y) u) = fun x => (⟪F' u, F x⟫_ℂ).re := by
      funext x
      rw [hdy_u x, ← inner_conj_symm, Complex.conj_re]
    rw [hfn, (hre (F' u) hFu).deriv, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [← Complex.ofReal_pow]
  · have hd : HasDerivAt (fun y => deriv (fun z => correlator F u z) y) (⟪F u, F2⟫_ℂ).re u :=
      (hre (F u) hF').congr_of_eventuallyEq (hdy u)
    exact hd.deriv
  · have hxy : ∀ᶠ y in 𝓝 u,
        deriv (fun x => deriv (fun z => correlator F x z) y) u = (⟪F' u, F' y⟫_ℂ).re := by
      refine hF.mono fun y hy => ?_
      have hfn : (fun x => deriv (fun z => correlator F x z) y) = fun x => (⟪F' y, F x⟫_ℂ).re := by
        funext x
        unfold correlator
        rw [(hre (F x) hy).deriv, ← inner_conj_symm, Complex.conj_re]
      rw [hfn, (hre (F' y) hFu).deriv, ← inner_conj_symm, Complex.conj_re]
    have hd : HasDerivAt (fun y => deriv (fun x => deriv (fun z => correlator F x z) y) u)
        (⟪F' u, F2⟫_ℂ).re u :=
      (hre (F' u) hF').congr_of_eventuallyEq hxy
    exact hd.deriv

end ModularTime.Cosmo
