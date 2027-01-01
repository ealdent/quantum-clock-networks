import SliceAverage
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Analytic orbit vectors and contraction in the positive real direction -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {y : ℂ → E}

/-- Imaginary translations differentiate on the full strong generator domain. -/
theorem analytic_velocity (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (z : ℂ) :
    HasDerivAt (fun t => U t (y z)) (Complex.I • deriv y z) 0 := by
  have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) (0:ℝ) := Complex.ofRealCLM.hasDerivAt
  have he : HasDerivAt (fun t : ℝ => z + (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa only [one_mul] using (hr.mul_const Complex.I).const_add z
  simpa only [Function.comp_def,hshift] using
    (hd z).hasDerivAt.scomp_of_eq 0 he (by simp)

/-- With U'(0) = −iK, imaginary translations give K y(z) = −y'(z). -/
theorem analytic_energy (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (z : ℂ) :
    ∃ w : ↥(domain U), w.val = y z ∧ energy U w = -deriv y z := by
  have hv := analytic_velocity hd hshift z
  let w : ↥(domain U) := ⟨y z,⟨_,hv⟩⟩
  have he : velocity U w = Complex.I • deriv y z := (domain_deriv w).unique hv
  exact ⟨w,rfl,by rw [energy_eq,he,smul_smul,Complex.I_mul_I,neg_one_smul]⟩

/-- The real-axis derivative of the squared norm is twice the negative energy. -/
theorem analytic_norm_sq_deriv (hd : Differentiable ℂ y) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ‖y (t:ℂ)‖^2) (2 * (⟪y (r:ℂ),deriv y r⟫_ℂ).re) r := by
  have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) r := Complex.ofRealCLM.hasDerivAt
  have he : HasDerivAt (fun t : ℝ => y (t:ℂ)) (deriv y r) r := by
    simpa only [Function.comp_def,one_smul] using (hd (r:ℂ)).hasDerivAt.scomp r hr
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  exact he.norm_sq

theorem analytic_norm_antitone (hl : Lower U 0) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) :
    Antitone (fun r : ℝ => ‖y (r:ℂ)‖) := by
  have hm : Antitone (fun r : ℝ => ‖y (r:ℂ)‖^2) := by
    refine antitone_of_deriv_nonpos (fun r => (analytic_norm_sq_deriv hd r).differentiableAt) ?_
    intro r
    obtain ⟨w,hw,he⟩ := analytic_energy hd hshift (r:ℂ)
    have hh := hl w
    rw [zero_mul,hw,he,inner_neg_right,Complex.neg_re] at hh
    rw [(analytic_norm_sq_deriv hd r).deriv]
    linarith only [hh]
  exact fun _ _ h => (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (by decide : (2:ℕ) ≠ 0)).mp (hm h)

theorem analytic_norm_re (hu : GroupLaw U)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (z : ℂ) :
    ‖y z‖ = ‖y (z.re:ℂ)‖ := by
  have h := hshift (z.re:ℂ) z.im
  rw [Complex.re_add_im] at h
  rw [h,hu.avg_orbit_norm]

theorem analytic_norm_mono (hu : GroupLaw U) (hl : Lower U 0) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    {v z : ℂ} (hz : v.re ≤ z.re) : ‖y z‖ ≤ ‖y v‖ := by
  rw [hu.analytic_norm_re hshift z,hu.analytic_norm_re hshift v]
  exact analytic_norm_antitone hl hd hshift hz

theorem analytic_norm (hu : GroupLaw U) (hl : Lower U 0) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    {z : ℂ} (hz : 0 ≤ z.re) : ‖y z‖ ≤ ‖y 0‖ :=
  hu.analytic_norm_mono hl hd hshift (v := 0) hz

#print axioms analytic_energy
#print axioms analytic_norm_sq_deriv
#print axioms analytic_norm_antitone
#print axioms analytic_norm
end ADM.Slice.GroupLaw
