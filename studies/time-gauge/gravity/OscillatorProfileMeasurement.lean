import OscillatorProfilePeriod

/-! # Bounded two-outcome tests for the conditional packet -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Readout

/-- The projector associated to a non-normalized vector. -/
def projector (v : Space) : Space →L[ℂ] Space :=
  ((‖v‖ : ℂ)^2)⁻¹ • (innerSL ℂ v).smulRight v

theorem projector_apply (v ψ : Space) :
    projector v ψ = (⟪v,ψ⟫_ℂ / (‖v‖:ℂ)^2) • v := by
  rw [projector,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply,smul_smul,div_eq_mul_inv,mul_comm]

theorem projector_idem {v : Space} (hv : v ≠ 0) (ψ : Space) :
    projector v (projector v ψ) = projector v ψ := by
  have h : (‖v‖:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  rw [projector_apply,projector_apply,inner_smul_right,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,mul_div_cancel_right₀ _ h]

theorem projector_symmetric (v ψ ϕ : Space) :
    ⟪projector v ψ,ϕ⟫_ℂ = ⟪ψ,projector v ϕ⟫_ℂ := by
  rw [projector_apply,projector_apply,inner_smul_left,inner_smul_right,map_div₀,map_pow,
    Complex.conj_ofReal,inner_conj_symm]
  ring

def probability (v ψ : Space) : ℝ := ‖projector v ψ‖ ^ 2 / ‖ψ‖ ^ 2

theorem probability_formula {v : Space} (hv : v ≠ 0) (ψ : Space) :
    probability v ψ = ‖⟪v,ψ⟫_ℂ‖ ^ 2 / (‖v‖ ^ 2 * ‖ψ‖ ^ 2) := by
  have h := norm_ne_zero_iff.mpr hv
  rw [probability,projector_apply,norm_smul,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v),div_mul_eq_mul_div, sq ‖v‖]
  by_cases e : ψ = 0
  · simp [e]
  have k := norm_ne_zero_iff.mpr e
  field_simp

theorem probability_range {v ψ : Space} (hv : v ≠ 0) (hψ : ψ ≠ 0) :
    probability v ψ ∈ Set.Icc (0:ℝ) 1 := by
  rw [probability_formula hv]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The test family uses smooth smearings and phases chosen independently
of the clock endpoints. -/
def probe (z : ℂ) (f : R) := embed 1 + z • embed (field f)

theorem probe_ne (z : ℂ) (f : R) : probe z f ≠ 0 := by
  have a : ⟪embed 1,embed (field f)⟫_ℂ = 0 := by
    simpa only [excited_initial] using excited_orthogonal 1 1 f f
  intro h
  have e := congrArg (fun v => ⟪embed 1,v⟫_ℂ) h
  simp only [probe,inner_add_right,inner_smul_right,a,mul_zero,
    embed_inner 1 1,form_one,add_zero,inner_zero_right] at e
  exact one_ne_zero e

theorem probe_overlap (m c : ℝ) (σ₀ σ : R) (z : ℂ) (f : R) :
    ⟪probe z f,packet m c σ₀ σ⟫_ℂ =
      1 + conj z * ⟪embed (field f),packet m c σ₀ σ⟫_ℂ := by
  rw [probe,inner_add_left,inner_smul_left,packet_overlap]

#print axioms projector_idem
#print axioms projector_symmetric
#print axioms probability_formula
#print axioms probability_range
#print axioms probe_ne
end Readout
end ADM.Quantum.HalfFock.Oscillator.Profile
