import OscillatorProfileMeasurement

/-! # Four binary probabilities per smearing determine the profile phase -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Readout

def readings (m c : ℝ) (σ₀ σ f : R) (z : ℂ) :=
  probability (probe z f) (packet m c σ₀ σ)

theorem readings_range (m c : ℝ) (σ₀ σ f : R) (z : ℂ) :
    readings m c σ₀ σ f z ∈ Set.Icc (0:ℝ) 1 :=
  probability_range (probe_ne _ _) (packet_ne _ _ _ _)

def calibrated (σ₀ f : R) (d : ℂ → ℝ) (z : ℂ) :=
  d z * (‖probe z f‖ ^ 2 * (1 + avg (σ₀ * σ₀)))

theorem calibrated_eq (m c : ℝ) (σ₀ σ f : R) (z : ℂ) :
    calibrated σ₀ f (readings m c σ₀ σ f) z =
      ‖1 + conj z * ⟪embed (field f),packet m c σ₀ σ⟫_ℂ‖ ^ 2 := by
  have h := norm_ne_zero_iff.mpr (probe_ne z f)
  have k := norm_ne_zero_iff.mpr (packet_ne m c σ₀ σ)
  rw [calibrated,readings,probability_formula (probe_ne _ _),←packet_norm m c σ₀ σ,
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ k)),probe_overlap]

/-- The only inputs beyond the four probabilities are the reference and
the chosen test profile. No clock value is used in this inversion. -/
def amplitude (σ₀ f : R) (d : ℂ → ℝ) : ℂ :=
  ⟨(calibrated σ₀ f d 1 - calibrated σ₀ f d (-1)) / 4,
    (calibrated σ₀ f d Complex.I - calibrated σ₀ f d (-Complex.I)) / 4⟩

private theorem quadrature (w : ℂ) :
    ((⟨(‖1 + conj (1:ℂ) * w‖ ^ 2 - ‖1 + conj (-1:ℂ) * w‖ ^ 2) / 4,
      (‖1 + conj Complex.I * w‖ ^ 2 - ‖1 + conj (-Complex.I) * w‖ ^ 2) / 4⟩) : ℂ) = w := by
  apply Complex.ext <;>
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem amplitude_eq (m c : ℝ) (σ₀ σ f : R) :
    amplitude σ₀ f (readings m c σ₀ σ f) = ⟪embed (field f),packet m c σ₀ σ⟫_ℂ := by
  simp only [amplitude,calibrated_eq]
  exact quadrature _

/-- Two real integrals of the phase, including their signs. -/
theorem phase_reading (m c : ℝ) (σ₀ σ f : R) :
    amplitude σ₀ f (readings m c σ₀ σ f) =
      (avg (f * (cosProfile (m • -elapsed c σ₀ σ) * σ₀)) : ℂ) +
      Complex.I * (avg (f * (sinProfile (m • -elapsed c σ₀ σ) * σ₀)) : ℂ) := by
  have a : ⟪embed (field f),embed 1⟫_ℂ = 0 := by
    rw [←inner_conj_symm]
    simpa only [excited_initial,map_zero] using
      congrArg (starRingEnd ℂ) (excited_orthogonal 1 1 f f)
  rw [amplitude_eq,packet,excited,state_core,onCore,spin_field,map_add,map_smul,
    inner_add_right,a,zero_add,inner_add_right,inner_smul_right,embed_field,embed_field]

theorem packet_ext {m c : ℝ} {σ₀ σ τ : R}
    (h : ∀ f : R, ⟪embed (field f),packet m c σ₀ τ⟫_ℂ = ⟪embed (field f),packet m c σ₀ σ⟫_ℂ) :
    packet m c σ₀ τ = packet m c σ₀ σ := by
  let v := packet m c σ₀ τ - packet m c σ₀ σ
  have a : ⟪embed 1,v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,packet_overlap,packet_overlap,sub_self]
  have b (f : R) : ⟪embed (field f),v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,h,sub_self]
  have e (ρ : R) : ⟪packet m c σ₀ ρ,v⟫_ℂ = 0 := by
    rw [packet,excited,state_core,onCore,spin_field,map_add,map_smul,inner_add_left,
      a,zero_add,inner_add_left,b,zero_add,inner_smul_left,b,mul_zero]
  have z : ⟪v,v⟫_ℂ = 0 := by
    change ⟪packet m c σ₀ τ - packet m c σ₀ σ,v⟫_ℂ = _
    rw [inner_sub_left,e,e,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp z)

#print axioms readings_range
#print axioms amplitude_eq
#print axioms phase_reading
#print axioms packet_ext
end Readout
end ADM.Quantum.HalfFock.Oscillator.Profile
