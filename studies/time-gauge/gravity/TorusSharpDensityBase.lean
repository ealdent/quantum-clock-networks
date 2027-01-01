import TorusSharpBase

/-! # Square-integrable position kets of the single-mode sharp transform -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {C : ℝ}

theorem ket_continuous (z : ℂ) : Continuous (ket z) := by
  unfold ket gauss
  fun_prop

theorem ket_mem (z : ℂ) : MemLp (ket z) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm (ket_continuous z).aestronglyMeasurable).mpr
  let c : ℂ := ((Real.sqrt (Real.sqrt (2*π)))⁻¹ : ℝ) * (Real.exp (-(‖z‖^2)/2) : ℂ)
  have hi := (integrable_cexp_quadratic (b := (1/2:ℂ)) (by norm_num) (2*z) (-(z^2))).const_mul (c^2)
  refine hi.norm.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← norm_pow]
  apply congrArg (‖·‖)
  have h : ket z t = c * Complex.exp (-(t:ℂ)^2/4 + (z*t - z^2/2)) := by
    rw [ket,gauss,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.exp_add]
    unfold c
    ring
  rw [h,mul_pow c (Complex.exp _) 2,sq (Complex.exp _),← Complex.exp_add]
  congr 2
  ring

def wave (z : ℂ) : Lp ℂ 2 (volume : Measure ℝ) := (ket_mem z).toLp _

theorem wave_ae (z : ℂ) : (⇑(wave z)) =ᵐ[volume] ket z := (ket_mem z).coeFn_toLp

#print axioms ket_mem
#print axioms wave_ae

end ADM.Quantum.Sharp
