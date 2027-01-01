import GowdyWeylLower
import GowdyWeylFourier

/-! # Explicit elementary factorization of the phase-fixed operator

If b is nonzero, apply a quadratic phase, Fourier transform, dilation
and another quadratic phase. If b vanishes, the matrix is already lower
triangular. Vacuum rephasing gives the same unitary as the Gram lift.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

variable (M : Step) (h : M.det = 1)

private theorem top_ne (hb : M.b = 0) (hd : M.det = 1) : M.a ≠ 0 := by
  intro ha
  simp [Step.det,ha,hb] at hd

def factorized : Unitary :=
  if hb : M.b = 0 then lowerU (top_ne M hb h) (M.c/M.a)
  else ((lowerU one_ne_zero (M.a/M.b)).trans fourier).trans (lowerU hb (M.d/M.b))

theorem factorized_covariance : Implements M (factorized M h) := by
  intro q p f
  rw [factorized]
  split_ifs with hb
  · have ha := top_ne M hb h
    have hd : 1/M.a = M.d := by
      rw [div_eq_iff ha,mul_comm]
      simpa [Step.det,hb] using h.symm
    rw [lowerU_implements]
    simp only [Step.top,Step.bot,lower,hb,zero_mul,add_zero,hd,div_mul_cancel₀ _ ha]
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [lowerU_implements,fourier_W,lowerU_implements]
    simp only [Step.top,Step.bot,lower,zero_mul,add_zero,mul_one,one_mul,
      div_one,div_mul_cancel₀ _ hb]
    congr 2
    · field_simp
    · unfold Step.det at h
      field_simp
      linear_combination q*h

theorem factorized_overlap :
    ‖⟪vacuum,factorized M h vacuum⟫_ℂ‖^2 = 1 / ‖M.alpha‖ :=
  overlap_invariant M h _ (factorized_covariance M h)

theorem U_factorization (f : H) :
    U M h f = ((starRingEnd ℂ) ⟪vacuum,factorized M h vacuum⟫_ℂ /
      (‖⟪vacuum,factorized M h vacuum⟫_ℂ‖:ℂ)) • factorized M h f := by
  obtain ⟨c,hc,he⟩ := unique_phase M h _ (factorized_covariance M h)
  have hp := Real.sqrt_pos.mpr (one_div_pos.mpr (alpha_pos M h))
  have hz := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [he,he,inner_smul_right,vacuum_positive,norm_mul,hc,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,map_mul,Complex.conj_ofReal,smul_smul]
  have he' : ((starRingEnd ℂ) c * (Real.sqrt (1 / ‖M.alpha‖):ℂ) /
      (Real.sqrt (1 / ‖M.alpha‖):ℂ)) * c = 1 := by
    rw [mul_div_cancel_right₀ _ hz,Complex.conj_mul',hc,Complex.ofReal_one,one_pow]
  rw [he',one_smul]

#print axioms factorized_covariance
#print axioms factorized_overlap
#print axioms U_factorization
end ADM.Gowdy.Weyl
