import TorusAntiWickBase

/-! # Gaussian factorial moments in the complex plane -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open MeasureTheory.Measure Real

private theorem radial_moment (m : ℕ) :
    (∫ t : ℝ in Ioi 0, t * ((|t|^2)^m * Real.exp (-|t|^2))) = (m.factorial:ℝ) / 2 := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-y) * y^m)
    (show (2:ℝ) ≠ 0 by norm_num)
  have hg : (∫ y : ℝ in Ioi 0, Real.exp (-y) * y^m) = (m.factorial:ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial,Real.Gamma_eq_integral (by positivity)]
    simp [Real.rpow_natCast]
  rw [hg] at h
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),← integral_mul_const,← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Real.rpow_two,abs_of_pos (show 0 < t from ht),
    abs_of_pos zero_lt_two,smul_eq_mul]
  ring

theorem plane_moment (m : ℕ) :
    (∫ z : ℂ, (‖z‖^2)^m * Real.exp (-‖z‖^2)) = π * (m.factorial:ℝ) := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  simp only [Complex.norm_polarCoord_symm,smul_eq_mul]
  have h := setIntegral_prod_mul (fun t : ℝ => t * ((|t|^2)^m * Real.exp (-|t|^2)))
    (fun _ : ℝ => (1:ℝ)) (s:=Ioi 0) (t:=Ioo (-π) π) (μ:=volume) (ν:=volume)
  simp only [mul_one,← volume_eq_prod,radial_moment,integral_const,measureReal_restrict_apply
    MeasurableSet.univ,Set.univ_inter,volume_real_Ioo_of_le (show -π ≤ π by linarith [Real.pi_pos]),
    smul_eq_mul] at h
  rw [h]
  ring


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unit_diagonal (μ : Multiset ι) :
    (∫ z, ‖phi μ z‖^2 ∂area ι) = 1 := by
  let g : ι → ℂ → ℝ := fun i z =>
    ((‖z‖^2)^μ.count i * Real.exp (-‖z‖^2)) / ((μ.count i).factorial:ℝ)
  have he (z : ι → ℂ) : ‖phi μ z‖^2 = ∏ i, g i (z i) := by
    simp only [phi_squared,g,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      ← Real.exp_sum,Finset.sum_neg_distrib]
    ring
  have hm (i : ι) : (∫ z, g i z) = π := by
    rw [show g i = (fun z : ℂ => ((‖z‖^2)^μ.count i * Real.exp (-‖z‖^2)) /
        ((μ.count i).factorial:ℝ)) from rfl,integral_div,plane_moment]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.factorial_pos _).ne')
  simp_rw [he]
  rw [area_integral,integral_fintype_prod_volume_eq_prod g]
  simp [hm,smul_eq_mul,Real.pi_ne_zero]

theorem phi_sq_integrable (μ : Multiset ι) :
    Integrable (fun z => ‖phi μ z‖^2) (area ι) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (unit_diagonal μ))

#print axioms plane_moment
#print axioms unit_diagonal

end ADM.Quantum.AntiWick
