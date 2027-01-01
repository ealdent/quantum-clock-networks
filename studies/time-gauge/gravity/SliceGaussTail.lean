import SliceHardyLocalize

/-! # Quantitative Gaussian truncation in the clock Hilbert space -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

namespace Gaussian

theorem mass (f : H) : Integrable (fun r => ‖f r‖^2) volume ∧
    (∫ r, ‖f r‖^2) = ‖f‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) f f
  have hh : (fun r => ‖f r‖^2) = fun r => RCLike.re ⟪f r,f r⟫_ℂ :=
    funext fun r => (inner_self_eq_norm_sq (𝕜 := ℂ) (f r)).symm
  rw [hh]
  refine ⟨hi.re,?_⟩
  rw [integral_re hi,← L2.inner_def,inner_self_eq_norm_sq]

def cut (R : ℝ) : H :=
  ((Lp.memLp vacuum).indicator (measurableSet_Icc (a := -R) (b := R))).toLp _

theorem cut_ae (R : ℝ) :
    ⇑(cut R) =ᵐ[volume] (Icc (-R) R).indicator (⇑vacuum) := MemLp.coeFn_toLp _

variable {R : ℝ}

private theorem tail_comp {x : ℝ} (h : 0 ≤ R*(x-R)) :
    ‖shape 1 0 x‖^2 ≤ Real.exp (-(R^2)) * ‖shape 1 0 (x-R)‖^2 := by
  rw [shape_norm_sq,shape_norm_sq,mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (sq_nonneg _)

/-- Compare the two Gaussian tails to outward translations of the respective
half densities. The comparison density integrates to one. -/
theorem tail (hR : 0 ≤ R) : ‖cut R - vacuum‖^2 ≤ Real.exp (-(R^2)) := by
  let f := fun r : ℝ => ‖vacuum r‖^2
  let p := (Ici (0:ℝ)).indicator f
  let q := (Ici (0:ℝ))ᶜ.indicator f
  have hi : Integrable (fun r : ℝ => p (r-R)) volume :=
    (measurePreserving_sub_right volume R).integrable_comp_of_integrable
      ((mass vacuum).1.indicator measurableSet_Ici)
  have hj : Integrable (fun r : ℝ => q (r- -R)) volume :=
    (measurePreserving_sub_right volume (-R)).integrable_comp_of_integrable
      ((mass vacuum).1.indicator measurableSet_Ici.compl)
  have hm : (∫ r : ℝ, p (r-R) + q (r- -R)) = 1 := by
    rw [integral_add hi hj,integral_sub_right_eq_self p,integral_sub_right_eq_self q]
    unfold p q f
    rw [integral_indicator measurableSet_Ici,integral_indicator measurableSet_Ici.compl,
      integral_add_compl measurableSet_Ici (mass vacuum).1,(mass vacuum).2,vacuum_norm,one_pow]
  have hv : ⇑vacuum =ᵐ[volume] shape 1 0 := gaussian_ae 1 0 zero_lt_one
  rw [← (mass (cut R - vacuum)).2]
  have h : (∫ r : ℝ, Real.exp (-(R^2)) * (p (r-R) + q (r- -R))) = Real.exp (-(R^2)) := by
    rw [integral_const_mul,hm,mul_one]
  refine (integral_mono_ae (mass (cut R - vacuum)).1
    ((hi.add hj).const_mul (Real.exp (-(R^2)))) ?_).trans_eq h
  filter_upwards [Lp.coeFn_sub (cut R) vacuum,cut_ae R,hv,
    (measurePreserving_sub_right volume R).quasiMeasurePreserving.ae hv,
    (measurePreserving_sub_right volume (-R)).quasiMeasurePreserving.ae hv] with r hd hc hr hp hq
  change ‖(cut R - vacuum) r‖^2 ≤ Real.exp (-(R^2)) * (p (r-R) + q (r- -R))
  rw [hd,Pi.sub_apply,hc]
  have h₁ : 0 ≤ p (r-R) := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have h₂ : 0 ≤ q (r- -R) := indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases hm' : r ∈ Icc (-R) R
  · rw [indicator_of_mem hm',sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg h₁ h₂)
  rw [indicator_of_notMem hm',zero_sub,norm_neg,hr]
  rcases not_and_or.mp hm' with hl|hu
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) (Real.exp_pos _).le)
    have hx : r- -R < 0 := sub_neg.mpr (lt_of_not_ge hl)
    unfold q f
    rw [indicator_of_mem (show r- -R ∈ (Ici (0:ℝ))ᶜ from not_le.mpr hx),hq,← neg_sq R]
    exact tail_comp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hR) hx.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂) (Real.exp_pos _).le)
    have hx : 0 ≤ r-R := sub_nonneg.mpr (lt_of_not_ge hu).le
    unfold p f
    rw [indicator_of_mem (show r-R ∈ Ici (0:ℝ) from hx),hp]
    exact tail_comp (mul_nonneg hR hx)

end Gaussian
#print axioms Gaussian.tail
end ADM.Slice.Hardy
