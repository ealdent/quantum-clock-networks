import SplitStretchJac

/-! # Exact change of variables and a witness for the unweighted mean -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open Real TorusSpace
open scoped ContDiff
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

variable {a : ℝ}

open VolumeLaw (marginal avg_marginal marginal_continuous marginal_axis)

theorem marginal_pull (ha : |a| < 1) (f : R) (t : ℝ) :
    marginal (σ ha f) t = marginal f (θ a t) := by
  have e (y z : ℝ) : φ a ![t,y,z] = ![θ a t,y,z] := by rw [φ_apply]; rfl
  simp only [marginal,σ_eval,e]

theorem avg_change (ha : |a| < 1) (f : R) :
    avg (J a * σ ha f) = avg f := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=2*π)
    (fun t _ => θ_deriv a t)
    (show Continuous (fun t => 1 + a * cos t) by fun_prop).continuousOn
    (marginal_continuous f)
  have e (t : ℝ) :
      marginal (J a * σ ha f) t = marginal f (θ a t) * (1 + a * cos t) := by
    rw [marginal_axis (J a) (σ ha f) (fun s => 1 + a * cos s) (J_eval a),
      marginal_pull,mul_comm]
  have t₂ : θ a (2*π) = 2*π := by simp [θ]
  have t₀ : θ a 0 = 0 := by simp [θ]
  rw [avg_marginal,avg_marginal]
  simp_rw [e]
  simp only [Function.comp_apply] at h
  rw [h,t₂,t₀]

theorem avg_inverse (ha : |a| < 1) (f : R) :
    avg ((σ ha).symm f) = avg (J a * f) := by
  simpa only [RingEquiv.apply_symm_apply] using
    (avg_change ha ((σ ha).symm f)).symm

private theorem cos_mean : avg (cs 0) = 0 := by
  simpa only [d_sn,↓reduceIte] using stokes 0 (sn 0)

private theorem cos_sq_mean : avg (cs 0 * cs 0) = 1/2 := by
  have e := stokes 0 (sn 0 * cs 0)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_cs,d_sn,if_pos rfl,if_pos rfl,
    show sn 0 * -sn 0 = -(sn 0 * sn 0) by ring,map_add,map_neg] at e
  have h := congrArg avg (TorusSpace.circle 0)
  rw [map_add,sq,sq,avg_one] at h
  linarith

theorem avg_inverse_cos (ha : |a| < 1) :
    avg ((σ ha).symm (cs 0)) = a / 2 := by
  rw [avg_inverse,J,add_mul,one_mul,smul_mul_assoc,map_add,map_smul,
    smul_eq_mul,cos_mean,cos_sq_mean]
  ring

theorem changes_mean (ha : |a| < 1) (hne : a ≠ 0) :
    ∃ f : R, avg (σ ha f) ≠ avg f := by
  refine ⟨(σ ha).symm (cs 0),?_⟩
  rw [RingEquiv.apply_symm_apply,cos_mean,avg_inverse_cos]
  exact Ne.symm (div_ne_zero hne (by norm_num))

#print axioms marginal_pull
#print axioms avg_change
#print axioms avg_inverse
#print axioms avg_inverse_cos
#print axioms changes_mean

end ADM.Split.Finite.GNS.Stretch
