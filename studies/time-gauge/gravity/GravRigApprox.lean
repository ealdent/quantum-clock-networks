import GravRigMask

/-! # Recover arbitrary L¹ ∩ L² histories in the averaging graph -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

private def proportion (n : ℕ) (x : ℝ) : ℝ :=
  mask x / (mask x + ((n:ℝ)+1)⁻¹)

private theorem prop_limit (x : ℝ) : Tendsto (fun n => proportion n x) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e : Tendsto (fun _ : ℕ => mask x) atTop (𝓝 (mask x)) := tendsto_const_nhds
  have ht := e.div (e.add h.inv_tendsto_atTop) (by simpa only [add_zero] using (mask_pos x).ne')
  simpa only [add_zero,div_self (mask_pos x).ne'] using ht

private theorem prop_pos (n : ℕ) (x : ℝ) : 0 < proportion n x :=
  div_pos (mask_pos _) (add_pos (mask_pos _) (by positivity))

private theorem prop_bound (n : ℕ) (x : ℝ) : proportion n x ≤ 1 :=
  (div_le_one (add_pos (mask_pos x) (by positivity : 0 < ((n:ℝ)+1)⁻¹))).mpr
    (le_add_of_nonneg_right (by positivity))

private theorem prop_cont (n : ℕ) : Continuous (proportion n) :=
  mask_continuous.div (mask_continuous.add continuous_const)
    (fun x => (add_pos (mask_pos x) (by positivity : 0 < ((n:ℝ)+1)⁻¹)).ne')

private theorem inverse_mem (v : LogSpace) (n : ℕ) :
    MemLp (fun x => (mask x + ((n:ℝ)+1)⁻¹)⁻¹ • v x) 2 volume := by
  have hm : Continuous (fun x => (mask x + ((n:ℝ)+1)⁻¹)⁻¹) :=
    (mask_continuous.add continuous_const).inv₀
      (fun x => (add_pos (mask_pos x) (by positivity : 0 < ((n:ℝ)+1)⁻¹)).ne')
  refine ((Lp.memLp v).const_smul ((n:ℝ)+1)).of_le
    (hm.stronglyMeasurable.smul (Lp.stronglyMeasurable v)).aestronglyMeasurable ?_
  filter_upwards with x
  have hp := add_pos (mask_pos x) (by positivity : 0 < ((n:ℝ)+1)⁻¹)
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (inv_le_comm₀ hp (by positivity)).mpr (le_add_of_nonneg_left (mask_pos _).le)

def approx (v : Domain) (n : ℕ) := smooth ((inverse_mem v.val n).toLp _)

theorem approx_ae (v : Domain) (n : ℕ) :
    ⇑(approx v n).val =ᵐ[volume] fun x => proportion n x • v.val x := by
  filter_upwards [smooth_ae ((inverse_mem v.val n).toLp _),(inverse_mem v.val n).coeFn_toLp]
    with x h e
  rw [approx,h,e,smul_smul,proportion,div_eq_mul_inv]

private theorem log_norm_sq (v : LogSpace) : ‖v‖^2 = ∫ x, ‖v x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v t)

theorem approx_log (v : Domain) : Tendsto (fun n => (approx v n).val) atTop (𝓝 v.val) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp v.val).1).mp (Lp.memLp v.val)
  let e := fun (n : ℕ) (x : ℝ) => (proportion n x - 1)^2 * ‖v.val x‖^2
  have ht : Tendsto (fun n => ∫ x, e n x) atTop (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖v.val x‖^2)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) hi ?_
    · exact (((prop_cont n).sub continuous_const).pow 2).aestronglyMeasurable.mul
        ((Lp.memLp v.val).1.norm.pow 2)
    · filter_upwards with x
      have h : (proportion n x - 1)^2 ≤ 1 := by
        nlinarith [prop_pos n x,prop_bound n x]
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold e; positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) h
    · filter_upwards with x
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] using
        (((prop_limit x).sub_const 1).pow 2).mul_const (‖v.val x‖^2)
  have he (n : ℕ) : ∫ x, e n x = ‖(approx v n).val - v.val‖^2 := by
    rw [log_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (approx v n).val v.val,approx_ae v n] with x h a
    have hd : proportion n x • v.val x - v.val x = (proportion n x - 1) • v.val x := by
      rw [sub_smul,one_smul]
    rw [h,Pi.sub_apply,a,hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp only [he,integral_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

theorem approx_average (D : Dynamics Weighted) (v : Domain) :
    Tendsto (fun n => D.average (approx v n)) atTop (𝓝 (D.average v)) := by
  have h (n : ℕ) : D.average (approx v n) = ∫ x, proportion n x • D.frame.symm v.val x := by
    change (∫ x, D.frame.symm (approx v n).val x) = _
    apply integral_congr_ae
    filter_upwards [D.back_ae (approx v n).val,D.back_ae v.val,approx_ae v n] with x a b e
    rw [a,b,e,← Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [h]
  change Tendsto _ _ (𝓝 (∫ x, D.frame.symm v.val x))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖D.frame.symm v.val x‖)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    (D.back_integrable v).norm ?_
  · exact (prop_cont n).aestronglyMeasurable.smul (Lp.memLp _).1
  · filter_upwards with x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (prop_pos n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (prop_bound n x)
  · filter_upwards with x
    simpa only [one_smul] using (prop_limit x).smul_const (D.frame.symm v.val x)

#print axioms approx_log
#print axioms approx_average
end ADM.Quantum.GravJoint.Rig
