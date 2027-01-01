import GravRigPackets

/-! # A positive bounded mask bridging the two polynomial norms

In x = log T, m(x) = T exp(−T/4) is everywhere positive, bounded and
square integrable. Multiplying a translated polynomial packet by m
gives an unshifted polynomial packet. Multiplication by m maps all of
log L² continuously into the averaging domain with its L¹ norm.
-/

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

open HalfFock.Dilation (basis basis_mem amp_square raw)
open GravStationary (Bivariate)

def mask (x : ℝ) := amp (1/4) x ^ 2

theorem mask_pos (x : ℝ) : 0 < mask x := sq_pos_of_pos (amp_pos _ _)

theorem mask_le (x : ℝ) : mask x ≤ 4 := by
  rw [mask,amp_square,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp ((1/4)*Real.exp x)]

theorem mask_continuous : Continuous mask := by unfold mask amp; fun_prop

theorem mask_mem : MemLp mask 2 volume := by
  have h : Integrable mask := by
    have e := basis_mem (by norm_num : (0:ℝ) < 1/4) 0
    have g := (memLp_two_iff_integrable_sq_norm e.1).mp e
    simpa only [basis,pow_zero,mul_one,Real.norm_eq_abs,sq_abs,mask] using g
  apply (memLp_two_iff_integrable_sq_norm mask_continuous.aestronglyMeasurable).mpr
  refine (h.const_mul 4).mono' (mask_continuous.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (mask_le _) (mask_pos _).le

private theorem mem (v : LogSpace) :
    MemLp (fun x => mask x • v x) 2 volume := by
  refine ((Lp.memLp v).const_smul (4:ℝ)).of_le
    (mask_continuous.stronglyMeasurable.smul (Lp.stronglyMeasurable v)).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (mask_pos x),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_right (mask_le _) (norm_nonneg _)

def masked (v : LogSpace) : LogSpace := (mem v).toLp _

theorem masked_ae (v : LogSpace) : ⇑(masked v) =ᵐ[volume] fun x => mask x • v x :=
  (mem v).coeFn_toLp

private theorem masked_add (v w : LogSpace) : masked (v+w) = masked v + masked w := by
  apply Lp.ext
  filter_upwards [masked_ae (v+w),masked_ae v,masked_ae w,Lp.coeFn_add (masked v) (masked w),
    Lp.coeFn_add v w] with x h a b c d
  rw [h,d,Pi.add_apply,c,Pi.add_apply,a,b,smul_add]

private theorem masked_smul (c : ℂ) (v : LogSpace) : masked (c • v) = c • masked v := by
  apply Lp.ext
  filter_upwards [masked_ae (c • v),masked_ae v,Lp.coeFn_smul c (masked v),
    Lp.coeFn_smul c v] with x h a b d
  rw [h,d,Pi.smul_apply,b,Pi.smul_apply,a,smul_comm]

def maskCLM : LogSpace →L[ℂ] LogSpace :=
  (show LogSpace →ₗ[ℂ] LogSpace from ⟨⟨masked,masked_add⟩,masked_smul⟩).mkContinuous 4 (by
    intro v
    change ‖masked v‖ ≤ 4 * ‖v‖
    have hn : ‖(4:ℝ) • v‖ = 4 * ‖v‖ := by rw [norm_smul]; norm_num
    rw [← hn]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [masked_ae v,Lp.coeFn_smul (4:ℝ) v] with x a b
    rw [a,b,Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (mask_pos _),
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_right (mask_le _) (norm_nonneg _))

private theorem masked_test (v : LogSpace) : maskCLM v ∈ Domain := by
  apply (test_iff _).mpr
  have h := mask_mem.integrable_mul (Lp.memLp v).norm
  refine h.mono' (Lp.memLp _).1 ?_
  filter_upwards [masked_ae v] with x h
  change ‖masked v x‖ ≤ _
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (mask_pos _)]
  exact le_rfl

def smooth : LogSpace →ₗ[ℂ] Domain := maskCLM.toLinearMap.codRestrict Domain masked_test

theorem smooth_ae (v : LogSpace) : ⇑(smooth v).val =ᵐ[volume] fun x => mask x • v x :=
  masked_ae _


private def transform (p : ℂ[X]) : ℂ[X] :=
  C (Real.exp (-(Real.log 2)/2):ℂ) * X *
    p.comp (C ((1/2:ℝ):ℂ) * X)

private theorem weight_mask (x : ℝ) :
    mask x * weight (x-Real.log 2) =
      weight x * (Real.exp (-(Real.log 2)/2) * Real.exp x) := by
  rw [weight,weight,mask,amp_square,amp,amp,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem raw_mask (x : ℝ) (p : ℂ[X]) :
    (mask x:ℂ) * raw p (x-Real.log 2) = raw (transform p) x := by
  rw [raw,raw,← mul_assoc,← Complex.ofReal_mul,weight_mask,transform,
    eval_mul,eval_mul,eval_C,eval_X,eval_comp,eval_mul,eval_C,eval_X,
    Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have h : Real.exp x / 2 = 1/2 * Real.exp x := by ring
  rw [h,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc]

private theorem masked_tensor (p : ℂ[X]) (y : Weighted) :
    maskCLM (shift (Real.log 2) (chart (tensor (WJ p) y))) =
      chart (tensor (WJ (transform p)) y) := by
  apply Lp.ext
  let v := chart (tensor (WJ p) y)
  filter_upwards [masked_ae (shift (Real.log 2) v),shift_ae (Real.log 2) v,
    (measurePreserving_sub_right volume (Real.log 2)).quasiMeasurePreserving.ae (chart_tensor p y),
    chart_tensor (transform p) y] with x a b d e
  change masked (shift (Real.log 2) v) x = _
  change v (x-Real.log 2) = _ at d
  rw [a,b,d,e,← Complex.coe_smul,smul_smul,raw_mask]

theorem smooth_packet (p : Bivariate) :
    ∃ q : Bivariate, polynomial q = smooth (shift (Real.log 2) (chart (J p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'+q',by simp only [map_add,hp',hq']⟩
  | monomial n f =>
    refine ⟨monomial n (transform f),Subtype.ext ?_⟩
    rw [polynomial_val,J_monomial,J_monomial]
    exact (masked_tensor f _).symm

private def mVec : Kin ℝ := mask_mem.toLp _

private theorem m_inner (v : LogSpace) :
    ∫ x, ‖(smooth v).val x‖ =
      ⟪mVec,((Lp.memLp v).norm.toLp _)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smooth_ae v,mask_mem.coeFn_toLp,(Lp.memLp v).norm.coeFn_toLp] with x h e d
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (mask_pos _)]
  unfold mVec
  rw [e,d,real_inner_comm]
  rfl

def averageMask (D : Dynamics Weighted) : LogSpace →L[ℂ] Weighted :=
  (D.average.comp smooth).mkContinuous ‖mVec‖ (by
    intro v
    have hn : ‖((Lp.memLp v).norm.toLp _)‖ = ‖v‖ := by
      have h : ∀ᵐ x ∂volume, ‖((Lp.memLp v).norm.toLp _) x‖ = ‖v x‖ := by
        filter_upwards [(Lp.memLp v).norm.coeFn_toLp] with x e
        simp [e]
      exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
        (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))
    rw [LinearMap.comp_apply,Dynamics.average_apply]
    apply (norm_integral_le_integral_norm _).trans
    simp only [LinearIsometryEquiv.norm_map]
    rw [m_inner,← hn]
    exact real_inner_le_norm _ _)

#print axioms smooth_packet
#print axioms averageMask
end ADM.Quantum.GravJoint.Rig
