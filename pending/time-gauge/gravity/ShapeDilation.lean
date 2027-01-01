import ShapeAdvection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A genuine smooth periodic vector field agreeing with a Euclidean
dilation on some neighborhood of any prescribed point. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open scoped ContDiff

private def denom (t : ℝ) : ℝ := Real.cos t + 2 * Real.smoothTransition (1 - 2 * Real.cos t)

private theorem denom_pos (t : ℝ) : 0 < denom t := by
  unfold denom
  by_cases h : 0 < Real.cos t
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - 2 * Real.cos t)]
  linarith [Real.neg_one_le_cos t]

private def angle (t : ℝ) := Real.arctan (Real.sin t / denom t)

private theorem angle_smooth : ContDiff ℝ ∞ angle := by
  have hd : ContDiff ℝ ∞ denom := Real.contDiff_cos.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))))
  exact Real.contDiff_arctan.comp (Real.contDiff_sin.div hd fun t => (denom_pos t).ne')

private theorem angle_periodic (t : ℝ) : angle (t + 2*Real.pi) = angle t := by
  simp only [angle,denom,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem angle_local : angle =ᶠ[𝓝 (0:ℝ)] id := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 1/2 < Real.cos t :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have hp := Real.pi_pos
  filter_upwards [h, lt_mem_nhds (show -(Real.pi/2) < 0 by linarith),
    gt_mem_nhds (show 0 < Real.pi/2 by linarith)] with t ht hlo hhi
  rw [angle,denom,Real.smoothTransition.zero_of_nonpos (by linarith : 1 - 2 * Real.cos t ≤ 0),
    mul_zero,add_zero,← Real.tan_eq_sin_div_cos,Real.arctan_tan hlo hhi,id_eq]

def dilation (x : Point) : Vec R := fun i =>
  ⟨fun y => angle (y i - x i), angle_smooth.comp ((contDiff_apply ℝ ℝ i).sub contDiff_const), by
    intro j y
    by_cases h : j = i
    · simpa only [Pi.add_apply,Pi.smul_apply,axis,if_pos h,smul_eq_mul,mul_one,
        add_sub_right_comm] using angle_periodic (y i - x i)
    · simp only [Pi.add_apply,Pi.smul_apply,axis,if_neg h,smul_eq_mul,mul_zero,add_zero]⟩

theorem dilation_local (x : Point) (i : I) :
    (fun y => eval y (dilation x i)) =ᶠ[𝓝 x] (fun y => y i - x i) := by
  have ht : Tendsto (fun y : Point => y i - x i) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (((continuous_apply i).sub (continuous_const (y := x i))).tendsto x)
  exact angle_local.comp_tendsto ht

theorem dilation_zero (x : Point) (i : I) : eval x (dilation x i) = 0 :=
  (dilation_local x i).eq_of_nhds.trans (sub_self _)

theorem dilation_deriv (x : Point) (i j : I) : ∀ᶠ y in 𝓝 x,
    eval y (chart.d i (dilation x j)) = if i = j then 1 else 0 := by
  filter_upwards [(dilation_local x j).fderiv (𝕜:=ℝ)] with y hy
  rw [d_eval,hy,((hasFDerivAt_apply (𝕜:=ℝ) j y).sub_const (x j)).fderiv]
  rfl

theorem dilation_div (x : Point) : eval x (chart.div (dilation x)) = 3 := by
  rw [Electric.Chart.div,map_sum]
  simp only [show ∀ i, eval x (chart.d i (dilation x i)) = 1 from fun i =>
    ((dilation_deriv x i i).self_of_nhds.trans (if_pos rfl))]
  norm_num

theorem dilation_dir (x : Point) (f : R) : eval x (chart.dir (dilation x) f) = 0 := by
  simp only [Electric.Chart.dir,map_sum,map_mul,dilation_zero,zero_mul,Finset.sum_const_zero]

#print axioms dilation_local
#print axioms dilation_deriv
#print axioms dilation_div
end ADM.Quantum.ShapeTime
