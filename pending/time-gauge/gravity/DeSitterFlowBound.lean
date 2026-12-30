import DeSitterFlowFrame
import DeSitterFlowBoxes

/-! # Exact squeeze and an ultraviolet bound at arbitrary finite times

The first-order term in Ha/k is a rotation precisely at d = 1. In this
frame the norm of the antilinear coefficient of each individual column
pair is exactly (Ha/k)²/2, independent of its phase. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def scale (c t : ℝ) := |hubble c| * size c t
def cost (c t : ℝ) := scale c t ^ 2 / 2

def slope (d b : ℝ) := √((1-d)^2 + d^2 * b^2) / 2

theorem scale_nonneg (c t : ℝ) : 0 ≤ scale c t :=
  mul_nonneg (abs_nonneg _) (size_pos _ _).le

theorem scale_ne {c s t : ℝ} (hc : c ≠ 0) (hd : s ≠ t) : scale c s ≠ scale c t := by
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  exact fun e => rates_separate hc hd (mul_left_cancel₀ (abs_ne_zero.mpr h) e)

theorem slope_nonneg (d b : ℝ) : 0 ≤ slope d b := by unfold slope; positivity

theorem slope_mono (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    slope d a ≤ slope d b :=
  div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) (sq_nonneg d)) _)) (by norm_num)

theorem slope_zero (d : ℝ) : slope d 0 = |1-d| / 2 := by
  simp [slope,sqrt_sq_eq_abs]

theorem shear_beta (d v : ℝ) : ‖(shear d v).beta‖ = |v| * slope d |v| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (slope_nonneg _ _))).mp
  rw [Step.beta_sq,slope,mul_pow,div_pow,sq_sqrt (by positivity),sq_abs]
  simp only [shear]
  ring

theorem frame_beta (d c t : ℝ) {k : ℝ} (hk : 0 < k) :
    ‖(frame d c k t).beta‖ = scale c t / k * slope d (scale c t / k) := by
  rw [frame,beta_rot,shear_beta,u,abs_div,abs_mul,abs_of_pos (size_pos c t),abs_of_pos hk]
  rfl

theorem frame_beta_plain (c t : ℝ) {k : ℝ} (hk : 0 < k) :
    ‖(frame 0 c k t).beta‖ = scale c t / (2*k) := by
  rw [frame_beta _ _ _ hk]
  simp [slope]
  ring

theorem frame_beta_corrected (c t : ℝ) {k : ℝ} (hk : 0 < k) :
    ‖(frame 1 c k t).beta‖ = cost c t / k^2 := by
  rw [frame_beta _ _ _ hk,slope,sub_self,zero_pow (by norm_num : 2 ≠ 0),one_pow,one_mul,
    zero_add,sqrt_sq (div_nonneg (scale_nonneg _ _) hk.le),cost]
  ring

theorem frame_square (c t : ℝ) : Square (fun k => frame 1 c k t) :=
  square_of_bound (A := cost c t) fun _ h =>
    (frame_beta_corrected c t (zero_lt_one.trans_le h)).le

theorem corrected_bound (c s t : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    ‖(corrected c k s t).beta‖ ≤
      (cost c s + cost c t + 2*cost c s*cost c t) / k^2 := by
  have h := transfer_upper (frame_det 1 c k s) (frame_det 1 c k t)
  have hp := zero_lt_one.trans_le hk
  rw [frame_beta_corrected c s hp,frame_beta_corrected c t hp] at h
  refine h.trans ?_
  have a : 0 ≤ cost c s := by unfold cost; positivity
  have b : 0 ≤ cost c t := by unfold cost; positivity
  have e : 1 ≤ k^2 := one_le_pow₀ hk
  have f := div_le_self b e
  calc
    _ ≤ cost c s/k^2 + cost c t/k^2 + 2*(cost c s/k^2)*cost c t :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left f (by positivity))
    _ = _ := by ring

theorem corrected_square (c s t : ℝ) : Square (fun k => corrected c k s t) :=
  square_of_bound fun _ hk => corrected_bound c s t hk

#print axioms shear_beta
#print axioms frame_beta_plain
#print axioms frame_beta_corrected
#print axioms frame_square
#print axioms corrected_bound
#print axioms corrected_square

end ADM.Quantum.HJ.Flow.DeSitter
