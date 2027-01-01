import ModularTime.AreaOrbit
import ModularTime.AreaOrbitBlocks

/-! Pullback velocity for the action of unimodular matrices on
pure covariances. The smooth nonlinear part has a global Lipschitz
constant independent of the magnitude of the Gaussian draw. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Cov
set_option maxHeartbeats 1120000

def tangent (r d ω : ℝ) (A : Cov) : Cov :=
  ⟨2*(r*A.P+(d+ω)*A.R),2*((d-ω)*A.R-r*A.Q),(d+ω)*A.Q+(d-ω)*A.P⟩

def velocity (a b z : ℂ) : ℂ := a*(width ‖z‖:ℝ)+b*z

theorem act (r d ω : ℝ) (z : ℂ) :
    let w := width ‖z‖
    let B := tangent r d ω ⟨w+z.re,w-z.re,z.im⟩
    ((B.P-B.Q)/2,B.R) =
      let v := velocity (2*((r:ℂ)+Complex.I*d)) (-2*Complex.I*ω) z
      (v.re,v.im) := by
  simp only [tangent,velocity,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,
    Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,Prod.mk.injEq]
  constructor <;> ring

theorem width_one_side (x y : ℝ) : width x-width y ≤ |x-y| := by
  have ha := width_pos y
  have h1 := abs_le.mpr (show -width y ≤ y ∧ y ≤ width y by
    constructor <;> nlinarith only [ha,width_sq y])
  rw [sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (by positivity)
  have h2 : (x-y)*y ≤ |x-y| * width y :=
    (le_abs_self ((x-y)*y)).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  rw [width_sq,add_sq,sq_abs,width_sq]
  linarith only [h2]

theorem velocity_lip (a b z y : ℂ) :
    ‖velocity a b z-velocity a b y‖ ≤ (‖a‖+‖b‖)*‖z-y‖ := by
  have h : |width ‖z‖-width ‖y‖| ≤ |‖z‖-‖y‖| := by
    apply abs_sub_le_iff.mpr
    refine ⟨width_one_side _ _,?_⟩
    rw [abs_sub_comm]
    exact width_one_side _ _
  rw [velocity,velocity,add_sub_add_comm,← mul_sub,← mul_sub,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h.trans (abs_norm_sub_norm_le z y)) (norm_nonneg _)) le_rfl

theorem velocity_residual (a b z c : ℂ) :
    ‖velocity a b z-c‖ ≤ ‖a-c‖+(‖a‖+‖b‖)*‖z‖ := by
  have h := velocity_lip a b z 0
  rw [show velocity a b 0 = a by simp [velocity,width],sub_zero] at h
  rw [add_comm]
  rw [← sub_add_sub_cancel (velocity a b z) a c]
  exact (norm_add_le _ _).trans (add_le_add h le_rfl)

end ModularTime.Gowdy.Typical
