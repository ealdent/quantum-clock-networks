import ModularTime.AreaPhaseCosine
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Finite polygonal estimates on the real unit sphere. These do not require
a tangent vector or differentiability of the curve sampled at the vertices. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y z : E}

def distAngle (x y : E) := arccos ⟪x,y⟫_ℝ

theorem cosine_unit (hx : ‖x‖=1) (hy : ‖y‖=1) :
    cos (distAngle x y) = ⟪x,y⟫_ℝ := by
  have hp := abs_real_inner_le_norm x y
  rw [hx,hy,mul_one] at hp
  exact cos_arccos (abs_le.mp hp).1 (abs_le.mp hp).2

theorem transverse_norm (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ‖x-⟪x,y⟫_ℝ • y‖ = sin (distAngle x y) := by
  rw [distAngle,sin_arccos]
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans ?_
  congr 1
  rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,hx,hy,norm_eq_abs,mul_one,sq_abs]
  ring

theorem triangle (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    distAngle x z ≤ distAngle x y + distAngle y z := by
  rcases le_total (distAngle x y+distAngle y z) π with h|h
  · have hi := abs_real_inner_le_norm (x-⟪x,y⟫_ℝ • y) (z-⟪z,y⟫_ℝ • y)
    rw [transverse_norm hx hy,transverse_norm hz hy] at hi
    rw [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hy,
      real_inner_comm y z] at hi
    have he : distAngle z y = distAngle y z := by unfold distAngle; rw [real_inner_comm]
    rw [he] at hi
    have hc : cos (distAngle x y+distAngle y z) ≤ ⟪x,z⟫_ℝ := by
      rw [cos_add,cosine_unit hx hy,cosine_unit hy hz]
      linarith only [(abs_le.mp hi).1]
    have h0 : 0 ≤ distAngle x y + distAngle y z :=
      add_nonneg (arccos_nonneg _) (arccos_nonneg _)
    exact (arccos_le_arccos hc).trans_eq (arccos_cos h0 h)
  exact (arccos_le_pi _).trans h

theorem chord_factor {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) π) :
    (1+cos t)*t^2 ≤ 4*(1-cos t) := by
  have hi := cosine_support ht 0
  rw [cos_zero] at hi
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  rw [sinSlope,if_neg h.ne'] at hi
  have hb : t*sin t ≤ 2*(1-cos t) := by
    apply le_of_mul_le_mul_left _ h
    field_simp at hi
    linarith only [hi]
  have hs := pow_le_pow_left₀ (mul_nonneg h.le (sin_nonneg_of_nonneg_of_le_pi h.le ht.2)) hb 2
  have hc : 0 < 1-cos t := sub_pos.mpr (by
    simpa only [cos_zero] using strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) ht h)
  apply le_of_mul_le_mul_left _ hc
  linarith only [hs,congrArg (t^2 * ·) (sin_sq_add_cos_sq t)]

theorem chord_bound (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (4-‖x-y‖^2)*distAngle x y^2 ≤ 4*‖x-y‖^2 := by
  have h := chord_factor (t:=distAngle x y) ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [cosine_unit hx hy] at h
  rw [norm_sub_sq_real,hx,hy]
  linarith only [h]

end ModularTime.Gowdy.HistoryReader.Date
