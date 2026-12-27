import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Triangle inequality for the ordinary unoriented angle in a real inner
product space (including the convention for zero vectors). In this pinned
Mathlib it appears as a proof_wanted in Unoriented.Basic. -/
namespace PathSphere
open InnerProductGeometry Real
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V}

theorem unit_cos (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : cos (angle x y) = ⟪x,y⟫ := by
  rw [cos_angle,hx,hy,mul_one,div_one]

theorem residual (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - ⟪x,y⟫ • y‖ = sin (angle x y) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg x y)).mp
  rw [norm_sub_sq_real,hx,real_inner_smul_right,norm_smul,hy,mul_one,
    Real.norm_eq_abs,sq_abs,sin_sq,unit_cos hx hy]
  ring

theorem cosine_sum (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    cos (angle x y + angle y z) ≤ cos (angle x z) := by
  have h := (abs_le.mp (abs_real_inner_le_norm (x - ⟪x,y⟫ • y) (z - ⟪z,y⟫ • y))).1
  rw [residual hx hy,residual hz hy,angle_comm z y,inner_sub_left,inner_sub_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hy,real_inner_comm y z] at h
  rw [Real.cos_add,unit_cos hx hy,unit_cos hy hz,unit_cos hx hz]
  linarith

theorem unit_triangle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angle x z ≤ angle x y + angle y z := by
  rcases le_total π (angle x y + angle y z) with h|h
  · exact (angle_le_pi x z).trans h
  exact (Real.strictAntiOn_cos.le_iff_ge
    ⟨add_nonneg (angle_nonneg _ _) (angle_nonneg _ _),h⟩
    ⟨angle_nonneg _ _,angle_le_pi _ _⟩).mp (cosine_sum hx hy hz)

theorem angle_triangle (x y z : V) : angle x z ≤ angle x y + angle y z := by
  by_cases hx : x = 0
  · rw [hx,angle_zero_left,angle_zero_left]
    exact le_add_of_nonneg_right (angle_nonneg _ _)
  by_cases hy : y = 0
  · rw [hy,angle_zero_right,angle_zero_left,add_halves]
    exact angle_le_pi _ _
  by_cases hz : z = 0
  · rw [hz,angle_zero_right,angle_zero_right]
    exact le_add_of_nonneg_left (angle_nonneg _ _)
  have u (v : V) (h : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have r := unit_triangle (u x hx) (u y hy) (u z hz)
  have s (v : V) (h : v ≠ 0) : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h)
  simpa only [angle_smul_left_of_pos _ _ (s x hx),angle_smul_left_of_pos _ _ (s y hy),
    angle_smul_right_of_pos _ _ (s y hy),angle_smul_right_of_pos _ _ (s z hz)] using r

end
end PathSphere
