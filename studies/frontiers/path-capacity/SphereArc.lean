import Frontiers.path_capacity.extensions.SphereTriangle

/-! Constant speed spherical interpolation between two unit vectors
at most a right angle apart, including a constant path for equal vectors. -/
namespace PathSphere
open Real InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V}

theorem unit_eq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (e : angle x y = 0) : x = y := by
  rw [← sub_eq_zero,← norm_eq_zero,norm_sub_eq_abs_sub_norm_of_angle_eq_zero e,
    hx,hy,sub_self,abs_zero]

theorem normal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (u : 0 < angle x y) (v : angle x y ≤ π/2) :
    ∃ z : V, ‖z‖ = 1 ∧ ⟪x,z⟫ = 0 ∧ cos (angle x y) • x + sin (angle x y) • z = y := by
  have h := sin_pos_of_pos_of_lt_pi u (by linarith [pi_pos])
  refine ⟨(sin (angle x y))⁻¹ • (y - ⟪y,x⟫ • x),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),residual hy hx,angle_comm y x,
      inv_mul_cancel₀ h.ne']
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hx,real_inner_comm y x,one_pow,mul_one,sub_self,mul_zero]
  rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul,unit_cos hx hy,real_inner_comm x y,
    add_sub_cancel]

def circle (x z : V) (s : ℝ) := cos s • x + sin s • z

theorem circle_dot (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h : ⟪x,z⟫ = 0) (s t : ℝ) :
    ⟪circle x z s,circle x z t⟫ = cos (t-s) := by
  simp [circle,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hx,hz,h,show ⟪z,x⟫ = 0 by rw [real_inner_comm,h],cos_sub,mul_comm]

theorem interpolate (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : angle x y ≤ π/2) :
    ∃ f : ℝ → V, Continuous f ∧ (∀ t, ‖f t‖ = 1) ∧ f 0 = x ∧ f (angle x y) = y ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ angle x y → angle (f s) (f t) = t-s := by
  rcases (angle_nonneg x y).eq_or_lt with e|e
  · have g := unit_eq hx hy e.symm
    refine ⟨fun _ => x,continuous_const,fun _ => hx,rfl,g,?_⟩
    intro s t a b c
    rw [show angle x x = 0 from g.symm ▸ e.symm]
    linarith
  obtain ⟨z,hz,h,l⟩ := normal hx hy e v
  have u (s : ℝ) : ‖circle x z s‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,circle_dot hx hz h,sub_self,cos_zero,one_pow]
  refine ⟨circle x z,by unfold circle;fun_prop,u,by simp [circle],l,?_⟩
  intro s t a b c
  rw [angle,u,u,mul_one,div_one,circle_dot hx hz h,arccos_cos (by linarith)
    (by linarith [pi_pos])]

end
end PathSphere
