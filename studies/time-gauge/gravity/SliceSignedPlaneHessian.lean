import SliceSignedPlaneFirst

/-! # Exact Fréchet Hessian of the signed tilt -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

namespace Plane
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Plane Ω)

theorem first_product : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w ξ,
    along v p.d x ξ * along w p.d x ξ =
      (p.r ξ)^2 * (p.B x v ξ * p.B x w ξ / p.Q x ξ) := by
  filter_upwards [p.first_d,p.Q_pos] with x hx hq
  intro v w ξ
  rw [← mul_div_assoc,eq_div_iff (hq ξ).ne']
  apply mul_left_cancel₀ (pow_ne_zero 2 (p.ne ξ))
  calc
    _ = ((p.r ξ)^2 * p.Q x ξ) * (along v p.d x ξ * along w p.d x ξ) := by ring
    _ = (p.d x ξ * along v p.d x ξ) * (p.d x ξ * along w p.d x ξ) := by
      rw [← p.d_sq x ξ (hq ξ)]
      ring
    _ = _ := by rw [hx,hx]; ring

theorem second_d : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w ξ,
    p.d x ξ * fderiv ℝ (fderiv ℝ p.d) x v w ξ = -p.H x v w ξ := by
  filter_upwards [p.d_smooth,p.first_d.eventually_nhds,p.first_product] with x h₃ h₁ hp
  intro v w ξ
  have hd := h₃.differentiableAt (by norm_num)
  have h₂ : ContDiffAt ℝ 2 p.d x := h₃.of_le (by norm_num)
  have hw := (along_smooth h₂ (m:=1) (by norm_num) w).differentiableAt le_rfl
  have hb : DifferentiableAt ℝ (fun y => p.B y w) x := by unfold B; fun_prop
  have he : p.d * along w p.d =ᶠ[𝓝 x] (fun y => -(p.r^2) * p.B y w) := by
    filter_upwards [h₁] with y hy
    exact ContinuousMap.ext (hy w)
  have h := congrArg (fun A : C(Ω,ℝ) => A ξ) (differentiate hd hw hb he v)
  rw [along_along h₂] at h
  change p.d x ξ * fderiv ℝ (fderiv ℝ p.d) x v w ξ +
    along w p.d x ξ * along v p.d x ξ = -(p.r ξ)^2 * along v (fun y => p.B y w) x ξ at h
  rw [mul_comm (along w p.d x ξ),hp,p.along_B] at h
  unfold H
  linarith only [h]

/-- The sign of the launch is retained when dividing by the actual signed root. -/
theorem second_div : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w ξ,
    -fderiv ℝ (fderiv ℝ p.d) x v w ξ = p.H x v w ξ / p.d x ξ := by
  filter_upwards [p.second_d,p.Q_pos] with x hh hq
  intro v w ξ
  rw [eq_div_iff (p.d_ne x ξ (hq ξ)),neg_mul,mul_comm,hh,neg_neg]

#print axioms first_product
#print axioms second_d
#print axioms second_div
end Plane
end ADM.Slice.Signed
