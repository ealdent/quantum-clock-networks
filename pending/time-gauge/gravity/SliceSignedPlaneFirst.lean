import SliceSignedPlaneSmooth
import SliceSignedCurl

/-! # Differentiating the quadratic defining the signed characteristic -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

namespace Plane
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Plane Ω)


theorem along_Q (x v : ℝ × ℝ) (ξ : Ω) :
    along v p.Q x ξ = -2 * p.B x v ξ := by
  have h₁ := (hasFDerivAt_const (𝕜:=ℝ) (1:C(Ω,ℝ)) x).sub p.c.hasFDerivAt
  have hm : HasFDerivAt p.M p.M x := by
    exact ContinuousLinearMap.hasFDerivAt (E:=ℝ × ℝ) (F:=(ℝ × ℝ) →L[ℝ] C(Ω,ℝ)) (𝕜:=ℝ) p.M
  have h₂ := hm.clm_apply (hasFDerivAt_id (𝕜:=ℝ) x)
  have h := (h₁.mul h₁).sub h₂
  rw [along,show p.Q = fun y => (1-p.c y)*(1-p.c y) - p.M y y from
    funext fun y => by rw [Q,pow_two]]
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] C(Ω,ℝ) => L v ξ) h.fderiv).trans ?_
  change (1-p.c x ξ)*(0-p.c v ξ) + (1-p.c x ξ)*(0-p.c v ξ) -
    (p.M x v ξ + p.M v x ξ) = _
  rw [p.B_apply,p.symm v x]
  ring

theorem along_B (x v w : ℝ × ℝ) (ξ : Ω) :
    along v (fun y => p.B y w) x ξ = p.M v w ξ - p.c v ξ * p.c w ξ := by
  have h₁ := (hasFDerivAt_const (𝕜:=ℝ) (1:C(Ω,ℝ)) x).sub p.c.hasFDerivAt
  have hm : HasFDerivAt p.M p.M x := by
    exact ContinuousLinearMap.hasFDerivAt (E:=ℝ × ℝ) (F:=(ℝ × ℝ) →L[ℝ] C(Ω,ℝ)) (𝕜:=ℝ) p.M
  have h₂ := hm.clm_apply (hasFDerivAt_const (𝕜:=ℝ) w x)
  have h := (h₁.mul (hasFDerivAt_const (𝕜:=ℝ) (p.c w) x)).add h₂
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] C(Ω,ℝ) => L v ξ) h.fderiv).trans ?_
  change (1-p.c x ξ)*0 + p.c w ξ*(0-p.c v ξ) + (p.M x 0 ξ + p.M v w ξ) = _
  rw [map_zero,ContinuousMap.zero_apply]
  ring

theorem d_sq (x : ℝ × ℝ) (ξ : Ω) (hq : 0 < p.Q x ξ) :
    (p.d x ξ)^2 = (p.r ξ)^2 * p.Q x ξ := by
  rw [p.d_apply,mul_pow,Real.sq_sqrt hq.le]

theorem d_ne (x : ℝ × ℝ) (ξ : Ω) (hq : 0 < p.Q x ξ) : p.d x ξ ≠ 0 :=
  mul_ne_zero (p.ne ξ) (Real.sqrt_pos.mpr hq).ne'

theorem differentiate {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g h : (ℝ × ℝ) → A} {x : ℝ × ℝ} {a : A}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x)
    (he : f*g =ᶠ[𝓝 x] fun y => a * h y) (v : ℝ × ℝ) :
    f x * along v g x + g x * along v f x = a * along v h x := by
  rw [← along_mul hf hg,along,he.fderiv_eq,fderiv_fun_mul (differentiableAt_const a) hh,
    (hasFDerivAt_const (𝕜:=ℝ) a x).fderiv]
  change a * along v h x + h x * 0 = _
  rw [mul_zero,add_zero]

theorem first_d : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v ξ,
    p.d x ξ * along v p.d x ξ = -(p.r ξ)^2 * p.B x v ξ := by
  have he : p.d*p.d =ᶠ[𝓝 (0:ℝ × ℝ)] fun y => p.r^2 * p.Q y := by
    filter_upwards [p.Q_pos] with y hy
    ext ξ
    exact (pow_two (p.d y ξ)).symm.trans (p.d_sq y ξ (hy ξ))
  filter_upwards [p.d_smooth,he.eventually_nhds] with x hx hh
  intro v ξ
  have hd := hx.differentiableAt (by norm_num)
  have hq : DifferentiableAt ℝ p.Q x := by unfold Q; fun_prop
  have h := congrArg (fun A : C(Ω,ℝ) => A ξ) (differentiate hd hd hq hh v)
  change p.d x ξ * along v p.d x ξ + p.d x ξ * along v p.d x ξ =
    (p.r ξ)^2 * along v p.Q x ξ at h
  rw [p.along_Q] at h
  linarith only [h]

#print axioms along_Q
#print axioms along_B
#print axioms first_d
end Plane
end ADM.Slice.Signed
