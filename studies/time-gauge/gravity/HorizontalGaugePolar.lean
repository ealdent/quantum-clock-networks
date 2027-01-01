import HorizontalGaugeBilinear

/-! # Polarizing the one-state scalar kinetic identity

It suffices to impose the form identity for primitive averages on
vectors of any common stable subspace. No product rule is assumed.
-/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

namespace Primitive

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Submodule ℂ (State μ)} {K : D →ₗ[ℂ] State μ}
    {f g a b : Ω → ℝ}

theorem symm (x y : State μ) : overlap x y = overlap y x := by
  funext z
  exact inner_re_symm (𝕜:=ℂ) (x z) (y z)

theorem unique {x y z : State μ} (ha : ActsOn x y f) (hb : ActsOn x z f) : y = z :=
  by
    apply Lp.ext
    filter_upwards [ha,hb] with w hw hv
    exact hw.trans hv.symm

theorem pair {x y : State μ} (h : ActsOn x y f) (u : State μ) :
    overlap u y =ᵐ[μ] fun z => f z * overlap u x z := by
  filter_upwards [h] with z hz
  rw [overlap,overlap,hz,← smul_eq_mul (↑(f z):ℂ) (x z),inner_smul_right]
  simp

theorem through {x y t : State μ} (h : ActsOn x y f) (k : ActsOn y t g) :
    ActsOn x t (g*f) := by
  filter_upwards [h,k] with z hz kz
  rw [kz,hz,Pi.mul_apply,Complex.ofReal_mul,mul_assoc]

theorem sum_sq (x y : State μ) :
    overlap (x+y) (x+y) =ᵐ[μ] fun z =>
      overlap x x z + overlap y y z + 2 * overlap x y z := by
  filter_upwards [Lp.coeFn_add x y] with z hz
  have he : (⟪y z,x z⟫_ℂ).re = (⟪x z,y z⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) (y z) (x z)
  simp only [overlap,hz,Pi.add_apply,inner_add_left,inner_add_right,Complex.add_re,he]
  ring

def Skew (K : D →ₗ[ℂ] State μ) :=
  ∀ x y : D, (⟪K x,y.val⟫_ℂ).re + (⟪K y,x.val⟫_ℂ).re = 0

structure Weak (K : D →ₗ[ℂ] State μ) (f a : Ω → ℝ) : Prop where
  ok : ∀ x y : D, Integrable (fun z => a z * overlap x.val y.val z) μ
  test : ∀ x : D, ∃ y : D, ActsOn x.val y.val f ∧
    (⟪K x,y.val⟫_ℂ).re = ∫ z, a z * overlap x.val x.val z ∂μ

theorem Weak.at_pair (h : Weak K f a) {x u : D} (hu : ActsOn x.val u.val f) :
    (⟪K x,u.val⟫_ℂ).re = ∫ z, a z * overlap x.val x.val z ∂μ := by
  obtain ⟨w,hw,eq⟩ := h.test x
  rw [unique hu hw,eq]

theorem Weak.polarize (h : Weak K f a) {x y u v : D}
    (hu : ActsOn x.val u.val f) (hv : ActsOn y.val v.val f) :
    (⟪K x,v.val⟫_ℂ).re + (⟪K y,u.val⟫_ℂ).re =
      2 * (∫ z, a z * overlap x.val y.val z ∂μ) := by
  have hs : ActsOn (x+y : D).val (u+v : D).val f := by
    filter_upwards [hu,hv,Lp.coeFn_add x.val y.val,Lp.coeFn_add u.val v.val] with z hx hy hl hr
    change (u.val+v.val) z = _ * (x.val+y.val) z
    simp only [hl,hr,Pi.add_apply,hx,hy,mul_add]
  have he := h.at_pair hs
  rw [map_add,Submodule.coe_add,inner_add_left,inner_add_right,inner_add_right,
    Complex.add_re,Complex.add_re,Complex.add_re,h.at_pair hu,h.at_pair hv] at he
  have eq : (fun z => a z * overlap (x.val+y.val) (x.val+y.val) z) =ᵐ[μ]
      fun z => (a z * overlap x.val x.val z + a z * overlap y.val y.val z) +
        2 * (a z * overlap x.val y.val z) := by
    filter_upwards [sum_sq x.val y.val] with z hz
    rw [hz]
    ring
  have hi : Integrable (fun z => a z * overlap x.val x.val z + a z * overlap y.val y.val z) μ :=
    (h.ok x x).add (h.ok y y)
  rw [Submodule.coe_add,integral_congr_ae eq,
    integral_add hi ((h.ok x y).const_mul 2),
    integral_add (h.ok x x) (h.ok y y),integral_const_mul] at he
  linarith

#print axioms Weak.polarize
end Primitive
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
