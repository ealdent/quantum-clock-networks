import ClockFlow.TwoSquares

/-! Sharpness and uniqueness among all positive interior readings.
The measure conclusion is an equality on arbitrary continuous functions. -/
noncomputable section
namespace ClockFlow.Interval
open MeasureTheory Real
variable {s a b : ℝ} {f g : Field}

namespace Model
variable (p : Model s a b)

theorem centered_gap (h : Jet f g) (e : p.law.mean f = 0) : 0 ≤ p.law.form s f g := by
  let r := g*g - (s^2) • (f*f)
  have q : 0 ≤ (∫ x in (0:ℝ)..1, density s a x * r x + s^2*p.changeRate f g x) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    simpa only [r,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,sq] using p.pointwise f g x
  rw [intervalIntegral.integral_add ((p.density_cont.mul r.continuous).intervalIntegrable 0 1)
    ((continuous_const.mul (p.rate_cont f g)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => p.derivative_correction f g h x) ((p.rate_cont f g).intervalIntegrable 0 1),
    p.correction_left,p.correction_right f e] at q
  change 0 ≤ p.law.ν r + s^2*(-b*(f 1)^2-a*(f 0)^2) at q
  unfold r at q
  rw [map_sub,map_smul,smul_eq_mul] at q
  rw [Reading.form,e]
  change 0 ≤ p.law.ν (g*g) - s^2*((p.law.ν (f*f) + a*(f 0*f 0) + b*(f 1*f 1))-0^2)
  linarith

theorem sharp_gap : p.law.Gap s := by
  intro f g h
  let c := p.law.mean f
  let u := f - c • (1:Field)
  have z : p.law.mean u = 0 := by
    rw [show u = f - c • (1:Field) from rfl,map_sub,map_smul,p.law.mean_one,
      smul_eq_mul,mul_one]
    exact sub_self _
  have k : Jet u g := by
    intro x
    have d : ⇑u = fun x => f x - c := by funext y; simp [u]
    rw [d]
    exact (h x).sub_const c
  have t := p.centered_gap k z
  have w : u*u = f*f - (2*c) • f + (c^2) • (1:Field) := by
    ext x
    simp [u]
    ring
  rw [Reading.form,z,w,map_add,map_sub,map_smul,map_smul,p.law.mean_one,
    smul_eq_mul,smul_eq_mul] at t
  unfold c at t
  rw [Reading.form]
  linarith

theorem unique_law (L : Reading a b) (h : L.Gap s) : L.ν = p.law.ν := by
  apply LinearMap.ext
  exact fun f => L.forced p.rate h p.sat f

theorem sharp_iff (L : Reading a b) : L.Gap s ↔ L.ν = p.law.ν := by
  refine ⟨p.unique_law L,?_⟩
  intro eq f g h
  have q := p.sharp_gap _ _ h
  rw [Reading.form] at q ⊢
  simp only [Reading.mean,LinearMap.coe_mk,AddHom.coe_mk,eq]
  exact q

end Model
end ClockFlow.Interval
