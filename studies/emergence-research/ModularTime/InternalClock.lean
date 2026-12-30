import ModularTime.PlaneMaps

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def speed := Real.sqrt 19 / 3
def cosine (t : ℝ) := Real.cos (speed*t)
def arc (t : ℝ) := Real.sin (speed*t) / speed

theorem speed_sq : speed^2 = 19/9 := by
  rw [speed,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem speed_pos : 0 < speed := by unfold speed;positivity

theorem darc (t : ℝ) : HasDerivAt (fun s => (arc s:ℂ)) (cosine t:ℂ) t := by
  apply HasDerivAt.ofReal_comp
  simpa [cosine,arc,speed_pos.ne'] using
    (((hasDerivAt_id' t).const_mul speed).sin.div_const speed)

theorem dcos (t : ℝ) : HasDerivAt (fun s => (cosine s:ℂ)) (-(19/9)*(arc t:ℂ)) t := by
  have h : -Real.sin (speed*t) * (speed*1) = -(19/9)*arc t := by
    have a := speed_pos.ne'
    rw [← speed_sq,arc]
    field_simp
  have k := ((hasDerivAt_id' t).const_mul speed).cos
  rw [h] at k
  simpa [cosine] using k.ofReal_comp

def common (t : ℝ) := Complex.exp ((-(5/3)*Complex.I)*t)

theorem dcommon (t : ℝ) : HasDerivAt common (common t * (-(5/3)*Complex.I)) t := by
  unfold common
  simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul (-(5/3)*Complex.I)).cexp

theorem unimodular (t : ℝ) : ‖common t‖ = 1 := by
  rw [common,Complex.norm_exp]
  norm_num

def inPlace (t : ℝ) : ℂ := common t * (cosine t + (4/3)*Complex.I * arc t)
def away (t : ℝ) : ℂ := common t * (Complex.I * arc t)

/-- The initial state is the normalized projection of the
stationary ray. The two frame directions have squared norms 6
and 2 and both coefficients are in units of 1/sqrt(6). -/
theorem initial : inPlace 0 = 1 ∧ away 0 = 0 := by
  simp [inPlace,away,common,cosine,arc]

theorem first_row (t : ℝ) :
    HasDerivAt inPlace (-Complex.I*(op 0 0 * inPlace t + op 0 1 * away t)) t := by
  convert (dcommon t).mul ((dcos t).add ((darc t).const_mul (4/3*Complex.I))) using 1
  simp [inPlace,away,op]
  ring_nf
  norm_num
  ring

theorem last_row (t : ℝ) :
    HasDerivAt away (-Complex.I*(op 1 0 * inPlace t + op 1 1 * away t)) t := by
  convert (dcommon t).mul ((darc t).const_mul Complex.I) using 1
  simp [inPlace,away,op]
  ring_nf

end ModularTime.RayModel
end
