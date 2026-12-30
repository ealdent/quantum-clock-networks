import ModularTime.InternalClock

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

theorem away_norm (t : ℝ) : ‖away t‖^2 = arc t ^ 2 := by
  rw [away,norm_mul,unimodular,one_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem pythagoras (t : ℝ) : cosine t ^ 2 + (19/9)*arc t ^ 2 = 1 := by
  rw [← speed_sq,arc,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ speed_pos.ne'),cosine,
    add_comm,Real.sin_sq_add_cos_sq]

def signal (t : ℝ) := ‖away t‖^2 / 3

theorem prob (t : ℝ) : signal t = 3/19 * Real.sin (Real.sqrt 19 * t / 3)^2 := by
  rw [signal,away_norm,arc,div_pow,speed_sq,speed,div_mul_eq_mul_div]
  ring

theorem preserved (t : ℝ) : ‖inPlace t‖^2 + signal t = 1 := by
  rw [signal,away_norm,inPlace,norm_mul,unimodular,one_mul,Complex.sq_norm,Complex.normSq_apply]
  norm_num
  linarith [pythagoras t]

/-- The internal transition probability has exact maximum 3/19,
and equals zero at the initial reading. -/
theorem change_visible : signal 0 = 0 ∧
    IsGreatest (range signal) (3/19) := by
  refine ⟨by rw [signal,initial.2];norm_num,⟨(Real.pi/2)/speed,?_⟩,?_⟩
  · rw [prob,← div_mul_eq_mul_div,← speed,mul_div_cancel₀ _ speed_pos.ne',Real.sin_pi_div_two]
    norm_num
  rintro _ ⟨t,rfl⟩
  rw [signal,away_norm]
  nlinarith [pythagoras t,sq_nonneg (cosine t)]

end ModularTime.RayModel
end
