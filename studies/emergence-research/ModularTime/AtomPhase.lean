import ModularTime.CopiesBound

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

def coeff (z : ℂ) : ℂ := (1+z)/(Real.sqrt 2:ℝ)
def phase (z : ℂ) := -(1+z)/(1+conj z)
def odds (z : ℂ) := gap z / ‖coeff z‖^2

variable {z w : ℂ}

theorem plus_one (a : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro e
  have g : z = -1 := by linear_combination e
  simp [g] at a

theorem plus_bar (a : ‖z‖ < 1) : 1+conj z ≠ 0 :=
  plus_one (by simpa using a)

theorem coef_ne (a : ‖z‖ < 1) : coeff z ≠ 0 :=
  div_ne_zero (plus_one a) (Complex.ofReal_ne_zero.mpr (by positivity))

theorem odds_pos (a : ‖z‖ < 1) : 0 < odds z :=
  div_pos (gap_pos a) (pow_pos (norm_pos_iff.mpr (coef_ne a)) _)

theorem unit_phase (a : ‖z‖ < 1) : ‖phase z‖ = 1 := by
  rw [phase,norm_div,norm_neg,← map_one (conj : ℂ →+* ℂ),← map_add,
    RCLike.norm_conj,map_one,div_self (norm_ne_zero_iff.mpr (plus_one a))]

theorem transform (a : ‖z‖ < 1) (b : ‖w‖ < 1) :
    phase z * (1-((gap z:ℂ)/coeff z)*(coeff w*(1/(1-conj z*w)))) = pivot z w := by
  have m := plus_one a
  have n := plus_bar a
  have u := separated (member.mpr a.le) b
  have r : ((Real.sqrt 2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show (gap z:ℂ) = 1-conj z*z by simp [gap,Complex.conj_mul'],phase,coeff,coeff,pivot]
  field_simp
  ring

end ModularTime.Comparison.Noise
end
