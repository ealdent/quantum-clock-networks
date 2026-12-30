import ModularTime.Rays
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable (p : Coordinate)

theorem intensity (x : ℝ) :
    ‖wave p x‖^2 = p.a^2 * Real.exp (-(p.a^2*x)) := by
  rw [wave,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,damp,
    sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem normal : unit (wave p) := by
  unfold unit
  simp_rw [intensity,← neg_mul]
  have h := sq_pos_of_pos p.pos
  rw [integral_const_mul,line,integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp [h.ne']

theorem positive : 0 < weight (wave p) := by
  have a : 0 < (3:ℝ)/2 := by norm_num
  have h := sq_pos_of_pos p.pos
  unfold weight
  simp_rw [intensity,mul_left_comm (Real.sqrt _) (p.a^2),
    Real.sqrt_eq_rpow,show (1:ℝ)/2 = 3/2-1 by norm_num]
  rw [integral_const_mul,line,Real.integral_rpow_mul_exp_neg_mul_Ioi a h]
  exact mul_pos h (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos a))

def companion (x : ℝ) : ℂ := p.a * Real.sqrt x * wave p x

theorem preimage : lift (wave p) (companion p) := by
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x h
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro y k
  have d : (Real.sqrt (x+y):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (add_pos h k)).ne'
  rw [eq_div_iff d,companion,wave,wave,wave,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem realizes : reading (wave p) := by
  refine ⟨normal p,companion p,p.a * weight (wave p),preimage p,
    mul_pos p.pos (positive p),?_⟩
  rw [Complex.ofReal_mul]
  exact tilt (A := ↑p.a) (z := pole p) (preimage p) (Eventually.of_forall fun _ => rfl)

end ModularTime.RayModel
end
