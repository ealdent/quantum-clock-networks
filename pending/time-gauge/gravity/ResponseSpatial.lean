import ResponseCurvature

/-! # Divergent and vanishing terms of a scaled normal constraint -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem spatial_path (z : Q) (r : R) (t : ℝ) :
    region.calculus.value (path z t) (Half.subleading r) =
      Real.exp (-1/3*t) * region.calculus.value z (curve r) +
      Real.exp (-7/3*t) * region.calculus.value z (gradTerm r) := by
  rw [path,scale_free,fixed_free,mul_add,← mul_assoc _ (Real.exp (-t)^2),
    pow_two,← Real.exp_add,← Real.exp_add,show -1/3*t+(-t + -t) = -7/3*t by ring]

theorem spatial_normalized (z : Q) (r : R) (t : ℝ) :
    Real.exp t * region.calculus.value (path z t) (Half.subleading r) =
      Real.exp (2/3*t) * region.calculus.value z (curve r) +
      Real.exp (-4/3*t) * region.calculus.value z (gradTerm r) := by
  rw [spatial_path,mul_add,← mul_assoc,← mul_assoc (Real.exp t) (Real.exp (-7/3*t)),
    ← Real.exp_add,← Real.exp_add,show t + -1/3*t = 2/3*t by ring,show t + -7/3*t = -4/3*t by ring]

theorem potential_conj (r : R) (t : ℝ) :
    ex t • conj t (mult (Half.subleading r)) =
      ex (2/3*t) • mult (curve r) + ex (-4/3*t) • mult (gradTerm r) := by
  rw [conj_mult]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  have h := congrArg Complex.ofReal (spatial_normalized z r t)
  simp only [LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mult_apply,pull_value,
    ex,← mul_assoc,← add_mul]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,h]

#print axioms spatial_path
#print axioms spatial_normalized
#print axioms potential_conj

end ADM.Quantum.Response
