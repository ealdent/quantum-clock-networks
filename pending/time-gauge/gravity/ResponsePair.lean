import ResponseScale

/-! # The two weights in the mixed Hessian pairing -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem cube_scale (u : R) (t : ℝ) :
    (Real.exp (-t) • u)^3 = Real.exp (-3*t) • u^3 := by
  rw [pow_succ,pow_succ,pow_one,pow_succ,pow_succ,pow_one]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add]
  rw [show -t+(-t + -t) = -3*t by ring]

theorem matter_pair (z : Q) (r : R) (p q : Fields J) :
    matterPair z r p q = p none * (r * half R * nu z ^ 3 * q none) := by
  rw [matterPair,coefficient_read,← nu_sq]
  change p none * (r * nu z * half R * nu z ^ 2 * q none) = _
  ring

theorem grav_path (z : Q) (r : R) (t : ℝ) (p q : Fields J) :
    gravPair (path z t) r p q =
      Real.exp (-3*t) • gravPair z r (jac t p) (jac t q) := by
  rw [gravPair,gravPair,path_nu,cube_scale,mul_smul_comm,smul_mul_assoc,
    jac_pack,jac_pack,symbol_transfer]

theorem matter_path (z : Q) (r : R) (t : ℝ) (p q : Fields J) :
    matterPair (path z t) r p q =
      Real.exp (-t) • matterPair z r (jac t p) (jac t q) := by
  rw [matter_pair,matter_pair,path_nu,cube_scale]
  have h (w : Fields J) : jac t w none = Real.exp (-t) • w none := rfl
  simp only [h,mul_smul_comm,smul_mul_assoc,smul_smul,← Real.exp_add]
  rw [show -t+(-t + -t) = -3*t by ring]

theorem mixed_value (z : Q) (r : R) (a b : L) :
    region.calculus.value z (Half.halfGamma r a b) =
      avg (gravPair z r (region.mom z a) (region.mom z b) +
        matterPair z r (region.mom z a) (region.mom z b)) := by
  rw [Half.halfGamma_at,((normal _ _ _).sym z).on_atom]
  exact normal_pair _ _ _ _

theorem gamma_dilation (z : Q) (r : R) (t : ℝ) (a b : L) :
    region.calculus.value (path z t) (Half.halfGamma r a b) =
      Real.exp (-3*t) * region.calculus.value z (Half.halfGamma r (pull t a) (pull t b)) +
      (Real.exp (-t)-Real.exp (-3*t)) *
        region.calculus.value z ((scalarNormal r).N (pull t a) (pull t b)) := by
  rw [mixed_value,mixed_value,scalar_gamma,pull_mom,pull_mom,grav_path,matter_path]
  simp only [matterPair,map_add,map_smul,smul_eq_mul]
  ring

#print axioms cube_scale
#print axioms grav_path
#print axioms matter_path
#print axioms gamma_dilation

end ADM.Quantum.Response
