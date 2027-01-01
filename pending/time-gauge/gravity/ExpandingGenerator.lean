import ExpandingLower

/-! # The limiting ADM constraint induces the Gaussian number operator at each fixed metric -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock
open HalfFock.Oscillator (amp generator number number_field number_lit)

theorem local_lapse (r f : R) (z : Q) :
    region.read z (times r (region.constant f)) = (r * nu z)*f := by
  rw [times,map_mul,Half.read_lapse,Region.read_const]
  rfl

theorem normalize_step {m : ℝ} (hm : 0 < m) (a b h e q : ℂ) :
    (amp m:ℂ)⁻¹ * (-(amp m:ℂ)⁻¹ * a + m * (amp m * b * h) + e * (m * q)) =
      m * (b * h - 2 * a + ((amp m:ℂ)⁻¹ * e) * q) := by
  have ha : 0 < amp m := Real.sqrt_pos.mpr (Oscillator.floor_pos hm)
  have he : (amp m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  linear_combination a * Oscillator.scale_idC hm

theorem induces {m : ℝ} (hm : 0 < m) (c : ℝ) (r : R) (p : P) (z : Q) :
    (limitNormal c m r ((matter m).pull p)).val z =
      (generator m (r * nu z) p).val (coordinate m z) := by
  induction p using polys_induction with
  | constant u =>
    rw [Label.pull_lit,map_smul,vacuum,smul_zero,w_zero,generator,LinearMap.smul_apply,
      number_lit,smul_zero,p_zero]
  | add p q ih ik =>
    rw [map_add,map_add,w_add,ih,ik,map_add,p_add]
  | step f p ih =>
    rw [matter_step,map_smul,commute_apply,excitation,LinearMap.add_apply,
      LinearMap.smul_apply,w_smul,w_add,w_add,w_smul,lower,raising hm,matter_at,
      mult_apply,ih,local_lapse]
    simp only [generator,LinearMap.smul_apply,p_smul,number_field,p_add,p_sub,p_mul,
      field_val,coord_probe]
    exact normalize_step hm _ _ _ _ _

#print axioms local_lapse
#print axioms normalize_step
#print axioms induces

end ADM.Quantum.Response
