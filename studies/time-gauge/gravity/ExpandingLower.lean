import ExpandingCylinder

/-! # Unshifted scalar momentum differentiates the actual cylinder coordinates -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock
open HalfFock.Oscillator (amp)

theorem commute_apply (A B : Op) (p : Wave) : A (B p) = br A B p + B (A p) :=
  (sub_add_cancel _ _).symm

theorem w_add (v w : Wave) (z : Q) : (v+w).val z = v.val z + w.val z := rfl
theorem w_smul (u : ℂ) (v : Wave) (z : Q) : (u • v).val z = u * v.val z := rfl
theorem w_zero (z : Q) : (0:Wave).val z = 0 := rfl
theorem p_add (v w : P) (x : R) : (v+w).val x = v.val x + w.val x := rfl
theorem p_sub (v w : P) (x : R) : (v-w).val x = v.val x - w.val x := rfl
theorem p_smul (u : ℂ) (v : P) (x : R) : (u • v).val x = u * v.val x := rfl
theorem p_mul (v w : P) (x : R) : (v*w).val x = v.val x * w.val x := rfl
theorem p_zero (x : R) : (0:P).val x = 0 := rfl

theorem matter_at (m : ℝ) (p : P) (z : Q) :
    ((matter m).pull p).val z = p.val (coordinate m z) := rfl

theorem matter_step (m : ℝ) (f : R) (p : P) :
    (matter m).pull (HalfFock.field f * p) =
      (amp m:ℂ)⁻¹ • mult (probe f) ((matter m).pull p) :=
  Label.pull_step (matter m) f p

theorem read_coupling (z : Q) (f : R) (g : L) :
    (region.calculus.value z (region.constant f * g):ℂ) = HalfFock.B f (region.read z g) := by
  change (avg (region.read z (region.constant f * g)):ℂ) = _
  rw [map_mul,Region.read_const]
  rfl

theorem lower (m : ℝ) (g : L) (p : P) (z : Q) :
    (down g ((matter m).pull p)).val z =
      -(amp m:ℂ)⁻¹ * (d (region.read z g) p).val (coordinate m z) := by
  induction p using polys_induction with
  | constant u =>
    rw [Label.pull_lit,map_smul,down_seed,smul_zero,w_zero,d_lit,p_zero,mul_zero]
  | add p q ih ik =>
    rw [map_add,map_add,w_add,ih,ik,map_add,p_add,mul_add]
  | step f p ih =>
    rw [matter_step,map_smul,commute_apply,down_probe,LinearMap.smul_apply,
      w_smul,w_add,w_smul,mult_apply,read_coupling,matter_at,mult_apply,ih,d_step,
      p_add,p_smul,p_mul,field_val,coord_probe]
    ring

theorem raising {m : ℝ} (hm : 0 < m) (g : L) (p : Wave) (z : Q) :
    (position g p).val z = (amp m:ℂ) * HalfFock.B (region.read z g) (coordinate m z) * p.val z := by
  have ha : 0 < amp m := Real.sqrt_pos.mpr (Oscillator.floor_pos hm)
  have he : (amp m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [position,mult_apply,coordinate,B_smul,Complex.ofReal_inv,← mul_assoc,
    mul_inv_cancel₀ he,one_mul]
  change (avg (region.read z (Response.field g)):ℂ) * _ = _
  rw [Response.field,map_mul (region.read z),map_mul (region.read z),read_scalar,mul_assoc]
  rfl

#print axioms matter_step
#print axioms lower
#print axioms raising

end ADM.Quantum.Response
