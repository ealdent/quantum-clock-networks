import ExpandingProduct
import TwoTransport

/-! # The spatial constraint acts simultaneously on clock and Gaussian matter -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (P transport lit polys_induction)
open Weight (waveMul waveMul_apply)

def Covariant (a : Label) (X : Vec R) :=
  ∀ f, D X (atom (a.test f)) = Complex.I • atom (a.test (HalfFock.transport X f))

theorem matter_covariant (m : ℝ) (X : Vec R) : Covariant (matter m) X :=
  fun f => Two.generator_shift Interaction.variableField X f

theorem clock_covariant (X : Vec R) : Covariant clockLabel X := by
  intro f
  have h := Two.generator_shift (Interaction.const 1) X f
  simp only [Half.generator,Interaction.const,constR,map_one,mul_one] at h
  exact h

theorem spatial_step (X : Vec R) {a : Label} (ha : Covariant a X) (f : R) (p : Wave) :
    D X (mult (a.test f) p) =
      Complex.I • mult (a.test (HalfFock.transport X f)) p + mult (a.test f) (D X p) := by
  rw [Half.shift_step,ha,← Weight.waveMul_atom (a.test (HalfFock.transport X f))]
  congr 1
  apply Subtype.ext
  funext z
  rw [waveMul_apply,w_smul,w_smul,waveMul_apply,mul_assoc]

theorem spatial_matter (m : ℝ) (X : Vec R) (p : P) :
    D X ((matter m).pull p) = (matter m).pull (HalfFock.D X p) := by
  induction p using polys_induction with
  | constant c => rw [Label.pull_lit,map_smul,D_seed,smul_zero,HalfFock.D_lit,map_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]
  | step f p ih =>
    rw [Label.pull_step,map_smul,spatial_step X (matter_covariant m X),ih,
      HalfFock.D_mul,HalfFock.D_field,smul_mul_assoc,map_add,map_smul,Label.pull_step,
      Label.pull_step,smul_add,smul_comm Complex.I]

theorem spatial_clock (X : Vec R) (a : P) (p : Wave) (z : Q) :
    (D X (liftClock a p)).val z =
      (HalfFock.D X a).val (sigma z) * p.val z + a.val (sigma z) * (D X p).val z := by
  induction a using polys_induction with
  | constant c =>
    rw [liftClock_lit,map_smul,w_smul,HalfFock.D_lit,p_zero,zero_mul,zero_add,HalfFock.lit_val]
  | add a b ih ik =>
    rw [liftClock_add,map_add,w_add,ih,ik,map_add,p_add,p_add]
    ring
  | step f a ih =>
    have h : D X (reading f (liftClock a p)) =
        Complex.I • reading (HalfFock.transport X f) (liftClock a p) + reading f (D X (liftClock a p)) :=
      spatial_step X (clock_covariant X) f _
    rw [liftClock_step,h,w_add,w_smul,reading,reading,mult_apply,mult_apply,liftClock_at,ih,
      HalfFock.D_mul,HalfFock.D_field,p_add,p_mul,p_mul,p_mul,p_smul,HalfFock.field_val,
      HalfFock.field_val,coord_clock,coord_clock]
    ring

def spatialAt (X : Vec R) (σ : R) (a p : P) : P :=
  (-Complex.I * (HalfFock.d (HalfFock.transport X σ) a).val σ) • p + a.val σ • HalfFock.D X p

theorem joint_spatial (m : ℝ) (X : Vec R) (a p : P) (z : Q) :
    (D X (jointTest m a p)).val z = (spatialAt X (sigma z) a p).val (coordinate m z) := by
  rw [jointTest,spatial_clock,spatial_matter,matter_at,matter_at,HalfFock.D_eval,spatialAt,
    p_add,p_smul,p_smul]

#print axioms matter_covariant
#print axioms clock_covariant
#print axioms spatial_matter
#print axioms spatial_clock
#print axioms joint_spatial

end ADM.Quantum.Response
