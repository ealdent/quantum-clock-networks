import EraseCurvature
import HalfLapseWeight
import ADMSplit

/-! # Ultralocal products and the vector fields of nested contractions -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

def X (a : L) : J → L := (kernel 1).act (region.momenta a)

theorem X_at (z : Q) (a : L) : region.atPoint z (X a) = step a z :=
  (kernel 1).read z _

theorem read_X (z : Q) (a : L) (j : J) : region.read z (X a j) = step a z j :=
  congrFun (X_at z a) j

private theorem value_pair (z : Q) (a b : L) :
    region.calculus.value z (Γ a b) =
      pairing (region.atPoint z (region.momenta b)) (region.atPoint z (X a)) := by
  rw [gamma_step,region.euler,X_at]
  rfl

theorem nested (z : Q) (a b c : L) :
    region.calculus.value z (Γ a (Γ b c)) =
      pairing (region.hess z c (step a z)) (step b z) +
      pairing (region.mom z c) (region.fieldD z (X b) (step a z)) := by
  rw [gamma_step,region.euler]
  have e := region.first_var z (Γ b c) (step a z)
  change HasDerivAt (fun t => region.calculus.value
    (region.move z (step a z) t) (Γ b c)) _ _ at e
  simp_rw [value_pair] at e
  have d := region.field_pair_deriv z (region.momenta c) (X b) (step a z)
  rw [X_at z b] at d
  exact e.unique d

theorem antisymm (z : Q) (a b c : L) :
    region.calculus.value z (Γ a (Γ b c)) - region.calculus.value z (Γ b (Γ a c)) =
      pairing (region.mom z c)
        (region.fieldD z (X b) (step a z) - region.fieldD z (X a) (step b z)) := by
  rw [nested,nested,region.symmetric,map_sub]
  abel

theorem ultra_trace : Ultralocal metricTrace := by
  intro z f v
  have e : project region.flip (Contact.fieldMult J f v) =
      Contact.fieldMult J f (project region.flip v) := by
    funext j
    change (2:ℝ)⁻¹ • (f * v j + f * v (region.flip j)) =
      f * ((2:ℝ)⁻¹ • (v j + v (region.flip j)))
    rw [← mul_add,mul_smul_comm]
  simp only [metricTrace,diag,velocity_sum,velocity_q,e,Finset.mul_sum]
  rfl

private theorem transfer (s : R) (p v : Fields J) :
    pairing (Contact.fieldMult J s p) v = pairing p (Contact.fieldMult J s v) := by
  simp only [pairing_def,Contact.fieldMult_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg avg (by ring)

theorem mom_product {a b : L} (ha : Ultralocal a) (hb : Ultralocal b) (z : Q) :
    region.mom z (a*b) = Contact.fieldMult J (region.read z a) (region.mom z b) +
      Contact.fieldMult J (region.read z b) (region.mom z a) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_add,LinearMap.add_apply,transfer,transfer,
    ← region.euler,← region.euler,← region.euler,Region.velocity_mul,ha,hb,← map_add]
  apply congrArg avg
  ring

theorem X_mul {a b : L} (ha : Ultralocal a) (hb : Ultralocal b) (j : J) :
    X (a*b) j = a * X b j + b * X a j := by
  apply region.extForm
  intro z
  rw [map_add,map_mul (region.read z),map_mul (region.read z),read_X,read_X,read_X,
    step,mom_product ha hb,map_add,kernel_multiplier,kernel_multiplier]
  rfl

theorem velocity_X (z : Q) (a : L) (i j : I) :
    region.velocity z (metric.q i j) (step a z) = step a z (some (i,j)) := by
  rw [velocity_q,step,kernel_A,project_pack _ (Symbol.A_sym _ _ _ (momentum_symmetric z a)),
    unpack_pack]
  rfl

theorem Z_value (z : Q) (a b : L) :
    region.calculus.value z (Conformal.Z a b) =
      pairing (region.mom z b) (region.atPoint z (Conformal.field a)) := by
  change avg (region.read z _) = _
  rw [Conformal.read_Z,region.euler]

#print axioms nested
#print axioms antisymm
#print axioms X_mul
#print axioms velocity_X
#print axioms Z_value
end Erase
end ADM.Quantum.NormalField
