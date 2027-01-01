import HalfRepresentation
import DustSpatial

/-! # A test of refoliation on the invariant domain itself

The commutator on a one-normal excitation. The shift is evaluated
at a metric only after taking the commutator, including derivatives
of the resulting vector field on space.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 1000000

variable (u : Interaction) (Λ : ℝ) (N M f : R)

def defect : Wave :=
  (halfH u Λ N * halfH u Λ M - halfH u Λ M * halfH u Λ N) (halfH u Λ f seed)

def drag (z : Q) (N M : R) := (g z).w • (g z).metricShift N M
def coefficient (z : Q) := region.read z (factor * energyDensity u Λ)

theorem halfU_value (z : Q) :
    region.calculus.value z (halfU u Λ N) = avg (N * coefficient u Λ z) := by
  change avg (region.read z _) = _
  rw [halfU,lapse,mul_assoc,map_mul,Region.read_const]
  rfl

theorem drag_X (z : Q) :
    (shiftBy metric.w N M).X z = (tangent (drag z N M)).X z := by
  have e := shift_square factor N M z
  rw [← map_pow,factor_sq,read_w] at e
  rw [e,tangent_X]
  rfl

theorem defect_value (z : Q) :
    (defect u Λ N M f).val z =
      -(avg (HalfFock.transport (drag z N M) f * coefficient u Λ z) : ℂ) := by
  rw [defect,half_HH,halfH_seed,LinearMap.smul_apply,Dust.shift_at _ z _ _ (drag_X N M z),
    Dust.spatial_apply,shift_potential,smul_smul,Complex.I_mul_I,neg_one_smul,
    Submodule.coe_neg,Pi.neg_apply,atom_apply,halfU_value]

variable {u Λ} (s : Reference (effective u Λ))

theorem restricted_HH (p : Tests u Λ) :
    normalOp s N (normalOp s M p) - normalOp s M (normalOp s N p) =
      Complex.I • structureOp s N M p := by
  apply Subtype.ext
  exact LinearMap.congr_fun (half_HH u Λ N M) p.val

include s in
theorem defect_mem : defect u Λ N M f ∈ domain (Allowed (effective u Λ)) :=
  (normalOp s N (normalOp s M (normalOp s f (start _))) -
   normalOp s M (normalOp s N (normalOp s f (start _)))).property

theorem defect_lost :
    Jmap s (normalOp s N (normalOp s M (normalOp s f (start _))) -
      normalOp s M (normalOp s N (normalOp s f (start _)))) = 0 := by
  rw [restricted_HH,map_smul,structure_null,smul_zero]

#print axioms halfU_value
#print axioms drag_X
#print axioms defect_value
#print axioms restricted_HH
#print axioms defect_mem
#print axioms defect_lost
end ADM.Quantum.Half
