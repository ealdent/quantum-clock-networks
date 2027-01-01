import JetWardPhysical
import HalfRepresentation

/-! # Spatially invariant amplitudes alone need not satisfy the normal constraint -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half Weight
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1250000
variable {u : Interaction} {Λ : ℝ} (r : Reference (effective u Λ))

def fockTrial : Cyclic u Λ →ₗ[ℂ] ℂ :=
  (innerSL ℂ (Jmap r (Weight.start _))).toLinearMap.comp
    ((Jmap r).comp (Submodule.inclusion (cyclic_allowed u Λ)))

theorem fockTrial_unit : fockTrial r (cyclicUnit u Λ) = 1 := by
  change ⟪Jmap r (Weight.start _),Jmap r (Weight.start _)⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,unit_norm]
  norm_num

theorem fockTrial_spatial (X : Vec R) (p : Cyclic u Λ) :
    fockTrial r (Dcyc u Λ X p) = 0 := by
  let q : Tests u Λ := ⟨p.val,cyclic_allowed u Λ p.property⟩
  change ⟪Jmap r (Weight.start _),Jmap r (spatialOp r X q)⟫_ℂ = 0
  have e : spatialOp r X (Weight.start _) = 0 := Subtype.ext (D_seed X)
  rw [← spatial_sym,e,map_zero,inner_zero_left]

theorem fockTrial_structure (N M : R) (p : Cyclic u Λ) :
    fockTrial r (Scyc u Λ N M p) = 0 := by
  let q : Tests u Λ := ⟨p.val,cyclic_allowed u Λ p.property⟩
  change ⟪Jmap r (Weight.start _),Jmap r (structureOp r N M q)⟫_ℂ = 0
  rw [Half.structure_null,inner_zero_right]

theorem fockTrial_pair (N M : R) :
    fockTrial r (cyclicWord u Λ [N,M]) = (avg (N*M) : ℂ) := by
  change ⟪Jmap r (Weight.start _),Jmap r (Half.normalOp r N (Half.normalOp r M (Weight.start _)))⟫_ℂ = _
  rw [← Half.normal_sym,Half.transition_kernel]

theorem fockTrial_distinct : fockTrial r ≠ amplitude u Λ := by
  intro h
  have e := fockTrial_pair r 1 1
  rw [h,cyclicWord_cons,amplitude_normal,one_mul,avg_one,Complex.ofReal_one] at e
  exact zero_ne_one e

#print axioms fockTrial_unit
#print axioms fockTrial_spatial
#print axioms fockTrial_structure
#print axioms fockTrial_pair
#print axioms fockTrial_distinct
end ADM.Quantum.JetWard
