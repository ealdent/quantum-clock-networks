import HalfDualSymmetry
import HalfIdeal

/-! # The minimal unavoidable kernel of a spatially symmetric Hilbert realization

Normal symmetry and continuity of the realization are unnecessary.
The same conclusion holds for incomplete positive inner product spaces.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1170000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Tests u Λ →ₗ[ℂ] E)

def SpatialSym := ∀ X p q,
  ⟪J (spatialOp s X p), J q⟫_ℂ = ⟪J p, J (spatialOp s X q)⟫_ℂ

def NormalSym := ∀ N p q,
  ⟪J (normalOp s N p), J q⟫_ℂ = ⟪J p, J (normalOp s N q)⟫_ℂ

def viaSection := J.comp (sectionMap (effective u Λ))

theorem minimal_kernel : LinearMap.ker (Jmap s) = lowIdeal (effective u Λ) := by
  rw [← ideal_kernel s]
  exact Submodule.ext fun p => J_kernel s

variable (hd : SpatialSym s J)
include hd

theorem mandatory : Drops J := fun {_} ha p => Dual.spatial_null s J hd ha p

theorem minimal : LinearMap.ker (Jmap s) ≤ LinearMap.ker J := by
  rw [minimal_kernel,← ideal_kernel s]
  exact (drops_iff s J).mp (mandatory s J hd)

theorem via_reduction (p : Tests u Λ) : J p = viaSection J (reduce s p) :=
  normal_form s p J (mandatory s J hd)

theorem unique_factor : ∃! L : HalfFock.P →ₗ[ℂ] E, J = L.comp (reduce s) := by
  refine ⟨viaSection J,LinearMap.ext (via_reduction s J hd),?_⟩
  intro L e
  apply LinearMap.ext
  intro x
  rw [viaSection,LinearMap.comp_apply,e,LinearMap.comp_apply,reduce_section]

theorem every_structure_null (N M : R) (p : Tests u Λ) :
    J (structureOp s N M p) = 0 := by
  rw [via_reduction s J hd,structure_image,map_zero]

theorem every_commutes (N M : R) (p : Tests u Λ) :
    J (normalOp s N (normalOp s M p)) = J (normalOp s M (normalOp s N p)) := by
  simp only [via_reduction s J hd,normal_image,mul_left_comm]

theorem every_kinetic_null (N : R) (p : Tests u Λ) :
    J ⟨halfK N p.val,(kinetic_zero s N p).mem⟩ = 0 := by
  rw [via_reduction s J hd,(kinetic_zero s N p).eq,map_zero]

theorem each_normal (N : R) (p : Tests u Λ) :
    J (normalOp s N p) = viaSection J (HalfFock.field N * reduce s p) := by
  rw [via_reduction s J hd,normal_image]

theorem each_shift (X : Vec R) (p : Tests u Λ) :
    J (spatialOp s X p) = viaSection J (HalfFock.D X (reduce s p)) := by
  rw [via_reduction s J hd,spatial_image]

#print axioms minimal_kernel
#print axioms mandatory
#print axioms minimal
#print axioms unique_factor
#print axioms every_structure_null
#print axioms every_commutes
#print axioms every_kinetic_null
#print axioms each_normal
#print axioms each_shift
end ADM.Quantum.Half
