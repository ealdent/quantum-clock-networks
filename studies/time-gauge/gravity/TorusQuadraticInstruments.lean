import TorusQuadraticConsistency

/-! # The star algebra of bounded physical wave operations. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

/-- Finite wave support for both the operation and its adjoint. -/
def instruments : StarSubalgebra ℂ End where
  carrier := {P | ∃ A, Supported A P ∧ Supported A (star P)}
  zero_mem' := ⟨∅,zero_supported _,by erw [star_zero End];exact zero_supported _⟩
  one_mem' := ⟨∅,unit_supported _,by erw [star_one End];exact unit_supported _⟩
  add_mem' := by
    rintro P Q ⟨A,h,h'⟩ ⟨B,k,k'⟩
    exact ⟨A ∪ B,(h.mono Finset.subset_union_left).add (k.mono Finset.subset_union_right),
      by erw [star_add P Q]
         exact (h'.mono Finset.subset_union_left).add (k'.mono Finset.subset_union_right)⟩
  mul_mem' := by
    rintro P Q ⟨A,h,h'⟩ ⟨B,k,k'⟩
    exact ⟨A ∪ B,(h.mono Finset.subset_union_left).mul (k.mono Finset.subset_union_right),
      by erw [star_mul P Q]
         exact (k'.mono Finset.subset_union_right).mul (h'.mono Finset.subset_union_left)⟩
  algebraMap_mem' := by
    intro z
    erw [Algebra.algebraMap_eq_smul_one]
    refine ⟨∅,(unit_supported _).scale z,?_⟩
    erw [star_smul z (1:End), star_one End]
    exact (unit_supported _).scale _
  star_mem' := by
    rintro P ⟨A,h,k⟩
    exact ⟨A,k,by rwa [star_star]⟩

theorem mem_instruments {P : End} : P ∈ instruments ↔ ∃ A, Supported A P ∧ Supported A (star P) := Iff.rfl
#print axioms mem_instruments

end ADM.Quantum.Osgood.Quadratic
