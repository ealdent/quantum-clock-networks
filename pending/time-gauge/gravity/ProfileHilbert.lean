import ProfileLifts
import HalfDilation

/-! # Physical inner product, core and self-adjoint closure for the lifted dilation -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock (P)
open HalfFock.Variance (poly poly_eval moment)
open HalfFock.Dilation (euler corrected)
open HalfFock.Dilation (Weighted physicalCore physicalGraph WJ evolution logEvent)
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 252000
set_option maxHeartbeats 1170000

variable {G : L → Prop} (g : Graded G) (S : ↥(domain G) →ₗ[ℂ] P)

variable (ι : P →ₗ[ℂ] ↥(domain G))

def rig := WJ.comp (reading S)

theorem rig_zero (p : domain G) : rig S p = 0 ↔ reading S p = 0 := by
  rw [rig,LinearMap.comp_apply,← map_zero WJ,HalfFock.Dilation.WJ_inj.eq_iff]

theorem onto (hι : ∀ p, S (ι p) = p) : Function.Surjective (reading S) := by
  intro q
  obtain ⟨p,rfl⟩ := HalfFock.Variance.poly_surjective q
  exact ⟨ι p,by rw [reading,LinearMap.comp_apply,hι]⟩

theorem dense (hι : ∀ p, S (ι p) = p) : DenseRange (rig S) := by
  have e : Set.range (rig S) = Set.range WJ := by
    rw [rig,LinearMap.coe_comp,Function.Surjective.range_comp (onto S ι hι)]
  intro x
  rw [e]
  exact HalfFock.Dilation.WJ_dense x

def graph := LinearMap.range ((rig S).prod ((rig S).comp (generator g S ι)))

theorem graph_eq (hS : Projected S) (hι : ∀ p, S (ι p) = p) :
    graph g S ι = physicalCore (3/2) := by
  have e (p : domain G) : rig S (generator g S ι p) =
      coefficient • WJ (corrected (reading S p)) := by
    rw [rig,LinearMap.comp_apply,lift_eq g S ι hS hι,map_smul]
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨reading S p,Prod.ext rfl (e p).symm⟩
  · rintro _ ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := onto S ι hι q
    exact ⟨p,Prod.ext rfl (e p)⟩

theorem closed_generator (hS : Projected S) (hι : ∀ p, S (ι p) = p)
    (x y : Weighted) :
    (x,y) ∈ (graph g S ι).topologicalClosure ↔
      HasDerivAt (fun s => evolution (3/2*s) x) (Complex.I • y) 0 := by
  rw [graph_eq g S ι hS hι]
  exact HalfFock.Dilation.physical_generator (by norm_num) x y

theorem selfadjoint (hS : Projected S) (hι : ∀ p, S (ι p) = p) (x y : Weighted) :
    (x,y) ∈ (graph g S ι).topologicalClosure ↔ ∀ a b,
      (a,b) ∈ (graph g S ι).topologicalClosure → ⟪a,y⟫_ℂ = ⟪b,x⟫_ℂ := by
  rw [graph_eq g S ι hS hι]
  exact HalfFock.Dilation.physical_selfadjoint (by norm_num : (3/2:ℝ) ≠ 0) x y

theorem readout (hS : Projected S) (r s : ℝ) :
    (Real.log (-Real.log (‖logEvent (measurableSet_Ioi (a:=r))
      (evolution (3/2*s) (rig S (start _)))‖^2)) - r) / (3/2) = s := by
  rw [rig,reading,LinearMap.comp_apply,LinearMap.comp_apply,hS.unit,HalfFock.Variance.poly_one]
  exact HalfFock.Dilation.scaled_readout (by norm_num) r s

#print axioms rig_zero
#print axioms onto
#print axioms dense
#print axioms graph_eq
#print axioms closed_generator
#print axioms selfadjoint
#print axioms readout
end ADM.Quantum.ProfileScale
