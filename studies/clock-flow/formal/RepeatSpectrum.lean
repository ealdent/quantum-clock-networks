import ClockFlow.OrderProbe
import ClockFlow.OrbitRecord

/-! In a finite matrix commutant the sharp yes/no questions span all
matrices, including when some of the charges fail to commute. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def atValue (z w : ℂ) := if w=z then (1 : ℂ) else 0

theorem spectral_yes (U : Operator I) (z : ℂ) :
    IsStarProjection (cfc (atValue z) U) := by
  constructor
  · change cfc (atValue z) U * cfc (atValue z) U = _
    rw [← cfc_mul _ _ U (U.finite_spectrum.continuousOn _) (U.finite_spectrum.continuousOn _)]
    congr 1
    funext w
    by_cases h : w=z <;> simp [atValue,h]
  change star (cfc (atValue z) U) = _
  rw [← cfc_star]
  congr 1
  funext w
  by_cases h : w=z <;> simp [atValue,h]

theorem spectral_linear (u : U ∈ unitary (Operator I)) :
    U=∑ z ∈ U.finite_spectrum.toFinset, z • cfc (atValue z) U := by
  let f (z w : ℂ) := z • atValue z w
  have g : Set.EqOn (∑ z ∈ U.finite_spectrum.toFinset, f z) id (spectrum ℂ U) := by
    intro w hw
    simp [f,atValue,hw]
  have m (z : ℂ) : cfc (f z) U=z • cfc (atValue z) U :=
    cfc_smul z (atValue z) U (U.finite_spectrum.continuousOn _)
  calc
    U = cfc (id : ℂ → ℂ) U := (cfc_id ℂ U (isStarNormal_of_mem_unitary u)).symm
    _ = _ := (cfc_congr g).symm.trans ((cfc_sum f U _ (fun _ _ =>
      U.finite_spectrum.continuousOn _)).trans (sum_congr rfl fun z _ => m z))

theorem sharp_span {L : Submodule ℂ (Operator I)}
    (h : ∀ P ∈ symmetries H, IsStarProjection P → P ∈ L) : symmetries H ≤ L := by
  apply (span_test (with_adj H)).mp
  intro U u a
  rw [spectral_linear u]
  exact L.sum_mem fun z _ => L.smul_mem _ (h _ (fun Q q =>
    calculus_commutes u (central_iff.mp a Q q) _) (spectral_yes U z))

end ClockFlow.Repeat
