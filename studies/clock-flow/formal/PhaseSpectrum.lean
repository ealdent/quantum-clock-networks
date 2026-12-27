import ClockFlow.PhaseLawMatch
import ClockFlow.RepeatSpectrum

/-! Split a fixed positive state by the unitary spectrum, keeping all degeneracies. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

open Repeat (atValue)

abbrev Values (U : Operator I) := ↥U.finite_spectrum.toFinset

def select (U : Operator I) (i : Values U) := cfc (atValue i.val) U

theorem modulus (u : U ∈ unitary (Operator I)) (i : Values U) : ‖i.val‖=1 :=
  mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary u (U.finite_spectrum.mem_toFinset.mp i.property))

theorem resolves (u : U ∈ unitary (Operator I)) : ∑ i, select U i=1 := by
  have e : Set.EqOn (∑ z ∈ U.finite_spectrum.toFinset, atValue z) 1 (spectrum ℂ U) := by
    intro w hw
    simp [atValue,hw]
  have t := cfc_sum atValue U U.finite_spectrum.toFinset
    (fun _ _ => U.finite_spectrum.continuousOn _)
  rw [cfc_congr e,cfc_one ℂ U (isStarNormal_of_mem_unitary u)] at t
  rw [← Finset.sum_attach] at t
  exact t.symm

theorem eigen (u : U ∈ unitary (Operator I)) (i : Values U) :
    U*select U i=i.val • select U i := by
  have t : (fun z : ℂ => id z * atValue i.val z)=(fun z => i.val • atValue i.val z) := by
    funext z
    by_cases q : z=i.val <;> simp [atValue,q]
  have e := cfc_mul (id : ℂ → ℂ) (atValue i.val) U (U.finite_spectrum.continuousOn _)
    (U.finite_spectrum.continuousOn _)
  rw [t,cfc_id ℂ U (isStarNormal_of_mem_unitary u),
    cfc_smul _ _ _ (U.finite_spectrum.continuousOn _)] at e
  exact e.symm

end ClockFlow.PhaseLaw
