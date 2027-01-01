import SliceMultiReadingBase
import SliceMultiTransport

/-! # Extracting every inverse component from a normal commutator -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Reading
open Pair Sample
open Sample.Binary (weights site coord pulse_slope)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : Surface → Surface} {S : Finset X} {f : Frame} {R : Surface}
  (F : Bool → Frame) (P : Op E) (h t : ℝ) (i k : Fin 3)

def predicted (F : Bool → Frame) (P : Op E) (t : ℝ) (i k : Fin 3) : Op E :=
  Branch.Tensor.diagonal P (upper (F false) t i k) (upper (F true) t i k)

theorem on_mark (hg : Good (chart F false) site (horizontal t))
    (Φ : ↥(domain (chart F false) site E)) :
    ((raised F false (weights P) h (regular_one site) (regular_zero site)
      (regular_pulse site (k,false)) (regular_zero site)
      (mark i (horizontal t) (by simp [site]) Φ)).val (horizontal t)) =
      (h:ℂ)^2 • (predicted F P t i k (Φ.val (horizontal t))) := by
  rw [raised_apply,Submodule.coe_sum,Finset.sum_apply]
  simp only [Fintype.sum_bool,post_apply]
  rw [response h i _ _ hg Φ, response h i _ _ hg Φ,compose_eq,compose_eq]
  simp only [predicted,Branch.Tensor.diagonal,weights,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_add]
  exact add_comm _ _
#print axioms on_mark

end Multi.Reading

end ADM.Slice
