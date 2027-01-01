import TorusSharpGram
import TorusSharpDensity
import TorusSharpPosition
import TorusSharpBargmann

/-! # The Bargmann position unitary and its vacuum -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

abbrev Position := Lp ℂ 2 (volume : Measure ℝ)

theorem vector_total : Dense ((Submodule.span ℂ (Set.range vector)) : Set (Fock Unit)) := by
  let K := Submodule.span ℂ (Set.range vector)
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have hz (z : Unit → ℂ) : ⟪coherent z,v⟫_ℂ = 0 := by
      refine (K.mem_orthogonal v).mp hv _ (Submodule.subset_span ⟨z (),?_⟩)
      unfold vector
      exact congrArg coherent (funext (fun i : Unit => by cases i; rfl))
    have he := AntiWick.resolution_sq v
    simp_rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] at he
    rw [Submodule.mem_bot]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  intro x
  change x ∈ closure (K : Set (Fock Unit))
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,ho,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem vector_gram (z w : ℂ) : ⟪vector z,vector w⟫_ℂ = ⟪wave z,wave w⟫_ℂ := by
  have he := (bargmann (f:=fun _ => 1) (C:=1) continuous_const (fun _ => by simp) z w).trans
    (position (C:=1) continuous_const (fun _ => by simp) z w).symm
  rw [AntiWick.operator_one,ContinuousLinearMap.one_apply] at he
  rw [he,L2.inner_def,smear_one]
  refine integral_congr_ae ?_
  filter_upwards [wave_ae z,wave_ae w] with t hz hw
  rw [hz,hw,RCLike.inner_apply']
  simp

/-- Uniquely specified on a total family. -/
def transform : Fock Unit ≃ₗᵢ[ℂ] Position :=
  (match_gram vector_total ket_total vector_gram).choose

theorem transform_vector (z : ℂ) : transform (vector z) = wave z :=
  (match_gram vector_total ket_total vector_gram).choose_spec z

theorem transform_vacuum :
    ⇑(transform (vector 0)) =ᵐ[volume] fun t => (gauss t : ℂ) := by
  rw [transform_vector]
  exact (wave_ae 0).trans (Eventually.of_forall ket_zero)
#print axioms vector_total
#print axioms vector_gram
#print axioms transform_vector
#print axioms transform_vacuum

end ADM.Quantum.Sharp
