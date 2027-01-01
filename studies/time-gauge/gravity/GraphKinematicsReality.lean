import GraphKinematicsMirror
import GraphKinematicsConstruct

/-! # The real structure on the observed space and reality of the kinetic output -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
open RealForm
variable (s : Positions D E) {q : Tensor D} {W : s.Potential} {T : s.Operator}

/-- All real test pairs see a real potential. -/
def NoPhase (W : s.Potential) :=
  ∀ a b, star a = a → star b = b → conj ⟪W.V a,s.J b⟫_ℂ = ⟪W.V a,s.J b⟫_ℂ

theorem no_phase_bare : s.NoPhase s.bare := by
  intro a b _ _
  simp [bare]

theorem real_value (h : s.Develops q W T) (hv : s.NoPhase W)
    {a b} (ha : star a = a) (hb : star b = b) :
    conj ⟪T (s.insertion a),s.J b⟫_ℂ = ⟪T (s.insertion a),s.J b⟫_ℂ := by
  rw [Develops.eval s q W h,ha,map_add,s.conjugate,q.real,ha,hb,hv a b ha hb]

theorem real_inputs : Compatible (s.J '' {a | star a = a}) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  change star a = a at ha
  change star b = b at hb
  rw [←Complex.conj_eq_iff_im,s.pair,s.conjugate,star_mul,star_star,ha,hb,mul_comm]

variable [StarModule ℂ D]

theorem parts (a : D) :
    ∃ x y, star x=x ∧ star y=y ∧ a = (1/2:ℂ) • (x - Complex.I • y) := by
  refine ⟨a+star a,Complex.I • (a-star a),?_,?_,?_⟩
  · rw [star_add,star_star,add_comm]
  · rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,←smul_neg,
      neg_sub]
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul]
    module

theorem test_real {x y : E} (h : ∀ b : D, star b=b → ⟪x,s.J b⟫_ℂ = ⟪y,s.J b⟫_ℂ) :
    x=y := by
  apply s.toTests.ext
  intro a
  obtain ⟨u,v,hu,hv,rfl⟩ := parts a
  rw [map_smul,map_sub,map_smul,inner_smul_right,inner_smul_right,inner_sub_right,
    inner_sub_right,inner_smul_right,inner_smul_right,h u hu,h v hv]

theorem fixes [CompleteSpace E] (h : s.Develops q W T) (hv : s.NoPhase W) :
    ∃ k : Mirror E, ∀ a : D, star a=a → k.K (s.J a) = s.J a ∧
      k.K (T (s.insertion a)) = T (s.insertion a) := by
  obtain ⟨k,hk⟩ := conjugation s.real_inputs
  refine ⟨k,fun a ha => ⟨hk _ ⟨a,ha,rfl⟩,?_⟩⟩
  apply s.test_real
  intro b hb
  have hb' := hk _ ⟨b,hb,rfl⟩
  have he := k.inner (T (s.insertion a)) (s.J b)
  rw [hb',s.real_value h hv ha hb] at he
  exact he

end Positions
#print axioms Positions.real_value
#print axioms Positions.fixes
end ADM.GraphKinematics
