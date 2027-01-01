import ExpandingProjector

/-! # An orthonormal pair carried by every admissible geometry -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed P Space field)
open HalfFock.Oscillator.Profile (Positive excited excited_ne excited_orthogonal excited_initial state state_core state_chain)
open HalfFock.Oscillator.Profile.Readout (projector probability probability_formula)
open scoped InnerProductSpace ComplexConjugate
namespace Moving

variable {m c : ℝ} {U : Q → R} {z : Q}

def level (m c : ℝ) (U : Q → R) : Family := fun y => sectionP m c U y + (-1:ℂ) • (1:P)

theorem level_eq (m c : ℝ) (U : Q → R) (z : Q) :
    embed (level m c U z) = excited m (rateH c) (U z) (sigma z) := by
  rw [level,map_add,map_smul,←show vector m c U z = embed (sectionP m c U z) from rfl,
    vector_eq, HalfFock.Oscillator.Profile.packet,neg_one_smul,add_comm (embed 1),add_neg_cancel_right]

theorem level_ne (m c : ℝ) (h : Positive (U z)) : embed (level m c U z) ≠ 0 := by
  rw [level_eq]
  exact excited_ne _ _ h _

def first (m c : ℝ) (U : Q → R) := unit (level m c U)

theorem Reference.first (h : Reference c U z) (hc : c ≠ 0) (m : ℝ) :
    Solves m c z (Moving.first m c U) :=
  ((h.solves hc m).add ((ground m c z).constant (-1))).unit (level_ne m c h.positive)

theorem first_norm (m c : ℝ) (h : Positive (U z)) :
    ‖embed (first m c U z)‖ = 1 := unit_norm (level_ne m c h)

theorem first_orthogonal (m c : ℝ) (U : Q → R) (z : Q) :
    ⟪embed 1,embed (first m c U z)⟫_ℂ = 0 := by
  rw [first,unit,map_smul,inner_smul_right,level_eq,excited_orthogonal,mul_zero]

def pair (m c : ℝ) (U : Q → R) (a b : ℂ) : Family := fun y => a • (1 : P) + b • first m c U y

theorem Reference.pair (h : Reference c U z) (hc : c ≠ 0) (m : ℝ) (a b : ℂ) :
    Solves m c z (Moving.pair m c U a b) :=
  ((ground m c z).constant a).add ((h.first hc m).constant b)

theorem pair_inner (m c : ℝ) (h : Positive (U z)) (a b d e : ℂ) :
    ⟪embed (pair m c U a b z),embed (pair m c U d e z)⟫_ℂ = conj a * d + conj b * e := by
  have f := inner_conj_symm (𝕜 := ℂ) (embed (first m c U z)) (embed 1)
  rw [first_orthogonal,map_zero] at f
  simp only [pair,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    first_orthogonal,←f,inner_self_eq_norm_sq_to_K,HalfFock.embed_one,first_norm m c h]
  simp
  ring

theorem pair_norm (m c : ℝ) (h : Positive (U z)) (a b : ℂ) :
    ‖embed (pair m c U a b z)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [pair,map_add,norm_add_sq (𝕜 := ℂ),map_smul,map_smul,inner_smul_left,inner_smul_right,
    first_orthogonal,norm_smul,norm_smul,HalfFock.embed_one,first_norm m c h]
  simp

#print axioms level_eq
#print axioms Reference.first
#print axioms first_orthogonal
#print axioms Reference.pair
#print axioms pair_inner
#print axioms pair_norm
end Moving

end ADM.Quantum.Response
