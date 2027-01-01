import GowdyVolumeInfluence
import GowdyVolumePhase

/-! # Transporting the energy variance to the initial product -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Model E) (v : E)

def pulled (s t : ℝ) := s⁻¹ • pull A s 0 t (s⁻¹ • A.C t)

theorem push (s t : ℝ) :
    U A s 0 t (pulled A s t v) = (s^2)⁻¹ • A.C t (U A s 0 t v) := by
  simp only [pulled,ContinuousLinearMap.smul_apply,pull_apply,← Complex.coe_smul,
    map_smul,LinearIsometryEquiv.apply_symm_apply,smul_smul]
  rw [← inv_pow, pow_two,Complex.ofReal_mul]

theorem center (s t : ℝ) : ⟪v,pulled A s t v⟫_ℂ = (μ A v s t : ℂ) := by
  let u := U A s 0 t v
  have h : conj ⟪u,A.C t u⟫_ℂ = ⟪u,A.C t u⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.C_sa t)) u u
  rw [← (U A s 0 t).inner_map_map, push,← Complex.coe_smul,inner_smul_right,
    μ,div_eq_inv_mul,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp h]

theorem centered_norm (s t : ℝ) :
    ‖pulled A s t v - ⟪v,pulled A s t v⟫_ℂ • v‖ = residual A v s t := by
  rw [center,← (U A s 0 t).norm_map,map_sub,push,map_smul,Complex.coe_smul]
  rfl

theorem scaled_comm {B : ℝ} (hs : 0 < s) (X : E →L[ℂ] E)
    (h : ‖comm X (pull A s 0 t (s⁻¹ • A.C t))‖ ≤ B) :
    ‖comm X (pulled A s t)‖ ≤ B/s := by
  rw [pulled,VolumeInfluence.comm,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)

#print axioms pulled
#print axioms push
#print axioms center
#print axioms centered_norm
#print axioms scaled_comm

end ADM.Gowdy.VolumeConcentration
