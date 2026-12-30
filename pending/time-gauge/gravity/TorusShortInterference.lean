import TorusShortPhase
import TorusReadRisk

/-! # The relative phase of two orthogonal physical packets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (probability balanced balanced_unit half_sq)
variable {p q : ↥neutral} {w z : ℂ}

theorem balanced_inner (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0) (z : ℂ) :
    ⟪balanced p q 1,balanced p q z⟫_ℂ = (1+z)/2 := by
  have h : ⟪q,p⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have he : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1/2 := by
    rw [← Complex.ofReal_pow,half_sq]; norm_num
  simp only [balanced,one_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    inner_add_left,inner_add_right,ho,h,inner_self_eq_norm_sq_to_K,hp,hq]
  norm_num at he ⊢
  linear_combination (1+z) * he

theorem coherent_probability (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    probability (balanced p q 1) (w • balanced p q z) = (1 + z.re)/2 := by
  rw [probability,inner_smul_right,norm_mul,hw,one_mul,balanced_inner hp hq ho,
    norm_div,Complex.norm_ofNat,div_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq z,hz,Complex.normSq_one,one_mul,Complex.conj_re]
  ring

theorem phasor_add (κ L K v : ℝ) :
    phasor κ L v * phasor κ (K-L) v = phasor κ K v := by
  simp only [phasor,← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem phasor_re (κ L v : ℝ) :
    (phasor κ L v).re = Real.cos (κ * L * v) := by
  have h : phasor κ L v = Complex.exp (((-(κ*L*v) : ℝ):ℂ)*Complex.I) := by
    unfold phasor; congr 1; push_cast; ring
  rw [h,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem approximate_balanced (U : ↥neutral →L[ℂ] ↥neutral) {κ L K v ε : ℝ}
    (hp : ‖U p - phasor κ L v • p‖ ≤ ε)
    (hq : ‖U q - phasor κ K v • q‖ ≤ ε) :
    ‖U (balanced p q 1) - phasor κ L v • balanced p q (phasor κ (K-L) v)‖ ≤ 2 * ε := by
  have h : U (balanced p q 1) - phasor κ L v • balanced p q (phasor κ (K-L) v) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      ((U p - phasor κ L v • p) + (U q - phasor κ K v • q)) := by
    rw [balanced,balanced,one_smul,map_smul,map_add,smul_comm (phasor κ L v),
      smul_add (phasor κ L v),smul_smul,phasor_add]
    rw [← smul_sub]
    congr 1
    abel
  have he : ((Real.sqrt 2)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by norm_num))
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),two_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
    ((norm_add_le _ _).trans (add_le_add hp hq))

#print axioms balanced_inner
#print axioms coherent_probability
#print axioms phasor_add
#print axioms phasor_re
#print axioms approximate_balanced

end ADM.Quantum.TorusAtlas.Clip.Short
