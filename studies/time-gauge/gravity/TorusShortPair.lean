import TorusShortLocal

/-! # The two prepared amplitudes and their generator approximation -/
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

open TorusRead (balanced balanced_unit half_sq)
variable {p q x : ↥neutral} {z w r : ℂ} {L K ε : ℝ}

def mix (p q : ↥neutral) (z w : ℂ) := coeff • (z • p + w • q)

theorem detect (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0) (r z w : ℂ) :
    ⟪balanced p q r,mix p q z w⟫_ℂ = (z + conj r * w)/2 := by
  have h : ⟪q,p⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have he : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1/2 := by
    rw [← Complex.ofReal_pow,half_sq]; norm_num
  simp only [mix,coeff,balanced,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    inner_add_left,inner_add_right,ho,h,inner_self_eq_norm_sq_to_K,hp,hq]
  norm_num at he ⊢
  linear_combination (z + conj r * w) * he

theorem mix_factor (p q : ↥neutral) (w z : ℂ) :
    mix p q w (w*z) = w • balanced p q z := by
  rw [mix,balanced,smul_comm w,smul_add w,smul_smul w z]
  rfl

theorem mix_one (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) : ‖mix p q w (w*z)‖ = 1 := by
  rw [mix_factor,norm_smul,balanced_unit hp hq ho hz,hw,mul_one]

theorem mix_H {B : ↥neutral →L[ℂ] ↥neutral} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hp : ‖B p - (L:ℂ) • p‖ ≤ ε) (hq : ‖B q - (K:ℂ) • q‖ ≤ ε) :
    ‖B (mix p q w (w*z)) - mix p q (w*L) (w*z*K)‖ ≤ 2*ε := by
  have he : B (mix p q w (w*z)) - mix p q (w*L) (w*z*K) =
      coeff • (w • (B p - (L:ℂ) • p) + (w*z) • (B q - (K:ℂ) • q)) := by
    rw [mix,mix,map_smul,map_add,map_smul,map_smul,← smul_sub,
      smul_sub w,smul_sub (w*z),smul_smul,smul_smul]
    congr 1
    abel
  have hn : ‖coeff‖ ≤ 1 := by
    rw [coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  rw [he,norm_smul,two_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans ((norm_add_le _ _).trans ?_)
  simp only [norm_smul,norm_mul,hw,hz,one_mul]
  exact add_le_add hp hq

#print axioms detect
#print axioms mix_factor
#print axioms mix_one
#print axioms mix_H

end ADM.Quantum.TorusAtlas.Clip.Short
