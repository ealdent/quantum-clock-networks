import TorusReadBase

/-! # Two fixed phase choices and a calibrated slope -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] TorusUnitary.Path.realE

def balanced (p q : E) (z : ℂ) : E :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (p + z • q)

theorem half_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow,Real.sq_sqrt (by norm_num),one_div]

variable {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
include hp ho

theorem balanced_amplitude (z : ℂ) :
    ⟪p,balanced p q z⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [balanced,inner_smul_right,inner_add_right,inner_smul_right,ho,mul_zero,add_zero,
    inner_self_eq_norm_sq_to_K,hp]
  simp

theorem balanced_probability (z : ℂ) : probability p (balanced p q z) = 1/2 := by
  rw [probability,balanced_amplitude hp ho,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),half_sq]

include hq in
theorem balanced_unit {z : ℂ} (hz : ‖z‖ = 1) : ‖balanced p q z‖ = 1 := by
  have h : ⟪p,z • q⟫_ℂ = 0 := by rw [inner_smul_right,ho,mul_zero]
  have hn : ‖p + z • q‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _),pow_two,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,norm_smul,
      hp,hq,hz]
    norm_num
  rw [balanced,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),hn,inv_mul_cancel₀ (by positivity)]

variable [CompleteSpace E]

theorem initial_slope (A : Path E) (κ s : ℝ) (z : ℂ) :
    HasDerivAt (read A κ s p (balanced p q z)) (κ * (z * ⟪p,A.H s q⟫_ℂ).im) s := by
  have h : ⟪p,A.H s p⟫_ℂ = conj ⟪p,A.H s p⟫_ℂ := by
    rw [inner_conj_symm]
    exact ((A.hermitian s).isSymmetric p p).symm
  refine (initial_current A κ s p (balanced p q z)).congr_deriv ?_
  rw [balanced_amplitude hp ho,balanced,map_smul,map_add,map_smul,inner_smul_right,
    inner_add_right,inner_smul_right,Complex.conj_ofReal,Complex.im_mul_ofReal,
    Complex.im_ofReal_mul,Complex.add_im,Complex.conj_eq_iff_im.mp h.symm,zero_add]
  calc
    _ = 2 * κ * ((Real.sqrt 2)⁻¹ ^ 2) * (z * ⟪p,A.H s q⟫_ℂ).im := by ring
    _ = _ := by rw [half_sq]; ring

omit hp ho

/-- Choose the stronger of two preassigned preparations using the
reference entry. The choice remains fixed as the cutoff changes. -/
def phase (w : ℂ) : ℂ := if |w.re| ≤ |w.im| then 1 else Complex.I

theorem phase_cases (w : ℂ) : phase w = 1 ∨ phase w = Complex.I := by
  unfold phase
  split <;> simp

theorem phase_unit (w : ℂ) : ‖phase w‖ = 1 := by
  rcases phase_cases w with h|h <;> simp [h]

theorem phase_bound (w : ℂ) : ‖w‖^2 ≤ 2 * (phase w * w).im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,phase]
  split
  · next h =>
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at he
    rw [one_mul]
    nlinarith
  · next h =>
    have he := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h).le 2
    rw [sq_abs,sq_abs] at he
    rw [Complex.I_mul_im]
    nlinarith

theorem phase_nonzero {w : ℂ} (hw : w ≠ 0) : (phase w * w).im ≠ 0 := by
  intro he
  have h := phase_bound w
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact (pow_pos (norm_pos_iff.mpr hw) 2).not_ge h

def rate (c d : ℝ) := (-4/c)/d^2

theorem rate_ne {c d : ℝ} (hc : c ≠ 0) (hd : 0 < d) : rate c d ≠ 0 :=
  div_ne_zero (div_ne_zero (by norm_num) hc) (pow_ne_zero _ hd.ne')

#print axioms initial_slope
#print axioms balanced_unit
#print axioms phase_bound

end ADM.Quantum.TorusRead
