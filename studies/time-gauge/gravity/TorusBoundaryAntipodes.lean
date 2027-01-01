import TorusRaySpectrum
import TorusTomography

/-! # Balance two opposite approximate phases into a single discriminating state -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Ray (Approx)
open TorusTomography (Probe unit unit_norm)
open scoped InnerProductSpace ComplexConjugate
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem align (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z*w = ↑‖w‖ := by
  let v := Complex.exp (↑w.arg * Complex.I)
  have hv : ‖v‖ = 1 := by simp [v,Complex.norm_exp]
  have e : (‖w‖ : ℂ) * v = w := Complex.norm_mul_exp_arg_mul_I w
  refine ⟨v⁻¹,by simp [hv],?_⟩
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  rw [mul_comm,← div_eq_mul_inv]
  exact (div_eq_iff hn).mpr e.symm

theorem aligned {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : ⟪x,y⟫_ℂ = ↑r) :
    1 ≤ ‖x+y‖ ∧ ⟪x+y,x-y⟫_ℂ = 0 := by
  have hxx : ⟪x,x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hx]; simp
  have hyy : ⟪y,y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hy]; simp
  constructor
  · have h := norm_inner_le_norm (𝕜:=ℂ) x (x+y)
    rw [inner_add_right,hxx,he,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith),hx,one_mul] at h
    linarith
  · have hyx : ⟪y,x⟫_ℂ = ↑r := by rw [← inner_conj_symm,he,Complex.conj_ofReal]
    rw [inner_sub_right,inner_add_left,inner_add_left,hxx,hyy,he,hyx,add_comm,sub_self]

#print axioms align
#print axioms aligned

end ADM.Quantum.TorusAtlas.Clip.Boundary
