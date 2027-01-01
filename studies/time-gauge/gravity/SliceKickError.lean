import SliceKickSmear

/-! # Uniform Gaussian estimate on the momentum parameter derivative -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

private theorem envelope_mem :
    MemLp (fun x : ℝ => (third + |x|^3) * gauss x) 2 volume := by
  refine (((gauss_mem 0).norm.const_mul third).add (gauss_mem 3).norm).ae_eq ?_
  filter_upwards with x
  simp only [Pi.add_apply,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    pow_zero,one_mul,abs_of_pos (gauss_pos x),add_mul]

def envelope : Lp ℝ 2 (volume : Measure ℝ) := envelope_mem.toLp _

theorem envelope_ae : ∀ᵐ x : ℝ, ‖envelope x‖ = (third + |x|^3) * gauss x := by
  filter_upwards [envelope_mem.coeFn_toLp] with x hx
  rw [envelope,hx,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (add_nonneg third_nn (by positivity)) (gauss_pos _).le)]

def image (k : ℝ) := diagonal (symbol_cont k) (symbol_bound k)

theorem image_ae (k p : ℝ) :
    ∀ᵐ x : ℝ, image k (line p) x =
      (smear (symbol k) x : ℂ) * (phase (p*x) * (gauss x : ℂ)) := by
  filter_upwards [diagonal_ae (symbol_cont k) (symbol_bound k) (line p),
    line_ae p] with x hx hv
  rw [image,hx,hv]

theorem position_error {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (p : ℝ) :
    ‖(b*k/2) • tangent p - (Complex.I*(b : ℂ)) • image k (line p)‖ ≤
      b * (32*k^3) * ‖envelope‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub ((b*k/2) • tangent p)
    ((Complex.I*(b : ℂ)) • image k (line p)), Lp.coeFn_smul (b*k/2) (tangent p),
    Lp.coeFn_smul (Complex.I*(b : ℂ)) (image k (line p)),
    tangent_ae p, image_ae k p, envelope_ae] with x hs h₁ h₂ hd hi hw
  simp only [hs,Pi.sub_apply,h₁,h₂,Pi.smul_apply,Complex.real_smul,smul_eq_mul,hd,hi,hw]
  have he :
      (↑(b*k/2:ℝ) : ℂ) * (Complex.I*x*(phase (p*x)*(gauss x:ℂ))) -
      Complex.I*b*((smear (symbol k) x : ℂ)*(phase (p*x)*(gauss x:ℂ))) =
      Complex.I*b*((↑(k*(x/2) - smear (symbol k) x : ℝ)):ℂ)*phase (p*x)*(gauss x:ℂ) := by
    push_cast
    ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,phase_norm,
    mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,
    abs_of_pos (gauss_pos x),abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (smear_error hk x) hb) (gauss_pos x).le).trans_eq (by ring)

#print axioms position_error
end ADM.Slice.Kick
