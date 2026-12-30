import ModularTime.Chord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

/-! Bounds in both directions between the phase chord and the
residual number of turns after removing a nearest whole turn. -/
namespace ModularTime.Traces
open Real Returns Unwrap
open scoped ComplexConjugate
noncomputable section

theorem half_wave (x : ℝ) : 2*|sin x| ≤ ‖phase (x+x)-1‖ := by
  have e : phase (x+x)-1 = (phase x-conj (phase x))*phase x := by
    rw [phase_add,sub_mul,neutral]
  rw [e,norm_mul,modulus,mul_one]
  have l := Complex.abs_im_le_norm (phase x-conj (phase x))
  rw [Complex.sub_im,Complex.conj_im,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  simpa only [phase,Complex.exp_ofReal_mul_I_im] using l

theorem chord_error (x : ℝ) : 4*|x-round x| ≤ ‖turn x-1‖ := by
  let y := x-(round x:ℝ)
  have p : turn x = turn y := phase_iff.mpr ⟨round x,by unfold y;ring⟩
  have h : |π*y| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le).trans_eq (by ring)
  rw [p,turn,show 2*π*y = π*y+π*y by ring]
  apply le_trans _ (half_wave _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ)≤2))
  rw [abs_mul,abs_of_pos pi_pos]
  change 4*|y| ≤ _
  exact le_of_eq (by field_simp;ring)

theorem length (x y : ℝ) : ‖turn x-turn y‖ = ‖turn (x-y)-1‖ := by
  have e : turn x-turn y = (turn (x-y)-1)*turn y := by
    rw [sub_mul,one_mul,turn,turn,turn,← phase_add,← mul_add,sub_add_cancel]
  rw [e,norm_mul,show ‖turn y‖ = 1 from modulus _,mul_one]

theorem short (x y : ℝ) : ‖turn x-turn y‖ ≤ 2*π*|x-y| := by
  rw [length]
  apply (Split.short _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

end
end ModularTime.Traces
