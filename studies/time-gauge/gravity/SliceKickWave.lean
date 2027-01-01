import TorusSharpDiagonal

/-! # Differentiating the full imaginary coherent line in position space -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

theorem gauss_mem (n : ℕ) :
    MemLp (fun x : ℝ => (x : ℂ)^n * (gauss x : ℂ)) 2 volume := by
  have hc : Continuous (fun x : ℝ => (x : ℂ)^n * (gauss x : ℂ)) := by
    unfold gauss
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := ((n*2 : ℕ) : ℝ)) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
  apply (hi.const_mul ((Real.sqrt (Real.sqrt (2*π)))⁻¹ ^ 2)).congr
  filter_upwards with x
  rw [Real.rpow_natCast,pow_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,← abs_pow,sq_abs,sq_abs,gauss,mul_pow,
    sq (Real.exp _),← Real.exp_add,show -(x^2)/4 + -(x^2)/4 = -(1/2) * x^2 by ring]
  ring

def basisWave (n : ℕ) : Position := (gauss_mem n).toLp _

theorem basisWave_ae (n : ℕ) :
    ∀ᵐ x : ℝ, ‖basisWave n x‖ = |x|^n * gauss x := by
  filter_upwards [(gauss_mem n).coeFn_toLp] with x hx
  rw [basisWave,hx,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gauss_pos _)]

def line (p : ℝ) : Position := wave ((p : ℂ) * Complex.I)

theorem line_ae (p : ℝ) :
    ∀ᵐ x : ℝ, line p x = phase (p*x) * (gauss x : ℂ) := by
  filter_upwards [wave_ae ((p : ℂ) * Complex.I)] with x hx
  rw [line,hx,ket_modulation]

private theorem tangent_mem (p : ℝ) :
    MemLp (fun x : ℝ => Complex.I * (x : ℂ) * (phase (p*x) * (gauss x : ℂ))) 2 volume := by
  have hc : Continuous (fun x : ℝ =>
      Complex.I * (x : ℂ) * (phase (p*x) * (gauss x : ℂ))) := by
    unfold gauss phase
    fun_prop
  apply (gauss_mem 1).mono hc.aestronglyMeasurable
  filter_upwards with x
  simp only [norm_mul,Complex.norm_I,phase_norm,one_mul,pow_one,le_refl]

def tangent (p : ℝ) : Position := (tangent_mem p).toLp _

theorem tangent_ae (p : ℝ) :
    ∀ᵐ x : ℝ, tangent p x = Complex.I * (x : ℂ) * (phase (p*x) * (gauss x : ℂ)) :=
  (tangent_mem p).coeFn_toLp

private theorem exp_error (x : ℝ) :
    ‖phase x - 1 - (x : ℂ) * Complex.I‖ ≤ 3 * x^2 := by
  have he : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  by_cases h : |x| ≤ 1
  · have hb := Complex.norm_exp_sub_one_sub_id_le (he.le.trans h)
    rw [he,sq_abs] at hb
    exact hb.trans (by nlinarith)
  have hb := (norm_sub_le (phase x - 1) ((x : ℂ) * Complex.I)).trans
    (add_le_add_right (norm_sub_le (phase x) 1) _)
  rw [he,phase_norm,norm_one] at hb
  exact hb.trans (by nlinarith [sq_abs x])

theorem line_error (p r : ℝ) :
    ‖line (p+r) - line p - r • tangent p‖ ≤ (3 * r^2) * ‖basisWave 2‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (line (p+r)-line p) (r • tangent p),
    Lp.coeFn_sub (line (p+r)) (line p),Lp.coeFn_smul r (tangent p),
    line_ae (p+r),line_ae p,tangent_ae p,basisWave_ae 2] with x hs hr hm ha hb ht hg
  simp only [hs,Pi.sub_apply,hr,hm,Pi.smul_apply,ha,hb,ht,Complex.real_smul,hg]
  rw [add_mul,phase_add]
  rw [show phase (p*x)*phase (r*x)*(gauss x:ℂ) - phase (p*x)*(gauss x:ℂ) -
      r*(Complex.I*x*(phase (p*x)*(gauss x:ℂ))) =
      (phase (r*x)-1 - ((r*x:ℝ):ℂ)*Complex.I)*phase (p*x)*(gauss x:ℂ) by
        rw [Complex.ofReal_mul]; ring,
    norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (gauss_pos x),sq_abs]
  exact (mul_le_mul_of_nonneg_right (exp_error (r*x)) (gauss_pos x).le).trans_eq (by ring)

theorem line_deriv (p : ℝ) : HasDerivAt line (tangent p) p := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (Asymptotics.isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by decide))
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * ‖basisWave 2‖,Eventually.of_forall fun r => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (line_error p r).trans_eq (by ring)

#print axioms line_deriv
#print axioms gauss_mem
end ADM.Slice.Kick
