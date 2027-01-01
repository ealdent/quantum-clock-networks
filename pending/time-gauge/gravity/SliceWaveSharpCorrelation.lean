import SliceWaveSharpCircle

/-! # Exact compact autocorrelation from Parseval, without differentiating a sharp cutoff -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open AddCircle
variable {δ : ℝ}

theorem repr_smeared (δ : ℝ) (x : CircleT) (n : ℤ) :
    fourierBasis.repr (smeared δ x) n = fourier n x * coeff δ n := by
  rw [fourierBasis_repr,coeff,fourierCoeff,fourierCoeff,← integral_const_mul]
  let f (z : CircleT) := fourier n x * (fourier (-n) z • box δ 0 z)
  rw [← integral_add_right_eq_self (μ:=μ) f x]
  refine integral_congr_ae ?_
  filter_upwards [smeared_ae δ x] with z hz
  have e : fourier (-n) (z+x) = fourier (-n) z * fourier (-n) x := by
    simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
  have g : fourier n x * fourier (-n) x = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  unfold f
  rw [hz,box_shift,e,smul_eq_mul,smul_eq_mul]
  linear_combination -(fourier (-n) z * box δ 0 (z+x)) * g

theorem correlation (δ : ℝ) (x : CircleT) :
    HasSum (fun n => fourier n x * (weight δ n:ℂ))
      ⟪smeared δ 0,smeared δ x⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜:=ℂ) (fourierBasis.repr (smeared δ 0))
    (fourierBasis.repr (smeared δ x))
  rw [LinearIsometryEquiv.inner_map_map] at h
  refine h.congr_fun fun n => ?_
  rw [repr_smeared,repr_smeared,fourier_eval_zero,one_mul,RCLike.inner_apply,
    mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem weight_sum (hd : 0 < δ) (hu : δ ≤ 1) :
    HasSum (weight δ) (π/δ) := by
  have h := correlation δ 0
  have hq : ⟪smeared δ 0,smeared δ 0⟫_ℂ = ((π/δ:ℝ):ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← box_sq hd hu, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq])
  rw [hq] at h
  exact Complex.hasSum_ofReal.mp (h.congr_fun fun n => by rw [fourier_eval_zero,one_mul])

theorem disjoint_boxes {x : CircleT} (h : 2*δ < ‖x‖) :
    ⟪smeared δ 0,smeared δ x⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_zero CircleT ℂ]
  apply integral_congr_ae
  filter_upwards [smeared_ae δ 0,smeared_ae δ x] with z h0 hx
  rw [h0,hx,box,neg_zero,box]
  by_cases hz : z ∈ Metric.closedBall 0 δ
  · have hn : z ∉ Metric.closedBall (-x) δ := by
      intro he
      have hh := dist_triangle (-x) z 0
      rw [dist_zero_right,norm_neg,dist_comm (-x)] at hh
      exact h.not_ge (hh.trans ((add_le_add (Metric.mem_closedBall.mp he)
        (Metric.mem_closedBall.mp hz)).trans_eq (two_mul _).symm))
    rw [indicator_of_notMem hn,inner_zero_right]
  · rw [indicator_of_notMem hz,inner_zero_left]

def phase (s : ℝ) := Complex.exp ((s:ℂ) * Complex.I)

theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (a : ℝ) : phase (-a) = conj (phase a) := by
  rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem fourier_real (n : ℤ) (x : ℝ) : fourier n (x : CircleT) = phase (n*x) := by
  rw [fourier_coe_apply,phase,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_intCast]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  congr 1
  norm_num
  field_simp

theorem chord_circle (x : ℝ) : 2*|Real.sin (x/2)| ≤ ‖(x : CircleT)‖ := by
  rw [AddCircle.norm_eq]
  generalize round ((2*π)⁻¹ * x) = n
  have h : |Real.sin (x/2)| = |Real.sin ((x-n*(2*π))/2)| := by
    rw [Real.abs_sin_half,Real.abs_sin_half,Real.cos_sub_int_mul_two_pi]
  rw [h]
  have hg := Real.abs_sin_le_abs (x:=(x-n*(2*π))/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  linarith

theorem corr_zero {x : ℝ} (h : δ < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ => phase (n*x) * (weight δ n:ℂ)) 0 := by
  have e := correlation δ (x:CircleT)
  rw [disjoint_boxes ((mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ)<2)).trans_le
    (chord_circle x))] at e
  exact e.congr_fun fun n => by rw [fourier_real]

#print axioms correlation
#print axioms weight_sum
#print axioms corr_zero
end ADM.Slice.WaveSharp
