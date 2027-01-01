import OscillatorProfileUnique

/-! # Spatial covariance of relative clock time -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


theorem d_cos (i : I) (L : R) :
    chart.d i (cosProfile L) = -(chart.d i L * sinProfile L) := by
  apply eval_ext
  intro x
  have e := (hasDerivAt_axis i (cosProfile L) x 0).unique (hasDerivAt_axis i L x 0).cos
  rw [map_neg,map_mul,sin_eval]
  simpa only [zero_smul,add_zero,neg_mul,mul_comm] using e

theorem d_sin (i : I) (L : R) :
    chart.d i (sinProfile L) = chart.d i L * cosProfile L := by
  apply eval_ext
  intro x
  have e := (hasDerivAt_axis i (sinProfile L) x 0).unique (hasDerivAt_axis i L x 0).sin
  rw [map_mul,cos_eval]
  simpa only [zero_smul,add_zero,mul_comm] using e

private theorem mul_neg_R (a b : R) : a * -b = -(a * b) := mul_neg a b

private theorem neg_mul_R (a b : R) : -a * b = -(a * b) := neg_mul a b

theorem dir_cos (X : Vec R) (L : R) :
    chart.dir X (cosProfile L) = -(chart.dir X L * sinProfile L) := by
  simp only [Electric.Chart.dir,d_cos,mul_neg_R,Finset.sum_neg_distrib,
    Finset.sum_mul,mul_assoc]

theorem dir_sin (X : Vec R) (L : R) :
    chart.dir X (sinProfile L) = chart.dir X L * cosProfile L := by
  simp only [Electric.Chart.dir,d_sin,Finset.sum_mul,mul_assoc]

theorem d_log (i : I) {σ : R} (h : Positive σ) :
    chart.d i (logR σ) = rate (chart.d i σ) σ := by
  apply eval_ext
  intro x
  have a := hasDerivAt_axis i (logR σ) x 0
  simp only [log_eval h] at a
  have e := a.unique ((hasDerivAt_axis i σ x 0).log (h _).ne')
  rw [rate_eval _ h]
  simpa only [zero_smul,add_zero] using e

theorem dir_log (X : Vec R) {σ : R} (h : Positive σ) :
    chart.dir X (logR σ) = rate (chart.dir X σ) σ := by
  apply eval_ext
  intro x
  simp only [Electric.Chart.dir,d_log _ h,map_sum,map_mul,rate_eval _ h,
    Finset.sum_div,mul_div_assoc]

theorem dir_smul (X : Vec R) (t : ℝ) (f : R) :
    chart.dir X (t • f) = t • chart.dir X f := by
  simp only [Electric.Chart.dir,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]

theorem dir_neg (X : Vec R) (f : R) : chart.dir X (-f) = -chart.dir X f := by
  simpa using dir_smul X (-1) f

/-- The divergence parts of the two half-density Lie derivatives cancel. -/
theorem dir_elapsed (X : Vec R) (c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ) :
    chart.dir X (elapsed c σ₀ σ) =
      c⁻¹ • (rate (transport X σ) σ - rate (transport X σ₀) σ₀) := by
  rw [elapsed,dir_smul,Electric.Chart.dir_sub,dir_log _ h,dir_log _ h₀]
  apply congrArg (c⁻¹ • ·)
  apply eval_ext
  intro x
  simp only [transport,map_sub,rate_eval _ h,rate_eval _ h₀,map_add,map_smul,map_mul,smul_eq_mul]
  field_simp [(h x).ne',(h₀ x).ne']
  ring

private theorem rise_neg (f : R) (p : P) : rise (-f) p = -rise f p := by
  simpa using rise_smul (-1) f p

/-- Differential covariance holds for every finite phase and every smooth
spatial field. Its sign is fixed by D = i times half-density transport. -/
theorem D_spin (X : Vec R) (L : R) (p : P) :
    D X (spin L p) = spin L (D X p) - number (chart.dir X L) (spin L p) := by
  induction p using creation_induction with
  | const z => simp only [spin_lit,D_lit,map_zero,number_lit,sub_zero]
  | add p q ih ik => simp only [map_add,ih,ik]; abel
  | scale a p ih => simp only [map_smul,ih,smul_sub]
  | step f p ih =>
    simp only [spin_rise,D_rise,map_smul,map_add,ih,number_rise,map_sub,transport_mul,
      rise_add,dir_cos,dir_sin,neg_mul_R,rise_neg,mul_assoc,smul_add,smul_sub,
      smul_neg,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    abel

#print axioms dir_elapsed
#print axioms D_spin
end ADM.Quantum.HalfFock.Oscillator.Profile
