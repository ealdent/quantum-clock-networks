import TorusGravitonWaveMode

/-! # Projecting the normalized pair to the open disk

The two combinations `q ± i p` obey a linear system with the actual signed
coefficients `A, B` from `TorusGravitonBase`. Their squared norm difference
is four, so the projective coordinate is defined for every real time.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Real (exp)
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

variable {k : ℝ}

def waveNum (k t : ℝ) : ℂ := q k t + Complex.I * p k t
def waveDen (k t : ℝ) : ℂ := q k t - Complex.I * p k t

/-- Squeezing parameter with vacuum initial value. -/
def v (k t : ℝ) : ℂ := waveNum k t / waveDen k t

theorem wave_gap (k t : ℝ) : ‖waveDen k t‖^2 - ‖waveNum k t‖^2 = 4 := by
  calc
    _ = 4 * (conj (q k t) * p k t).im := by
      simp only [waveDen, waveNum, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    _ = 4 := by rw [wave_wronskian, mul_one]

theorem wave_den_bound (k t : ℝ) : 2 ≤ ‖waveDen k t‖ := by
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  linarith [wave_gap k t, sq_nonneg ‖waveNum k t‖]

theorem wave_den_ne (k t : ℝ) : waveDen k t ≠ 0 := by
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (wave_den_bound k t))

theorem wave_num_lt_den (k t : ℝ) : ‖waveNum k t‖ < ‖waveDen k t‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [wave_gap k t]

theorem wave_num_deriv (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (waveNum k)
      (-Complex.I * ((A k t : ℂ) * waveNum k t + (B k t : ℂ) * waveDen k t)) t := by
  refine ((q_deriv hk t).add ((p_deriv hk t).const_mul Complex.I)).congr_deriv ?_
  unfold waveNum waveDen A B
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination ((k : ℂ) * exp (-3*t) * p k t) * Complex.I_sq

theorem wave_den_deriv (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (waveDen k)
      (Complex.I * ((A k t : ℂ) * waveDen k t + (B k t : ℂ) * waveNum k t)) t := by
  refine ((q_deriv hk t).sub ((p_deriv hk t).const_mul Complex.I)).congr_deriv ?_
  unfold waveNum waveDen A B
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination ((k : ℂ) * exp (-3*t) * p k t) * Complex.I_sq

theorem v_squeeze (hk : k ≠ 0) : Squeeze k (v k) where
  initial := by simp [v, waveNum, q_zero, p_zero]
  inside t := by
    rw [v, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (wave_den_ne k t))).mpr (wave_num_lt_den k t)
  motion t := by
    have hd := wave_den_ne k t
    refine ((wave_num_deriv hk t).div (wave_den_deriv hk t) hd).congr_deriv ?_
    unfold v
    field_simp
    ring

#print axioms wave_gap
#print axioms wave_den_bound
#print axioms wave_den_ne
#print axioms wave_num_lt_den
#print axioms wave_num_deriv
#print axioms wave_den_deriv
#print axioms v_squeeze

end ADM.Quantum.Osgood.Pair
