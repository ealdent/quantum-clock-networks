import MellinClock

/-! On the proper-lapse rescaling path the scalar half-density stays
fixed. Only the phase of the Mellin insertion changes. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock.Oscillator (amp sinProfile cosProfile sin_eval cos_eval)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {z : Q} {m r : ℝ}

private theorem path_metric (z : Q) (t : ℝ) :
    (g (path z t)).q = (algebraMap ℝ R (Real.exp (4/3*t))) • (g z).q := by
  rw [path_q]
  funext i j
  exact Algebra.smul_def (Real.exp (4/3*t)) ((g z).q i j)

theorem path_regular (hz : ShapeTime.Regular z) (t : ℝ) : ShapeTime.Regular (path z t) :=
  (ShapeTime.regular_iff (fun _ => Real.exp_pos _) (path_metric z t)).mpr hz

theorem path_reference (z : Q) (t : ℝ) :
    ShapeTime.reference (path z t) = ShapeTime.reference z :=
  ShapeTime.reference_shape (fun _ => Real.exp_pos _) (path_metric z t)

theorem path_clock (r : ℝ) (hz : ShapeTime.Regular z) (t : ℝ) (x : Point) :
    eval x (ShapeTime.clock r (path z t)) = eval x (ShapeTime.clock r z) + t/r := by
  rw [ShapeTime.clock_shape r hz (fun _ => Real.exp_pos _) (path_metric z t),map_add,
    map_smul,smul_eq_mul,ShapeTime.log_eval (fun _ => Real.exp_pos _)]
  change _ + 3/(4*r) * Real.log (Real.exp (4/3*t)) = _
  rw [Real.log_exp]
  ring

theorem rotating_path (m r : ℝ) (hz : ShapeTime.Regular z) (t : ℝ) :
    rotating m r (path z t) =
      Complex.exp (-Complex.I * (m:ℂ) * (t:ℂ) / (r:ℂ)) • rotating m r z := by
  apply ContinuousMap.ext
  intro x
  have h : (eval x (angle m r (path z t)) : ℂ) * Complex.I =
      -Complex.I * (m:ℂ) * (t:ℂ) / (r:ℂ) + (eval x (angle m r z) : ℂ) * Complex.I := by
    rw [angle,angle,map_smul,map_neg,map_smul,map_neg,path_clock r hz]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,
      Complex.ofReal_div]
    ring
  rw [ContinuousMap.smul_apply,smul_eq_mul,rotating_apply,rotating_apply,path_reference,
    path_channel,h,Complex.exp_add]
  ring

theorem value_path (m : ℝ) (hr : r ≠ 0) (hz : ShapeTime.Regular z) (t : ℝ) :
    value m r (path z t) = Complex.exp (-Complex.I * (m:ℂ) * (t:ℂ) / (r:ℂ)) * value m r z := by
  rw [value_rotating m hr (path_regular hz t),value_rotating m hr hz,rotating_path m r hz t,
    map_smul,smul_eq_mul]

theorem value_path_deriv (m : ℝ) (hr : r ≠ 0) (hz : ShapeTime.Regular z) (t : ℝ) :
    HasDerivAt (fun s => value m r (path z s))
      ((-Complex.I * (m:ℂ) / (r:ℂ)) * value m r (path z t)) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
  have h := (((ht.const_mul (-Complex.I * (m:ℂ))).div_const
    (r:ℂ)).cexp).mul_const (value m r z)
  simp only [value_path m hr hz]
  convert h using 1
  ring

theorem value_nonzero_rate (hm : 0 < m) (hr : r ≠ 0) (hz : ShapeTime.Regular z) :
    ∃ p : R, value m r (fixed z p) ≠ 0 := by
  have hc : -8*r/3 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hr) (by norm_num)
  have h := value_nonzero hm hc hz
  rwa [show rateH (-8*r/3) = r by unfold rateH; ring] at h

#print axioms path_clock
#print axioms value_path
#print axioms value_path_deriv
#print axioms value_nonzero_rate
end ADM.Quantum.Response.Mellin
