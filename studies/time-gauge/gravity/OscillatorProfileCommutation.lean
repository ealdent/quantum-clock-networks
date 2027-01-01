import OscillatorProfileModes

/-! # Exact action on the zero mode and a single positive Fourier mode -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200
namespace Fixed
open Moments (coord)


/-- Creation with real and imaginary parts supplied separately. -/
def wave (f g : R) : Module.End ℂ P := rise f + Complex.I • rise g
def minus (k : ℕ) := wave (C k) (S k)
def plus := wave (cs 0) (sn 0)
def shift (a : ℝ) (k : ℕ) : Module.End ℂ P :=
  test a (coord 0 (C k)) + Complex.I • test a (coord 0 (S k))

theorem wave_apply (f g : R) (p : P) :
    wave f g p = rise f p + Complex.I • rise g p := rfl

theorem shift_apply (a : ℝ) (k : ℕ) (p : P) :
    shift a k p = test a (coord 0 (C k)) p + Complex.I • test a (coord 0 (S k)) p := rfl

theorem minus_zero : minus 0 = rise 1 := by
  have hc : C 0 = 1 := eval_ext fun x => by simp [C_eval]
  have hs : S 0 = 0 := eval_ext fun x => by simp [S_eval]
  apply LinearMap.ext
  intro p
  rw [minus,wave_apply,hc,hs,rise_zero,smul_zero,add_zero]

theorem shift_one (a : ℝ) (k : ℕ) : shift a k 1 = 0 := by
  rw [shift_apply,test_one,test_one,smul_zero,add_zero]

theorem shift_rise (a : ℝ) (k : ℕ) (f : R) (p : P) :
    shift a k (rise f p) = rise f (shift a k p) +
      Complex.I • wave (C k * chart.d 0 f) (S k * chart.d 0 f) p +
      ((k:ℂ) * twist a) • wave (C k * f) (S k * f) p := by
  have e : (k:ℂ) * twist a * Complex.I = (Complex.I/2 - a) * k := by
    unfold twist
    linear_combination ((a:ℂ)*(k:ℂ)) * Complex.I_sq
  have g : Complex.I * ((Complex.I/2 - a) * (-(k:ℂ))) = k * twist a := by
    unfold twist
    linear_combination (-(k:ℂ)/2) * Complex.I_sq
  simp only [shift_apply,test_rise,wave_apply,dir_coord,div_coord,dC,dS,
    smul_mul_assoc,rise_smul,map_add,map_smul,Complex.ofReal_neg,
    Complex.ofReal_natCast,smul_add,smul_smul,e,g]
  abel

theorem shift_zero_mode (a : ℝ) (k : ℕ) (p : P) :
    shift a k (rise 1 p) = rise 1 (shift a k p) + ((k:ℂ) * twist a) • minus k p := by
  rw [shift_rise,Derivation.map_one_eq_zero,mul_zero,mul_zero,wave_apply,
    rise_zero,smul_zero,zero_add,smul_zero,add_zero,mul_one,mul_one]
  rfl

private theorem wave_prev (k : ℕ) (p : P) :
    wave (C (k+1)*cs 0) (S (k+1)*cs 0) p +
      Complex.I • wave (C (k+1)*sn 0) (S (k+1)*sn 0) p = minus k p := by
  rw [minus,←C_prev k,←S_prev k]
  simp only [wave_apply,rise_sub,rise_add,smul_add,smul_smul Complex.I Complex.I,Complex.I_mul_I]
  module

private theorem wave_neg (f g : R) (p : P) :
    wave (f * -sn 0) (g * -sn 0) p = -wave (f * sn 0) (g * sn 0) p := by
  have n (u : R) : rise (-u) p = -rise u p := by simpa using rise_smul (-1) u p
  have e (a : R) : a * -sn 0 = -(a*sn 0) := mul_neg a _
  rw [e,e,wave_apply,wave_apply,n,n,smul_neg]
  abel

theorem shift_plus (a : ℝ) (k : ℕ) (p : P) :
    shift a (k+1) (plus p) = plus (shift a (k+1) p) +
      (((k+1:ℕ):ℂ) * twist a - 1) • minus k p := by
  rw [plus,wave_apply,map_add,map_smul,shift_rise,shift_rise,d_cs,d_sn,if_pos rfl,
    if_pos rfl,wave_neg,wave_apply (cs 0),←wave_prev k]
  simp only [smul_add,smul_smul Complex.I Complex.I,Complex.I_mul_I]
  module

#print axioms shift_rise
#print axioms shift_zero_mode
#print axioms shift_plus
end Fixed
end ADM.Quantum.HalfFock.Oscillator.Profile
