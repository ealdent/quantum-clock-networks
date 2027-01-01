import OscillatorProfileCovariance
import HalfMomentsStep

/-! # A finite Fourier test for the residual reference constraint -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200
namespace Fixed
open Moments (coord)


/-- Spatial test at a constant reference, with twist a = m/(2c). -/
def test (a : ℝ) (X : Vec R) : Module.End ℂ P :=
  D X - (a:ℂ) • number (chart.div X)

def twist (a : ℝ) : ℂ := 1/2 + Complex.I * (a:ℂ)

theorem eq_test (m c : ℝ) (X : Vec R) :
    spatialTest X m c 1 = test (m/(2*c)) X := by
  apply LinearMap.ext
  intro p
  exact spatialTest_one X m c p

theorem test_one (a : ℝ) (X : Vec R) : test a X 1 = 0 := by
  rw [test,LinearMap.sub_apply,LinearMap.smul_apply,D_one,number_one,smul_zero,sub_zero]

theorem test_rise (a : ℝ) (X : Vec R) (f : R) (p : P) :
    test a X (rise f p) =
      rise f (test a X p) + Complex.I • rise (chart.dir X f) p +
      (Complex.I / 2 - (a:ℂ)) • rise (chart.div X * f) p := by
  simp only [test,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    D_rise,number_rise,transport,rise_add,rise_smul]
  push_cast
  module

theorem test_constant (a : ℝ) (X : Vec R) (p : P) :
    test a X (rise 1 p) =
      rise 1 (test a X p) + (Complex.I / 2 - (a:ℂ)) • rise (chart.div X) p := by
  rw [test_rise,show chart.dir X 1 = 0 by simp [Electric.Chart.dir],
    rise_zero,smul_zero,add_zero,mul_one]

theorem div_coord (i : I) (f : R) : chart.div (coord i f) = chart.d i f := by
  simp [Electric.Chart.div,coord,apply_ite]

theorem dir_coord (i : I) (f g : R) : chart.dir (coord i f) g = f * chart.d i g := by
  simp [Electric.Chart.dir,coord,ite_mul]

/-- The real and imaginary parts of exp(-ikx). -/
def C (k : ℕ) : R :=
  ⟨fun x => Real.cos ((k:ℝ)*x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0:I))).cos, by
      intro i x
      by_cases h : i = 0 <;> simp [axis,h,mul_add,Real.cos_add_nat_mul_two_pi]⟩

def S (k : ℕ) : R :=
  ⟨fun x => -Real.sin ((k:ℝ)*x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0:I))).sin.neg, by
      intro i x
      by_cases h : i = 0 <;> simp [axis,h,mul_add,Real.sin_add_nat_mul_two_pi]⟩

theorem C_eval (k : ℕ) (x : Point) : eval x (C k) = Real.cos ((k:ℝ)*x 0) := rfl
theorem S_eval (k : ℕ) (x : Point) : eval x (S k) = -Real.sin ((k:ℝ)*x 0) := rfl

private theorem phase (k : ℕ) (x : Point) :
    HasDerivAt (fun t : ℝ => (k : ℝ) * (x + t • axis 0) 0) (k : ℝ) 0 := by
  simpa [axis] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (axis 0 0)).const_add (x 0)).const_mul (k:ℝ)

theorem dC (k : ℕ) : chart.d 0 (C k) = (k:ℝ) • S k := by
  apply eval_ext
  intro x
  have e := (hasDerivAt_axis 0 (C k) x 0).unique (phase k x).cos
  rw [map_smul,S_eval,smul_eq_mul]
  simpa only [zero_smul,add_zero,mul_comm] using e

theorem dS (k : ℕ) : chart.d 0 (S k) = (- (k:ℝ)) • C k := by
  apply eval_ext
  intro x
  have e := (hasDerivAt_axis 0 (S k) x 0).unique (phase k x).sin.neg
  rw [map_smul,C_eval,smul_eq_mul]
  simpa only [zero_smul,add_zero,mul_comm,neg_mul] using e

theorem C_prev (k : ℕ) : C (k+1) * cs 0 - S (k+1) * sn 0 = C k := by
  apply eval_ext
  intro x
  simp only [map_sub,map_mul,C_eval,S_eval,sn_eval,cs_eval,Nat.cast_succ,add_mul,
    one_mul,neg_mul,sub_neg_eq_add,←Real.cos_sub,add_sub_cancel_right]

theorem S_prev (k : ℕ) : C (k+1) * sn 0 + S (k+1) * cs 0 = S k := by
  apply eval_ext
  intro x
  simp only [map_add,map_mul,C_eval,S_eval,sn_eval,cs_eval,Nat.cast_succ,add_mul,one_mul]
  have e := Real.sin_sub ((k:ℝ)*x 0 + x 0) (x 0)
  rw [add_sub_cancel_right] at e
  rw [e]
  ring

#print axioms test_rise
#print axioms dC
#print axioms dS
#print axioms C_prev
#print axioms S_prev
end Fixed
end ADM.Quantum.HalfFock.Oscillator.Profile
