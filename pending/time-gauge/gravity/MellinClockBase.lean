import ShapePowerBase
import MomentMean
import ExpandingLevel
import ExpandingCylinder

/-! The complex Mellin weight reconstructed from the shape clock.
Here r is the rate of log half-volume. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock.Oscillator (amp sinProfile cosProfile sin_eval cos_eval)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


def alpha (m r : ℝ) : ℂ := (1:ℂ)/4 + Complex.I * (m:ℂ) / (4*(r:ℂ))

variable {z : Q} {m c r : ℝ}

theorem ratio_pos (hz : ShapeTime.Regular z) (x : Point) :
    0 < eval x (region.read z Order.invariantRatio) := by
  rw [Order.ratio_eval]
  exact (ShapeTime.ratio_positive z x).mpr (hz x)

/-- The total definition uses zero off the positive chart. -/
def value (m r : ℝ) (z : Q) : ℂ := by
  classical
  exact if hz : ShapeTime.Regular z then
    mean (asComplex ((g z).v * phi z) *
      exponent (alpha m r) (region.read z Order.invariantRatio) (ratio_pos hz))
  else 0

theorem value_eq (m r : ℝ) (hz : ShapeTime.Regular z) :
    value m r z = mean (asComplex ((g z).v * phi z) *
      exponent (alpha m r) (region.read z Order.invariantRatio) (ratio_pos hz)) := by
  rw [value,dif_pos hz]

def angle (m r : ℝ) (z : Q) : R := m • -ShapeTime.clock r z

theorem weight_eval (m : ℝ) (hr : r ≠ 0) (hz : ShapeTime.Regular z) (x : Point) :
    exponent (alpha m r) (region.read z Order.invariantRatio) (ratio_pos hz) x =
      ((eval x (ShapeTime.reference z) / eval x (sigma z) : ℝ) : ℂ) *
        Complex.exp ((eval x (angle m r z) : ℂ) * Complex.I) := by
  have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have he : -r * eval x (ShapeTime.clock r z) =
      Real.log (eval x (ShapeTime.reference z) / eval x (sigma z)) := by
    rw [ShapeTime.clock_ratio r hz,Real.log_div (ShapeTime.sigma_pos z x).ne'
      (ShapeTime.reference_pos hz x).ne',Real.log_div (ShapeTime.reference_pos hz x).ne'
      (positive_clock z x).ne']
    change -r * ((Real.log (eval x (sigma z)) - _) / r) = _
    field_simp
    ring
  have h : alpha m r * ((-4*r*eval x (ShapeTime.clock r z) : ℝ) : ℂ) =
      ((-r * eval x (ShapeTime.clock r z) : ℝ) : ℂ) + (eval x (angle m r z) : ℂ) * Complex.I := by
    simp only [alpha,angle,map_smul,map_neg,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_ofNat]
    field_simp
    ring
  rw [exponent_apply,Order.ratio_clock hr hz,Real.log_exp,h,he,Complex.exp_add,
    ← Complex.ofReal_exp,Real.exp_log (div_pos (ShapeTime.reference_pos hz x) (positive_clock z x))]

def rotating (m r : ℝ) (z : Q) : C(Point,ℂ) :=
  asComplex (ShapeTime.reference z * (sigma z * phi z)) *
    (asComplex (cosProfile (angle m r z)) + Complex.I • asComplex (sinProfile (angle m r z)))

theorem rotating_apply (m r : ℝ) (z : Q) (x : Point) :
    rotating m r z x =
      (eval x (ShapeTime.reference z * (sigma z * phi z)) : ℂ) *
        Complex.exp ((eval x (angle m r z) : ℂ) * Complex.I) := by
  rw [rotating,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,asComplex_apply,asComplex_apply,asComplex_apply,cos_eval,sin_eval,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,mul_comm Complex.I]

theorem value_rotating (m : ℝ) (hr : r ≠ 0) (hz : ShapeTime.Regular z) :
    value m r z = mean (rotating m r z) := by
  rw [value_eq _ _ hz]
  apply congrArg mean
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.mul_apply,asComplex_apply,weight_eval m hr hz,rotating_apply,
    ← mul_assoc,← Complex.ofReal_mul,← sigma_sq]
  congr 2
  rw [map_mul,map_pow,map_mul,map_mul]
  have hp := (positive_clock z x).ne'
  field_simp

#print axioms value_eq
#print axioms weight_eval
#print axioms value_rotating
end ADM.Quantum.Response.Mellin
