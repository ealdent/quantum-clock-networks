import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic checks for a specified semiclassical scattering relation.
   The identification of the phase with the JT saddle is physical input. -/
noncomputable section
open Real
namespace JTShock

theorem phase (C p q x y : ℝ) (h : C ≠ 0) :
    -2*C*x*y-x*q-y*p = -2*C*(x+p/(2*C))*(y+q/(2*C))+p*q/(2*C) := by
  field_simp
  ring

/-- A conditional phase cannot reveal the lost marker population
    on its own when both conditional memory contributions are scalar. -/
theorem blind (c u v : ℝ) :
    (1+c)/4*(u+v)+(1-c)/4*(u+v) = (u+v)/2 := by ring

def contrast (x : ℝ) := cos x - cos (2*x)
def direct (c x : ℝ) := 1/2 - c*contrast x/8
def smooth (c x : ℝ) :=
  1/2+c*(contrast (x/2)+contrast (2*x)-2*contrast x)/32

theorem projective (c a b : ℝ) :
    ((1-c/2*(cos a-cos b))/2+1/2)/2 =
    1/2-c*(cos a-cos b)/8 := by ring

theorem resonance (c : ℝ) :
    direct c π = 1/2 + c/4 ∧ smooth c π = 1/2+5*c/32 := by
  unfold direct smooth contrast
  rw [cos_pi,cos_two_pi,cos_pi_div_two,show 2*(π/2)=π by ring,cos_pi,cos_two_mul,cos_two_pi]
  constructor <;> ring

theorem reversal (c x : ℝ) :
    direct c (-x) = direct c x ∧ smooth c (-x) = smooth c x := by
  simp [direct,smooth,contrast,mul_neg,neg_div]

theorem lipschitz (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (abs_sin_le_one ((x+y)/2))
  refine (mul_le_mul h (abs_sin_le_abs (x:=(x-y)/2)) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem bound (x y : ℝ) : |contrast x - contrast y| ≤ 3*|x-y| := by
  have a := abs_le.mp (lipschitz x y)
  have b := lipschitz (2*x) (2*y)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  have j := abs_le.mp b
  unfold contrast
  apply abs_le.mpr
  constructor <;> linarith

theorem packets (c x : ℝ) (hc : 0 ≤ c) :
    1/2 + c*(2-3*|x-π|)/8 ≤ direct c x ∧
    1/2 + c*(5-27/2*|x-π|)/32 ≤ smooth c x := by
  have a := abs_le.mp (bound x π)
  have b := bound (2*x) (2*π)
  rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  have d := bound (x/2) (π/2)
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at d
  have h := abs_le.mp b
  have k := abs_le.mp d
  have e := resonance c
  unfold direct smooth at *
  constructor
  · linarith only [e.1, mul_le_mul_of_nonneg_left a.2 hc]
  · linarith only [e.2, mul_le_mul_of_nonneg_left a.2 hc,
      mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left k.1 hc]

theorem contrast_max (c b : ℝ)
    (variance : ∀ x y : ℝ, (x*c+y*b)^2 ≤ x^2+y^2) :
    c^2+b^2 ≤ 1 := by
  have h := variance c b
  rw [←pow_two,←pow_two] at h
  nlinarith

theorem exchange_invariant (p q r : ℝ) (hr : 0 < r) :
    (p*r)*(q/r)=p*q := by field_simp

theorem blocked (θ0 θ1 z p : ℝ) (a : -1 ≤ θ0) (b : θ0 ≤ 1)
    (c : -1 ≤ θ1) (d : θ1 ≤ 1)
    (prob : p = 1/2 + z*(θ1-θ0)/8) :
    |p-1/2| ≤ |z|/4 := by
  rw [prob,add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  have u : |θ1-θ0| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  linarith only [mul_le_mul_of_nonneg_left u (abs_nonneg z)]

#print axioms phase
#print axioms blind
#print axioms projective
#print axioms resonance
#print axioms reversal
#print axioms lipschitz
#print axioms bound
#print axioms packets
#print axioms contrast_max
#print axioms exchange_invariant
#print axioms blocked
end JTShock
