import DeSitterWickWeyl

/-! # Normalized circular oscillator polynomials and their derivatives -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

open Weyl Operator
open Triad (Side)

def power (n : ℕ) (z : ℂ) := (Ladder.factor n:ℂ) * z^n

def sqrtN (n : ℕ) : ℂ := (√(n:ℝ):ℂ)

def a₁ : ℂ := Ladder.factor 1

theorem factor_step (n : ℕ) :
    √((n+1:ℕ):ℝ) * Ladder.factor (n+1) = Ladder.factor 1 * Ladder.factor n := by
  apply (sq_eq_sq₀ (by unfold Ladder.factor; positivity) (by unfold Ladder.factor; positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Ladder.factor_sq,
    Ladder.factor_sq,Ladder.factor_sq,Nat.factorial_succ,pow_succ]
  push_cast
  have hp := Nat.factorial_pos n
  norm_num
  field_simp

theorem power_up (n : ℕ) (z : ℂ) :
    sqrtN (n+1) * power (n+1) z = a₁ * z * power n z := by
  have h := congrArg Complex.ofReal (factor_step n)
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at h
  rw [sqrtN,power,power,← mul_assoc,h,pow_succ,a₁]
  ring

theorem power_down (n : ℕ) (z : ℂ) :
    (Ladder.factor n:ℂ) * (n:ℂ) * z^(n-1) =
      a₁ * sqrtN n * power (n-1) z := by
  cases n with
  | zero => simp [sqrtN]
  | succ n =>
    have h : sqrtN (n+1)^2 = ((n+1:ℕ):ℂ) := by
      rw [sqrtN,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
      simp
    have f := congrArg Complex.ofReal (factor_step n)
    rw [Complex.ofReal_mul,Complex.ofReal_mul] at f
    change sqrtN (n+1) * (Ladder.factor (n+1):ℂ) = a₁ * (Ladder.factor n:ℂ) at f
    rw [Nat.succ_sub_one,← h,power]
    linear_combination (sqrtN (n+1) * z^n) * f

theorem power_deriv (n : ℕ) (z d : ℂ) :
    HasDerivAt (fun t : ℝ => power n (z - (t:ℂ) * d))
      (-(a₁*d) * sqrtN n * power (n-1) z) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have hv := (((ht.mul_const d).const_sub z).pow n).const_mul (Ladder.factor n:ℂ)
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,one_mul] at hv
  convert hv using 1
  linear_combination d * power_down n z

def direction (b : Side) (q : Bool) : ℂ :=
  match b with
  | .sin => (Circular.a:ℂ)
  | .cos => if q then (Circular.a:ℂ) * Complex.I else -((Circular.a:ℂ) * Complex.I)

theorem direction_flip (b : Side) (q : Bool) :
    conj (direction b q) = direction b (!q) := by
  cases b <;> cases q <;> simp [direction]

def pos (z : Weyl.Label) := fstZ (Circular.polar z)
def neg (z : Weyl.Label) := sndZ (Circular.polar z)

theorem moved_pos (b : Side) (q p t : ℝ) (z : Weyl.Label) :
    pos (moved b q p t z) = pos z - (t:ℂ) * (direction b true * label q p) := by
  simp only [pos,Circular.first]
  cases b <;> simp [direction,moved,Weyl.Label.plus,along,
    Side.pick,fstZ,sndZ,label] <;> ring

theorem moved_neg (b : Side) (q p t : ℝ) (z : Weyl.Label) :
    neg (moved b q p t z) = neg z - (t:ℂ) * (direction b false * label q p) := by
  simp only [neg,Circular.second]
  cases b <;> simp [direction,moved,Weyl.Label.plus,along,
    Side.pick,fstZ,sndZ,label] <;> ring

#print axioms power_up
#print axioms power_deriv
#print axioms moved_pos
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
