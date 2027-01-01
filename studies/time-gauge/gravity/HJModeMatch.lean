import HJScaleTest
import HJCoMoving
import HJModeNorm

/-! # The precise meeting point of the formal and positive solutions

At low frequency the convergent tensor test gives the *real* d=0
width, evaluated at the geometric reading. Every normalizable
choice has a strictly different complex Hessian.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open TorusSpace Wheeler Gradient Riccati Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable (c t : ℝ) (k : ℕ) (b d : ℝ)

theorem size_cube : Real.exp (3/2*logScale c t) = size c t ^ 3 := by
  rw [← size_eq, ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem argument_eq (hc : c ≠ 0) :
    arg c k t ^ 2 = Real.exp (-logScale c t) * Gradient.ratio c k := by
  have h := arg_relation c k hc t
  have hk : Real.exp (-logScale c t) = (size c t ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← size_eq, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hp := (size_pos c t).ne'
  rw [hk, Gradient.ratio]
  field_simp
  linarith

def responseTerm (n : ℕ) : ℂ :=
  secondAt (relative c (logScale c t) (n+1))
    (polarizedMode k b d) (polarizedMode k b d)

theorem matches_even (hc : c ≠ 0) (hk : 0 < k) (hu : b^2+d^2=1) (hl : |arg c k t| < 1) :
    HasSum (responseTerm c t k b d) (Complex.I * width c k 0 t) := by
  have s := finite_sum c hc (logScale c t) k hk b d hu _ (argument_eq c t k hc) hl
  have e := mode_tsum_complex hl
  rw [(mode_closed hl).tsum_eq] at e
  rw [size_cube, Complex.ofReal_mul, e] at s
  exact s

theorem distinct (hc : c ≠ 0) (hk : 0 < k) (hu : b^2+d^2=1)
    (hl : |arg c k t| < 1) (B : ℂ) (hB : 0 < c * B.im) :
    ¬ HasSum (responseTerm c t k b d) (Complex.I * width c k B t) := by
  intro hs
  have eq := mul_left_cancel₀ Complex.I_ne_zero (hs.unique (matches_even c t k b d hc hk hu hl))
  have h := width_pos c k B hc (by positivity) hB t
  rw [eq, width, modeWidth_pos hc (size_pos c t) (by positivity) 0] at h
  simp at h

#print axioms size_cube
#print axioms argument_eq
#print axioms matches_even
#print axioms distinct
end ADM.Quantum.HJ.Flow
