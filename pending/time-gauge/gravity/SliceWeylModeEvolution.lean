import DeSitterFlowDynamics
import SliceWeylModeProjection

/-! # Conformal-time evolution from the Hamilton equations -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open HJ.Flow
variable {c k : ℝ}

/-- Derivative with respect to conformal time, evaluated at cosmic time t. -/
def prime (c : ℝ) (f : ℝ → ℝ) (t : ℝ) := size c t * deriv f t

theorem prime_eta (c t : ℝ) : prime c (DeSitter.eta c) t = 1 := by
  have ha := size_pos c t
  rw [prime,(DeSitter.eta_deriv _ _).deriv]
  field_simp

theorem prime_cosine (c k A B t : ℝ) :
    prime c (DeSitter.cosine c k A B) t = k * DeSitter.sine c k A B t := by
  have ha := size_pos c t
  rw [prime,(DeSitter.cosine_deriv _ _ _ _ _).deriv]
  field_simp

theorem prime_sine (c k A B t : ℝ) :
    prime c (DeSitter.sine c k A B) t = -k * DeSitter.cosine c k A B t := by
  have ha := size_pos c t
  rw [prime,(DeSitter.sine_deriv _ _ _ _ _).deriv]
  field_simp

def velocity (f : DeSitter.Mode c k) (t : ℝ) := 2 * f.p t / size c t ^ 2

def acceleration (f : DeSitter.Mode c k) (t : ℝ) :=
  -k^2 * f.x t - 4*hubble c * f.p t / size c t

theorem prime_x (f : DeSitter.Mode c k) : prime c f.x = velocity f := by
  funext t
  have ha := size_pos c t
  rw [prime,(f.dx _).deriv,velocity]
  field_simp

theorem velocity_deriv (f : DeSitter.Mode c k) (t : ℝ) :
    HasDerivAt (velocity f) (acceleration f t / size c t) t := by
  have ha := size_pos c t
  convert ((f.dp t).const_mul 2).div ((size_deriv c t).pow 2)
    (pow_ne_zero 2 ha.ne') using 1
  unfold acceleration
  norm_num
  field_simp
  ring

theorem prime_velocity (f : DeSitter.Mode c k) :
    prime c (velocity f) = acceleration f := by
  funext t
  have ha := size_pos c t
  rw [prime,(velocity_deriv _ _).deriv]
  field_simp

theorem conformal_ode (f : DeSitter.Mode c k) (t : ℝ) :
    prime c (prime c f.x) t + 2 * hubble c * size c t * prime c f.x t +
      k^2 * f.x t = 0 := by
  have ha := size_pos c t
  rw [prime_x,prime_velocity,acceleration,velocity]
  field_simp
  ring

theorem solution_velocity (c k : ℝ) (hk : 0 < k) (A B t : ℝ) :
    prime c (DeSitter.solution c k hk A B).x t =
      k * DeSitter.sine c k A B t / size c t := by
  have ha := size_pos c t
  rw [prime_x,velocity]
  simp only [DeSitter.solution]
  field_simp

#print axioms prime_eta
#print axioms prime_cosine
#print axioms prime_sine
#print axioms conformal_ode
#print axioms solution_velocity
end ADM.Slice.Tidal.Mode
