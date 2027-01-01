import HJClock

/-! # The Dirichlet problem for one transverse tensor mode on the Euclidean end -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

/-- The two independent modes are obtained by reversing the sign of k. -/
def U (k r : ℝ) := (1+k*r)*Real.exp (-k*r)

def dU (k r : ℝ) := -k^2*r*Real.exp (-k*r)

def ddU (k r : ℝ) := k^2*(k*r-1)*Real.exp (-k*r)

@[simp] theorem origin (k : ℝ) : U k 0 = 1 := by simp [U]

theorem U_pos (hk : 0 < k) (hr : 0 < r) : 0 < U k r := by unfold U; positivity

theorem rate (k r : ℝ) : HasDerivAt (U k) (dU k r) r := by
  have h := (hasDerivAt_id' r).const_mul k
  have e := ((hasDerivAt_id' r).const_mul (-k)).exp
  convert (h.const_add 1).mul e using 1
  unfold dU
  ring

theorem accel (k r : ℝ) : HasDerivAt (dU k) (ddU k r) r := by
  have e := ((hasDerivAt_id' r).const_mul (-k)).exp
  convert ((hasDerivAt_id' r).const_mul (-k^2)).mul e using 1
  unfold ddU
  ring

structure Solves (k : ℝ) (f : ℝ → ℝ) : Prop where
  vel : ∀ r, 0 < r → DifferentiableAt ℝ f r
  acc : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r
  eq : ∀ r, 0 < r → r * deriv (deriv f) r = 2*deriv f r + k^2*r*f r

theorem deriv_U (k : ℝ) : deriv (U k) = dU k := funext fun r => (rate k r).deriv

theorem solves (k : ℝ) : Solves k (U k) where
  vel r _ := (rate k r).differentiableAt
  acc r _ := by rw [deriv_U]; exact (accel k r).differentiableAt
  eq r _ := by rw [deriv_U,(accel k r).deriv,ddU,dU,U]; ring

theorem reverse (k : ℝ) : Solves k (U (-k)) := by
  have h := solves (-k)
  exact ⟨h.vel,h.acc,fun r e => by simpa only [neg_sq] using h.eq r e⟩

def determinant (f g : ℝ → ℝ) (r : ℝ) := f r * deriv g r - deriv f r * g r

theorem wronskian (k r : ℝ) : determinant (U k) (U (-k)) r = -2*k^3*r^2 := by
  rw [determinant,deriv_U,deriv_U,U,U,dU,dU,neg_neg,neg_sq]
  have e : Real.exp (-k*r) * Real.exp (k*r) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  linear_combination -2*k^3*r^2 * e

#print axioms solves
#print axioms wronskian

end ADM.Quantum.HJ.RadialTT
