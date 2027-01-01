import GowdyArealReductionData

/-! # The canonical two-form including log scale and all residual null directions -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

open ArealCharge

structure Chart where
  ell : ℝ
  piL : ℝ
  data : Data

namespace Chart

def along (x v : Chart) (t : ℝ) : Chart :=
  ⟨x.ell+t*v.ell,x.piL+t*v.piL,line x.data v.data t⟩

def theta (x v : Chart) := x.piL * v.ell + ∫ r in 0..2*π, x.data.p r * v.data.g r

def pair (v w : Chart) := v.ell*w.piL - v.piL*w.ell + Data.omega v.data w.data

theorem theta_path (x v w : Chart) (t : ℝ) :
    (x.along v t).theta w = x.theta w + t * v.theta w := by
  have hi (d : Data) : Continuous (fun r => d.p r * w.data.g r) :=
    d.p1.continuous.mul w.data.g2.continuous
  have h (r : ℝ) : (x.data.p r + t*v.data.p r)*w.data.g r =
      x.data.p r*w.data.g r + t*(v.data.p r*w.data.g r) := by ring
  simp only [theta,along,line,h]
  rw [intervalIntegral.integral_add ((hi x.data).intervalIntegrable _ _)
    ((continuous_const.mul (hi v.data)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

theorem theta_deriv (x v w : Chart) :
    HasDerivAt (fun t => (x.along v t).theta w) (v.theta w) 0 := by
  simp_rw [theta_path]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v.theta w)).const_add (x.theta w)

theorem two_form (x v w : Chart) :
    deriv (fun t => (x.along w t).theta v) 0 -
    deriv (fun t => (x.along v t).theta w) 0 = pair v w := by
  rw [(theta_deriv x w v).deriv,(theta_deriv x v w).deriv,theta,theta,pair,Data.omega,
    intervalIntegral.integral_sub ((v.data.g2.continuous.mul w.data.p1.continuous).intervalIntegrable _ _)
      ((v.data.p1.continuous.mul w.data.g2.continuous).intervalIntegrable _ _)]
  simp_rw [mul_comm (w.data.p _) (v.data.g _)]
  ring

def Null (x v : Chart) : Prop :=
  Tangent x.data v.data ∧ ∀ w : Chart, Tangent x.data w.data → pair v w = 0

theorem null_iff (x v : Chart) (hd : Smooth x.data) :
    x.Null v ↔ v.ell = 0 ∧ v.piL = 0 ∧ ∃ b : ℝ, v.data = scale b (generator x.data hd) := by
  rw [← kernel_iff hd]
  constructor
  · rintro ⟨hv,h⟩
    have ht : Tangent x.data zero := by
      apply (tangent_iff hd).mpr
      exact ⟨smooth_zero,by simp [Data.omega,zero]⟩
    have h₁ := h ⟨0,1,zero⟩ ht
    have h₂ := h ⟨1,0,zero⟩ ht
    simp only [pair, mul_one, mul_zero, sub_zero, zero_sub,
      show Data.omega v.data zero = 0 by simp [Data.omega,zero], add_zero, neg_eq_zero] at h₁ h₂
    exact ⟨h₁,h₂,hv,fun e he => by simpa [pair] using h ⟨0,0,e⟩ he⟩
  rintro ⟨h₁,h₂,hv,h⟩
  exact ⟨hv,fun w hw => by simp [pair,h₁,h₂,h w.data hw]⟩

end Chart

#print axioms Chart.theta_path
#print axioms Chart.theta_deriv
#print axioms Chart.two_form
#print axioms Chart.null_iff

end ADM.Gowdy.ArealReduction
