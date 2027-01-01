import TorusMetricMotion
import TorusLapse

/-! # Uniform analytic coefficient bounds for the actual Einstein normal rates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} (u : Atlas s c)

def Atlas.bending := rate (rawQ u.h u.t) (rawD s c u.t) (rawP u.k s u.t + u.Y) c

theorem Atlas.bending_eq (hd : Ball s u.t d) :
    u.bending (param s u.t (weaken d)) = drift d.1 (u.core d) (u.P d) := by
  let ρ := param s u.t (weaken d)
  have h₁ : rawD s c u.t ρ = (2/c)*Real.exp (-d.1) := hd.relaxed.amount c
  have h₂ : (rawP u.k s u.t + u.Y) ρ = u.P d := by
    rw [Pi.add_apply,show rawP u.k s u.t ρ = _ from hd.relaxed.momentum u.k]
    rfl
  rw [Atlas.bending,drift_rate _ u.branch ρ h₁,h₂]
  rfl

theorem Atlas.coefficients :
    u.M ≤ 1/1000 ∧ Mcost ((-4/c:ℝ) • u.bending) (1/1000) ∧
      Mcost (u.t • u.h + (-2/c:ℝ) • u.bending) (1/1000) := by
  have h₁ := TorusMetric.small u.bounds
  have h₂ := u.bounds.factor.nonneg
  have h₃ := u.bounds.rad.pos.le
  have h₄ : 0 ≤ u.D*(2*(108*(3*u.M))) := by positivity
  refine ⟨by linarith only [h₁,h₄],(rate_bound u.bounds u.regular.cost u.branch (-4)).mono ?_,
    (u.bounds.control.cost.add (rate_bound u.bounds u.regular.cost u.branch (-2))).mono ?_⟩
  · norm_num
    linarith only [h₁,h₃]
  · norm_num
    linarith only [h₁,h₄]

theorem Atlas.cap (d : State) (x : Point) : TorusLapse.Cap x (u.X d) (1/1000) :=
  fun i j => ((u.bounds.control.cost.mono u.coefficients.1) i j).eval (param s u.t (weaken d)) x

theorem Atlas.cap_normal (hd : Ball s u.t d) (x : Point) :
    TorusLapse.Cap x (u.X d + (-2/c:ℝ) • drift d.1 (u.core d) (u.P d)) (1/1000) := by
  rw [← u.bending_eq hd]
  exact fun i j => (u.coefficients.2.2 i j).eval (param s u.t (weaken d)) x

#print axioms Atlas.bending_eq
#print axioms Atlas.coefficients
#print axioms Atlas.cap_normal

end ADM.Quantum.TorusAtlas
