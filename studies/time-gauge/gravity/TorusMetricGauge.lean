import TorusMetricScale
import TorusMetricPatch
import TorusAtlas

/-! # A gauge for unit scale speed on the full atlas, with uniform bounds -/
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

def normalLapse (f : Family State) (d : State) :=
  lapse c (f (param s u.t (weaken d)))

def vector (V : State → Vec R) (d : State) := V (param s u.t (weaken d))

def residual (d : State) (N : R) (X : Vec R) :=
  N • ((-c/2:ℝ) • (delta + u.X d) + drift d.1 (u.core d) (u.P d)) +
    lie chart X (delta + u.X d) - (2:ℝ) • (delta + u.X d)

structure Gauge where
  f : Family State
  V : State → Vec R
  cost : Bounded f V (96*(1/1000))
  sign : ∀ d x, c * eval x (normalLapse u f d) < 0
  free : ∀ ⦃d⦄, Ball s u.t d → Free (residual u d (normalLapse u f d) (vector u V d))

theorem gauge_exists : Nonempty (Gauge u) := by
  obtain ⟨f,V,he,ht⟩ := TorusMetric.gauge u.bounds u.regular.cost
    (fun s => (u.regular.aligned.comp s).sym) u.branch
  refine ⟨⟨f,V,he,fun d => (ht _).1,?_⟩⟩
  intro d hd
  let ρ := param s u.t (weaken d)
  have h₁ : rawD s c u.t ρ = (2/c)*Real.exp (-d.1) := hd.relaxed.amount c
  have h₂ : (rawP u.k s u.t + u.Y) ρ = u.P d := by
    rw [Pi.add_apply,show rawP u.k s u.t ρ = _ from hd.relaxed.momentum u.k]
    rfl
  have h := (ht ρ).2
  rw [drift_rate _ u.branch ρ h₁,h₂] at h
  exact h

#print axioms gauge_exists

end ADM.Quantum.TorusAtlas
