import TorusMetricSpatial

/-! # Recover the velocity from the common Fourier solution on the larger domain -/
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

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

def Gauge.inner (d : State) :=
  TorusLapse.tangent c (u.xw d) (drift d.1 (u.cw d) (u.pw d))
    (lapse c (b.f (param s u.t d))) (b.V (param s u.t d))

theorem Gauge.represented (hd : Ball s u.t d) :
    b.raw (param s u.t d) = b.inner d := by
  let ρ := param s u.t d
  have h₂ : (rawP u.k s u.t + u.Y) ρ = u.pw d := by
    rw [Pi.add_apply,hd.momentum u.k]
    rfl
  have h₁ : u.bending ρ = drift d.1 (u.cw d) (u.pw d) := by
    rw [Atlas.bending,drift_rate _ u.branch ρ (hd.amount c),h₂]
    rfl
  rw [Gauge.raw,h₁,TorusLapse.output_eq,← TorusLapse.physical_eq u.branch]
  rfl

theorem Gauge.inner_analytic (hd : Ball s u.t d) (i j : I) (x : Point) :
    AnalyticAt ℝ (read b.inner i j) (d,x) := by
  refine (u.analytic_record (b.raw_cost i j) hd x).analyticAt.congr ?_
  filter_upwards [continuousAt_fst.eventually (show ∀ᶠ y in 𝓝 (d,x).1, Ball s u.t y
    from hd.nhds)] with y hy
  simp only [read,b.represented hy]

#print axioms Gauge.represented
#print axioms Gauge.inner_analytic

end ADM.Quantum.TorusAtlas
