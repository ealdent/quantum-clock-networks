import TorusMetricUnique
import TorusMetricAnalytic

/-! # Joint Fourier control of the full TT velocity, without a wave cutoff -/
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

open TorusLapse (output output_eq physical_eq output_bound)

def Gauge.raw (w : State) :=
  output (u.t • u.h w) ((-4/c:ℝ) • u.bending w)
    (u.t • u.h w + (-2/c:ℝ) • u.bending w) (b.f w) (b.V w)

theorem Gauge.raw_cost : Mcost b.raw (290*(1/1000)) :=
  output_bound (ε:=1/1000) le_rfl (u.bounds.control.cost.mono u.coefficients.1)
    (fun i j l => (u.bounds.control.gradient i j l).mono u.coefficients.1)
    u.coefficients.2.1 u.coefficients.2.2 b.cost

theorem Gauge.raw_eq (hd : Ball s u.t d) :
    b.raw (param s u.t (weaken d)) = b.speed d := by
  rw [Gauge.raw,u.bending_eq hd,output_eq,← physical_eq u.branch]
  rfl

theorem Gauge.speedBound (hd : Ball s u.t d) (i j : I) (x : Point) :
    |eval x (b.speed d i j)| ≤ 29/100 := by
  rw [← b.raw_eq hd,show (29:ℝ)/100 = 290*(1/1000) by norm_num]
  exact (b.raw_cost i j).eval _ _

theorem Gauge.analytic_speed (hd : Ball s u.t d) (i j : I) (x : Point) :
    AnalyticAt ℝ (read b.speed i j) (d,x) := by
  refine (u.cost_eval (b.raw_cost i j) hd x).congr ?_
  filter_upwards [continuousAt_fst.eventually (show ∀ᶠ y in 𝓝 (d,x).1, Ball s u.t y
    from hd.nhds)] with y hy
  simp only [read,b.raw_eq hy]

#print axioms Gauge.raw_cost
#print axioms Gauge.speedBound
#print axioms Gauge.analytic_speed

end ADM.Quantum.TorusAtlas
