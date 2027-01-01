import TorusMetricLine
import TorusForce

/-! # Realize the TT tests by physical metric paths on the infinite chart -/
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

def probe (d : State) (x : Coord) := Real.exp (2*d.1) • frame x

theorem no_matter (d : State) : phi (u.z d) = 0 := by
  change phi (u.core d) = 0
  exact u.phi d

theorem physical_line (hd : Ball s u.t d) (x p : Coord) :
    ∀ᶠ t in 𝓝 (0:ℝ), region.move (u.z d) (pack (probe d x,0)) t =
      u.z (line d x p t) := by
  have hs : Sym (probe d x) := sym_scale (frame_free x).sym _
  filter_upwards [metric_line u hd x p,move_line (u.z d) (probe d x,0) hs] with t ht e
  apply Subtype.ext
  rw [e,← data_eq (u.z d),← data_eq (u.z (line d x p t)),no_matter,no_matter]
  change pack (u.q d,0) + t • pack (probe d x,0) = pack (u.q (line d x p t),0)
  rw [← packLinear_apply,← packLinear_apply (probe d x,0),← map_smul,← map_add,
    packLinear_apply,ht]
  simp [Prod.mk_add_mk,Prod.smul_mk,probe]


#print axioms physical_line

end ADM.Quantum.TorusAtlas
