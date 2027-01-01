import TorusClipEncode
import TorusClipSection

/-! # The continued classical symbol agrees on a full infinite-dimensional neighborhood -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable (ha : Window u a)

theorem recover {x p : Coord} (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4) (r : ℝ) :
    data b ρ ha.pos b.unit r (encode b ρ x p) = (r,x,p) := by
  rw [data,decodeQ,decodeP,small_identity ha.pos hx,small_identity ha.pos hp]

theorem exact_energy {x p : Coord} (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4) (r : ℝ) :
    symbol b ρ ha b.unit r (encode b ρ x p) = u.H (r,x,p) := by
  rw [symbol,recover b ρ ha hx hp]

def pulled (ha : Window u a) (d : State) :=
  symbol b ρ ha b.unit d.1 (encode b ρ d.2.1 d.2.2)

theorem germ (hx : ‖d.2.1‖ < a/4) (hp : ‖d.2.2‖ < a/4) :
    pulled b ρ ha =ᶠ[𝓝 d] u.H := by
  filter_upwards [(xIn.continuous.norm.continuousAt (x:=d)).eventually (gt_mem_nhds hx),
    (pIn.continuous.norm.continuousAt (x:=d)).eventually (gt_mem_nhds hp)] with e he ke
  exact exact_energy b ρ ha (le_of_lt he) (le_of_lt ke) _

theorem jets (hx : ‖d.2.1‖ < a/4) (hp : ‖d.2.2‖ < a/4) (n : ℕ) :
    iteratedFDeriv ℝ n (pulled b ρ ha) d = iteratedFDeriv ℝ n u.H d :=
  ((germ b ρ ha hx hp).iteratedFDeriv ℝ n).eq_of_nhds

#print axioms recover
#print axioms exact_energy
#print axioms jets

end ADM.Quantum.TorusAtlas.Clip
