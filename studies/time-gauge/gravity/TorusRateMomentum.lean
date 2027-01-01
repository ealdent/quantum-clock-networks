import TorusRateEnergy

/-! # Joint spacetime and parameter analyticity of the general smooth shifted force -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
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

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

theorem momentum (c : ℝ) {P : State → Tensor R} (hs : ∀ s, Sym (P s))
    {N : State → R} {X : State → Vec R}
    (hq : ∀ i j, JointAt a (fun s => (Quantum.g (z s)).q i j))
    (hw : JointAt a (fun s => (Quantum.g (z s)).w))
    (hp : ∀ i j, JointAt a (fun s => P s i j))
    (hn : JointAt a N) (hx : ∀ i, JointAt a (fun s => X s i)) (i j : I) :
    JointAt a (fun s => TorusModuli.Hamilton.momentumRate c (z s) (P s)
      (hs s) (N s) (X s) i j) := by
  have h : TensorRegular a z (fun _ => metric.q) := fun k l => coordinate k l (hq k l)
  obtain ⟨hw',hv⟩ := volume (det_regular h) hw
  have hb := inverse_regular h hw'
  have hπ := physical_regular c hp hv hb
  have he := energy_regular hs c (minimal (3*c^2/16)) h hb hw' hv hπ
  have hd := ((Regular.constant hn).mul he).add (hπ.pair (drag_regular hx h))
  exact (hd.momentum (some (i,j))).neg

#print axioms momentum

end ADM.Quantum.TorusAtlas.Local
