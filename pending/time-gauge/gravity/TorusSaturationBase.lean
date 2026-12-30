import TorusClipPack

/-! # Exterior plateau profiles in the full weighted chart -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Saturation
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

def profile {a : ℝ} (ha : 0 < a) (Q P : Site → ℝ) (e : Site → Plane) (r : ℝ) : State :=
  (r,bound ha (fun _ => a/2,fun i => (a/2 * Q i) • e i),
     bound ha (fun _ => a/2,fun i => (a/2 * P i) • e i))

theorem profile_mem {s a : ℝ} (ha : 0 < a) (Q P : Site → ℝ) (e : Site → Plane)
    {r : ℝ} (hr : |r-s| ≤ a) : profile ha Q P e r ∈ domain s a :=
  domain_bound ha hr _ _

#print axioms profile_mem

end ADM.Quantum.TorusAtlas.Clip.Saturation
