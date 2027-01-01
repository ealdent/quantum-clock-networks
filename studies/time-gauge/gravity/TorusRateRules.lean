import TorusRateAdjoint

/-! # Closure under the operations in the ADM density -/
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

theorem Regular.add (hf : Regular a z f) (hg : Regular a z g) :
    Regular a z (fun s => f s + g s) := by
  constructor
  · simp only [map_add]
    exact hf.read.add hg.read
  intro w hw j
  simp only [adj_sum,Pi.add_apply]
  exact (hf.adjoint hw j).add (hg.adjoint hw j)

theorem Regular.mul (hf : Regular a z f) (hg : Regular a z g) :
    Regular a z (fun s => f s * g s) := by
  constructor
  · simp only [map_mul]
    exact hf.read.mul hg.read
  intro w hw j
  simp only [adj_mul,Pi.add_apply]
  exact (hf.adjoint (hw.mul hg.read) j).add (hg.adjoint (hw.mul hf.read) j)

theorem Regular.d (hf : Regular a z f) (i : I) :
    Regular a z (fun s => region.space.d i (f s)) := by
  constructor
  · simp only [Region.read_space]
    exact hf.read.d i
  intro w hw j
  simp only [adj_d]
  exact hf.adjoint (hw.d i).neg j

theorem adj_constant (q : Q) (h w : R) : adj q (region.constant h) w = 0 := by
  apply adj_ext
  intro Y
  rw [adj_pair,Region.velocity_const,mul_zero,map_zero,map_zero,LinearMap.zero_apply]

theorem Regular.constant (hu : JointAt a u) :
    Regular a z (fun s => region.constant (u s)) := by
  constructor
  · simpa only [Region.read_const] using hu
  intro w _ j
  simp only [adj_constant,Pi.zero_apply]
  exact JointAt.zero

theorem Regular.momentum (hf : Regular a z f) (j : J) :
    JointAt a (fun s => region.mom (z s) (f s) j) := by
  simpa only [adj,map_one,one_mul] using hf.adjoint JointAt.one j

#print axioms Regular.mul
#print axioms Regular.d
#print axioms Regular.momentum

end ADM.Quantum.TorusAtlas.Local
