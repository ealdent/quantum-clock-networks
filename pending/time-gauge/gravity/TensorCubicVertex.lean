import TensorCubicProjection
import EinsteinVertex

/-! # Matching the signed wavevector convention to the physical triads -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

def planeMode (s : Site) := tensor s.1.val (pol s.1.val s.2)
def V (g : Triad) : ℝ :=
  vertex (planeMode g.a (Real.pi/2)) (planeMode g.b (Real.pi/2)) (planeMode g.d (Real.pi/2))

theorem reflect (p : Lattice) (l : Fin 2) (r : ℝ) :
    tensor (-p) (pol (-p) l) (Real.pi-r) = tensor p (pol p l) r := by
  have e : sine (-p) (Real.pi-r) = sine p r := by
    apply eval_ext
    intro x
    have h : LocalHessian.phase (-p) x = -LocalHessian.phase p x := by simp [LocalHessian.phase]
    rw [sine_eval,sine_eval,h,show -LocalHessian.phase p x+(Real.pi-r) = Real.pi-(LocalHessian.phase p x+r) by ring,
      Real.sin_pi_sub]
  rw [pol_neg]
  unfold tensor
  rw [e]

theorem reflect_cos (p : Lattice) (l : Fin 2) :
    tensor (-p) (pol (-p) l) (Real.pi/2) = tensor p (pol p l) (Real.pi/2) := by
  simpa only [show Real.pi - Real.pi/2 = Real.pi/2 by ring] using reflect p l (Real.pi/2)

theorem V_phase (g : Triad) (a b r : ℝ) :
    vertex (planeMode g.a a) (planeMode g.b b) (planeMode g.d r) =
      V g * Real.sin (a+b-r) := by
  have h : g.a.1.val + g.b.1.val + -g.d.1.val = 0 := by rw [g.sum,add_neg_cancel]
  unfold V planeMode
  rw [← reflect g.d.1.val g.d.2 r,vertex_phase_rule h (forward_ne g.a.1.property)
    (forward_ne g.b.1.property) (neg_ne_zero.mpr (forward_ne g.d.1.property)),
    reflect_cos,show a+b+(Real.pi-r) = a+b-r+Real.pi by ring,Real.sin_add_pi]
  ring

theorem V_limit (g : Triad) (c t a b r : ℝ) :
    Tendsto (mixed (hubble c * t) (planeMode g.a a) (planeMode g.b b) (planeMode g.d r))
      (𝓝[≠] 0) (𝓝 (size c t * (V g * Real.sin (a+b-r)))) := by
  rw [← V_phase]
  exact mixed_limit (PhysicalTT.mode (pol_tt (forward_ne g.a.1.property) _) _)
    (PhysicalTT.mode (pol_tt (forward_ne g.b.1.property) _) _)
    (PhysicalTT.mode (pol_tt (forward_ne g.d.1.property) _) _) _

#print axioms reflect
#print axioms V_phase
#print axioms V_limit

end ADM.Quantum.HJ.TensorCubic
