import HJScalePhase
import HJWaveJets

/-! # Hamilton's equations along a functional Hamilton--Jacobi graph

The first slot is the full smooth metric plus scalar field. Its
momentum derivative is tested on all fixed smooth fields. The normal
uses the actual ADM inverse kinetic tensor and potential.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

namespace Flow

abbrev generator (Λ : ℝ) (N : R) := normal (Interaction.const 0) Λ N

def energy (Λ : ℝ) (N : R) (z : Q) (p : Fields J) : ℝ :=
  region.calculus.pair p ((generator Λ N).A z p) +
    region.calculus.value z (generator Λ N).U

def velocity (Λ : ℝ) (N : R) (z : Q) (p : Fields J) : Fields J :=
  (2:ℝ) • (generator Λ N).A z p

/-- Negative configuration derivative of the symbol at fixed momentum,
evaluated against a fixed test direction. -/
def force (Λ : ℝ) (N : R) (z : Q) (p w : Fields J) : ℝ :=
  - ((generator Λ N).dA z w p p +
     region.calculus.pair (region.calculus.momentum z (generator Λ N).U) w)

def onGraph (Λ : ℝ) (N : R) (a : Integrated) :=
  pairAt N a a + ofLabel (generator Λ N).U

theorem onGraph_eval (Λ : ℝ) (N : R) (a : Integrated) (z : Q) :
    (onGraph Λ N a).val z = energy Λ N z (momentumAt z a) := rfl

theorem graph_derivative (Λ : ℝ) (N : R) (a : Integrated) (z : Q) (w : Fields J) :
    region.calculus.pair (momentumAt z (onGraph Λ N a)) w =
      region.calculus.pair (hessianAt z a (velocity Λ N z (momentumAt z a))) w -
        force Λ N z (momentumAt z a) w := by
  rw [hessianAt_symm, onGraph, map_add, map_add, LinearMap.add_apply]
  obtain ⟨b,rfl⟩ := ofLabel_surjective a
  simp only [pairAt_label, momentumAt_label, hessianAt_label, velocity, force, map_smul,
    smul_eq_mul, show γ N = (generator Λ N).N from rfl, (generator Λ N).diff]
  ring

theorem graph_force (Λ : ℝ) (N : R) (a : Integrated) (z : Q)
    (hc : momentumAt z (onGraph Λ N a) = 0) (w : Fields J) :
    region.calculus.pair (hessianAt z a (velocity Λ N z (momentumAt z a))) w =
      force Λ N z (momentumAt z a) w := by
  have e := graph_derivative Λ N a z w
  rw [hc, map_zero, LinearMap.zero_apply] at e
  exact sub_eq_zero.mp e.symm

theorem graph_cancel (Λ c : ℝ) (h : 3*c^2/8 = 2*Λ) (N : R) :
    onGraph Λ N (phase c 0) = curvature N := by
  rw [onGraph, generator, potential_split, map_add, map_smul]
  change pairAt N (phase c 0) (phase c 0) + (curvature N + (2*Λ) • localVolume N) = _
  rw [add_comm (curvature N), ← add_assoc, leading Λ c N h, zero_add]

theorem spatial (c : ℝ) (z : Q) (X : Vec R) :
    region.calculus.pair (momentumAt z (phase c 0)) ((tangent X).X z) = 0 := by
  exact congrFun (congrArg Subtype.val (spatial_phase c X 0)) z

theorem speed (Λ c : ℝ) (z : Q) :
    velocity Λ 1 z (momentumAt z (phase c 0)) =
      (-c/2) • metricDilation.X z := by
  rw [velocity, generator, phase, volume, map_smul, momentumAt_label, normal_A, map_smul]
  change (2:ℝ) • c • (kernel 1).A z (region.mom z metric.v) = _
  rw [volume_dilation, smul_smul, smul_smul, show (2:ℝ)*c*(-1/4) = -c/2 by ring]

theorem flat_potential (s : ℝ) (N : R) :
    (curvature N).val (rescale s background) = 0 := by
  have h : curvature N + (2*(1:ℝ)) • pairAt N volume (correction 1 0) = 0 :=
    system.first 1 one_ne_zero N
  have e := congrFun (congrArg Subtype.val h) (rescale s background)
  simpa only [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, pairAt_eval, scaled_critical, map_zero, mul_zero, add_zero] using e

theorem constrained (Λ c : ℝ) (h : 3*c^2/8 = 2*Λ) (s : ℝ) (N : R) :
    energy Λ N (rescale s background)
      (momentumAt (rescale s background) (phase c 0)) = 0 := by
  rw [← onGraph_eval, graph_cancel Λ c h, flat_potential]

#print axioms graph_derivative
#print axioms graph_force
#print axioms graph_cancel
#print axioms spatial
#print axioms speed
#print axioms flat_potential
#print axioms constrained
end Flow
end ADM.Quantum.HJ
