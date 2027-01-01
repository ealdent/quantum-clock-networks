import ProfileRaw
import HalfStationarySeparation

/-! # The order-preserving stationary solution carries the same metric rate -/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock.Variance ProfileScale
open HalfFock.Dilation (Weighted physicalGraph)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u)

theorem graded (u : Interaction) : Graded (Admits u) := by
  intro a ha
  obtain ⟨d,_,_,e⟩ := ha.bound
  exact ⟨d,e⟩

theorem profile : Projected (surface u r) := by
  refine ⟨surface_start u r,?_⟩
  intro a ha
  rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
  · exact .inl (surface_low u r hl)
  · refine .inr ⟨?_,HalfFock.field f,fun t => rescale_field t f,surface_clock u r _ e⟩
    rw [Eigen,e]
    exact Half.generator_weight _ _
  · exact .inl (surface_low u r hl)
  · exact .inl (surface_energy u r _ e)

def detector := variance (surface u r) (scalarSection u)
def conjugate := generator (graded u) (surface u r) (scalarSection u)
def packet := rig (surface u r)

theorem detector_at (p : Test u) : physical u r (detector u r p) = X * physical u r p :=
  variance_eq _ _ (scalar_right u r) p

theorem conjugate_at (p : Test u) :
    physical u r (conjugate u r p) = coefficient • HalfFock.Dilation.corrected (physical u r p) :=
  lift_eq _ _ _ (profile u r) (scalar_right u r) p

theorem physical_bracket (p : Test u) :
    physical u r (conjugate u r (detector u r p) - detector u r (conjugate u r p)) =
      coefficient • physical u r (detector u r p) :=
  commutator _ _ _ (profile u r) (scalar_right u r) p

theorem packet_joint : Joint u r (packet u r) :=
  (joint_iff u r).mpr ⟨HalfFock.Dilation.WJ,rfl⟩

theorem packet_kernel (p : Test u) : packet u r p = 0 ↔ p ∈ constraints u r := by
  rw [packet,rig_zero,in_constraints]
  rfl

theorem packet_dense : DenseRange (packet u r) := dense _ _ (scalar_right u r)

theorem generator_graph :
    (graph (graded u) (surface u r) (scalarSection u)).topologicalClosure =
      physicalGraph (3/2) := by
  rw [graph_eq _ _ _ (profile u r) (scalar_right u r)]
  rfl

#print axioms profile
#print axioms detector_at
#print axioms conjugate_at
#print axioms physical_bracket
#print axioms packet_joint
#print axioms packet_kernel
#print axioms packet_dense
#print axioms generator_graph
end ADM.Quantum.Stationary
