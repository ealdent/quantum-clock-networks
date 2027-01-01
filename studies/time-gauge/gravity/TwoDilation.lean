import ProfileHilbert
import TwoQuotient

/-! # The variance observable and its conjugate on the actual ADM quotient -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance Polynomial
open ProfileScale
open HalfFock.Dilation (Weighted physicalGraph)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (Λ : ℝ)

theorem graded (u : Interaction) : Graded (Admits u) := by
  intro a ha
  obtain ⟨d,_,_,e⟩ := ha.bound
  exact ⟨d,e⟩

theorem profile (c : ℝ) : Projected (surface r c) := by
  refine ⟨surface_start r c,?_⟩
  intro a ha
  rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
  · exact .inl (surface_low r c hl)
  · refine .inr ⟨?_,HalfFock.field f,fun t => rescale_field t f,surface_geo r c _ e⟩
    rw [Eigen,e]
    exact Half.generator_weight _ _
  · exact .inl (surface_low r c hl)
  · refine .inr ⟨?_,(c:ℂ) • HalfFock.field f,?_,?_⟩
    · rw [Eigen,e]
      exact Half.generator_weight _ _
    · intro t
      rw [map_smul,rescale_field,smul_comm]
    · intro p
      rw [surface_matter r c _ e,smul_mul_assoc]

def detector := variance (surface r (-(2*Λ))) (geometric u)
def conjugate := generator (graded u) (surface r (-(2*Λ))) (geometric u)
def packet := rig (surface r (-(2*Λ)))

theorem detector_at (p : Test u) : physical r Λ (detector r Λ p) = X * physical r Λ p :=
  variance_eq _ _ (geometric_right r _) p

theorem conjugate_at (p : Test u) :
    physical r Λ (conjugate r Λ p) = coefficient • HalfFock.Dilation.corrected (physical r Λ p) :=
  lift_eq _ _ _ (profile r _) (geometric_right r _) p

theorem physical_bracket (p : Test u) :
    physical r Λ (conjugate r Λ (detector r Λ p) - detector r Λ (conjugate r Λ p)) =
      coefficient • physical r Λ (detector r Λ p) :=
  commutator _ _ _ (profile r _) (geometric_right r _) p

theorem packet_joint : Joint r Λ (packet r Λ) :=
  (joint_iff r Λ).mpr ⟨HalfFock.Dilation.WJ,rfl⟩

theorem packet_kernel (p : Test u) : packet r Λ p = 0 ↔ p ∈ constraints r Λ := by
  rw [packet,rig_zero,in_constraints]
  rfl

theorem packet_dense : DenseRange (packet r Λ) := dense _ _ (geometric_right r _)

theorem generator_graph :
    (graph (graded u) (surface r (-(2*Λ))) (geometric u)).topologicalClosure =
      physicalGraph (3/2) := by
  rw [graph_eq _ _ _ (profile r _) (geometric_right r _)]
  rfl

theorem material_graph (h : Λ ≠ 0) :
    (graph (graded u) (surface r (-(2*Λ))) (calibrated u (-(2*Λ)))).topologicalClosure =
      physicalGraph (3/2) := by
  rw [graph_eq _ _ _ (profile r _) (calibrated_right r _
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero h)))]
  rfl

#print axioms profile
#print axioms detector_at
#print axioms conjugate_at
#print axioms physical_bracket
#print axioms packet_joint
#print axioms packet_kernel
#print axioms packet_dense
#print axioms generator_graph
#print axioms material_graph
end ADM.Quantum.Two
