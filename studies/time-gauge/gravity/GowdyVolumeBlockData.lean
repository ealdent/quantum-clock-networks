import GowdyVolumeBlockFlow
import GowdyVolumeUnitaryData

/-! # The canonical generator on admissible volume data

No injectivity condition on the wave factor is used on the closed
subspace of admissible pairs. The operator is defined once, at volume
zero, and its graph can be tested or differentiated at any volume.
-/
noncomputable section
namespace ADM.Gowdy.VolumeBlock
open History Filter Set MeasureTheory
open VolumeFlow VolumeTrace VolumeCurrent
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open VolumeProp VolumeChart VolumeUnitary

variable [CompleteSpace E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : Model E} (G : Factor A F) {y z : Data G}

theorem frame_covariant : Covariant (frame G) := by
  intro c d x
  apply Subtype.ext
  rw [frame_val,frame_val]
  change chart G c (ArealFree.W 0 (c-d) x) = chart G d x
  rw [covariance,sub_sub_cancel]

def dataOp : LinearPMap ℂ (Data G) (Data G) := transported (frame G 0)

theorem data_eq (c : ℝ) : dataOp G = transported (frame G c) :=
  independent (frame G) (frame_covariant G) 0 c

theorem data_selfAdjoint : IsSelfAdjoint (dataOp G) :=
  selfAdjoint (frame G 0)

theorem data_hasCore (c : ℝ) : (dataOp G).HasCore (packets (frame G c)) := by
  rw [data_eq G c]
  exact hasCore (frame G c)

theorem data_graph_iff (c : ℝ) : (y,z) ∈ (dataOp G).graph ↔
    ∃ x w : Kin E, TimesK x w ∧ frame G c x = y ∧ frame G c w = z := by
  rw [data_eq G c]
  exact graph_exists (frame G c)

theorem data_test_iff (c : ℝ) : (y,z) ∈ (dataOp G).graph ↔
    ∀ v w : Kin E, v ∈ core → TimesK v w →
      ⟪y.val,chart G c w⟫_ℂ = ⟪z.val,chart G c v⟫_ℂ := by
  rw [data_eq G c]
  exact test_iff (frame G c)

theorem data_band_iff (c : ℝ) : (y,z) ∈ (dataOp G).graph ↔
    ∀ (p v w : Kin E) (R : ℝ), 0 ≤ R → TimesK p v → TimesK v w → Band R p → Band R v →
      ⟪y.val,chart G c w⟫_ℂ = ⟪z.val,chart G c v⟫_ℂ := by
  rw [data_eq G c]
  exact test_band_iff (frame G c)

theorem move_iff (c : ℝ) : (y,z) ∈ (dataOp G).graph ↔
    HasDerivAt (fun t => move G c t y) ((-Complex.I) • z) c := by
  rw [data_eq G c]
  exact generator_iff (frame G) (frame_covariant G) c

theorem move_domain (c : ℝ) : y ∈ (dataOp G).domain ↔
    DifferentiableAt ℝ (fun t => move G c t y) c := by
  rw [data_eq G c]
  exact generator_domain (frame G) (frame_covariant G) c

#print axioms frame_covariant
#print axioms dataOp
#print axioms data_eq
#print axioms data_selfAdjoint
#print axioms data_hasCore
#print axioms data_graph_iff
#print axioms data_test_iff
#print axioms data_band_iff
#print axioms move_iff
#print axioms move_domain

end ADM.Gowdy.VolumeBlock
