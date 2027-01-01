import GowdyVolumeBlockData
import GowdyVolumeUnitaryFull

/-! # The same operator on the entire two-component space

When C has trivial kernel almost everywhere, the canonical volume
chart is onto. In that case there is no admissibility restriction in
the packet test for the maximal graph.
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

variable [CompleteSpace E] (A : Model E)
    (h : ∀ᵐ b : ℝ, ∀ v : E, A.C b v = 0 → v = 0) {y z : Kin (Fibre E E)}

theorem full_covariant : Covariant (full A h) := by
  intro c d x
  rw [full_apply,full_apply]
  change chart (canonical A) c (ArealFree.W 0 (c-d) x) = chart (canonical A) d x
  rw [covariance,sub_sub_cancel]

def fullOp : LinearPMap ℂ (Kin (Fibre E E)) (Kin (Fibre E E)) :=
  transported (full A h 0)

theorem full_eq (c : ℝ) : fullOp A h = transported (full A h c) :=
  independent (full A h) (full_covariant A h) 0 c

theorem full_selfAdjoint : IsSelfAdjoint (fullOp A h) :=
  selfAdjoint (full A h 0)

theorem full_hasCore (c : ℝ) : (fullOp A h).HasCore (packets (full A h c)) := by
  rw [full_eq A h c]
  exact hasCore (full A h c)

theorem full_graph_iff (c : ℝ) : (y,z) ∈ (fullOp A h).graph ↔
    ∃ x w : Kin E, TimesK x w ∧ chart (canonical A) c x = y ∧ chart (canonical A) c w = z := by
  rw [full_eq A h c]
  exact graph_exists (full A h c)

theorem full_test_iff (c : ℝ) : (y,z) ∈ (fullOp A h).graph ↔
    ∀ v w : Kin E, v ∈ core → TimesK v w →
      ⟪y,chart (canonical A) c w⟫_ℂ = ⟪z,chart (canonical A) c v⟫_ℂ := by
  rw [full_eq A h c]
  exact test_iff (full A h c)

theorem full_band_iff (c : ℝ) : (y,z) ∈ (fullOp A h).graph ↔
    ∀ (p v w : Kin E) (R : ℝ), 0 ≤ R → TimesK p v → TimesK v w → Band R p → Band R v →
      ⟪y,chart (canonical A) c w⟫_ℂ = ⟪z,chart (canonical A) c v⟫_ℂ := by
  rw [full_eq A h c]
  exact test_band_iff (full A h c)

theorem full_move_iff (c : ℝ) : (y,z) ∈ (fullOp A h).graph ↔
    HasDerivAt (fun t => chart (canonical A) t ((full A h c).symm y)) ((-Complex.I) • z) c := by
  rw [full_eq A h c]
  exact generator_iff (full A h) (full_covariant A h) c

theorem full_move_domain (c : ℝ) : y ∈ (fullOp A h).domain ↔
    DifferentiableAt ℝ (fun t => chart (canonical A) t ((full A h c).symm y)) c := by
  rw [full_eq A h c]
  exact generator_domain (full A h) (full_covariant A h) c

#print axioms full_covariant
#print axioms fullOp
#print axioms full_eq
#print axioms full_selfAdjoint
#print axioms full_hasCore
#print axioms full_graph_iff
#print axioms full_test_iff
#print axioms full_band_iff
#print axioms full_move_iff
#print axioms full_move_domain

end ADM.Gowdy.VolumeBlock
