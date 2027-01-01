import GowdyVolumeUVPushFieldLaw
import GowdyVolumeUVPushFieldUnique

/-! # The quadrature-square evolution and its vacuum law

The test data are columns of the canonical two-mode operator on
charge-zero number vectors. Their Hilbert representatives determine
a unique family of unitaries starting at the identity. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_add phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

/-- Test the derivative against the canonical operator before compression. -/
def PositionEvolution (U : ℝ → Product.Op Oscillator) : Prop :=
  (∀ x, U 0 x = x) ∧
  ∀ j : ℕ, ∃ y : Oscillator, embed y = Scale.positionPair (embed (ket j)) ∧
    ∀ g, HasDerivAt (fun t => U t (ket j)) (U g ((Complex.I/2) • y)) g

theorem push_position : PositionEvolution push :=
  ⟨push_zero,fun j => ⟨positionKet j,positionKet_embed j,push_ket_deriv j⟩⟩

theorem PositionEvolution.eq_push {U : ℝ → Product.Op Oscillator}
    (hU : PositionEvolution U) : U = push := by
  apply push_unique hU.1
  intro j g
  obtain ⟨y,hy,hd⟩ := hU.2 j
  have he : y = positionKet j :=
    lp.ext (Mode.diagonal_injective (hy.trans (positionKet_embed j).symm))
  rw [← he]
  exact hd g

theorem position_unique : ∃! U : ℝ → Product.Op Oscillator, PositionEvolution U :=
  ⟨push,push_position,fun _ h => h.eq_push⟩

/-- The unique finite law with this vacuum characteristic function is
the unit exponential. The shear parameter `g` gives Fourier argument `g/2`. -/
theorem PositionEvolution.law_iff {U : ℝ → Product.Op Oscillator}
    (hU : PositionEvolution U) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ t : ℝ, charFun μ t = ⟪ket 0,U (2*t) (ket 0)⟫_ℂ) ↔
    μ = (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  rw [hU.eq_push]
  exact ⟨push_vacuum_law,fun h => by rw [h]; exact push_vacuum_char⟩

#print axioms PositionEvolution
#print axioms push_position
#print axioms PositionEvolution.eq_push
#print axioms position_unique
#print axioms PositionEvolution.law_iff

end ADM.Gowdy.VolumeUV
