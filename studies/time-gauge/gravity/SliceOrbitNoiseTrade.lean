import SliceOrbitNoiseSpread

/-! # Sharp and biased pointer calibrations under compression -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}
open ContinuousLinearMap Leak
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A B : Pair.Op F} (J : ↥neutral →ₗᵢ[ℂ] F)

def deviation (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h p : ℝ) (B R : End) : ℝ :=
  |expect B (pulse a ρ j h p vacuum) - expect R (pulse a ρ j h p vacuum)| +
  |expect B vacuum - expect R vacuum|

theorem deviation_contrast (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h p : ℝ) (B R : End) :
    |contrast a ρ j h p R| ≤ deviation a ρ j h p B R + |contrast a ρ j h p B| := by
  rw [← sub_le_iff_le_add]
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [abs_sub_comm,contrast,contrast,sub_sub_sub_comm]
  exact abs_sub _ _

theorem deviation_norm (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h p : ℝ) (B R : End) :
    deviation a ρ j h p B R ≤ 2 * ‖B-R‖ := by
  rw [two_mul]
  have hv := (pulse_norm a ρ j h p vacuum).trans vacuum_unit
  exact add_le_add (Osgood.expect_le hv.le (le_refl _))
    (Osgood.expect_le vacuum_unit.le (le_refl _))

/-- Inputs (vacuum and a single full pulse) are fixed independently of B.
The threshold W measures the absolute response that must be explained. -/
def Detects (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p W : ℝ) (R : End) : Prop :=
  W ≤ |contrast a ρ j h p R|

variable {W : ℝ} {R : End} (hd : Detects a ρ j h p W R)
include hd

theorem Detects.first (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B) :
    W ≤ deviation a ρ j h p (compress J B) R +
      a*|p|/h * (2 * ensemble a ρ j h p (mismatch J A (meter a ρ j h)) * ‖B‖) :=
  le_trans hd ((deviation_contrast _ _ _ _ _ _ _).trans
    (add_le_add (le_refl _) (first_product J ha hh hA hB hc ρ j p)))

theorem Detects.center (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    {b : ℝ → ℝ} (hb : Continuous b) :
    W ≤ deviation a ρ j h p (compress J B) R +
      a*|p|/h * (2 * ensemble a ρ j h p (mismatch J A (meter a ρ j h)) *
        spread J a ρ j h p B b) :=
  le_trans hd ((deviation_contrast _ _ _ _ _ _ _).trans
    (add_le_add (le_refl _) (center_product J ha hh hA hB hc ρ j p hb)))

theorem Detects.product (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    (he : compress J A = meter a ρ j h) :
    W ≤ deviation a ρ j h p (compress J B) R +
      a*|p|/h * (2 * ensemble a ρ j h p (leak J A) * ensemble a ρ j h p (leak J B)) :=
  le_trans hd ((deviation_contrast _ _ _ _ _ _ _).trans
    (add_le_add (le_refl _) (exact_product J ha hh hA hB hc he p)))

theorem Detects.unbiased (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    (he : compress J A = meter a ρ j h) (he' : compress J B = R) :
    W ≤ a*|p|/h * (2 * ensemble a ρ j h p (leak J A) * ensemble a ρ j h p (leak J B)) :=
  le_trans hd (he' ▸ exact_product J ha hh hA hB hc he p)
#print axioms deviation_contrast
#print axioms deviation_norm
#print axioms Detects.first
#print axioms Detects.center
#print axioms Detects.product
#print axioms Detects.unbiased

end Kick

end ADM.Slice
