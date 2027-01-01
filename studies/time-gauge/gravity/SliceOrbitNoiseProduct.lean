import SliceOrbitNoiseRay
import SliceLeak

/-! # Noise on a common ensemble for every commuting dilation -/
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

/-- The pulse has any sign and the tested operator need not be positive. -/
theorem by_rms (ha : 0 < a) (hh : 0 < h) {B : End} {X Y : ℝ → ℝ}
    (hX : Continuous X) (hY : Continuous Y)
    (hb : ∀ r, let v := rayState a ρ j h p r
               let M := meter a ρ j h
               ‖⟪v,(M*B-B*M) v⟫_ℂ‖ ≤ 2 * X r * Y r) :
    |contrast a ρ j h p B| ≤ a*|p|/h * (2 * rms X * rms Y) := by
  rw [ray_identity,abs_mul,abs_div,abs_mul,abs_of_pos ha,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left
    (rms_pair hX hY (rayIm_continuous _ _ _ _ _ _) fun r =>
      (Complex.abs_im_le_norm _).trans (hb r)) (by positivity)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A B : Pair.Op F} (J : ↥neutral →ₗᵢ[ℂ] F)

def ensemble (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (P : (↥neutral) →L[ℂ] F) : ℝ :=
  rms fun r => ‖P (rayState a ρ j h p r)‖

omit [CompleteSpace F] in
theorem ensemble_le (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (P : (↥neutral) →L[ℂ] F) : ensemble a ρ j h p P ≤ ‖P‖ := by
  refine rms_cap (P.continuous.comp (ray_continuous a ρ j h p)).norm (norm_nonneg P) ?_
  intro r
  simp only [Function.comp_apply]
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (P.le_opNorm _).trans_eq (by rw [ray_unit,mul_one])

theorem exact_product (ha : 0 < a) (hh : 0 < h) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hc : Commute A B) (he : compress J A = meter a ρ j h) (p : ℝ) :
    |contrast a ρ j h p (compress J B)| ≤
      a*|p|/h * (2 * ensemble a ρ j h p (leak J A) * ensemble a ρ j h p (leak J B)) := by
  have hv := ray_continuous a ρ j h p
  refine by_rms ha hh (((leak J A).continuous.comp hv).norm)
    (((leak J B).continuous.comp hv).norm) ?_
  intro r
  dsimp only [Function.comp_apply]
  rw [← he]
  exact compress_state J hA hB hc _
#print axioms by_rms
#print axioms ensemble_le
#print axioms exact_product

end Kick

end ADM.Slice
