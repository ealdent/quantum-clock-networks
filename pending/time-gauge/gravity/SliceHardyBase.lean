import SliceExclusion
import SliceShiftMultiplier
import GowdyWeylFourier

/-! The positive-frequency Hilbert subspace of the translation representation. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Set Filter Shift
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

private def cut : ℝ → ℂ := (Iio (0:ℝ)).indicator (fun _ => 1)

private theorem cut_measurable : Measurable cut :=
  measurable_const.indicator measurableSet_Iio

private theorem cut_bound : ∀ᵐ r ∂(volume : Measure ℝ), ‖cut r‖ ≤ 1 := by
  filter_upwards with r
  by_cases hr : r < 0 <;> simp [cut,Set.indicator,hr]

private def negative : Pair.Op H :=
  (ADM.Quantum.Sharp.multiply cut cut_measurable cut_bound).comp
    Gowdy.Weyl.fourier.toLinearIsometry.toContinuousLinearMap

/-- The negative half-line of the Fourier transform vanishes. -/
def positive : Submodule ℂ H := LinearMap.ker negative.toLinearMap

theorem mem_iff (ψ : H) :
    ψ ∈ positive ↔ ∀ᵐ r : ℝ ∂volume, r < 0 → Gowdy.Weyl.fourier ψ r = 0 := by
  have h : ⇑(negative ψ) =ᵐ[volume] fun r => cut r * Gowdy.Weyl.fourier ψ r :=
    ADM.Quantum.Sharp.multiply_ae cut cut_measurable cut_bound _
  change negative ψ = 0 ↔ _
  constructor
  · intro he
    rw [he] at h
    filter_upwards [h,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hh hz hr
    simpa [cut,Set.indicator,hr] using hh.symm.trans hz
  · intro hp
    apply Lp.ext
    filter_upwards [h,hp,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hh he hz
    rw [hh,hz]
    by_cases hr : r < 0
    · rw [he hr,mul_zero]; rfl
    · simp [cut,Set.indicator,hr]

theorem positive_closed : IsClosed (positive : Set H) :=
  isClosed_eq negative.continuous (continuous_const (y := (0 : H)))

abbrev Space := ↥positive

instance complete : CompleteSpace Space := positive_closed.completeSpace_coe

def embed : Space →ₗᵢ[ℂ] H := positive.subtypeₗᵢ

@[simp] theorem embed_apply (x : Space) : embed x = x.val := rfl

theorem fourier_U (t : ℝ) (ψ : H) :
    Gowdy.Weyl.fourier (U t ψ) = Gowdy.Weyl.W 0 (-t) (Gowdy.Weyl.fourier ψ) := by
  have he : U t ψ = Gowdy.Weyl.W t 0 ψ := by
    apply Lp.ext
    filter_upwards [U_ae t ψ,Gowdy.Weyl.W_ae t 0 ψ] with r hu hw
    rw [hu,hw,Gowdy.Weyl.action,zero_mul,Gowdy.Weyl.phase_zero,one_mul]
  rw [he,Gowdy.Weyl.fourier_W]

#print axioms mem_iff
#print axioms positive_closed
#print axioms complete
#print axioms fourier_U

end ADM.Slice.Hardy
