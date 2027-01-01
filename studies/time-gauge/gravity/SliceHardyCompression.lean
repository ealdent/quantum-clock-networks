import SliceHardyBoostApprox
import SliceHardyEnergyApprox
import SliceNoise
import SliceGroup
import SliceShift

/-! # Positive frequency compression preserves expectation and covariance -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open Pair Shift MeasureTheory
open scoped BoundedContinuousFunction InnerProduct
variable {t r e : ℝ} {A B : Op H} {f : ℝ → ℝ} {hf : Continuous f}
  {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}


theorem pairing (A : Op H) (x y : Space) :
    ⟪x,compress embed A y⟫_ℂ = ⟪embed x,A (embed y)⟫_ℂ := by
  rw [compress_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem compress_id : compress embed 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  exact ext_inner_left ℂ fun x => by
    rw [pairing,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,embed.inner_map_map]

theorem sandwich (t : ℝ) (A : Op H) :
    compress embed (unitary (-t) * A * unitary t) =
      flow (-t) * compress embed A * flow t := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have he (z : Space) : flow t (flow (-t) z) = z := by
    rw [← ContinuousLinearMap.mul_apply,← group.add,add_neg_cancel,group.zero,
      ContinuousLinearMap.one_apply]
  rw [pairing,← group.inner t x]
  simp only [ContinuousLinearMap.mul_apply,unitary_apply,he,pairing,intertwine]
  rw [← (U t).inner_map_map (embed x),← U_add,add_neg_cancel,U_zero]

theorem view_orbit (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) :
    Orbit flow (compress embed (meter f hf hb))
      (fun s => compress embed (Shift.view s f hf hb)) := by
  have h := group.orbits (compress_selfAdjoint embed (meter_selfAdjoint f hf hb))
  simpa only [Shift.view,sandwich] using h

theorem multiplier_faithful {f g : ℝ →ᵇ ℂ}
    (h : compress embed (multiplier f) = compress embed (multiplier g)) :
    multiplier f = multiplier g :=
  (approx_compress (multiplier_ae f)).unique (h.symm ▸ approx_compress (multiplier_ae g))

#print axioms pairing
#print axioms compress_id
#print axioms sandwich
#print axioms view_orbit
#print axioms multiplier_faithful

end Hardy

end ADM.Slice
