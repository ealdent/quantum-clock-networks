import SliceContinuousActsTilt

/-! # From a physical bracket tolerance to a metric variance -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
open Sample.Binary (site inclined inclined_jet inclined_good inclined_origin)
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E} {F : Ω → Frame}
  {A U : Surface} {Z z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K L R : Module.End ℂ ↥𝒟} {μ : V →L[ℝ] ℝ} {v : E}


open Cone
variable (α : Acts F D l h B 𝒟 K L R) {δ : ℝ}

theorem Acts.error_identity (H : SmoothFamily F) (hr : r.Realizes F z e l)
    (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x) (v : E) :
    r.t^2 * ‖α.test (slant z e l r.t) μ v‖ = h^2 * ‖D.defect r.f r.g v‖ := by
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r.t),norm_pow,
    Complex.norm_real,sq_abs] using congrArg norm (α.tilt H hr hm v)

theorem Acts.tolerance_iff (H : SmoothFamily F) (hr : r.Realizes F z e l)
    (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x) (hh : h ≠ 0) (hδ : 0 ≤ δ) :
    (∀ v, ‖α.test (slant z e l r.t) μ v‖ ≤ h^2 * δ * ‖v‖) ↔
    ‖D.defect r.f r.g‖ ≤ r.t^2 * δ := by
  constructor
  · intro htest
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hδ)
    intro v
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hh)
    rw [← α.error_identity H hr hm]
    exact (mul_le_mul_of_nonneg_left (htest v) (sq_nonneg _)).trans_eq (by ring)
  · intro hd v
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero r.ht)
    rw [α.error_identity H hr hm]
    have he := (D.defect r.f r.g).le_of_opNorm_le hd v
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

include α in
theorem Acts.metric_bound (H : SmoothFamily F) (hr : r.Realizes F z e l)
    (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x) (hh : h ≠ 0) (hδ : 0 ≤ δ)
    (ha : r.a ≤ 1) (htest : ∀ v, ‖α.test (slant z e l r.t) μ v‖ ≤ h^2 * δ * ‖v‖) :
    r.a * r.t^2 * ‖D.defect r.m r.m‖ ≤ 4 * δ := by
  have hd := (α.tolerance_iff H hr hm hh hδ).mp htest
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero r.ht)
  calc
    _ = r.a * r.t^4 * ‖D.defect r.m r.m‖ := by ring
    _ ≤ _ := D.metric_error r ha
    _ ≤ 4 * (r.t^2 * δ) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring
#print axioms Acts.error_identity
#print axioms Acts.tolerance_iff
#print axioms Acts.metric_bound

end ContinuousMeter

end ADM.Slice
