import ConeHilbertDense
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Extension of the position observation to the physical Hilbert space

The estimate only compares two position traces. In particular no bound
on derivatives of the initial field or its support enters the extension.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

theorem extend_of_bound {E F : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (a : E →ₗ[ℂ] H) (b : E →ₗ[ℂ] F) (C : ℝ) (hd : DenseRange a)
    (hb : ∀ x, ‖b x‖ ≤ C * ‖a x‖) :
    ∃ T : H →L[ℂ] F, ∀ x, T (a x) = b x := by
  let K := LinearMap.range a
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective
    a.rangeRestrict (LinearMap.range_rangeRestrict a)
  have hr' (x : K) : a (r x) = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let S : K →L[ℂ] F := (b.comp r).mkContinuous C (by
    intro x
    change ‖b (r x)‖ ≤ C * ‖(x : H)‖
    simpa only [hr' x] using hb (r x))
  have hd' : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (hd w)
    rintro _ ⟨x,rfl⟩
    exact ⟨a.rangeRestrict x,rfl⟩
  refine ⟨S.extend K.subtypeL hd' K.subtypeₗᵢ.isometry.isUniformInducing, fun x => ?_⟩
  change S.extend _ _ _ (K.subtypeL (a.rangeRestrict x)) = _
  rw [ContinuousLinearMap.extend_eq]
  change b (r (a.rangeRestrict x)) = b x
  have he : a (r (a.rangeRestrict x)) = a x := hr' _
  have h := hb (r (a.rangeRestrict x) - x)
  rw [map_sub a, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, map_sub] at h
  exact sub_eq_zero.mp h

private theorem exists_T (hv : v ≠ 0) (hu : Regular U) (κ t : ℝ) :
    ∃ T : H →L[ℂ] H, ∀ f : State v U κ, T (position 0 f) = position t f :=
  extend_of_bound _ _ _ (position_dense hv hu.smooth κ) (position_bound hv hu t)

/-- Observation at a finite log-volume time, acting on initial position data. -/
def T (hv : v ≠ 0) (hu : Regular U) (κ t : ℝ) : H →L[ℂ] H :=
  (exists_T hv hu κ t).choose

theorem T_position (hv : v ≠ 0) (hu : Regular U) (t : ℝ) (f : State v U κ) :
    T hv hu κ t (position 0 f) = position t f :=
  (exists_T hv hu κ t).choose_spec f

theorem T_unique (hv : v ≠ 0) (hu : Regular U) (κ t : ℝ) (A : H →L[ℂ] H)
    (h : ∀ f : State v U κ, A (position 0 f) = position t f) :
    A = T hv hu κ t := by
  apply ContinuousLinearMap.ext
  intro w
  refine (position_dense hv hu.smooth κ).induction_on w ?_ ?_
  · exact isClosed_eq A.continuous (T hv hu κ t).continuous
  · intro f
    rw [h, T_position]

theorem T_zero (hv : v ≠ 0) (hu : Regular U) (κ : ℝ) :
    T hv hu κ 0 = ContinuousLinearMap.id ℂ H :=
  (T_unique hv hu κ 0 _ (fun _ => rfl)).symm

theorem T_norm_le (hv : v ≠ 0) (hu : Regular U) (κ t : ℝ) :
    ‖T hv hu κ t‖ ≤ Real.sqrt (constant κ t) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro w
  refine (position_dense hv hu.smooth κ).induction_on w ?_ ?_
  · exact isClosed_le (T hv hu κ t).continuous.norm (continuous_const.mul continuous_norm)
  · intro f
    rw [T_position]
    exact position_bound hv hu t f

#print axioms T
#print axioms extend_of_bound
#print axioms T_position
#print axioms T_unique
#print axioms T_zero
#print axioms T_norm_le
end ADM.Cone.KG.Observe
