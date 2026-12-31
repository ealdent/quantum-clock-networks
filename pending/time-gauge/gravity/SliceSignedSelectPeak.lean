import SliceSignedSelectGram

/-! # Simultaneous maximization on the circle and the support -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Set
open scoped Topology
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    (m : Mean Ω) (c : (ℝ × ℝ) →L[ℝ] C(Ω,ℝ))
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] C(Ω,ℝ))

namespace Selection

theorem peak (hs : ∀ v w ξ, M v w ξ = M w v ξ)
    (hp : ∀ v, v ≠ 0 → ∀ ξ, 0 < M v v ξ) :
    ∃ v w : ℝ × ℝ, ∃ R : ℝ, v.1*w.2 - v.2*w.1 = 1 ∧ 0 < R ∧
      (∀ ξ ∈ m.support, c v ξ + Real.sqrt (M v v ξ) ≤ R) ∧
      (∃ ξ ∈ m.support, c v ξ + Real.sqrt (M v v ξ) = R) ∧
      ∀ ξ ∈ m.support,
        (c w ξ + M v w ξ / Real.sqrt (M v v ξ))^2 ≤
        2*R*(R - (c v ξ + Real.sqrt (M v v ξ))) := by
  obtain ⟨v,hv,ξ,hξ,hmax⟩ := highest m c M
  obtain ⟨w,hw,hrot⟩ := turn hv
  have hi := hw.trans_ne one_ne_zero
  let R := c v ξ + Real.sqrt (M v v ξ)
  have hr : 0 < R := by
    have hj : -v ∈ circle := by
      change (-v.1)^2 + (-v.2)^2 = 1
      rw [neg_sq,neg_sq]
      exact hv
    have hk := hmax (-v) hj ξ hξ
    simp only [map_neg,ContinuousMap.neg_apply,ContinuousLinearMap.neg_apply,neg_neg] at hk
    unfold R
    linarith only [hk,Real.sqrt_pos.mpr (hp _ (indep_ne hi).1 ξ)]
  refine ⟨v,w,R,hw,hr,hmax v hv,⟨ξ,hξ,rfl⟩,?_⟩
  intro η hη
  have hh : (c v η + Real.sqrt (M v v η))^2 +
      (c w η + M v w η / Real.sqrt (M v v η))^2 ≤ R^2 := by
    apply circle_bound
    intro x y hxy
    exact (supporting c M hs hp hi η x y).trans (hmax _ (hrot x y hxy) η hη)
  linarith only [hh,sq_nonneg (R-(c v η + Real.sqrt (M v v η)))]

theorem offset (v : ℝ × ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ, Real.sqrt (M v v ξ) < c v ξ + B := by
  let f : C(Ω,ℝ) := ⟨fun ξ => Real.sqrt (M v v ξ), (M v v).continuous.sqrt⟩
  refine ⟨‖f - c v‖ + 1,by positivity,?_⟩
  intro ξ
  have h : Real.sqrt (M v v ξ) - c v ξ ≤ ‖f - c v‖ :=
    (f - c v).apply_le_norm ξ
  linarith

theorem scale (v w : ℝ × ℝ) {τ : ℝ} (hτ : 0 < τ) (ξ : Ω) :
    c (τ • v) ξ = τ * c v ξ ∧
    Real.sqrt (M (τ • v) (τ • v) ξ) = τ * Real.sqrt (M v v ξ) ∧
    M (τ • v) w ξ / Real.sqrt (M (τ • v) (τ • v) ξ) =
      M v w ξ / Real.sqrt (M v v ξ) := by
  have he : Real.sqrt (M (τ • v) (τ • v) ξ) = τ * Real.sqrt (M v v ξ) := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg τ),Real.sqrt_sq hτ.le]
  refine ⟨?_,he,?_⟩
  · rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
  · rw [he,map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,mul_div_mul_left _ _ hτ.ne']

#print axioms peak
#print axioms offset
#print axioms scale
end Selection
end ADM.Slice.Signed
