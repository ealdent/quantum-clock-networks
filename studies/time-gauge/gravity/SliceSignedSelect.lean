import SliceSignedSelectPeak

/-! # A signed plane with a maximizing longitudinal direction -/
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

open Selection

/-- Choose two independent directions and a common affine offset. The
transverse component vanishes at every supported upper maximizer and
its square is controlled by the gap everywhere on the support. -/
theorem select (hs : ∀ v w ξ, M v w ξ = M w v ξ)
    (hp : ∀ v, v ≠ 0 → ∀ ξ, 0 < M v v ξ) :
    ∃ v w L K, Selection m c M v w L K := by
  obtain ⟨v,w,R,hi,hr,hmax,⟨ξ,hξ,he⟩,ht⟩ := peak m c M hs hp
  obtain ⟨B,hb,hlo⟩ := offset c M v
  let τ := (R+B)⁻¹
  have htau : 0 < τ := inv_pos.mpr (add_pos hr hb)
  have hunit : τ * (R+B) = 1 := inv_mul_cancel₀ (add_pos hr hb).ne'
  have hj : (τ • v).1*w.2 - (τ • v).2*w.1 ≠ 0 := by
    change τ*v.1*w.2 - τ*v.2*w.1 ≠ 0
    rw [mul_assoc,mul_assoc,← mul_sub,hi,mul_one]
    exact htau.ne'
  have h1 (η : Ω) :
      1 - (c (τ • v) η + τ*B + Real.sqrt (M (τ • v) (τ • v) η)) =
      τ * (R - (c v η + Real.sqrt (M v v η))) := by
    obtain ⟨hc,hq,_⟩ := scale c M v w htau η
    rw [hc,hq]
    linarith only [hunit]
  refine ⟨τ • v,w,τ*B,2*R*(R+B),hj,(indep_ne hj).1,(indep_ne hj).2,
    by positivity,?_,?_,?_,?_,gram M hs hp hj,?_⟩
  · intro η
    obtain ⟨hc,hq,_⟩ := scale c M v w htau η
    rw [hc,hq,← mul_add,← mul_sub]
    exact mul_pos htau (sub_pos.mpr (hlo η))
  · intro η
    linarith only [Real.sqrt_pos.mpr (hp _ (indep_ne hj).1 η)]
  · intro η hη
    rw [← sub_nonneg,h1]
    exact mul_nonneg htau.le (sub_nonneg.mpr (hmax η hη))
  · refine ⟨ξ,hξ,?_⟩
    have he' := h1 ξ
    rw [he,sub_self,mul_zero] at he'
    exact (sub_eq_zero.mp he').symm
  · intro η hη
    rw [h1,(scale c M v w htau η).2.2]
    refine (ht η hη).trans_eq ?_
    rw [mul_assoc (2*R) (R+B),← mul_assoc (R+B) τ,mul_comm (R+B) τ,hunit,one_mul]

theorem Selection.at_top {v w : ℝ × ℝ} {L K : ℝ} (h : Selection m c M v w L K)
    {ξ : Ω} (hξ : ξ ∈ m.support) (he : c v ξ + L + Real.sqrt (M v v ξ) = 1) :
    c w ξ + M v w ξ / Real.sqrt (M v v ξ) = 0 := by
  have hh := h.control ξ hξ
  rw [he,sub_self,mul_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

#print axioms select
#print axioms Selection.at_top
end ADM.Slice.Signed
