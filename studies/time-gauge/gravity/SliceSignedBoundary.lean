import SliceSignedBoundaryScaled

/-! # A common signed orientation follows from the scalar radial law -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

variable (p : Band Ω) (m : Mean Ω) (pk : Peak m p.a)

include pk in
theorem boundary_constant (hb : ∀ ξ, 0 < p.b ξ)
    (hedge : m.avg (p.root 1) = 0)
    (hlow : ∃ c > 0, ∀ t : ℝ, 0 < t → t < 1 → c*(1-t) ≤ (m.avg (p.root t))^2)
    (hrad : ∀ t : ℝ, 0 < t → t < 1 → ∃ Y Z, p.Rows t (p.root t) Y Z ∧
      m.avg (p.root t)*m.avg Y = m.avg Z) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ ξ ∈ m.support, p.a ξ = 1 ∧
      p.r ξ * Real.sqrt (1-p.b ξ) = c := by
  let s := Boundary.scaled p m pk hb
  have ha := p.endpoint_support m pk hb hedge hlow hrad
  have he := s.endpoint_const pk hb ha hrad
  have hh (ξ : Ω) (hξ : ξ ∈ m.support) :
      p.r ξ * Real.sqrt (1-p.b ξ) = m.avg (s.F 1) := by
    simpa only [s.first 1 le_rfl,mul_one] using he ξ hξ
  refine ⟨m.avg (s.F 1),?_,fun ξ hξ => ⟨ha ξ hξ,hh ξ hξ⟩⟩
  obtain ⟨ξ,hξ⟩ := m.nonempty
  rw [← hh ξ hξ]
  exact mul_ne_zero (p.ne ξ)
    (Real.sqrt_pos.mpr (sub_pos.mpr ((p.gap ξ).trans_le (pk.le ξ)))).ne'

include pk in
theorem boundary_orientation (hb : ∀ ξ, 0 < p.b ξ)
    (hedge : m.avg (p.root 1) = 0)
    (hlow : ∃ c > 0, ∀ t : ℝ, 0 < t → t < 1 → c*(1-t) ≤ (m.avg (p.root t))^2)
    (hrad : ∀ t : ℝ, 0 < t → t < 1 → ∃ Y Z, p.Rows t (p.root t) Y Z ∧
      m.avg (p.root t)*m.avg Y = m.avg Z) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ξ ∈ m.support, 0 < σ*p.r ξ := by
  obtain ⟨c,hc,he⟩ := p.boundary_constant m pk hb hedge hlow hrad
  have hs : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*c := by
    rcases hc.lt_or_gt with h | h
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_mul,neg_pos] using h⟩
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using h⟩
  obtain ⟨σ,hσ,hp⟩ := hs
  refine ⟨σ,hσ,fun ξ hξ => ?_⟩
  rw [← (he ξ hξ).2,← mul_assoc] at hp
  exact pos_of_mul_pos_left hp (Real.sqrt_nonneg _)

#print axioms endpoint_support
#print axioms boundary_constant
#print axioms boundary_orientation
end ADM.Slice.Signed.Band
