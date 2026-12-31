import SliceSignedTransform
import SliceSignedPencil

/-! # Choose a supported extremal tilt after a change of reference -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Plane Ω) (m : Mean Ω)

def Plane.hi (v : ℝ × ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.c v ξ + Real.sqrt (p.M v v ξ),by fun_prop⟩

def Plane.lo (v : ℝ × ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.c v ξ - Real.sqrt (p.M v v ξ),by fun_prop⟩

structure Plane.Axes (v w : ℝ × ℝ) : Prop where
  left : v ≠ 0
  lo : ∀ ξ, 0 < p.lo v ξ
  gap : ∀ ξ, p.lo v ξ < p.hi v ξ
  cap : ∀ ξ ∈ m.support, p.hi v ξ ≤ 1
  hit : ∃ ξ ∈ m.support, p.hi v ξ = 1
  det : ∀ ξ, 0 < p.M v v ξ * p.M w w ξ - (p.M v w ξ)^2
  tangent : ∀ ξ ∈ m.support, p.hi v ξ = 1 →
    p.c w ξ + p.M v w ξ / Real.sqrt (p.M v v ξ) = 0

theorem Plane.normalized (hl : p.Law m) :
    ∃ (l : (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ),
      (p.shift l).Law m ∧ (p.shift l).Axes m v w := by
  obtain ⟨v,w,L,K,h⟩ := select m p.c p.M p.symm p.pos
  obtain ⟨l,hv,hw⟩ := coordinate_form h.indep L
  have he (ξ : Ω) : (p.shift l).hi v ξ = p.c v ξ + L + Real.sqrt (p.M v v ξ) := by
    change (p.shift l).c v ξ + _ = _
    rw [Plane.shift_c,hv]; rfl
  have hb (ξ : Ω) : (p.shift l).lo v ξ = p.c v ξ + L - Real.sqrt (p.M v v ξ) := by
    change (p.shift l).c v ξ - _ = _
    rw [Plane.shift_c,hv]; rfl
  refine ⟨l,v,w,p.shift_law l m hl,h.left,?_,?_,?_,?_,h.det,?_⟩
  · intro ξ
    rw [hb]
    exact h.lo ξ
  · intro ξ
    rw [he,hb]
    exact h.gap ξ
  · intro ξ hξ
    rw [he]
    exact h.hi ξ hξ
  · obtain ⟨ξ,hξ,h₁⟩ := h.hit
    exact ⟨ξ,hξ,(he ξ).trans h₁⟩
  · intro ξ hξ hh
    rw [Plane.shift_c,hw,add_zero]
    exact Selection.at_top m p.c p.M h hξ ((he ξ).symm.trans hh)

#print axioms Plane.normalized

end Signed

end ADM.Slice
