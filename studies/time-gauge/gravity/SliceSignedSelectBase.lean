import SliceEndpointSupport

/-! # A plane and a normalization for an upper characteristic speed -/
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

/-- The normalization separates the two roots on the full compact space.
The upper envelope and transverse estimate are required only on the support. -/
structure Selection (v w : ℝ × ℝ) (L K : ℝ) : Prop where
  indep : v.1*w.2 - v.2*w.1 ≠ 0
  left : v ≠ 0
  right : w ≠ 0
  pos : 0 < K
  lo : ∀ ξ, 0 < c v ξ + L - Real.sqrt (M v v ξ)
  gap : ∀ ξ, c v ξ + L - Real.sqrt (M v v ξ) < c v ξ + L + Real.sqrt (M v v ξ)
  hi : ∀ ξ ∈ m.support, c v ξ + L + Real.sqrt (M v v ξ) ≤ 1
  hit : ∃ ξ ∈ m.support, c v ξ + L + Real.sqrt (M v v ξ) = 1
  det : ∀ ξ, 0 < M v v ξ * M w w ξ - (M v w ξ)^2
  control : ∀ ξ ∈ m.support,
    (c w ξ + M v w ξ / Real.sqrt (M v v ξ))^2 ≤
      K*(1-(c v ξ + L + Real.sqrt (M v v ξ)))

namespace Selection
def circle : Set (ℝ × ℝ) := {v | v.1^2 + v.2^2 = 1}

theorem circle_compact : IsCompact circle := by
  refine (isCompact_Icc (a:=((-1:ℝ),(-1:ℝ))) (b:=((1:ℝ),(1:ℝ)))).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  rintro ⟨a,b⟩ (h : a^2 + b^2 = 1)
  change ((-1:ℝ) ≤ a ∧ -1 ≤ b) ∧ (a ≤ 1 ∧ b ≤ 1)
  constructor <;> constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem circle_nonempty : circle.Nonempty :=
  ⟨(1,0),show (1:ℝ)^2 + 0^2 = 1 by norm_num⟩

theorem indep_ne {v w : ℝ × ℝ} (h : v.1*w.2 - v.2*w.1 ≠ 0) : v ≠ 0 ∧ w ≠ 0 := by
  constructor <;> intro he <;> simp [he] at h

theorem turn {v : ℝ × ℝ} (hv : v ∈ circle) :
    ∃ w : ℝ × ℝ, v.1*w.2 - v.2*w.1 = 1 ∧
      ∀ x y : ℝ, x^2 + y^2 = 1 → x • v + y • w ∈ circle := by
  change v.1^2 + v.2^2 = 1 at hv
  refine ⟨(-v.2,v.1),?_,?_⟩
  · change v.1 * v.1 - v.2 * (-v.2) = 1
    linarith only [hv]
  · intro x y hxy
    change (x * v.1 + y * (-v.2))^2 + (x * v.2 + y * v.1)^2 = 1
    calc
      _ = (x^2+y^2) * (v.1^2 + v.2^2) := by ring
      _ = _ := by rw [hxy,hv,one_mul]

theorem highest :
    ∃ v ∈ circle, ∃ ξ ∈ m.support, ∀ w ∈ circle, ∀ η ∈ m.support,
      c w η + Real.sqrt (M w w η) ≤ c v ξ + Real.sqrt (M v v ξ) := by
  let H := fun p : (ℝ × ℝ) × Ω => c p.1 p.2 + Real.sqrt (M p.1 p.1 p.2)
  have hc : Continuous H := by unfold H; fun_prop
  obtain ⟨⟨v,ξ⟩,h,hmax⟩ := (circle_compact.prod m.compact).exists_isMaxOn
    (circle_nonempty.prod m.nonempty) hc.continuousOn
  exact ⟨v,h.1,ξ,h.2,fun w hw η hη => hmax (a:=(w,η)) ⟨hw,hη⟩⟩

#print axioms turn
#print axioms highest
end Selection
end ADM.Slice.Signed
