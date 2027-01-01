import SliceFrame

/-! # Two-coordinate tests of first-order embedding operators -/
noncomputable section
namespace ADM.Slice.Symbol

open Module

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
variable {ev : D →ₗ[ℂ] E} {P Q H K : End ℂ D} {A B C F : End ℂ E}

/-- Ordered commutator on a common complex linear test space. -/
def br (H K : End ℂ D) : End ℂ D := H * K - K * H

theorem br_apply (H K : End ℂ D) (u : D) : br H K u = H (K u) - K (H u) := rfl

/-- Only the mixed-order test with this pair of multipliers is required. -/
def FirstOrder (H P Q : End ℂ D) : Prop := br (br H P) Q = 0

/-- No boundedness of the differential operators or of point evaluation is needed. -/
structure Principal (ev : D →ₗ[ℂ] E) (H P Q : End ℂ D) (A B : End ℂ E) : Prop where
  first : FirstOrder H P Q
  left : ∀ w, ev (br H P w) = A (ev w)
  right : ∀ w, ev (br H Q w) = B (ev w)

/-- The two scalar commutation tests obeyed by a zero-order change. -/
structure OrderZero (U P Q : End ℂ D) : Prop where
  left : br U P = 0
  right : br U Q = 0

theorem br_add (H K P : End ℂ D) : br (H+K) P = br H P + br K P := by
  unfold br
  rw [add_mul, mul_add]
  abel

theorem Principal.add_zero (h : Principal ev H P Q A B) (hU : OrderZero K P Q) :
    Principal ev (H+K) P Q A B := by
  have hP : br (H+K) P = br H P := by rw [br_add, hU.left, _root_.add_zero]
  have hQ : br (H+K) Q = br H Q := by rw [br_add, hU.right, _root_.add_zero]
  exact ⟨by rw [FirstOrder, hP]; exact h.first,
    fun w => by rw [hP, h.left], fun w => by rw [hQ, h.right]⟩

/-- Symmetric principal order of a commutator. The scalar multipliers need
not even be assumed to commute for this identity. -/
theorem double_bracket (H K P Q : End ℂ D) :
    br (br (br H K) P) Q =
      br (br (br H P) Q) K + br (br H P) (br K Q) +
      br (br H Q) (br K P) + br H (br (br K P) Q) := by
  simp only [br, mul_sub, sub_mul, mul_assoc]
  abel

theorem mixed (hH : Principal ev H P Q A B) (hK : Principal ev K P Q C F) (w : D) :
    ev (br (br (br H K) P) Q w) = (br A F + br B C) (ev w) := by
  have hh := hH.first
  have hk := hK.first
  unfold FirstOrder at hh hk
  rw [double_bracket, hh, hk]
  have h0 (J : End ℂ D) : br 0 J = 0 := by simp [br]
  have h1 (J : End ℂ D) : br J 0 = 0 := by simp [br]
  rw [h0, h1, zero_add, add_zero, LinearMap.add_apply, map_add, LinearMap.add_apply]
  rw [br_apply, br_apply (br H Q), map_sub, map_sub, hH.left, hH.right, hK.left, hK.right,
    hK.right, hK.left, hH.left, hH.right]
  rfl

/-- Centering is only needed to express the mixed bracket on an ordinary
two-coordinate test section. -/
def Centered (ev : D →ₗ[ℂ] E) (P : End ℂ D) : Prop := ∀ w, ev (P w) = 0

theorem centered_test (hp : Centered ev P) (hq : Centered ev Q) (H : End ℂ D) (w : D) :
    ev (br (br H P) Q w) = ev (H (P (Q w))) := by
  rw [br_apply, map_sub, hq, sub_zero, br_apply, map_sub, hp, sub_zero]

theorem FirstOrder.vanish (h : FirstOrder H P Q) (hp : Centered ev P)
    (hq : Centered ev Q) (w : D) : ev (H (P (Q w))) = 0 := by
  unfold FirstOrder at h
  rw [← centered_test hp hq, h, LinearMap.zero_apply, map_zero]

theorem mixed_test (hp : Centered ev P) (hq : Centered ev Q)
    (hH : Principal ev H P Q A B) (hK : Principal ev K P Q C F) (w : D) :
    ev (br H K (P (Q w))) = (br A F + br B C) (ev w) := by
  rw [← centered_test hp hq, mixed hH hK]

#print axioms double_bracket
#print axioms mixed_test
#print axioms Principal.add_zero
end ADM.Slice.Symbol
