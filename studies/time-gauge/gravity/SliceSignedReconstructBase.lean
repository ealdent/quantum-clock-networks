import SliceEndpointTwoSite
import SliceSignedOperator

/-! # Signed characteristic bands of a common spacelike jet -/
noncomputable section
namespace ADM.Slice.Signed
open Cone ContinuousMeter
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

variable {l : Cov} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω) (hl : l ≠ 0)

/-- The reference time form cannot vanish on another unit normal to the
same spatial plane. Its sign can vary over the family. -/
def geometry : Band Ω where
  r := ⟨fun ξ => timeForm (F ξ₀) z ((F ξ).n z),
    (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)⟩
  a := ⟨fun ξ => upper (timeForm (F ξ₀) z ((F ξ).n z))
    (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)), by
      have h₁ := (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)
      have h₂ := (l.comp (pull (F ξ₀) z)).continuous.comp (H.normal_slice hz)
      have h₃ := l.continuous.comp (Endpoint.up_continuous H hz ξ₀ l)
      exact (h₂.div h₁ (fun ξ => (timeForm_ne (hz ξ₀) (hz ξ)))).add
        (h₃.div (h₁.pow 2) (fun ξ => pow_ne_zero _ (timeForm_ne (hz ξ₀) (hz ξ)))).sqrt⟩
  b := ⟨fun ξ => lower (timeForm (F ξ₀) z ((F ξ).n z))
    (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)), by
      have h₁ := (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)
      have h₂ := (l.comp (pull (F ξ₀) z)).continuous.comp (H.normal_slice hz)
      have h₃ := l.continuous.comp (Endpoint.up_continuous H hz ξ₀ l)
      exact (h₂.div h₁ (fun ξ => (timeForm_ne (hz ξ₀) (hz ξ)))).sub
        (h₃.div (h₁.pow 2) (fun ξ => pow_ne_zero _ (timeForm_ne (hz ξ₀) (hz ξ)))).sqrt⟩
  ne := fun ξ => timeForm_ne (hz ξ₀) (hz ξ)
  gap := fun ξ => speeds (timeForm_ne (hz ξ₀) (hz ξ)) (directional_pos (hz ξ) hl)

theorem geometry_r (ξ : Ω) :
    (geometry H hz ξ₀ hl).r ξ = timeForm (F ξ₀) z ((F ξ).n z) := rfl

theorem geometry_a (ξ : Ω) :
    (geometry H hz ξ₀ hl).a ξ = upper (timeForm (F ξ₀) z ((F ξ).n z))
      (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)) := rfl

theorem geometry_b (ξ : Ω) :
    (geometry H hz ξ₀ hl).b ξ = lower (timeForm (F ξ₀) z ((F ξ).n z))
      (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)) := rfl

theorem geometry_mid (ξ : Ω) :
    (geometry H hz ξ₀ hl).mid ξ = l (pull (F ξ₀) z ((F ξ).n z)) /
      timeForm (F ξ₀) z ((F ξ).n z) := by
  change ((geometry H hz ξ₀ hl).a ξ + (geometry H hz ξ₀ hl).b ξ) / 2 = _
  rw [geometry_a,geometry_b,upper,lower]
  ring

theorem geometry_widthSq (ξ : Ω) :
    (geometry H hz ξ₀ hl).widthSq ξ = l ((F ξ).up z l) /
      (timeForm (F ξ₀) z ((F ξ).n z))^2 := by
  change (((geometry H hz ξ₀ hl).a ξ - (geometry H hz ξ₀ hl).b ξ)/2)^2 = _
  rw [geometry_a,geometry_b,upper,lower]
  have h := div_pos (directional_pos (hz ξ) hl)
    (sq_pos_of_ne_zero (timeForm_ne (hz ξ₀) (hz ξ)))
  convert Real.sq_sqrt h.le using 2
  ring

#print axioms geometry
#print axioms geometry_mid
#print axioms geometry_widthSq

end ADM.Slice.Signed
