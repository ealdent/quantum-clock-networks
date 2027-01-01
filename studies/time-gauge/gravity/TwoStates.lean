import TwoOrder
import HalfMomentsRepresentation

/-! # Square-positive joint states before imposing the metric order -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance Polynomial
open HalfFock.Moments (HasMoments mixture average states mixture_positive mixture_normalized)
open MeasureTheory
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (Λ : ℝ)

theorem nonneg_iff (z : ℂ) : OrderTest.Nonneg z ↔ HalfFock.Moments.Nonnegative z := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨rfl,h⟩
  · intro h
    exact ⟨z.re,h.2,Complex.ext rfl h.1⟩

theorem square_iff (c : ℝ) (F : P →ₗ[ℂ] ℂ) :
    SquarePositive (F.comp (surface r c)) ↔ HalfFock.Moments.Positive F := by
  have e (p : Test u) : surface r c (OrderTest.square p) =
      HalfFock.adj (surface r c p) * surface r c p := by
    rw [OrderTest.square,surface_mul,surface_conj]
  constructor
  · intro h p
    obtain ⟨q,rfl⟩ := surface_surj r c p
    rw [← e]
    exact (nonneg_iff _).mp (h q)
  · intro h q
    rw [nonneg_iff,LinearMap.comp_apply,e]
    exact h _

theorem joint_states (ℓ : Test u →ₗ[ℂ] ℂ) :
    Joint r Λ ℓ ∧ SquarePositive ℓ ∧ ℓ (start _) = 1 ↔
    ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), IsProbabilityMeasure μ ∧
      (mixture h).comp (surface r (-(2*Λ))) = ℓ := by
  constructor
  · rintro ⟨hj,hp,hu⟩
    have e := normal_factor r Λ (spatial_drops r hj.2) hj.1
    have h : HalfFock.Moments.Positive (ℓ.comp (geometric u)) :=
      (square_iff r (-(2*Λ)) _).mp (by rw [e]; exact hp)
    obtain ⟨μ,m,hμ,he⟩ := (states (ℓ.comp (geometric u))).mp
      ⟨from_spatial r Λ hj,h,by rw [LinearMap.comp_apply,geometric_one,hu]⟩
    exact ⟨μ,m,hμ,by rw [he,e]⟩
  · rintro ⟨μ,m,hμ,rfl⟩
    refine ⟨(joint_iff r Λ).mpr ⟨average m,rfl⟩,
      (square_iff r _ _).mpr (mixture_positive m),?_⟩
    rw [LinearMap.comp_apply,surface_start,(mixture_normalized m).mpr hμ]

theorem ordered_impossible (ℓ : Test u →ₗ[ℂ] ℂ) (h : Joint r Λ ℓ) (e : ℓ (start _) = 1) :
    ¬OrderPositive ℓ := by
  intro ho
  rw [order_zero r h.2 ho] at e
  exact zero_ne_one e

#print axioms nonneg_iff
#print axioms square_iff
#print axioms joint_states
#print axioms ordered_impossible
end ADM.Quantum.Two
