import WeightCollapse
import WeightDomainCharacter

/-! # The unique normalized square-positive solution on half-odd weights -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

def oddState : ↥(domain Odd) →ₗ[ℂ] ℂ := evalAt odd_stable.consistent

theorem oddState_one : oddState (start Odd) = 1 := evalAt_seed odd_stable.consistent

theorem odd_unique {ℓ : ↥(domain Odd) →ₗ[ℂ] ℂ} {u : Interaction} {Λ : ℝ} {c : ℂ}
    (hs : SquarePositive ℓ) (h : Solves ℓ u Λ 1 c) (p : domain Odd) :
    ℓ p = ℓ (start Odd) * oddState p := by
  have v : Odd metric.v := by simpa only [smeared_one] using odd_volume 1
  refine Weight.induction (fun q => ℓ q = ℓ (start Odd) * oddState q) ?_ ?_ ?_ ?_ p
  · dsimp only
    rw [oddState_one,mul_one]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,mul_add]
  · intro t a ha
    rw [map_smul,smul_eq_mul,map_smul,smul_eq_mul,ha]
    ring
  · intro a ha q _
    rw [h.active_ideal hs v ha ha.nonzero,oddState,eval_insert odd_stable.consistent,Complex.ofReal_zero,
      zero_mul,mul_zero]

theorem odd_classification (ℓ : ↥(domain Odd) →ₗ[ℂ] ℂ) (u : Interaction) (Λ : ℝ) :
    SquarePositive ℓ ∧ Solves ℓ u Λ 1 0 ∧ ℓ (start Odd) = 1 ↔ ℓ = oddState := by
  constructor
  · rintro ⟨hs,h,hn⟩
    exact LinearMap.ext fun p => by rw [odd_unique hs h p,hn,one_mul]
  · rintro rfl
    exact ⟨evalAt_squares odd_stable.consistent,solves_zero odd_stable u Λ 1,oddState_one⟩

#print axioms oddState_one
#print axioms odd_unique
#print axioms odd_classification
end ADM.Quantum.Weight
