import Formal.ClockOffsetMasks

/-!
The two settings have product probabilities. Each filter
with nonzero weight selects exactly the ground ray of the
law with the corresponding source terms replaced.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (a b : Mask d)
variable (h : weight φ = 1) (k : weight ψ = 1)
include h k

theorem independent :
    weight (filtered a b (prepare A B φ ψ)) =
      Complex.normSq (coeff φ a) * Complex.normSq (coeff ψ b) := by
  rw [replacement]
  have g := (ground A B _ _ (picked φ a h) (picked ψ b k)).1
  have v (c : ℂ) (z : Space d X → ℂ) : weight (c • z) = Complex.normSq c * weight z := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
  rw [v,g,mul_one,map_mul]

theorem intervention (p : coeff φ a ≠ 0) (q : coeff ψ b ≠ 0) :
    Common A B (filtered a b (prepare A B φ ψ)) ∧
    0 < weight (filtered a b (prepare A B φ ψ)) ∧
    ∀ v, Eigen (law A B (pick φ a) (pick ψ b)) 0 v ↔
      ∃ c : ℂ, v = c • filtered a b (prepare A B φ ψ) := by
  refine ⟨masks_close A B a b (in_kernel A B (inputs φ ψ)),?_,?_⟩
  · rw [independent A B φ ψ a b h k]
    exact mul_pos (Complex.normSq_pos.mpr p) (Complex.normSq_pos.mpr q)
  intro v
  rw [vanishes,unique_ray _ _ _ _ _ (picked φ a h) (picked ψ b k),replacement]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c/(coeff φ a * coeff ψ b),by rw [smul_smul,div_mul_cancel₀ _ (mul_ne_zero p q)]⟩
  rintro ⟨c,rfl⟩
  exact ⟨_,smul_smul ..⟩

end ClockNetwork.Offset
