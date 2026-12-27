import Formal.ClockCloningSix

/-!
The exact three-way optimization in the finite row model. Accept
with some positive probability, require a minimum first-output score,
maximize joint score, then maximize acceptance among all optimizers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Ensemble

def Best (d : ℕ) [NeZero d] (s t p : ℝ) : Prop :=
  (∃ A : Bool → Piece d, fits A ∧ 0 < amount A ∧
    localScore A = s ∧ jointScore A = t ∧ probability A = p) ∧
  ∀ (J : Type) [Fintype J] (A : J → Piece d), fits A → 0 < amount A →
    s ≤ localScore A → jointScore A ≤ t ∧ (t ≤ jointScore A → probability A ≤ p)

theorem best (d : ℕ) [NeZero d] (h : 0 ≤ a) :
    Best d (accuracy d a) (optimum d a) (success d a) := by
  refine ⟨⟨filters d a,valid h,?_,pair_score h,both_score h,?_⟩,
    fun _ _ A g t s => ⟨frontier A h t s,cost A h g t s⟩⟩
  · rw [size_formula h]
    exact div_pos (mul_pos (by norm_num) (volume_pos h)) (peak_pos h)
  rw [probability,size_formula h,success]

theorem at_six :
    ∃ t p : ℝ, Best 6 (99/100) t p ∧
      9881923858/10000000000 ≤ p ∧ p ≤ 9881923859/10000000000 := by
  obtain ⟨b,u,k,g⟩ := six
  rw [← k]
  exact ⟨_,_,best 6 u,g⟩
end Ensemble

end ClockNetwork.Cloning
