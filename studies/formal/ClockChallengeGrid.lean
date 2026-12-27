import Formal.ClockChallengeProduct

/-!
A rectangular grid with an arbitrary side length m j + 1 in each
direction. A one-step shift cancels every shared interior term.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ} {g : Fin n → ℝ}

namespace Grid
variable (m : Fin n → ℕ)
abbrev Vertex := (i : Fin n) → Fin (m i + 1)

def energy (g : Fin n → ℝ) (v : Vertex m) := ∑ i, (v i).val * g i
def uniform (g : Fin n → ℝ) : Law (Vertex m) where
  level := energy m g
  prob := fun _ => (Fintype.card (Vertex m):ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

abbrev rest (j : Fin n) := (i : {i // i ≠ j}) → Fin (m i + 1)
def unpack (j : Fin n) : Fin (m j+1) × rest m j ≃ Vertex m :=
  (Equiv.piSplitAt j (fun i => Fin (m i+1))).symm

theorem neighbors (j : Fin n) (v : rest m j) (k : Fin (m j)) :
    energy m g (unpack m j (k.succ,v)) =
      energy m g (unpack m j (k.castSucc,v)) + g j := by
  conv_rhs => rhs; rw [show g j = ∑ i, if i = j then g i else 0 by simp]
  unfold energy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i = j
  · subst i
    simp [unpack,add_mul]
  simp [unpack,a]

theorem endpoints {s : ℕ} (f h : Fin (s+1) → ℝ) (a : ∀ k : Fin s, f k.castSucc = h k.succ) :
    (∑ k, f k) - ∑ k, h k = f (Fin.last s) - h 0 := by
  rw [Fin.sum_univ_castSucc f,Fin.sum_univ_succ h]
  simp only [a]
  ring
end Grid

end ClockNetwork.Challenge
