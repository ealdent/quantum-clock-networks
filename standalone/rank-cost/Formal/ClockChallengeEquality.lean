import Formal.ClockChallengeFace

/-!
The product inequality is exact on every independent uniform box.
No one coordinate bound can be decreased with the rest fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ}

namespace Grid
variable (m : Fin n → ℕ) (g : Fin n → ℝ)
def sides (j : Fin n) := ((m j:ℝ)+1)⁻¹

theorem exact_card :
    (Fintype.card (Vertex m):ℝ) * ∏ j, sides m j = 1 := by
  unfold Vertex
  rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,sides]
  exact mul_inv_cancel₀ (by positivity)

theorem attained (t : Independent g) :
    ((occupiedLevels (uniform m g)).card:ℝ) * ∏ j, sides m j = 1 := by
  refine le_antisymm ?_ (sharp_product t (fun j => bound m g j))
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le _))
    (prod_nonneg fun j _ => by unfold sides; positivity)) (exact_card m).le

theorem optimal (t : Independent g) (j : Fin n) {δ : ℝ} :
    (uniform m g).closeBy (g j) δ ↔ sides m j ≤ δ := by
  refine ⟨fun h => ?_,fun a A x => (bound m g j A x).trans a⟩
  let c := Function.update (sides m) j δ
  have r : ∀ k, (uniform m g).closeBy (g k) (c k) := by
    intro k
    by_cases e : k = j
    · subst k; simpa [c] using h
    rw [show c k = sides m k from Function.update_of_ne e _ _]
    exact bound m g k
  have b := (exact_card m).le.trans (support_product t r)
  have d := le_of_mul_le_mul_left b (by positivity)
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ c (mem_univ j)] at d
  have e : ∏ k ∈ univ.erase j, c k = ∏ k ∈ univ.erase j, sides m k :=
    prod_congr rfl fun _ a => Function.update_of_ne (mem_erase.mp a).1 _ _
  rw [e,show c j = δ from Function.update_self _ _ _] at d
  exact le_of_mul_le_mul_right d (prod_pos fun _ _ => by unfold sides; positivity)
end Grid

end ClockNetwork.Challenge
