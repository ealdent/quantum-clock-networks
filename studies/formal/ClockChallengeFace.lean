import Formal.ClockChallengeGrid

/-!
For any event, at most one endpoint on each parallel line changes
its count. Divide by the full number of grid points.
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
variable (m : Fin n → ℕ) (g : Fin n → ℝ) (j : Fin n)

theorem face :
    (Fintype.card (rest m j):ℝ) * (Fintype.card (Vertex m):ℝ)⁻¹ =
    ((m j:ℝ)+1)⁻¹ := by
  rw [← Fintype.card_congr (unpack m j),Fintype.card_prod,Fintype.card_fin]
  push_cast
  have h : (Fintype.card (rest m j):ℝ) ≠ 0 := by positivity
  field_simp

theorem bound : (uniform m g).closeBy (g j) ((m j:ℝ)+1)⁻¹ := by
  intro A t
  let p := (Fintype.card (Vertex m):ℝ)⁻¹
  let F := fun x (w : Vertex m) => if energy m g w + x ∈ A then p else 0
  have split (x : ℝ) : (uniform m g).mass A x =
      ∑ v : rest m j, ∑ k, F x (unpack m j (k,v)) := by
    change ∑ w, F x w = _
    rw [← Equiv.sum_comp (unpack m j) (F x),Fintype.sum_prod_type,sum_comm]
  rw [split,split,← sum_sub_distrib,← face m j]
  apply (abs_sum_le_sum_abs _ _).trans
  have a : 0 ≤ p := by unfold p; positivity
  have b : ∑ _v : rest m j, p = (Fintype.card (rest m j):ℝ)*p := by simp
  rw [← b]
  apply sum_le_sum
  intro v _
  rw [endpoints (fun k => F (t+g j) (unpack m j (k,v)))
    (fun k => F t (unpack m j (k,v))) (by
      intro k
      simp only [F,neighbors]
      rw [add_assoc,add_comm (g j) t])]
  dsimp only [F]
  split_ifs <;> simp [abs_of_nonneg a,a]

end Grid

end ClockNetwork.Challenge
