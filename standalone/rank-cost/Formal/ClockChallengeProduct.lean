import Formal.ClockChallengeSupport

/-!
Product bound for an arbitrary finite distribution and independent
shifts. The middle quantity is exp(−H), for energy entropy H.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ} {g : Fin n → ℝ}

variable {p : Law I} {δ : Fin n → ℝ} (t : Independent g)
variable (h : ∀ j, p.closeBy (g j) (δ j))
include t h

theorem entropy : typical p ≤ ∏ j, δ j :=
  geometric p.nonneg p.total (v:=fun j i => ratio p g j (p.level i))
    (fun j _ => ratio_nn p g j _) (fun j => ratio_mean p g t j (h j))
    (fun _ => atom_nn p 0 _) (chain p g)

theorem sharp_product : 1 ≤ ((occupiedLevels p).card:ℝ) * ∏ j, δ j :=
  (size p).trans (mul_le_mul_of_nonneg_left (entropy t h) (by positivity))

theorem support_product : 1 ≤ (Fintype.card I:ℝ) * ∏ j, δ j := by
  have a : 0 ≤ ∏ j, δ j :=
    prod_nonneg fun j _ => (abs_nonneg _).trans (h j ∅ 0)
  exact (sharp_product t h).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (count_le p)) a)

end ClockNetwork.Challenge
